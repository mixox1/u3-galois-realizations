#!/usr/bin/env python3
"""Rebuild modular symbols and compare their Hecke eigenvalues with published examples."""

import argparse
import io
import json
from concurrent.futures import ProcessPoolExecutor
from contextlib import redirect_stdout
from fractions import Fraction
from itertools import product
from multiprocessing import get_context
from pathlib import Path

if not __debug__:
    raise SystemExit(
        "Refusing to run benchmark_published.py with Python optimization (-O / PYTHONOPTIMIZE), "
        "which disables assert statements."
    )

from export_certificates import FieldF64, FieldF81, nullspace_F, reconstruct_space

REFERENCE = Path(__file__).resolve().parents[1] / "benchmarks" / "reference.json"


class PrimeField:
    def __init__(self, ell):
        self.size = self.p = ell
        self.ADD = [[(a + b) % ell for b in range(ell)] for a in range(ell)]
        self.SUB = [[(a - b) % ell for b in range(ell)] for a in range(ell)]
        self.MUL = [[a * b % ell for b in range(ell)] for a in range(ell)]
        self.INV = [0] + [pow(a, -1, ell) for a in range(1, ell)]
        self.NEG = [(-a) % ell for a in range(ell)]
        self.CONJ = list(range(ell))
        self.MINUS1 = ell - 1


class Lookup:
    """Provide the same arithmetic indexing over Q as the finite-field tables."""

    def __init__(self, evaluate):
        self.evaluate = evaluate

    def __getitem__(self, entry):
        return self.evaluate(entry)


class RationalField:
    size = "Q"
    MINUS1 = -1
    ADD = Lookup(lambda a: Lookup(lambda b: a + b))
    SUB = Lookup(lambda a: Lookup(lambda b: a - b))
    MUL = Lookup(lambda a: Lookup(lambda b: a * b))
    NEG = Lookup(lambda a: -a)
    INV = Lookup(lambda a: 1 / Fraction(a))
    CONJ = Lookup(lambda a: a)


def character(case, field):
    level, kind = case["level"], case["kind"]
    if kind == "dihedral":
        return 2, [0] + [
            1 if pow(a, (level - 1) // 2, level) == 1 else field.MINUS1
            for a in range(1, level)
        ]
    if kind == "flag":
        values = [0] * level
        order = case["character_order"]
        g = case["generator"]
        zeta = case["generator_value"]
        value = 1
        for k in range(level - 1):
            values[pow(g, k, level)] = value
            value = field.MUL[value][zeta]
        if len(set(values[1:])) != order or 0 in values[1:] or value != 1:
            raise ValueError("Incorrect character fixture")
        return order, values
    return 1, [0] + [1] * (level - 1)


def factor_degrees(polynomial, prime):
    """Factor these small monic polynomials by trial division over F_p.

    Return None when the reduction has a repeated irreducible factor.
    """
    residual = [a % prime for a in polynomial]
    factors = set()
    degree = 1
    while 2 * degree <= len(residual) - 1:
        for coefficients in product(range(prime), repeat=degree):
            divisor = (*coefficients, 1)
            while len(residual) > degree:
                remainder = residual.copy()
                quotient = [0] * (len(residual) - degree)
                for i in reversed(range(len(quotient))):
                    quotient[i] = remainder[i + degree]
                    for j, a in enumerate(divisor):
                        remainder[i + j] = (remainder[i + j] - quotient[i] * a) % prime
                if any(remainder):
                    break
                if divisor in factors:
                    return None
                factors.add(divisor)
                residual = quotient
        degree += 1
    if len(residual) > 1:
        if tuple(residual) in factors:
            return None
        factors.add(tuple(residual))
    return tuple(sorted(len(factor) - 1 for factor in factors))


def dihedral_pair(coefficient, prime):
    # D4 acts by signed permutations of (u,v) for the quartic roots ±u, ±v.
    # Its determinant is the character of uv(u²-v²).
    cycle = factor_degrees([-3, 0, coefficient, 0, 1], prime)
    determinant_square = -3 * (coefficient**2 + 12)
    symbol = pow(determinant_square % prime, (prime - 1) // 2, prime)
    det = 1 if symbol == 1 else 2
    traces = {(1, (1, 1, 1, 1)): 2, (1, (2, 2)): 1, (1, (4,)): 0,
              (2, (1, 1, 2)): 0, (2, (2, 2)): 0}
    if symbol == 0 or (det, cycle) not in traces:
        raise ValueError(f"Cannot read unramified D4 data at p={prime}")
    trace = traces[det, cycle]
    # For D4 ⊕ 1 the coefficient of X is det(D4) + tr(D4) = p b_p.
    return (trace + 1) % 3, (det + trace) * pow(prime, -1, 3) % 3


def septic_options(polynomials, prime):
    # These are the characteristic polynomials of GL3(F2) for the given
    # cycle types on its seven nonzero vectors. In particular a 7-cycle
    # can have either of the two irreducible cubics.
    options = {(7,): ((0, 1), (1, 0)), (1, 2, 4): ((1, 1),), (1, 3, 3): ((0, 0),)}
    cycles = {factor_degrees(poly, prime) for poly in polynomials} - {None}
    if len(cycles) != 1 or next(iter(cycles)) not in options:
        raise ValueError(f"Cannot read a common squarefree septic cycle type at p={prime}")
    return options[next(iter(cycles))]


def flag_pairs(field, values, primes, *, inverse):
    def scalar(n):
        value = 0
        for _ in range(n % field.p):
            value = field.ADD[value][1]
        return value

    pairs = []
    for p in primes:
        value = values[p % len(values)]
        eta = field.INV[value] if inverse else value
        first = field.ADD[scalar(1 + p * p)][field.MUL[scalar(p)][eta]]
        second = field.ADD[scalar(p)][field.MUL[scalar(1 + p * p)][eta]]
        pairs.append((first, second))
    return tuple(pairs)


def check_flag_covector(space, primes, pairs, field, values):
    # Alternating sum of flag weights on a unimodular apartment. A flag
    # starts with a line in the level hyperplane and leaves that hyperplane.
    plus, minus, times = field.ADD, field.SUB, field.MUL

    def value(bottom):
        a, b, c = bottom
        x = minus[values[b]][values[c]] if a == 0 else 0
        if b == 0:
            x = plus[x][minus[values[c]][values[a]]]
        if c == 0:
            x = plus[x][minus[values[a]][values[b]]]
        return x

    covector = list(map(value, space.basis_cosets))
    if not any(covector):
        raise ValueError("Boundary flag covector vanished")
    for p, pair in zip(primes, pairs, strict=True):
        for operator, a in zip(("Tp1", "Tpp"), pair, strict=True):
            for j, column in enumerate(zip(*space.hecke[p, operator])):
                actual = 0
                for x, y in zip(covector, column, strict=True):
                    actual = plus[actual][times[x][y]]
                if actual != times[a][covector[j]]:
                    raise ValueError(f"Boundary flag covector failed at {operator}, p={p}")


def expected_signatures(case, field, values):
    kind, primes = case["kind"], case["primes"]
    if kind == "pairs":
        return [tuple(map(tuple, packet)) for packet in case["eigenvalues"]]
    if kind == "conjugate":
        return sorted({
            tuple(((a + b * root) % field.p, (a - b * root) % field.p)
                  for a, b in case["coefficients"])
            for root in range(field.p)
            if (root * root - case["discriminant_parameter"]) % field.p == 0
        })
    if kind == "dihedral":
        return [tuple(dihedral_pair(case["quartic_coefficient"], p) for p in primes)]
    if kind == "septic":
        return list(product(*(septic_options(case["polynomials"], p) for p in primes)))
    if kind == "flag":
        correct = flag_pairs(field, values, primes, inverse=True)
        inverted = flag_pairs(field, values, primes, inverse=False)
        return list(dict.fromkeys((correct, inverted, tuple((b, a) for a, b in correct))))
    raise ValueError(f"Unknown comparison: {kind}")


def joint_dimension(space, primes, signature, field):
    if space.dimension == 0:
        return 0
    equations = []
    for p, pair in zip(primes, signature, strict=True):
        for operator, a in zip(("Tp1", "Tpp"), pair, strict=True):
            equations.extend(
                [field.SUB[x][a] if i == j else x for j, x in enumerate(row)]
                for i, row in enumerate(space.hecke[p, operator])
            )
    return len(nullspace_F(equations, field))


def run_case(case):
    ell, level, kind = case["ell"], case["level"], case["kind"]
    primes = case["primes"]
    size = case.get("field_size", ell)
    if ell == 0:
        field = RationalField()
    elif size in (64, 81):
        field = {64: FieldF64, 81: FieldF81}[size]()
    else:
        field = PrimeField(ell)
    order, values = character(case, field)
    with redirect_stdout(io.StringIO()):
        space = reconstruct_space(level, order, field, primes, values)

    name = case["id"]
    if kind == "dimension":
        wanted = case["dimension"]
        if space.dimension != wanted:
            raise ValueError(f"{name}: expected dimension {wanted}, found {space.dimension}")
        return space.dimension, []

    candidates = expected_signatures(case, field, values)
    packets = [(signature, joint_dimension(space, primes, signature, field))
               for signature in candidates]
    found = [(signature, multiplicity) for signature, multiplicity in packets if multiplicity]
    if kind == "septic":
        if len(found) != 2:
            raise ValueError(f"{name}: expected two dual eigensystems, found {found}")
        first, second = (signature for signature, _ in found)
        if first != tuple((b, a) for a, b in second):
            raise ValueError(f"{name}: the two eigensystems are not dual")
    elif kind == "flag":
        if len(candidates) != 3 or space.dimension != 1 or found != [(candidates[0], 1)]:
            raise ValueError(f"{name}: flag test failed to distinguish inversion or operator exchange: {packets}")
        check_flag_covector(space, primes, candidates[0], field, values)
    elif not candidates or len(found) != len(candidates):
        raise ValueError(f"{name}: missing expected joint eigensystem: {packets}")
    if kind in ("pairs", "septic") and any(m != 1 for _, m in found):
        raise ValueError(f"{name}: expected one-dimensional eigenspaces: {found}")
    return space.dimension, found


def make_table(cases, results, sources):
    source_link = lambda key: f"[{key}]({sources[key]['url']})" if key in sources else "Boundary flag"
    lines = [
        "# Benchmark results", "",
        "Generated by `python3 scripts/benchmark_published.py --markdown benchmarks/RESULTS.md`.",
        "See [the benchmark guide](README.md) for commands, conventions and sources.", "",
        "## Published characteristic-zero dimensions", "",
        f"The dimensions over Q are compared with the complex dimensions in {source_link('VG1')}.", "",
        "| Level | Published dimension | Computed dimension |",
        "| ---: | ---: | ---: |",
    ]
    for case, (dimension, _) in zip(cases, results):
        if case["kind"] == "dimension":
            lines.append(f"| {case['level']} | {case['dimension']} | {dimension} |")
    lines.extend([
        "", "## Hecke eigenvalues", "",
        "Pairs are listed in prime order. Every row matched the reference comparison.",
        "Quotient dimensions and multiplicities are computed by this run.", "",
        "| Case | Source | Field | Character order | Quotient dim. | Primes | (a, b) pairs | Eigenspace dim. |",
        "| --- | --- | --- | ---: | ---: | --- | --- | ---: |",
    ])
    for case, (dimension, packets) in zip(cases, results):
        if not packets:
            continue
        key = case["source"]
        order = case.get("character_order", 2 if key == "ADP" else 1)
        field = f"F{case.get('field_size', case['ell'])}"
        primes = ", ".join(map(str, case["primes"]))
        for signature, multiplicity in packets:
            pairs = ", ".join(f"({a}, {b})" for a, b in signature)
            lines.append(f"| `{case['id']}` | {source_link(key)} | {field} | {order} | "
                         f"{dimension} | {primes} | {pairs} | {multiplicity} |")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true", help="list benchmark case IDs")
    parser.add_argument("--case", action="append", help="run only this case (repeatable)")
    parser.add_argument("--quick", action="store_true", help="skip the two slowest cases")
    parser.add_argument("--jobs", type=int, default=1, help="parallel worker processes")
    parser.add_argument("--markdown", type=Path, help="write a full results table after all checks pass")
    args = parser.parse_args()
    data = json.loads(REFERENCE.read_text(encoding="utf-8"))
    cases = [
        {"id": f"vg-{level}-q", "kind": "dimension", "level": int(level),
         "dimension": dimension, "ell": 0, "primes": []}
        for level, dimension in data["rational_dimensions"].items()
    ] + data["eigenvalue_cases"]
    ids = {case["id"] for case in cases}
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.case and set(args.case) - ids:
        parser.error(f"unknown case(s): {', '.join(sorted(set(args.case) - ids))}")
    if args.markdown and (args.case or args.quick or args.list):
        parser.error("--markdown requires the full suite")
    if args.list:
        print("\n".join(case["id"] for case in cases))
        return
    if args.case:
        cases = [case for case in cases if case["id"] in args.case]
    if args.quick:
        cases = [case for case in cases if case["id"] not in {"vg-163-q", "aps-251-f2"}]
    if not cases:
        parser.error("no cases selected")
    def report(computations):
        results = []
        for case, result in zip(cases, computations):
            dimension, packets = result
            results.append(result)
            print(f"PASS {case['id']}: dimension {dimension}, {len(packets)} matched eigensystem(s)", flush=True)
            if args.case and packets:
                print(f"  Primes: {case['primes']}")
                for signature, multiplicity in packets:
                    print(f"  {signature} (eigenspace dimension {multiplicity})")
        return results

    if args.jobs == 1:
        results = report(map(run_case, cases))
    else:
        with ProcessPoolExecutor(max_workers=args.jobs, mp_context=get_context("spawn")) as pool:
            results = report(pool.map(run_case, cases))
    print(f"PASS {len(cases)} cases on {len({case['level'] for case in cases})} distinct levels.")
    if args.markdown:
        args.markdown.write_text(make_table(cases, results, data["sources"]), encoding="utf-8")


if __name__ == "__main__":
    main()
