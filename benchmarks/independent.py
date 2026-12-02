#!/usr/bin/env python3
"""Reconstruct the full quotients and verify all four Hecke certificates."""

import argparse
import json
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path

if not __debug__:
    raise SystemExit(
        "Refusing to run independent.py with Python optimization (-O / PYTHONOPTIMIZE)."
    )


def field_tables(ell):
    # Elements are packed polynomial coefficients in base ell. Find their
    # logarithms by repeatedly multiplying by t modulo the defining polynomial.
    degree, feedback = (6, 3) if ell == 2 else (4, 28)
    size = ell**degree
    digits = [tuple(a // ell**i % ell for i in range(degree)) for a in range(size)]

    def packed(coefficients):
        return sum(ell**i * (x % ell) for i, x in enumerate(coefficients))

    add = [[packed(a + b for a, b in zip(x, y)) for y in digits] for x in digits]
    neg = [packed(-a for a in x) for x in digits]
    powers = [1]
    for _ in range(size - 2):
        high, shifted = divmod(ell * powers[-1], size)
        powers.append(add[shifted][packed(high * x for x in digits[feedback])])
    if len(set(powers)) != size - 1 or 0 in powers:
        raise ValueError("The defining polynomial does not give the expected primitive root")
    logs = {a: i for i, a in enumerate(powers)}
    mul = [[0 if a == 0 or b == 0 else powers[(logs[a] + logs[b]) % (size - 1)]
            for b in range(size)] for a in range(size)]
    inv = [0] + [powers[-logs[a] % (size - 1)] for a in range(1, size)]
    q = ell ** (degree // 2)
    conj = [0] + [powers[(q * logs[a]) % (size - 1)] for a in range(1, size)]
    encode = list(range(size)) if ell == 2 else [0, *powers]
    return add, neg, mul, inv, conj, encode


def permutation_sign(p):
    return (-1) ** sum(p[i] > p[j] for i, j in combinations(range(3), 2))


class Coinvariants:
    def __init__(self, level, chi, field):
        self.level, self.chi = level, chi
        self.add, self.neg, self.mul, self.inv, self.conj, _ = field
        self.mod_inv = [0] + [pow(a, -1, level) for a in range(1, level)]
        # Normalize the last nonzero coordinate. Process all three-term
        # relations in this set of coordinates, even when an orbit vanishes.
        points = [(a, b, 1) for a in range(level) for b in range(level)]
        points += [(a, 1, 0) for a in range(level)] + [(1, 0, 0)]
        self.orbits = {}
        self.generators = []
        for point in points:
            if point in self.orbits:
                continue
            orbit = {}
            killed = False
            for p in permutations(range(3)):
                sign = 1 if permutation_sign(p) == 1 else self.neg[1]
                for second, third in product((1, -1), repeat=2):
                    row = (point[p[0]], second * point[p[1]], third * point[p[2]])
                    representative, scale = self.normalize(row)
                    weight = self.mul[sign][self.inv[chi[scale]]]
                    if orbit.setdefault(representative, weight) != weight:
                        killed = True
            index = len(self.generators)
            for representative, weight in orbit.items():
                self.orbits[representative] = (index, 0 if killed else weight)
            if not killed:
                self.generators.append(point)

        self.rows = {}
        for a, b, c in points:
            row = {}
            for bottom, sign in (((a, b, c), 1), ((a + b, b, c), self.neg[1]),
                                 ((a, a + b, c), self.neg[1])):
                i, weight = self.symbol(bottom)
                self.accumulate(row, i, self.mul[sign][weight])
            self.insert(self.rows, row)

        self.basis = [i for i in range(len(self.generators)) if i not in self.rows]
        self.coordinates = {}
        for i in range(len(self.generators)):
            result = {}
            if i in self.rows:
                for j, x in self.rows[i].items():
                    if j != i:
                        for k, y in self.coordinates[j].items():
                            self.accumulate(result, k, self.mul[self.neg[x]][y])
            else:
                result[i] = 1
            self.coordinates[i] = result

    def normalize(self, row):
        a, b, c = (x % self.level for x in row)
        scale = c or b or a
        inverse = self.mod_inv[scale]
        return (a * inverse % self.level, b * inverse % self.level, c * inverse % self.level), scale

    def symbol(self, row):
        representative, scale = self.normalize(row)
        i, weight = self.orbits[representative]
        return i, self.mul[weight][self.chi[scale]]

    def accumulate(self, row, i, x):
        if x:
            value = self.add[row.get(i, 0)][x]
            if value:
                row[i] = value
            else:
                del row[i]

    def add_scaled(self, target, vector, scale):
        for i, x in vector.items():
            self.accumulate(target, i, self.mul[scale][x])

    def certificate_basis(self, points):
        columns = []
        pivots = {}
        for point in points:
            i, scale = self.symbol(point)
            column = {}
            if scale:
                self.add_scaled(column, self.coordinates[i], scale)
            self.insert(pivots, column.copy())
            columns.append(column)
        if len(columns) != len(self.basis) or len(pivots) != len(self.basis):
            raise ValueError("The listed coset symbols do not form a quotient basis")
        return columns

    def insert(self, pivots, row):
        while row:
            i = max(row)
            if i not in pivots:
                scale = self.inv[row[i]]
                pivots[i] = {j: self.mul[x][scale] for j, x in row.items()}
                return
            scale = self.neg[row[i]]
            for j, value in pivots[i].items():
                self.accumulate(row, j, self.mul[value][scale])

    def hecke_columns(self, prime, exponent):
        reps = [(matrix, self.inv[self.chi[matrix[2][2] % self.level]])
                for matrix in hecke_lattices(prime, exponent)]
        for i in self.basis:
            lift = frame(self.generators[i])
            result = {}
            for matrix, scalar in reps:
                columns = tuple(tuple(sum(a * b for a, b in zip(row, v)) for row in matrix) for v in lift)
                for bottom in reduce_symbol(columns):
                    j, weight = self.symbol(bottom)
                    if weight:
                        scale = self.mul[scalar][weight]
                        for k, value in self.coordinates[j].items():
                            self.accumulate(result, k, self.mul[value][scale])
            yield result

    def check_hecke_coordinates(self, columns, basis_change, recorded, encode):
        # S sends the listed basis to the independently reconstructed basis.
        # Verify T_ind S = S T_JSON on every column.
        dim = len(self.basis)
        if len(recorded) != dim or any(len(row) != dim for row in recorded):
            raise ValueError("Recorded Hecke matrix has the wrong dimensions")
        operator = dict(zip(self.basis, columns, strict=True))
        for new_coordinates, old_image in zip(basis_change, zip(*recorded), strict=True):
            left, right = {}, {}
            for i, entry in new_coordinates.items():
                self.add_scaled(left, operator[i], entry)
            for vector, entry in zip(basis_change, old_image, strict=True):
                if entry:
                    self.add_scaled(right, vector, encode[entry])
            if left != right:
                raise ValueError("Recorded Hecke matrix disagrees after the change of basis")

    def tau_columns(self):
        # Independently compute the semilinear involution A_tau on our basis:
        # [M] |-> [D_N (M^T)^{-1}] = [D_N cof(M)] (all frame() lifts have det = +1).
        for i in self.basis:
            a, b, c = frame(self.generators[i])
            cof = (cross(b, c), cross(c, a), cross(a, b))
            columns = tuple((v[0], v[1], self.level * v[2]) for v in cof)
            result = {}
            for bottom in reduce_symbol(columns):
                j, weight = self.symbol(bottom)
                if weight:
                    for k, value in self.coordinates[j].items():
                        self.accumulate(result, k, self.mul[value][weight])
            yield result

    def check_tau_coordinates(self, columns, basis_change, recorded, encode):
        # Under basis change S (sending listed basis to our basis), semilinear
        # compatibility is A_ind S^(q) = S A_JSON on every column.
        dim = len(self.basis)
        if len(recorded) != dim or any(len(row) != dim for row in recorded):
            raise ValueError("Recorded A_tau matrix has the wrong dimensions")
        operator = dict(zip(self.basis, columns, strict=True))
        for new_coordinates, old_image in zip(basis_change, zip(*recorded), strict=True):
            left, right = {}, {}
            for i, entry in new_coordinates.items():
                self.add_scaled(left, operator[i], self.conj[entry])
            for vector, entry in zip(basis_change, old_image, strict=True):
                if entry:
                    self.add_scaled(right, vector, encode[entry])
            if left != right:
                raise ValueError("Recorded A_tau matrix disagrees after the change of basis")

    def eigen_equations(self, columns, value):
        equations = {i: {i: self.neg[value]} if value else {} for i in self.basis}
        for j, col in zip(self.basis, columns, strict=True):
            for i, x in col.items():
                self.accumulate(equations[i], j, x)
        return equations.values()


def frame(point):
    # A unimodular matrix written by columns. The normalized coordinate is
    # used as pivot, and the remaining columns complete the frame with unit rows.
    a, b, c = point
    if c:
        return ((1, 0, a), (0, 1, b), (0, 0, 1))
    if b:
        return ((1, 0, a), (0, 0, 1), (0, -1, 0))
    return ((0, 0, 1), (1, 0, 0), (0, 1, 0))


def hecke_lattices(prime, exponent):
    # Enumerate row lattices between p Z³ and Z³ by the reduced row echelon
    # spaces in F_p³. Dimension 3-k gives index p^k and determinant p^k.
    for pivots in combinations(range(3), 3 - exponent):
        free = [(i, j) for i in pivots for j in range(i + 1, 3) if j not in pivots]
        for entries in product(range(prime), repeat=len(free)):
            matrix = [[int(i == j) * (1 if i in pivots else prime) for j in range(3)] for i in range(3)]
            for (i, j), entry in zip(free, entries):
                matrix[i][j] = entry
            yield matrix


def cross(a, b):
    x, y, z = a
    r, s, t = b
    return (y * t - z * s, z * r - x * t, x * s - y * r)


def reduce_symbol(columns):
    # Use primitive columns and the first usable cofactor column, centered
    # modulo the determinant. The determinant drops in every nonzero term.
    stack = [columns]
    while stack:
        cols = stack.pop()
        contents = tuple(gcd(*v) for v in cols)
        if 0 in contents:
            continue
        a, b, c = cols = tuple(tuple(x // d for x in v) if d != 1 else v
                               for v, d in zip(cols, contents))
        cofactors = (cross(b, c), cross(c, a), cross(a, b))
        determinant = abs(sum(x * y for x, y in zip(a, cofactors[0])))
        if determinant == 0:
            continue
        if determinant == 1:
            # Flipping column 1 (det = -1 -> +1) negates a[2] only, which lies in the same
            # W_48/{+-I_3} orbit with identical weight because chi is even and self.orbits
            # quotients by all four column sign patterns.
            yield (a[2], b[2], c[2])
            continue
        for column in zip(*cofactors):
            residues = tuple((x + determinant // 2) % determinant - determinant // 2
                             for x in column)
            if any(residues):
                break
        else:
            raise ArithmeticError("No nonzero cofactor column modulo the determinant")
        v = tuple(sum(x * y for x, y in zip(row, residues)) // determinant for row in zip(*cols))
        for i, coefficient in enumerate(residues):
            if coefficient:
                stack.append((*cols[:i], v, *cols[i + 1:]))


def verify_level(documents):
    first = documents[0][1]
    level = first["level_N"]
    field = field_tables(first["field"]["char_ell"])
    _, _, mul, _, _, encode = field
    zeta = encode[first["field"]["zeta_value"]]
    chi = [0] * level
    g, value = first["primitive_root_N"], 1
    for k in range(level - 1):
        chi[pow(g, k, level)] = value
        value = mul[value][zeta]
    primes = sorted({int(p) for _, cert in documents for p in cert["eigenclass"]["hecke"]})
    for path, cert in documents:
        if cert["field"] != first["field"] or [encode[x] for x in cert["chi_table"]] != chi:
            raise ValueError(f"{path.stem}: unexpected field or character")
    space = Coinvariants(level, chi, field)
    dimension = len(space.basis)
    points, generators, rank = len(space.orbits), len(space.generators), len(space.rows)
    print(f"N={level}: {points} points, {generators} generators, relation rank {rank}, "
          f"quotient dimension {dimension}", flush=True)
    checks = {}
    basis_changes = {}
    for path, cert in documents:
        recorded = cert["space"]
        if (recorded["num_cosets"], recorded["num_gens"], recorded["dim"]) != (points, generators, dimension):
            raise ValueError(f"{path.stem}: quotient reconstruction disagrees with the recorded sizes")
        basis_changes[path.stem] = space.certificate_basis(recorded["basis_cosets"])
        checks[path.stem] = ({}, {})
    tau_cols = list(space.tau_columns())
    for path, cert in documents:
        try:
            space.check_tau_coordinates(tau_cols, basis_changes[path.stem], cert["A_tau_matrix"], encode)
        except ValueError as error:
            raise ValueError(f"{path.stem}, A_tau_matrix: {error}") from error
    print("  rebuilt semilinear involution A_tau and matched recorded matrix", flush=True)
    for p in primes:
        for exponent, key, matrix_key in ((1, "a_p", "Tp1_matrix"), (2, "b_p", "Tpp_matrix")):
            columns = list(space.hecke_columns(p, exponent))
            for path, cert in documents:
                label = path.stem
                data = cert["eigenclass"]
                if str(p) not in data["hecke"]:
                    continue
                record = data["hecke"][str(p)]
                try:
                    space.check_hecke_coordinates(columns, basis_changes[label], record[matrix_key], encode)
                except ValueError as error:
                    raise ValueError(f"{label}, p={p}, {matrix_key}: {error}") from error
                value = encode[record[key]]
                first_prime, all_primes = checks[label]
                for row in space.eigen_equations(columns, value):
                    if data["singer_prime"] == p:
                        space.insert(first_prime, row.copy())
                    space.insert(all_primes, row)
        print(f"  rebuilt T({p},1) and T({p},{p}) and matched both matrices", flush=True)

    for path, _ in documents:
        label = path.stem
        first_prime, all_primes = checks[label]
        dimensions = dimension - len(first_prime), dimension - len(all_primes)
        if dimensions != (1, 1):
            raise ValueError(f"{label}: expected joint eigenspace dimension 1 at p0 and at all primes, found {dimensions}")
        print(f"PASS {label}: recorded eigenvalues give a common 1-dimensional eigenspace", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--level", type=int, choices=(181, 223, 281), help="check only this level")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1] / "certificates"
    for level in (181, 223, 281):
        if args.level in (None, level):
            documents = [(path, json.loads(path.read_text(encoding="utf-8")))
                         for path in sorted(root.glob(f"*_N{level}_*.json"))]
            if not documents:
                raise ValueError(f"No certificates found for N={level}")
            verify_level(documents)


if __name__ == "__main__":
    main()
