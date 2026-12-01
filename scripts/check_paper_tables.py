#!/usr/bin/env python3
"""
Cross-check Tables 1, 2, 3 and numerical claims in paper/u3_galois.tex
(and optionally paper/u3_galois.pdf via pdftotext) directly against the
four JSON certificates in certificates/*.json.

Uses only the Python 3 standard library. Exits 0 on full match, nonzero on
any discrepancy.
"""

from __future__ import annotations

import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEX_PATH = ROOT / "paper" / "u3_galois.tex"
PDF_PATH = ROOT / "paper" / "u3_galois.pdf"
CERT_DIR = ROOT / "certificates"


# ---------------------------------------------------------------------------
# Canonical finite-field power formatting matching paper/u3_galois.tex
# ---------------------------------------------------------------------------

def _build_f64_log_table() -> dict[int, int]:
    """Map nonzero bitmask in F_64 = F_2[t]/(t^6 + t + 1) to k in 0..62 (t^k)."""
    log: dict[int, int] = {}
    val = 1
    for k in range(63):
        if val in log:
            raise RuntimeError("t is not primitive in F_64")
        log[val] = k
        val <<= 1
        if val & 64:
            val ^= 0x43  # t^6 + t + 1 = 0b1000011
    if val != 1 or len(log) != 63:
        raise RuntimeError("Invalid F_64 multiplicative group")
    return log


F64_LOG = _build_f64_log_table()


def code_to_exp(field_size: int, code: int) -> int | None:
    """Return exponent k such that element = t^k (0 <= k < size-1), or None for 0."""
    if code == 0:
        return None
    if field_size == 81:
        if not (1 <= code <= 80):
            raise ValueError(f"Invalid F_81 code: {code}")
        return code - 1
    if field_size == 64:
        if code not in F64_LOG:
            raise ValueError(f"Invalid F_64 bitmask: {code}")
        return F64_LOG[code]
    raise ValueError(f"Unsupported field size: {field_size}")


def parse_tex_power(cell: str, field_size: int) -> int | None:
    """Parse LaTeX cell like '$0$', '$1$', '$t$', '$t^6$', '$t^{72}$' to exponent k."""
    s = cell.strip()
    if s.startswith("$") and s.endswith("$"):
        s = s[1:-1].strip()
    if s == "0":
        return None
    if s == "1":
        return 0
    if s == "t":
        return 1
    m = re.fullmatch(r"t\^(?:\{(\d+)\}|(\d+))", s)
    if not m:
        raise ValueError(f"Cannot parse field element cell: {cell!r}")
    exp = int(m.group(1) or m.group(2))
    order = field_size - 1
    if not (0 <= exp < order):
        raise ValueError(f"Exponent {exp} out of canonical range [0, {order - 1}] in {cell!r}")
    return exp


def parse_tex_int(cell: str) -> int:
    """Parse LaTeX integer like '$32{,}943$' or '$6^\\ast$'."""
    s = cell.strip()
    if s.startswith("$") and s.endswith("$"):
        s = s[1:-1].strip()
    s = s.replace("{,}", "").replace(",", "")
    s = re.sub(r"\^\{\\ast\}|\^\\ast", "", s).strip()
    return int(s)


def fmt_exp(exp: int | None) -> str:
    if exp is None:
        return "0"
    if exp == 0:
        return "1"
    if exp == 1:
        return "t"
    return f"t^{exp}"


# ---------------------------------------------------------------------------
# LaTeX table extraction
# ---------------------------------------------------------------------------

def extract_table_rows(tex: str, label: str) -> list[list[str]]:
    """Extract data rows between \\midrule and \\bottomrule for the table with \\label{label}."""
    target = f"\\label{{{label}}}"
    block = None
    for m in re.finditer(r"\\begin\{table\}.*?\\end\{table\}", tex, re.DOTALL):
        if target in m.group(0):
            block = m.group(0)
            break
    if block is None:
        raise RuntimeError(f"Could not locate table with \\label{{{label}}} in {TEX_PATH}")
    body_m = re.search(r"\\midrule(.*?)\\bottomrule", block, re.DOTALL)
    if not body_m:
        raise RuntimeError(f"Could not locate \\midrule..\\bottomrule in table {label}")
    body = body_m.group(1)

    rows: list[list[str]] = []
    for raw_line in body.splitlines():
        line = raw_line.strip()
        if not line or line.startswith("%") or line == r"\addlinespace":
            continue
        # Strip trailing \\ and optional [..]
        line = re.sub(r"\\\\\s*(?:\[[^\]]*\])?\s*$", "", line)
        cells = [c.strip() for c in line.split("&")]
        rows.append(cells)
    return rows


# ---------------------------------------------------------------------------
# Verification routines
# ---------------------------------------------------------------------------

def load_cert(filename: str) -> dict:
    path = CERT_DIR / filename
    with path.open("r", encoding="utf-8") as f:
        return json.load(f)


def check_table1(tex: str, certs: dict[str, dict]) -> int:
    """Verify Table 1 (tab:dims) and primitive roots against JSON certificates."""
    rows = extract_table_rows(tex, "tab:dims")
    expected_by_level = {
        181: certs["K1"],
        281: certs["K3"],
        223: certs["U38"],
    }
    assert len(rows) == 3, f"Expected 3 rows in tab:dims, found {len(rows)}"

    # Also ensure K1 and K2 share the exact same level-181 space parameters
    assert certs["K1"]["space"] == certs["K2"]["space"], "K1 and K2 space metadata disagree"

    checks = 0
    seen_levels = set()
    for cells in rows:
        assert len(cells) == 7, f"Expected 7 columns in tab:dims row, got {cells}"
        N = parse_tex_int(cells[0])
        ell = parse_tex_int(cells[1])
        chi_cell = cells[2]
        m_ord = re.search(r"\\chi_\{?(\d+)\}?", chi_cell)
        assert m_ord, f"Could not parse character order from {chi_cell!r}"
        char_ord = int(m_ord.group(1))
        proj_pts = parse_tex_int(cells[3])
        orbit_gens = parse_tex_int(cells[4])
        rel_rank = parse_tex_int(cells[5])
        quot_dim = parse_tex_int(cells[6])

        assert N in expected_by_level, f"Unexpected level N={N} in tab:dims"
        seen_levels.add(N)
        c = expected_by_level[N]
        sp = c["space"]

        assert ell == c["field"]["char_ell"], f"N={N}: ell {ell} != {c['field']['char_ell']}"
        assert char_ord == c["char_order"], f"N={N}: char_order {char_ord} != {c['char_order']}"
        assert proj_pts == sp["num_cosets"], f"N={N}: proj_pts {proj_pts} != {sp['num_cosets']}"
        assert proj_pts == N * N + N + 1, f"N={N}: proj_pts {proj_pts} != N^2+N+1"
        assert orbit_gens == sp["num_gens"], f"N={N}: orbit_gens {orbit_gens} != {sp['num_gens']}"
        assert quot_dim == sp["dim"], f"N={N}: quot_dim {quot_dim} != {sp['dim']}"
        assert rel_rank == orbit_gens - quot_dim, (
            f"N={N}: rel_rank {rel_rank} != {orbit_gens} - {quot_dim}"
        )
        checks += 7

    assert seen_levels == {181, 281, 223}, f"Missing levels in tab:dims: {seen_levels}"

    # Verify primitive roots stated in §5.2 prose
    assert "g_{181}=2" in tex and certs["K1"]["primitive_root_N"] == 2
    assert "g_{281}=g_{223}=3" in tex
    assert certs["K3"]["primitive_root_N"] == 3 and certs["U38"]["primitive_root_N"] == 3
    checks += 3
    return checks


def check_tau_eigenvalues_prose(tex: str, certs: dict[str, dict]) -> int:
    """Verify §5.3 prose involution eigenvalues against primal_tau_lambda in JSON."""
    m1 = re.search(
        r"K_1\$, \$K_2\$ and \$K_3\$ are \$(t\^\{\d+\})\$, \$(t\^\{\d+\})\$ and \$(t\^\{\d+\})\$",
        tex,
    )
    assert m1, "Could not locate K_1, K_2, K_3 involution eigenvalues sentence in §5.3"
    m2 = re.search(
        r"At level \$223\$ the involution eigenvalue is \$(t\^\{?\d+\}?)\$",
        tex,
    )
    assert m2, "Could not locate level-223 involution eigenvalue sentence in §5.3"

    expected_pairs = [
        ("K1", m1.group(1), 81),
        ("K2", m1.group(2), 81),
        ("K3", m1.group(3), 81),
        ("U38", m2.group(1), 64),
    ]
    checks = 0
    for key, tex_tok, fsize in expected_pairs:
        c = certs[key]
        tex_exp = parse_tex_power(tex_tok, fsize)
        json_exp = code_to_exp(fsize, c["eigenclass"]["primal_tau_lambda"])
        assert tex_exp == json_exp, (
            f"{key}: prose tau eigenvalue {fmt_exp(tex_exp)} != JSON {fmt_exp(json_exp)}"
        )
        # Verify norm 1: (q + 1) * exp == 0 mod (q^2 - 1)
        q = c["field"]["q"]
        assert tex_exp is not None and ((q + 1) * tex_exp) % (fsize - 1) == 0, (
            f"{key}: tau eigenvalue {fmt_exp(tex_exp)} does not have norm 1"
        )
        checks += 2
    return checks


def check_table2_u39(tex: str, certs: dict[str, dict]) -> int:
    """Verify every cell of Table 2 (tab:u39) and its footnote against JSON."""
    rows = extract_table_rows(tex, "tab:u39")
    assert len(rows) == 13, f"Expected 13 rows in tab:u39, found {len(rows)}"

    current_class: str | None = None
    seen_primes: dict[str, set[int]] = {"K1": set(), "K2": set(), "K3": set()}
    checks = 0

    for cells in rows:
        assert len(cells) == 7, f"Expected 7 columns in tab:u39 row, got {cells}"
        cls_cell = cells[0]
        if cls_cell:
            m_cls = re.search(r"K_([123]).*N=(\d+)", cls_cell)
            assert m_cls, f"Cannot parse class label: {cls_cell!r}"
            current_class = f"K{m_cls.group(1)}"
            level_in_label = int(m_cls.group(2))
            assert level_in_label == certs[current_class]["level_N"], (
                f"{current_class}: level {level_in_label} != {certs[current_class]['level_N']}"
            )
            checks += 1
        assert current_class is not None, "Table 2 row appeared before any class label"

        c = certs[current_class]
        p = parse_tex_int(cells[1])
        chi_inv_exp = parse_tex_power(cells[2], 81)
        a_exp = parse_tex_power(cells[3], 81)
        b_exp = parse_tex_power(cells[4], 81)
        n_roots = parse_tex_int(cells[5])
        proj_ord = parse_tex_int(cells[6])

        assert str(p) in c["eigenclass"]["hecke"], f"{current_class}: prime p={p} missing in JSON"
        seen_primes[current_class].add(p)
        hd = c["eigenclass"]["hecke"][str(p)]

        assert chi_inv_exp == code_to_exp(81, hd["chi_p_inv"]), (
            f"{current_class} p={p}: chi^-1 {fmt_exp(chi_inv_exp)} != {fmt_exp(code_to_exp(81, hd['chi_p_inv']))}"
        )
        assert a_exp == code_to_exp(81, hd["a_p"]), (
            f"{current_class} p={p}: a_p {fmt_exp(a_exp)} != {fmt_exp(code_to_exp(81, hd['a_p']))}"
        )
        assert b_exp == code_to_exp(81, hd["b_p"]), (
            f"{current_class} p={p}: b_p {fmt_exp(b_exp)} != {fmt_exp(code_to_exp(81, hd['b_p']))}"
        )
        assert n_roots == len(hd["roots_in_F"]), (
            f"{current_class} p={p}: roots count {n_roots} != {len(hd['roots_in_F'])}"
        )
        assert proj_ord == hd["proj_order"], (
            f"{current_class} p={p}: proj_order {proj_ord} != {hd['proj_order']}"
        )
        # Verify unitary eigenvalue relation b_p = chi(p)^{-1} * a_p^9 directly in exponent form
        assert a_exp is not None and b_exp is not None and chi_inv_exp is not None
        assert b_exp == (chi_inv_exp + 9 * a_exp) % 80, (
            f"{current_class} p={p}: unitary relation failed on paper entries"
        )
        checks += 6

    for k in ("K1", "K2", "K3"):
        json_primes = {int(p) for p in certs[k]["eigenclass"]["hecke"].keys()}
        assert seen_primes[k] == json_primes, (
            f"{k}: Table 2 primes {sorted(seen_primes[k])} != JSON primes {sorted(json_primes)}"
        )
        checks += 1

    # Verify Table 2 footnote for K_3 at p = 11: roots t^{32} (double) and t^{72} (simple)
    hd_k3_11 = certs["K3"]["eigenclass"]["hecke"]["11"]
    root_exps = sorted(code_to_exp(81, r) for r in hd_k3_11["roots_in_F"])
    assert root_exps == [32, 72], f"K3 p=11 roots {root_exps} != [32, 72]"
    assert "roots are $t^{32}$ (double) and $t^{72}$ (simple)" in tex
    checks += 2
    return checks


def check_table3_u38(tex: str, certs: dict[str, dict]) -> int:
    """Verify every cell of Table 3 (tab:u38) against u3_8_N223_class1.json."""
    rows = extract_table_rows(tex, "tab:u38")
    assert len(rows) == 3, f"Expected 3 rows in tab:u38, found {len(rows)}"

    c = certs["U38"]
    seen_primes: set[int] = set()
    checks = 0

    for cells in rows:
        assert len(cells) == 6, f"Expected 6 columns in tab:u38 row, got {cells}"
        p = parse_tex_int(cells[0])
        chi_inv_exp = parse_tex_power(cells[1], 64)
        a_exp = parse_tex_power(cells[2], 64)
        b_exp = parse_tex_power(cells[3], 64)
        n_roots = parse_tex_int(cells[4])
        proj_ord = parse_tex_int(cells[5])

        assert str(p) in c["eigenclass"]["hecke"], f"U38: prime p={p} missing in JSON"
        seen_primes.add(p)
        hd = c["eigenclass"]["hecke"][str(p)]

        assert chi_inv_exp == code_to_exp(64, hd["chi_p_inv"]), (
            f"U38 p={p}: chi^-1 {fmt_exp(chi_inv_exp)} != {fmt_exp(code_to_exp(64, hd['chi_p_inv']))}"
        )
        assert a_exp == code_to_exp(64, hd["a_p"]), (
            f"U38 p={p}: a_p {fmt_exp(a_exp)} != {fmt_exp(code_to_exp(64, hd['a_p']))}"
        )
        assert b_exp == code_to_exp(64, hd["b_p"]), (
            f"U38 p={p}: b_p {fmt_exp(b_exp)} != {fmt_exp(code_to_exp(64, hd['b_p']))}"
        )
        assert n_roots == len(hd["roots_in_F"]), (
            f"U38 p={p}: roots count {n_roots} != {len(hd['roots_in_F'])}"
        )
        assert proj_ord == hd["proj_order"], (
            f"U38 p={p}: proj_order {proj_ord} != {hd['proj_order']}"
        )
        # Verify unitary eigenvalue relation b_p = chi(p)^{-1} * a_p^8 in F_64
        assert a_exp is not None and b_exp is not None and chi_inv_exp is not None
        assert b_exp == (chi_inv_exp + 8 * a_exp) % 63, (
            f"U38 p={p}: unitary relation failed on paper entries"
        )
        checks += 6

    json_primes = {int(p) for p in c["eigenclass"]["hecke"].keys()}
    assert seen_primes == json_primes, (
        f"U38: Table 3 primes {sorted(seen_primes)} != JSON primes {sorted(json_primes)}"
    )
    checks += 1
    return checks


def check_pdf_sync() -> tuple[bool, int]:
    """If pdftotext and paper/u3_galois.pdf exist, check key rendered tokens appear in PDF."""
    if not PDF_PATH.exists():
        return (False, 0)
    pdftotext = shutil.which("pdftotext")
    if not pdftotext:
        return (False, 0)
    proc = subprocess.run(
        [pdftotext, str(PDF_PATH), "-"],
        check=True,
        capture_output=True,
        text=True,
    )
    txt = re.sub(r"\s+", " ", proc.stdout)
    # Key markers from Tables 1, 2, 3 and our protective Section 2 & 3 clarifications
    markers = [
        "32,943", "1,351", "1,318",
        "79,243", "3,266", "3,220",
        "49,953", "2,166", "2,125",
        "Table 1", "Table 2", "Table 3",
        "preserve this global orientation across all",
        "Under the adelic identification",
    ]
    for marker in markers:
        assert marker in txt, f"Expected text {marker!r} missing from compiled {PDF_PATH}"
    return (True, len(markers))


def main() -> int:
    tex = TEX_PATH.read_text(encoding="utf-8")
    certs = {
        "K1": load_cert("u3_9_N181_class1.json"),
        "K2": load_cert("u3_9_N181_class2.json"),
        "K3": load_cert("u3_9_N281_class1.json"),
        "U38": load_cert("u3_8_N223_class1.json"),
    }

    c1 = check_table1(tex, certs)
    print(f"[PASS] Table 1 (tab:dims) & primitive roots: {c1} assertions matched JSON.")

    c_tau = check_tau_eigenvalues_prose(tex, certs)
    print(f"[PASS] Section 5.3 involution eigenvalues (K1, K2, K3, U3(8)): {c_tau} assertions matched JSON.")

    c2 = check_table2_u39(tex, certs)
    print(f"[PASS] Table 2 (tab:u39, 13 rows + footnote): {c2} assertions matched JSON & unitary symmetry.")

    c3 = check_table3_u38(tex, certs)
    print(f"[PASS] Table 3 (tab:u38, 3 rows): {c3} assertions matched JSON & unitary symmetry.")

    pdf_checked, c_pdf = check_pdf_sync()
    if pdf_checked:
        print(f"[PASS] Compiled PDF ({PDF_PATH.name}) text sync: {c_pdf} markers verified via pdftotext.")
    else:
        print("[SKIP] PDF text sync check (pdftotext or PDF not present).")

    total = c1 + c_tau + c2 + c3 + c_pdf
    print(f"\nALL PAPER-TO-CERTIFICATE CHECKS PASSED ({total} assertions).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
