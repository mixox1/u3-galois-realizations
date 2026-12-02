# Referee & Specialist Quickstart (5-Minute Audit)

This guide is designed so a specialist can **run the fast certificate and benchmark checks and inspect the proof and Lean 4 formalization boundaries in under 5 minutes** without reading the full Lean codebase (~10,500 lines) or re-running multi-minute linear algebra first. *(Full refereeing of the adelic transfer, normalizations, unitary descent, and external automorphic inputs naturally takes longer and is pointed to in Step 4.)*

---

## Step 1 — 30 Seconds: Verify All Four Certificates & Paper Tables (Python 3 Stdlib + `pdftotext` for PDF Sync)

```bash
python3 scripts/verify_certificates.py
python3 scripts/check_paper_tables.py --self-test
```

*(Note: `verify_certificates.py` and the `.tex` checks in `check_paper_tables.py` use only the Python 3 standard library; compiled-PDF verification and `--self-test` additionally require `pdftotext` from Poppler / `poppler-utils` and will exit with an error if `pdftotext` is unavailable.)*

What this checks without any Gaussian elimination:
- **Zero-solver certificate verification (`verify_certificates.py`):** character tables, dual covectors vanishing on all three-term relations, $`\tilde\tau_N`$ and direct Ash–Rudolph dual Hecke action at all recorded primes, distinctness of the listed basis orbit generators, explicit $`(d-1)\times(d-1)`$ inverse minors witnessing $`\dim = 1`$ for the supplied $`p_0`$ matrices, companion-matrix projective orders, explicit invariant Hermitian forms, and Kronecker–Weber / maximal-subgroup divisibility bounds. *(Matrix and quotient-basis provenance from the full modular-symbol presentation are verified by the independent reconstructions in Step 2, and end-to-end in Lean 4 at level 223, $`p=3`$.)*
- **Paper-to-certificate sync (`check_paper_tables.py`):** parses every cell of Tables 1, 2, 3, primitive roots, and §5.3 involution eigenvalues directly from both [`paper/u3_galois.tex`](paper/u3_galois.tex) and the compiled [`paper/u3_galois.pdf`](paper/u3_galois.pdf) (`pdftotext -layout`) against `certificates/*.json` (plus negative mutation self-tests confirming altered PDF cells are rejected).

---

## Step 2 — 1 Minute: Sanity-Check Our Hecke Normalization Against Published Literature

```bash
python3 scripts/benchmark_published.py --quick
```

Runs **27 checks on 20 distinct levels**: **25 published cases** from van Geemen–van der Kallen–Top–Verberkmoes (1997), Ash–Doud–Pollack (2002), and De Witt–Doud (2009), plus **2 boundary-flag character-sign controls** (at levels 7 and 11) verifying the sign convention on $`\chi(\gamma_{33})`$. The full suite (`python3 scripts/benchmark_published.py --jobs 4`) additionally runs the two slowest published cases, including Ash–Pollack–Soares (2004) at level 251 (29 checks on 21 levels; see [`benchmarks/RESULTS.md`](benchmarks/RESULTS.md)).

*(Optional full independent reconstruction from scratch — several minutes:)*
```bash
python3 benchmarks/independent.py          # independent sparse quotient + involution + Hecke matrices
python3 scripts/export_certificates.py --check
```

---

## Step 3 — 2 Minutes: Audit the Lean 4 Proof Boundary (De Bruijn Checklist)

You do **not** need to read all 36 Lean modules. Open [`lean4/AUDIT_SUMMARY.md`](lean4/AUDIT_SUMMARY.md) (1 page):
- Inspect only the **5 flagship theorem statements** (`global_semilinear_hecke_intertwining`, `eigenvalue_symmetry`, `proposition42`, `unitary_descent_q8` / `unitary_descent_q9`, `corollary32_level223`) and their `#print axioms` output.
- Inspect only the **8 core `structure`/`def` definitions** (~125 lines total) listed with exact file/line links to confirm the formal objects match the manuscript.
- Optional local build (`leanprover/lean4:v4.37.0-rc1`, zero external Lean deps):
  ```bash
  cd lean4 && lake build
  ```
  Or inspect the public CI log from [`.github/workflows/verify.yml`](.github/workflows/verify.yml).

---

## Step 4 — 2 Minutes: Read the Core Mathematical Arguments in the Manuscript

Open [`paper/u3_galois.pdf`](paper/u3_galois.pdf) (13 pages):
1. **Section 2 (pp. 2–4):** Adelic transfer from $`H_0(\Gamma_0(N), \mathrm{St}_3 \otimes \mathbb{F}_{q^2}(\chi))`$ to $`H^3(X_{K^{(r)}}, \mathbb{F}_\ell)`$ via Borel–Serre duality and an auxiliary torsion-free prime $`r \ge 5`$, followed by Scholze's Galois attachment (Proposition 2.1).
2. **Section 3 (pp. 5–6):** The semilinear involution $`\tilde\tau_N`$ on $`\mathrm{St}_3`$, exact intertwining $`\tilde\tau_N \circ T(p,1) = \chi(p)\,T(p,p) \circ \tilde\tau_N`$ (Theorem 3.1), and global eigenvalue symmetry $`b_p = \chi(p)^{-1} a_p^q`$ for all $`p \nmid N`$ from a single 1-dimensional joint eigenspace at $`p_0`$ (Corollary 3.2).
3. **Section 4 (pp. 6–8):** Kronecker–Weber irreducibility (Proposition 4.1), characteristic-free descent to $`\mathrm{GU}_3(\mathbb{F}_q)`$ and $`\mathrm{PSU}_3(\mathbb{F}_q)`$ including $`\ell = 2`$ (Proposition 4.2), and surjectivity / linear disjointness (Proposition 4.3).
4. **Section 6 (pp. 11–12):** Explicit discussion of the automorphic input (Scholze 2015, Remark 5.4.6 / Arthur endoscopy, and the status of Halleck-Dubé's November 2026 preprint on the twisted weighted fundamental lemma).

*(Optional local SageMath cross-check if SageMath is installed: `sage scripts/verify_sage.sage` — also executed automatically in CI via [`.github/workflows/verify.yml`](.github/workflows/verify.yml).)*
