# Realizing $`U_3(9)`$, $`U_3(9)^3`$, and $`U_3(8)`$ over $`\mathbb{Q}`$

The [manuscript](paper/u3_galois.pdf) ([Zenodo DOI: 10.5281/zenodo.24760641](https://doi.org/10.5281/zenodo.24760641)) establishes the following realizations under the automorphic input stated in Theorems 1.1–1.2.

- $`U_3(9) = \mathrm{PSU}_3(\mathbb{F}_9)`$ (order 42,573,600) — **three pairwise non-isomorphic realizations** over $`\mathbb{Q}`$, unramified outside $`\lbrace 3, 181\rbrace`$ (two classes on $`\Gamma_0(181, \chi_{10})`$) and $`\lbrace 3, 281\rbrace`$ (one class on $`\Gamma_0(281, \chi_{10})`$), whose compositum realizes $`U_3(9)^3`$ over $`\mathbb{Q}`$.
- $`U_3(8) = \mathrm{PSU}_3(\mathbb{F}_8)`$ (order 5,515,776) — realized over $`\mathbb{Q}`$, unramified outside $`\lbrace 2, 223\rbrace`$ (on $`\Gamma_0(223, \chi_3)`$).

The repository provides code to reconstruct the four modular-symbol computations and several ways to check the resulting certificates. For a **5-minute specialist audit** without reading the full Lean codebase, start with [`REFEREE_QUICKSTART.md`](REFEREE_QUICKSTART.md) and the 1-page De Bruijn checklist [`lean4/AUDIT_SUMMARY.md`](lean4/AUDIT_SUMMARY.md).

## Proof & Verification Boundary

| Verified in Lean 4 (`lake build`, 0 external deps) | Proved in the Manuscript (`paper/u3_galois.pdf`) | Cited External Literature |
|---|---|---|
| **Theorem 3.1 & Corollary 3.2** on twisted Steinberg coinvariants (Cor. 3.2 taking Hecke commutativity & 1D eigenspace as explicit hypotheses; `GlobalHecke.lean`, pure kernel) | **Section 2 (Prop. 2.1):** Borel–Serre duality + auxiliary torsion-free prime $`r \ge 5`$ adelic transfer | **Borel–Serre (1973, Thm. 11.4.2)**; **Bykovskii (2003)** / **Church–Putman (2017, Thm. B)** |
| **Proposition 4.2** (coefficient descent, invariant Hermitian form, char-free Gram–Schmidt incl. $`\ell = 2`$, $`\mathrm{PSU}_3`$ descent) & $`\mathbb{F}_{64}/\mathbb{F}_{81}`$ specializations (`Proposition42.lean`, `DescentFiniteFields.lean`, pure kernel) | **Section 3 (Cor. 3.2):** commutativity of the unramified spherical Hecke algebra $`\mathbb{T}^N`$ via Section 2's adelic isomorphism | **Scholze (2015, Thms. 1.0.3, 5.4.1, Cor. 5.4.3 & Rem. 5.4.6)**; **Chenevier (2014, Thm. 2.12)**; **Halleck-Dubé (2026 preprint, §1.14)** |
| **Bykovskii bridge & Ash–Rudolph soundness/termination** (`BykovskiiBridge.lean`, `AshRudolph*.lean`, pure kernel); **end-to-end 41D level-223 geometric model & $`p=3`$ eigenline** (taking `Bykovskii.Presentation` & `CommutesAtThree223` as explicit hypotheses; `Level223*`, `Eigenspace223.lean`) | **Section 4 (Props. 4.1 & 4.3):** Kronecker–Weber irreducibility, surjectivity onto $`U_3(9), U_3(8)`$, and Goursat linear disjointness for $`U_3(9)^3`$ | **Chebotarev density**, **Brauer–Nesbitt** (Curtis–Reiner Thms. 30.16 & 82.7), **Schur's lemma**, **non-abelian Hilbert 90**, **Kronecker–Weber** |
| **All 4 certificate bundles:** dual covector relations, $`d\times d`$ matrices, inverse rank minors, 16 companion orders, explicit Hermitian forms (`native_decide`; relations & matrices independently verified in pure Python, and supplied matrices, ranks & companion data checked in SageMath in CI) | **Section 5 & Tables 1–3:** cross-checked automatically (LaTeX & compiled PDF) against `certificates/*.json` by `scripts/check_paper_tables.py` (250 assertions) | **Mitchell (1911)** / **Hartley (1925)** / **BHRD (2013, Tables 8.5–8.6)**; **Goursat's lemma** |

*(For levels 181 and 281, full quotient reconstruction and matrix provenance are verified by two independent Python solvers — `scripts/export_certificates.py --check` and `benchmarks/independent.py` — while Lean checks the exported covectors, matrices, inverse minors, and companion orders; end-to-end geometric coordinate reconstruction in Lean is completed at level 223.)*

## Published benchmarks

The [results tables](benchmarks/RESULTS.md) report the comparisons with published dimensions and Hecke eigenvalues. The [benchmark guide](benchmarks/README.md) explains the reference data, the two character-sign controls and the independent reconstruction of the four target eigenclasses.

```bash
python3 scripts/benchmark_published.py --quick
python3 scripts/benchmark_published.py --jobs 4
python3 benchmarks/independent.py
```

## Repository Layout

```text
u3-galois-realizations/
├── LICENSE                           # MIT (code & Lean 4) + CC BY 4.0 (manuscript & certificates)
├── CITATION.cff                      # Citation metadata for GitHub and Zenodo
├── VERSION                           # Release version identifier (v1.1.0)
├── SHA256SUMS.txt                    # SHA-256 checksums for all tracked files
├── REFEREE_QUICKSTART.md             # 5-minute specialist audit ladder
├── .github/workflows/verify.yml      # GitHub Actions CI (Python, tables, independent, Sage, Lean 4)
├── paper/
│   ├── u3_galois.tex                 # LaTeX manuscript (amsart)
│   └── u3_galois.pdf                 # Compiled manuscript
├── benchmarks/
│   ├── README.md                     # Published benchmark conventions, sources, and commands
│   ├── RESULTS.md                    # Generated tables of 19 dimensions and 17 eigensystems
│   ├── reference.json                # Reference data (VG, ADP, DD, APS, boundary controls)
│   └── independent.py                # Standalone full-quotient and Hecke matrix solver
├── certificates/
│   ├── u3_9_N181_class1.json         # U_3(9) #1: Gamma_0(181, chi_10) mod 3 (dim=33, ord 73/80)
│   ├── u3_9_N181_class2.json         # U_3(9) #2: Gamma_0(181, chi_10) mod 3 (dim=33, ord 73/80)
│   ├── u3_9_N281_class1.json         # U_3(9) #3: Gamma_0(281, chi_10) mod 3 (dim=46, ord 73/80)
│   └── u3_8_N223_class1.json         # U_3(8):    Gamma_0(223, chi_3)  mod 2 (dim=41, ord 19/21)
├── scripts/
│   ├── benchmark_published.py        # Reproduces published dimensions and Hecke eigensystems
│   ├── check_paper_tables.py         # Cross-checks LaTeX & PDF tables against JSON (250 checks)
│   ├── export_certificates.py        # Generates (or verifies via --check) all 4 JSON certs
│   ├── sl3_sharbly.py                # Modular-symbol routines used by the exporter
│   ├── verify_certificates.py        # Fast certificate checks without Gaussian elimination
│   ├── verify_sage.sage              # Matrix and polynomial checks using SageMath (run in CI)
│   └── generate_lean_certs.py        # Generates all four Lean certificate modules
└── lean4/                            # Zero-dep Lean 4 (v4.37.0-rc1) package (36 modules, 77 jobs)
    ├── AUDIT_SUMMARY.md              # 1-page De Bruijn audit checklist (theorems & core defs)
    ├── BRIDGE-AUDIT.md               # Inventory of proven statements, #check, and #print axioms
    ├── lean-toolchain
    ├── lakefile.lean
    ├── lake-manifest.json
    ├── U3Galois.lean
    └── U3Galois/
        ├── Building.lean             # Rank-2 rational Tits building in homogeneous coordinates
        ├── SteinbergCycles.lean      # Steinberg module as finite 1-cycles on the building
        ├── ModularSymbols.lean       # Apartments, signed permutations, 3-term relation, subdivision
        ├── TauInvolution.lean        # Matrix identities for tau_N and abstract semilinear argument
        ├── RationalTau.lean          # Building duality and tau_N^2 = id on GL_3(Q)
        ├── HeckeCosets.lean          # Congruence double-coset equivalence and tau_N bijection
        ├── FiniteHeckeCosets.lean    # Explicit finite right-coset representatives for T(p,1), T(p,p)
        ├── GlobalHecke.lean          # Twisted Steinberg coinvariants, Theorem 3.1, and Corollary 3.2
        ├── BykovskiiBridge.lean      # Universal property of Bykovskii presentation <-> coinvariants
        ├── ProjectiveRows.lean       # Left transversal for Gamma_0(N) via projective bottom rows
        ├── AshRudolph.lean           # Soundness of Ash-Rudolph reduction witnesses & Hecke/tau formulas
        ├── AshRudolphExistence.lean  # Strong-induction proof of existence/termination of reduction
        ├── CertificateCoordinates.lean # Agreement of executable cosetAndChi with transversal normalization
        ├── CertifiedEvaluation.lean  # Sound certificate evaluation and Hecke action on reduced symbols
        ├── DualHeckeBridge.lean      # Dual intertwining and geometric Corollary 3.2
        ├── CoordinateRank.lean       # Kernel proof that an invertible (n x n) minor cuts out a 1D eigenline
        ├── SparseElimination.lean    # Verified sparse elimination over F_64
        ├── HeckeAtThree.lean         # Kernel proof of completeness/distinctness for p=3 cosets at N=223
        ├── CertificateLevel223.lean  # Concrete cosetAndChi normalization at level 223
        ├── Level223.lean             # Full 41-coordinate dual isomorphism at level 223
        ├── Level223Geometry.lean     # Bridge from Level223 coordinates to geometric dual
        ├── GeometricMatrices223.lean # Checked Ash-Rudolph replay of T(3,1) and T(3,3) at level 223
        ├── Eigenspace223.lean        # Geometric 1D eigenline, tau_223 line, and corollary32_level223
        ├── Matrix3Field.lean         # 3x3 matrix algebra over arbitrary Lean.Grind.Field
        ├── Hermitian3.lean           # Invariant Hermitian forms (char-2 safe) and InPSU <-> NormCube
        ├── Orthonormal3.lean         # Characteristic-free Hermitian Gram-Schmidt in dimension 3
        ├── CoefficientDescent.lean   # Cyclic cocycle normalization and fixed-field model
        ├── Descent42.lean            # Unitary model construction from Frobenius compatibility
        ├── Proposition42.lean        # Full matrix argument of Proposition 4.2
        ├── FiniteFields.lean         # Kernel-checked F_81 and F_64 arithmetic, Hilbert 90, norm, cube roots
        ├── DescentFiniteFields.lean  # Field instances for F_64 and F_81 and Proposition 4.2 specializations
        ├── GroupTheory.lean          # Divisibility checks on explicit lists of subgroup orders
        ├── CompanionCerts.lean       # All 16 companion-matrix orders & explicit Hermitian forms
        ├── DualCertificates.lean     # All 4 d x d matrices: A*A^(q)=I_d, intertwining, and R*R^-1=I_{d-1}
        ├── BykovskiiCerts.lean       # Three-term relations, signed symmetries and selected dual actions
        └── VerifiedCertificates.lean # Certificate bundles and dependency audit with #print axioms
```

## Reproducing the modular-symbol computations

Run from the repository root with Python 3.

```bash
python3 scripts/export_certificates.py --check
```

This reconstructs the quotient using the three-term relations on all projective points, including points whose signed orbits vanish. It computes the quotient basis, the involution and both Hecke matrices at every recorded prime, then compares each reconstructed certificate with its checked-in JSON. It exits with an error on a mismatch and leaves the existing files intact. The reconstruction takes several minutes.

For a second verification of the full quotient and the matrix coordinates, run
`python3 benchmarks/independent.py`. It prints the relation ranks and checks the
listed basis, the semilinear involution, all recorded Hecke matrices and the
joint eigenspaces. Use `--level 281` to run just that level. The
[benchmark guide](benchmarks/README.md) gives the separate published comparisons.

## Checking the supplied certificates

### 1. Fast Python checks

```bash
sha256sum -c SHA256SUMS.txt
python3 scripts/verify_certificates.py
python3 scripts/check_paper_tables.py --self-test
```

The fast scripts check the character, the dual covector on the relations, and the involution and direct Ash–Rudolph dual Hecke action at every recorded prime. They verify the one-dimensional joint eigenspace for the supplied matrices using an explicit rank witness, check the companion orders, Hermitian forms and numerical conditions used in the group-theoretic argument, and cross-check every entry of Tables 1–3 and §5.3 of [`paper/u3_galois.tex`](paper/u3_galois.tex) and [`paper/u3_galois.pdf`](paper/u3_galois.pdf) against `certificates/*.json` (including controlled negative mutation tests). `verify_certificates.py` and the `.tex` checks use only the Python 3 standard library; compiled-PDF verification and `--self-test` require `pdftotext` from Poppler (`poppler-utils`) and exit with an error if `pdftotext` is unavailable. Use the reconstruction command above to check the quotient basis and the provenance of the supplied matrices.

### 2. SageMath matrix and polynomial checks

```bash
sage scripts/verify_sage.sage
```

### 3. Lean 4 certificate checks

```bash
cd lean4
lake build
```

The Lean package proves Theorem 3.1 on the Steinberg module realized as the finite one-cycles of the rank-two rational building. It proves the apartment formula and the signed permutation and three-term relations, constructs the two finite double coset representative lists, and descends the weighted Hecke sums and the semilinear involution to the twisted coinvariants. `U3Galois.GlobalHecke.global_semilinear_hecke_intertwining` proves the identity at every good index. `U3Galois.GlobalHecke.eigenvalue_symmetry` uses it in Corollary 3.2 with the commutativity and eigenspace hypotheses of that corollary. The build prints axiom dependencies for these theorems.

`U3Galois.UnitaryDescent.proposition42` formalizes the matrix argument of Proposition 4.2. It normalizes the cocycle for coefficient descent, constructs one invariant nondegenerate Hermitian form for the whole image, and finds an orthonormal basis, including in characteristic two. It then proves projective membership in $`\mathrm{PSU}_3`$ when the Frobenius determinants are cubes of norm-one scalars. The specializations over $`\mathbb{F}_{64}`$ and $`\mathbb{F}_{81}`$ verify the respective determinant conditions. The theorem takes the representation supplied by Scholze's attachment as input, together with Frobenius conjugacy coverage from Chebotarev, the two Brauer–Nesbitt comparisons, the scalar commutant from Schur's lemma, and the fixed-field, cyclic-norm, and matrix Hilbert 90 inputs for coefficient descent.

Lean's kernel checks the finite-field arithmetic used in Proposition 4.2 and its two specializations. The geometric proof of Theorem 3.1 also uses kernel proofs. The computational modular-symbol and matrix certificates use `native_decide`, whose compiler-backed checks appear separately in the axiom audit. The identification with the computational Bykovskii presentation, the attachment of Galois representations and the subgroup classifications use the results cited in the manuscript.

`U3Galois.Bykovskii.finite_presentation` identifies the finite presentation on normalized projective rows with the geometric twisted coinvariants, using the integral Bykovskii presentation as a stated input. Lean proves the Ash–Rudolph subdivision identity, determinant descent, and compatibility with the weighted Hecke sum and semilinear involution. `cosetAndChi_eq_normalization` identifies the indexing and character factor in the existing certificate format. The [bridge audit](lean4/BRIDGE-AUDIT.md) gives the exact statements and the remaining conditions for applying Corollary 3.2 to the stored eigensystems.

At level 223, `U3Galois.Level223.full_dual_coordinates` proves that any assignment to the 41 listed basis symbols extends uniquely to a solution of the full finite Bykovskii presentation over $`\mathbb{F}_{64}`$. `U3Galois.Level223.hecke_at_three` evaluates the original Ash–Rudolph routine on the resulting coordinate covectors and recovers every entry of the two recorded matrices at $`p=3`$.

`U3Galois.HeckeAtThree.firstAt3` and `secondAt3` prove completeness of the exact representative lists at level 223 and $`p=3`$. The checked reduction recovers both $`41\times 41`$ matrices, and `U3Galois.Bykovskii.geometric_eigenline223` proves that the stored covector spans the full eigenspace of the first operator. The global conclusion of Corollary 3.2 at this level has the remaining commutation premise `CommutesAtThree223`.

### 4. LaTeX manuscript compilation

```bash
cd paper
pdflatex u3_galois.tex
pdflatex u3_galois.tex
```

## Regenerating the Certificates

Run these commands from the repository root with Python 3. The first overwrites the four JSON certificates, and the second regenerates the corresponding Lean source files.

```bash
python3 scripts/export_certificates.py
python3 scripts/generate_lean_certs.py
```

## External results
- **Classical unconditional theorems:** Borel–Serre (1973, Thm. 11.4.2), Bykovskii (2003) / Church–Putman (2017, Thm. B), Chenevier (2014, Thm. 2.12), Brauer–Nesbitt (Curtis–Reiner Thms. 30.16 & 82.7), Kronecker–Weber, non-abelian Hilbert 90, Mitchell (1911) / Hartley (1925) / Bray–Holt–Roney-Dougal (2013, Tables 8.5–8.6), Goursat's Lemma.
- Over $`\mathbb{Q}`$, the Galois attachment uses Theorems 1.0.3 and 5.4.1 and Corollary 5.4.3 of Scholze, with the dependence on Arthur discussed in Remark 5.4.6. Section 6 of the manuscript discusses this input and Halleck-Dubé's preprint on the twisted weighted fundamental lemma. [Scholze (2015)](https://doi.org/10.4007/annals.2015.182.3.3), [Halleck-Dubé, §1.14](https://arxiv.org/abs/2611.26750v1)
