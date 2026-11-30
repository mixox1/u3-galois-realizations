# Realizing $U_3(9)$, $U_3(9)^3$, and $U_3(8)$ over $\mathbb{Q}$

The [manuscript](paper/u3_galois.pdf) establishes the following realizations under the automorphic input stated in Theorems 1.1–1.2.

- **$U_3(9) = \mathrm{PSU}_3(\mathbb{F}_9)$** (order $42{,}573{,}600$) — **three pairwise non-isomorphic realizations** over $\mathbb{Q}$, unramified outside $\{3, 181\}$ (two classes on $\Gamma_0(181, \chi_{10})$) and $\{3, 281\}$ (one class on $\Gamma_0(281, \chi_{10})$), whose compositum realizes **$U_3(9)^3$** over $\mathbb{Q}$.
- **$U_3(8) = \mathrm{PSU}_3(\mathbb{F}_8)$** (order $5{,}515{,}776$) — realized over $\mathbb{Q}$, unramified outside $\{2, 223\}$ (on $\Gamma_0(223, \chi_3)$).

The repository provides code to reconstruct the four modular-symbol computations and several ways to check the resulting certificates. The passage from Hecke eigenclasses to Galois representations and the identification of the Galois groups are proved in the manuscript.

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
├── paper/
│   ├── u3_galois.tex          # LaTeX manuscript (amsart)
│   └── u3_galois.pdf          # Compiled manuscript
├── certificates/
│   ├── u3_9_N181_class1.json   # U_3(9) #1: Gamma_0(181, chi_10) mod 3 (dim=33, p=2 ord 73, p=11 ord 80)
│   ├── u3_9_N181_class2.json   # U_3(9) #2: Gamma_0(181, chi_10) mod 3 (dim=33, p=2 ord 73, p=23 ord 80)
│   ├── u3_9_N281_class1.json   # U_3(9) #3: Gamma_0(281, chi_10) mod 3 (dim=46, p=7 ord 73, p=37 ord 80)
│   └── u3_8_N223_class1.json   # U_3(8):    Gamma_0(223, chi_3)  mod 2 (dim=41, p=3 ord 19, p=5  ord 21)
├── scripts/
│   ├── export_certificates.py  # Generates all 4 JSON certificates from scratch
│   ├── sl3_sharbly.py          # Modular-symbol routines used by the exporter
│   ├── verify_certificates.py  # Fast certificate checks without Gaussian elimination
│   ├── verify_sage.sage        # Matrix and polynomial checks using SageMath
│   ├── json_to_magma.py        # Converts JSON certificates to Magma loader
│   ├── verify_magma.m          # Matrix and polynomial checks using Magma
│   └── generate_lean_certs.py  # Generates CompanionCerts, DualCertificates, BykovskiiCerts, VerifiedCertificates
└── lean4/                      # Lean 4 (v4.37.0-rc1) package with no external dependencies
    ├── lean-toolchain
    ├── lakefile.lean
    ├── U3Galois.lean
    └── U3Galois/
        ├── FiniteFields.lean         # Verified F_81 & F_64 arithmetic, Frob, Hilbert 90, norm surjectivity, cube roots
        ├── TauInvolution.lean        # Matrix identities and abstract semilinear argument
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
listed basis, all recorded Hecke matrices and the joint eigenspaces. Use
`--level 281` to run just that level. The [benchmark guide](benchmarks/README.md)
gives the separate published comparisons.

## Checking the supplied certificates

### 1. Fast Python checks

```bash
python3 scripts/verify_certificates.py
```

The fast script checks the character, the dual covector on the relations, and the involution and dual Hecke action at the distinguished prime on the listed basis and sampled generators. It verifies the one-dimensional joint eigenspace for the supplied matrices using an explicit rank witness. It also checks the companion orders, Hermitian forms and numerical conditions used in the group-theoretic argument. Use the reconstruction command above to check the quotient basis and the provenance of the supplied matrices.

### 2. SageMath matrix and polynomial checks

```bash
sage scripts/verify_sage.sage
```

### 3. Magma matrix and polynomial checks

```bash
python3 scripts/json_to_magma.py > /tmp/u3_certs.m
magma /tmp/u3_certs.m scripts/verify_magma.m
```

### 4. Lean 4 certificate checks

```bash
cd lean4
lake build
```

The Lean package proves Theorem 3.1 on the Steinberg module realized as the finite one-cycles of the rank-two rational building. It proves the apartment formula and the signed permutation and three-term relations, constructs the two finite double coset representative lists, and descends the weighted Hecke sums and the semilinear involution to the twisted coinvariants. `U3Galois.GlobalHecke.global_semilinear_hecke_intertwining` proves the identity at every good index. `U3Galois.GlobalHecke.eigenvalue_symmetry` uses it in Corollary 3.2 with the commutativity and eigenspace hypotheses of that corollary. The build prints axiom dependencies for these theorems.

`U3Galois.UnitaryDescent.proposition42` formalizes the matrix argument of Proposition 4.2. It normalizes the cocycle for coefficient descent, constructs one invariant nondegenerate Hermitian form for the whole image, and finds an orthonormal basis, including in characteristic two. It then proves projective membership in $\mathrm{PSU}_3$ when the Frobenius determinants are cubes of norm-one scalars. The specializations over $\mathbb{F}_{64}$ and $\mathbb{F}_{81}$ verify the respective determinant conditions. The theorem takes the representation supplied by Scholze's attachment as input, together with Frobenius conjugacy coverage from Chebotarev, the two Brauer–Nesbitt comparisons, the scalar commutant from Schur's lemma, and the fixed-field, cyclic-norm, and matrix Hilbert 90 inputs for coefficient descent.

Lean's kernel checks the finite-field arithmetic used in Proposition 4.2 and its two specializations. The geometric proof of Theorem 3.1 also uses kernel proofs. The computational modular-symbol and matrix certificates use `native_decide`, whose compiler-backed checks appear separately in the axiom audit. The identification with the computational Bykovskii presentation, the attachment of Galois representations and the subgroup classifications use the results cited in the manuscript.

`U3Galois.Bykovskii.finite_presentation` identifies the finite presentation on normalized projective rows with the geometric twisted coinvariants, using the integral Bykovskii presentation as a stated input. Lean proves the Ash–Rudolph subdivision identity, determinant descent, and compatibility with the weighted Hecke sum and semilinear involution. `cosetAndChi_eq_normalization` identifies the indexing and character factor in the existing certificate format. The [bridge audit](lean4/BRIDGE-AUDIT.md) gives the exact statements and the remaining conditions for applying Corollary 3.2 to the stored eigensystems.

At level $223$, `U3Galois.Level223.full_dual_coordinates` proves that any assignment to the 41 listed basis symbols extends uniquely to a solution of the full finite Bykovskii presentation over $\mathbb{F}_{64}$. `U3Galois.Level223.hecke_at_three` evaluates the original Ash–Rudolph routine on the resulting coordinate covectors and recovers every entry of the two recorded matrices at $p=3$.

`U3Galois.HeckeAtThree.firstAt3` and `secondAt3` prove completeness of the exact representative lists at level $223$ and $p=3$. The checked reduction recovers both $41\times41$ matrices, and `U3Galois.Bykovskii.geometric_eigenline223` proves that the stored covector spans the full eigenspace of the first operator. The global conclusion of Corollary 3.2 at this level has the remaining commutation premise `CommutesAtThree223`.

### 5. LaTeX manuscript compilation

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
- **Classical unconditional theorems:** Borel–Serre (1973, Thm. 11.4.2), Bykovskii (2003) / Church–Putman (2017, Thm. B), Chenevier (2014, Thm. 2.12), Brauer–Nesbitt (Curtis–Reiner Thm. 30.16), Kronecker–Weber, non-abelian Hilbert 90, Mitchell (1911) / Hartley (1925) / Bray–Holt–Roney-Dougal (2013, Tables 8.5–8.6), Goursat's Lemma.
- Over $\mathbb Q$, the Galois attachment uses Theorems 1.0.3 and 5.4.1 and Corollary 5.4.3 of Scholze, with the dependence on Arthur discussed in Remark 5.4.6. Section 6 of the manuscript discusses this input and Halleck-Dubé's preprint on the twisted weighted fundamental lemma. [Scholze (2015)](https://doi.org/10.4007/annals.2015.182.3.3), [Halleck-Dubé, §1.14](https://arxiv.org/abs/2611.26750v1)
