# Machine-Verified Certificates for Realizing $U_3(9)$, $U_3(9)^3$, and $U_3(8)$ over $\mathbb{Q}$

This repository contains complete, self-contained **dual + primal certificates** and independent verifiers (Python 3 stdlib, SageMath, Magma, and zero-dependency Lean 4) for the realization of:
- **$U_3(9) = \mathrm{PSU}_3(\mathbb{F}_9)$** (order $42{,}573{,}600$) — **three pairwise non-isomorphic realizations** over $\mathbb{Q}$, unramified outside $\{3, 181\}$ (two classes on $\Gamma_0(181, \chi_{10})$) and $\{3, 281\}$ (one class on $\Gamma_0(281, \chi_{10})$), whose compositum realizes **$U_3(9)^3$** over $\mathbb{Q}$;
- **$U_3(8) = \mathrm{PSU}_3(\mathbb{F}_8)$** (order $5{,}515{,}776$) — realized over $\mathbb{Q}$, unramified outside $\{2, 223\}$ (on $\Gamma_0(223, \chi_3)$).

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
│   ├── verify_certificates.py  # Standalone ZERO-SOLVER verifier (pure Python 3 stdlib, ~2s total!)
│   ├── verify_sage.sage        # Independent native SageMath verifier
│   ├── json_to_magma.py        # Converts JSON certificates to Magma loader
│   ├── verify_magma.m          # Independent native Magma verifier
│   └── generate_lean_certs.py  # Generates CompanionCerts, DualCertificates, BykovskiiCerts, VerifiedCertificates
└── lean4/                      # Zero-dependency Lean 4 (v4.37.0-rc1) package (0 custom axioms, 0 opaque, 0 sorry!)
    ├── lean-toolchain
    ├── lakefile.lean
    ├── U3Galois.lean
    └── U3Galois/
        ├── FiniteFields.lean         # Verified F_81 & F_64 arithmetic, Frob, Hilbert 90, norm surjectivity, cube roots
        ├── TauInvolution.lean        # Pure-kernel proofs (0 axioms): tau_N on Gamma_0(N), tau_N^2=id, Corollary 3.2!
        ├── GroupTheory.lean          # Kronecker-Weber exclusions & BHRD maximal-subgroup checks (pure `decide`)
        ├── CompanionCerts.lean       # All 16 companion-matrix orders & explicit Hermitian forms
        ├── DualCertificates.lean     # All 4 d x d matrices: A*A^(q)=I_d, intertwining, and R*R^-1=I_{d-1}
        ├── BykovskiiCerts.lean       # Direct check of all 195,082 3-term Bykovskii relations, W_48 & Ash-Rudolph!
        └── VerifiedCertificates.lean # Master zero-axiom bundle + live mat3ProjOrder U_3(9)^3 + #print axioms audit
```

## Quick Verification

### 1. Standalone Zero-Solver Python 3 Verifier (~2 seconds, stdlib only)
```bash
python3 scripts/verify_certificates.py
```
Directly verifies (with **zero Gaussian elimination**):
- Dirichlet character $\chi$ (even, multiplicative, $\chi^q = \chi^{-1}$);
- Dual covector $\varphi \ne 0$ killing **all** $N^2 + N + 1$ 3-term Manin/Bykovskii relations (`32,943` / `79,243` / `49,953`) and **all 48** $W_3$ symmetries;
- Direct Ash–Rudolph checks of $\tilde\tau_N^*(\varphi) = \lambda \varphi$ and $T(p,1)^*, T(p,p)^*$;
- $A A^{(q)} = I_d$, Hecke commutativity & $\tilde\tau_N$-intertwining, and **$R R^{-1} = I_{d-1}$** (proving $\dim \ker = 1$ exactly!);
- Companion-matrix projective orders, explicit non-degenerate Hermitian forms, Kronecker–Weber exclusions, maximal-subgroup surjectivity, and Goursat linear disjointness for $U_3(9)^3$.

### 2. Independent SageMath Verification
```bash
sage scripts/verify_sage.sage
```

### 3. Independent Magma Verification
```bash
python3 scripts/json_to_magma.py > /tmp/u3_certs.m
magma /tmp/u3_certs.m scripts/verify_magma.m
```

### 4. Lean 4 Verification (0 Custom Axioms, 0 `opaque`, 0 `sorry`, `#print axioms`)
```bash
cd lean4
lake build
```

### 5. LaTeX Manuscript Compilation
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

## Honest External Dependency Ledger
- **Classical unconditional theorems:** Borel–Serre (1973, Thm. 11.4.2), Bykovskii (2003) / Church–Putman (2017, Thm. B), Chenevier (2014, Thm. 2.12), Brauer–Nesbitt (Curtis–Reiner Thm. 30.16), Kronecker–Weber, non-abelian Hilbert 90, Mitchell (1911) / Hartley (1925) / Bray–Holt–Roney-Dougal (2013, Tables 8.5–8.6), Goursat's Lemma.
- **Scholze (2015, *Annals of Math.* 182, Thm. 1.0.3 / Thm. 5.4.1 / Cor. 5.4.3) for $F = \mathbb{Q}$:** Exact same theorem used in Shaska (`I-AIMS:2026.0046`, Nov 2026) for $L_3(8)$. Strictly speaking, for torsion classes over $F = \mathbb{Q}$, Scholze's Thm. 1.0.3 cites Arthur's endoscopic classification for $\mathrm{Sp}_6$ (2013); after Mœglin–Waldspurger (2016) and Atobe–Gan–Ichino–Kaletha–Mínguez–Shin (arXiv:2410.13504, 2024), the sole remaining unproved technical hypothesis in Arthur's book is the twisted weighted fundamental lemma.
