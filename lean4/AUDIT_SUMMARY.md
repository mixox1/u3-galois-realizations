# Lean 4 Audit Summary (De Bruijn Checklist)

A reader auditing this Lean 4 package does **not** need to read all 36 modules (~10,500 lines). By the De Bruijn criterion, verifying the formal claims requires inspecting only:

1. The **flagship theorem statements** and their `#print axioms` output (Section 1).
2. The **~8 core `structure`/`def` definitions** (~125 lines total across the linked ranges) that appear in those statements (Section 2).
3. The **boundary** separating kernel-checked theory, `native_decide` certificate checks, and external mathematical inputs (Section 3).

Static audit across all `.lean` files: **0 `axiom`, 0 `opaque`, 0 `sorry`, 0 `admit`, 0 `partial`, 0 `unsafe`, 0 `implemented_by`**, and **0 external Lean dependencies** (`lake-manifest.json` is empty; toolchain `leanprover/lean4:v4.37.0-rc1`).

---

## 1. Flagship Theorems and Axiom Dependencies

| Theorem | Manuscript Result | File & Line | Axioms (`#print axioms`) |
|---|---|---|---|
| `U3Galois.GlobalHecke.global_semilinear_hecke_intertwining` | Theorem 3.1(4) — $`\tilde\tau_N \circ T(p,1) = \chi(p)\,T(p,p) \circ \tilde\tau_N`$ on twisted Steinberg coinvariants for every good index $`p`$ | [`GlobalHecke.lean`](U3Galois/GlobalHecke.lean#L451-L455) | `[propext, Classical.choice, Quot.sound]` |
| `U3Galois.GlobalHecke.eigenvalue_symmetry` | Corollary 3.2 — global unitary relation $`\chi(p)\,b_p = a_p^q`$ for every good index $`p`$ from a 1D joint eigenspace at $`p_0`$ | [`GlobalHecke.lean`](U3Galois/GlobalHecke.lean#L462-L486) | `[propext, Classical.choice, Quot.sound]` |
| `U3Galois.UnitaryDescent.proposition42` | Proposition 4.2 — coefficient descent to $`\mathbb{F}_{q^2}`$, invariant Hermitian form, char-free Gram–Schmidt to $`\mathrm{GU}_3(\mathbb{F}_q)`$, and $`\mathrm{PSU}_3(\mathbb{F}_q)`$ descent | [`Proposition42.lean`](U3Galois/Proposition42.lean#L118-L171) | `[propext, Classical.choice, Quot.sound]` |
| `U3Galois.UnitaryDescent.unitary_descent_q8` / `unitary_descent_q9` | Unitary & $`\mathrm{PSU}_3`$ descent specialized to coefficient-field models over $`\mathbb{F}_{64}`$ (char 2) and $`\mathbb{F}_{81}`$ (char 3) with kernel-checked field arithmetic (via `unitary_model_of_frobenius`) | [`DescentFiniteFields.lean`](U3Galois/DescentFiniteFields.lean#L241-L258) | `[propext, Classical.choice, Quot.sound]` |
| `U3Galois.Bykovskii.corollary32_level223` | End-to-end level-223 ($`U_3(8)`$) **dual** specialization of Corollary 3.2 on `Dual character223` (41D model + checked $`p=3`$ Ash–Rudolph operators; assuming `Bykovskii.Presentation` & `CommutesAtThree223`) | [`Eigenspace223.lean`](U3Galois/Eigenspace223.lean#L194-L244) | `[propext, Classical.choice, Quot.sound]` + 7 explicit `native_decide` lemmas (`Level223`, `GeometricMatrices223`) |

> All 30 theory modules (`Building`, `SteinbergCycles`, `ModularSymbols`, `TauInvolution`, `RationalTau`, `HeckeCosets`, `FiniteHeckeCosets`, `GlobalHecke`, `BykovskiiBridge`, `ProjectiveRows`, `AshRudolph`, `AshRudolphExistence`, `CertificateCoordinates`, `CertifiedEvaluation`, `DualHeckeBridge`, `CoordinateRank`, `SparseElimination`, `HeckeAtThree`, `CertificateLevel223`, `Level223Geometry`, `Eigenspace223`, `Matrix3Field`, `Hermitian3`, `Orthonormal3`, `CoefficientDescent`, `Descent42`, `Proposition42`, `FiniteFields`, `DescentFiniteFields`, `GroupTheory`) contain **zero** uses of `native_decide`.

For full `#check` type signatures and `#print axioms` logs of all bridge and level-223 theorems, see [`BRIDGE-AUDIT.md`](BRIDGE-AUDIT.md).

---

## 2. Core Definitions to Inspect (~125 Lines Total)

To confirm the theorems above encode the genuine mathematical objects (and not vacuous surrogates), inspect these eight definitions:

1. **Steinberg module $`\mathrm{St}_3 \otimes K`$ as finite 1-cycles on the rank-2 rational Tits building**
   - `DirectedEdge`, `boundary`, `Steinberg`: [`SteinbergCycles.lean`](U3Galois/SteinbergCycles.lean#L93-L131)
2. **Mod-$`N`$ character with unitary norm condition** $`\chi(a)\,\sigma(\chi(a)) = 1`$
   - `GlobalHecke.Character`: [`GlobalHecke.lean`](U3Galois/GlobalHecke.lean#L78-L85)
3. **Twisted coinvariants** $`H_0(\Gamma_0(N), \mathrm{St}_3 \otimes K(\chi))`$
   - `GlobalHecke.CoinvRelation` & `Coinvariants`: [`GlobalHecke.lean`](U3Galois/GlobalHecke.lean#L144-L155)
4. **Complete double-coset representatives** for $`T(p,1)`$ and $`T(p,p)`$
   - `HeckeCosets.Representatives`, `first`, `second`: [`HeckeCosets.lean`](U3Galois/HeckeCosets.lean#L276-L283)
5. **Integral Bykovskii / Church–Putman presentation interface (stated input)**
   - `Bykovskii.Presentation`: [`BykovskiiBridge.lean`](U3Galois/BykovskiiBridge.lean#L124-L130)
6. **Remaining Hecke commutativity premise at level 223**
   - `Bykovskii.CommutesAtThree223`: [`Eigenspace223.lean`](U3Galois/Eigenspace223.lean#L177-L180)
7. **Unitary and projective unitary groups** ($`\mathrm{GU}_3`$, $`\mathrm{SU}_3`$, $`\mathrm{PSU}_3`$)
   - `Unitary`, `SpecialUnitary`, `NormOne`, `NormCube`, `InPSU`: [`Hermitian3.lean`](U3Galois/Hermitian3.lean#L127-L131) and [`Hermitian3.lean`](U3Galois/Hermitian3.lean#L185-L186)
8. **Chebotarev and Brauer–Nesbitt interfaces for Proposition 4.2**
   - `FrobeniusImageCoverage`, `CoefficientComparison`, `FrobeniusPolynomials`: [`Proposition42.lean`](U3Galois/Proposition42.lean#L28-L42)
   - `UnitaryModel`, `FrobeniusCoverage`, `DualComparison`: [`Descent42.lean`](U3Galois/Descent42.lean#L58-L63) and [`Descent42.lean`](U3Galois/Descent42.lean#L173-L190)

---

## 3. Trust Boundary and Role of `native_decide`

- **Where `native_decide` is used:** Exclusively in six finite-certificate modules (`Level223.lean`, `GeometricMatrices223.lean`, `BykovskiiCerts.lean`, `CompanionCerts.lean`, `DualCertificates.lean`, `VerifiedCertificates.lean`) to execute large finite-field matrix, three-term relation, and Ash–Rudolph trace checks at native speed. Every modular-symbol relation, Ash–Rudolph reduction, and matrix identity is independently checked outside Lean in pure Python ([`scripts/verify_certificates.py`](../scripts/verify_certificates.py), [`scripts/export_certificates.py`](../scripts/export_certificates.py), and [`benchmarks/independent.py`](../benchmarks/independent.py)), while SageMath ([`scripts/verify_sage.sage`](../scripts/verify_sage.sage), run in CI) independently verifies all supplied $`d\times d`$ matrices, eigenspace ranks, intertwining identities, companion polynomials, projective orders, and Hermitian forms.
- **Explicit hypotheses passed into Lean theorems (proved in the manuscript or cited from literature):**
  1. `Bykovskii.Presentation K` — universal property of the integral apartment presentation (Bykovskii 2003; Church–Putman 2017, Thm. B).
  2. `CommutesAtThree223` (and the general commutativity hypotheses of `eigenvalue_symmetry`) — commutativity of the unramified spherical Hecke algebra $`\mathbb{T}^N`$, proved adelically via the isomorphism in Section 2 of the manuscript.
  3. Galois attachment (Scholze 2015, Thms. 1.0.3 & 5.4.1 / Cor. 5.4.3, with the Arthur/endoscopy status discussed in Section 6), Chebotarev density (`FrobeniusImageCoverage`), Brauer–Nesbitt (`CoefficientComparison`, `DualComparison`), Schur's lemma (`ScalarCommutant`), non-abelian Hilbert 90 (`MatrixHilbert90`), and maximal subgroup classifications (Mitchell / Hartley / BHRD Tables 8.5–8.6).
  4. For levels 181 and 281, full quotient reconstruction and matrix provenance are verified in Python (`scripts/export_certificates.py --check`, `benchmarks/independent.py`) while Lean checks the exported dual covectors, $`d\times d`$ matrices, rank witnesses, and companion orders; end-to-end geometric coordinate reconstruction in Lean is completed for level 223 (`Level223`, `GeometricMatrices223`, `Eigenspace223`).

---

## 4. Reproduce the Build Locally

```bash
cd lean4
lake build
```

Expected result: `Build completed successfully (77 jobs)` with all `#print axioms` lines emitted in the build output.
