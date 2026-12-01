# Steinberg coinvariants and the certificate interface

## Proven statements

The input `Bykovskii.Presentation K` is the universal property of the integral apartment presentation in determinant-one frames, with coefficients in `K`. It asserts extension and uniqueness for the signed permutation and three-term relations in [BykovskiiBridge.lean](U3Galois/BykovskiiBridge.lean). This is the coefficient version of Church–Putman, Theorem B. [Primary source](https://arxiv.org/abs/1507.06306)

Lean constructs the left transversal at prime level using the three charts of projective bottom rows. It proves the coefficient `χ(γ₃₃)` for the normalized symbol, including exact agreement with `cosetAndChi` when the residue inverse and character tables realize their stated values. [ProjectiveRows.lean](U3Galois/ProjectiveRows.lean), [CertificateCoordinates.lean](U3Galois/CertificateCoordinates.lean)

The two inverse linear maps identify the finite presentation with the twisted coinvariants. Lean proves the Ash–Rudolph subdivision from the oriented building edges, the strict determinant decrease of the cofactor construction, and the correctness of evaluation of every reduction witness. The executable `evaluateCertificate` uses that witness checker and the original `cosetAndChi` at its leaves. The Hecke formula applies to a complete list of double coset representatives, with a proof of completeness supplied by `Representatives`. Lean also transports the semilinear involution and proves Theorem 3.1 on the finite presentation and on the geometric dual. [ModularSymbols.lean](U3Galois/ModularSymbols.lean), [AshRudolph.lean](U3Galois/AshRudolph.lean), [AshRudolphExistence.lean](U3Galois/AshRudolphExistence.lean), [CertifiedEvaluation.lean](U3Galois/CertifiedEvaluation.lean), [DualHeckeBridge.lean](U3Galois/DualHeckeBridge.lean)

At level 223, `firstAt3` and `secondAt3` prove membership, coverage and distinctness for the exact two lists used in the certificates. `first_at3_replay` and `second_at3_replay` compute all 3,362 entries with the checked Ash–Rudolph reduction. `matrix_action_of_replay223` proves the resulting matrix formula on every geometric covector. The two eigenvalues at 3 and the inverse of the leading block of the first operator minus its eigenvalue are checked by the kernel. `geometric_eigenline223` then proves that the first eigenspace alone is the line of the stored covector. `phi223_tau_line` proves the involution and norm-one assertion on this line. [HeckeAtThree.lean](U3Galois/HeckeAtThree.lean), [GeometricMatrices223.lean](U3Galois/GeometricMatrices223.lean), [CoordinateRank.lean](U3Galois/CoordinateRank.lean), [Eigenspace223.lean](U3Galois/Eigenspace223.lean)

## Status of the stored eigensystems

| Level | What the existing Lean checks establish | What is still needed for a concrete application of Corollary 3.2 |
|---|---|---|
| 181, both systems | Full three-term checks for the expanded covectors, values on the listed coordinates, original reductions at $`p_0 = 2`$, and matrix/rank checks on the supplied arrays | A verified coordinate basis for the entire presentation and a proof that the supplied matrices at $`p_0`$ are the actions of the actual double cosets in these coordinates |
| 281 | The analogous covector and matrix checks at $`p_0 = 7`$ | The same coordinate and operator identifications |
| 223 | Full 41-coordinate model, actual operators at 3 with both certified matrix actions, a joint eigenvector, the full geometric eigenline, and the norm-one action of the involution | Commutation of the first operator at 3 with the first operator at every good index on the stored covector, as required by `CommutesAtThree223` |

The general form of Corollary 3.2 on the geometric dual uses two genuine eigenvector equations at the initial prime, a one-dimensional joint eigenspace, and commutation at every good index. At level 223 the first operator alone cuts out the line. The semilinear identity then supplies the second eigenvalue once first-family commutation is proved. The selected commutations of supplied matrices cover only the recorded indices. [DualCertificates.lean](U3Galois/DualCertificates.lean), [DualHeckeBridge.lean](U3Galois/DualHeckeBridge.lean), [Eigenspace223.lean](U3Galois/Eigenspace223.lean)

## External mathematical inputs

- The integral Bykovskii presentation enters explicitly as `Presentation K`.
- Spherical Hecke commutativity is used in the paper. At level 223 this is the remaining hypothesis of `corollary32_level223` in addition to the Bykovskii presentation. It is stated on the stored covector in `CommutesAtThree223`.
- Levels 181 and 281 still require the coordinate, operator and rank identifications stated in the table.
- The Galois attachment and other arithmetic results used after Corollary 3.2 remain outside this bridge.

## Lean output

The complete package was built with Lean 4 v4.37.0-rc1.

```text
Build completed successfully (77 jobs).
```

The four original data certificates also passed `python3 scripts/verify_certificates.py`.

### Exact signatures from `#check`

```lean
U3Galois.Bykovskii.finite_presentation {K : Type} [Lean.Grind.CommRing K] {N : Int} {I : Type}
  (C : U3Galois.GlobalHecke.Character N K) (S : U3Galois.Bykovskii.Transversal N I)
  (B : U3Galois.Bykovskii.Presentation K) :
  Function.LeftInverse (U3Galois.Bykovskii.fromGeometry C S B).apply (U3Galois.Bykovskii.toGeometry C S).apply ∧
    Function.RightInverse (U3Galois.Bykovskii.fromGeometry C S B).apply (U3Galois.Bykovskii.toGeometry C S).apply
U3Galois.Bykovskii.cosetAndChi_eq_normalization {n : Nat} (hn : U3Galois.GlobalHecke.PrimeLevel ↑n) {K : Type}
  [Lean.Grind.CommRing K] (C : U3Galois.GlobalHecke.Character (↑n) K) (inv chi : Array Nat)
  (hi : U3Galois.Bykovskii.InverseTable n inv) (encode : K → Nat)
  (hchi : ∀ (r : Fin n), chi[↑r]! = encode (C.value ↑↑r)) (A : U3Galois.Bykovskii.Frame) :
  U3Galois.cosetAndChi n inv chi A.val =
    (((U3Galois.Bykovskii.transversal n hn).index A).code,
      encode (U3Galois.Bykovskii.weight C (U3Galois.Bykovskii.transversal n hn) A))
U3Galois.Bykovskii.reduction_exists (A : U3Galois.Mat3Z) : Nonempty (U3Galois.Bykovskii.Reduction A)
U3Galois.Bykovskii.Reduction.sound {N : Int} {K I : Type} [Lean.Grind.CommRing K]
  (C : U3Galois.GlobalHecke.Character N K) (S : U3Galois.Bykovskii.Transversal N I) {A : U3Galois.Mat3Z}
  (r : U3Galois.Bykovskii.Reduction A) :
  (U3Galois.Bykovskii.toGeometry C S).apply (U3Galois.Bykovskii.Reduction.evaluate C S r) =
    U3Galois.GlobalHecke.Coinvariants.ofCycle (U3Galois.Building.modularSymbol A)
U3Galois.Bykovskii.hecke_on_reduced {N : Int} {K I : Type} [Lean.Grind.CommRing K]
  (C : U3Galois.GlobalHecke.Character N K) (S : U3Galois.Bykovskii.Transversal N I)
  (B : U3Galois.Bykovskii.Presentation K) {D : U3Galois.HeckeCosets.LevelMatrix N}
  (R : U3Galois.HeckeCosets.Representatives D) (A : U3Galois.Bykovskii.Frame)
  (r : (X : U3Galois.HeckeCosets.LevelMatrix N) → U3Galois.Bykovskii.Reduction (X.val.mul A.val)) (c : K) :
  U3Galois.Bykovskii.presentedHecke C S B R (c • U3Galois.Bykovskii.FiniteModule.reduced C S A) =
    U3Galois.sumOver (fun X => (C.weight X * c) • U3Galois.Bykovskii.Reduction.evaluate C S (r X)) R.entries
U3Galois.Bykovskii.tau_on_reduced {N : Int} {K I : Type} [Lean.Grind.CommRing K]
  (C : U3Galois.GlobalHecke.Character N K) (S : U3Galois.Bykovskii.Transversal N I)
  (B : U3Galois.Bykovskii.Presentation K) (hN : N ≠ 0) (A : U3Galois.Bykovskii.Frame)
  (r : U3Galois.Bykovskii.Reduction ((U3Galois.Building.levelDiagonal N).mul A.val.cof)) (c : K) :
  U3Galois.Bykovskii.presentedTau C S B hN (c • U3Galois.Bykovskii.FiniteModule.reduced C S A) =
    C.sigma.apply c • U3Galois.Bykovskii.Reduction.evaluate C S r
U3Galois.Bykovskii.presented_intertwining {N : Int} {K I : Type} [Lean.Grind.CommRing K]
  (C : U3Galois.GlobalHecke.Character N K) (S : U3Galois.Bykovskii.Transversal N I)
  (B : U3Galois.Bykovskii.Presentation K) (hN : 0 < N) (p : U3Galois.GlobalHecke.GoodIndex N)
  (v : U3Galois.Bykovskii.FiniteModule C S) :
  U3Galois.Bykovskii.presentedTau C S B ⋯
      (U3Galois.Bykovskii.presentedHecke C S B (U3Galois.GlobalHecke.firstRepresentatives hN p) v) =
    C.value p.value •
      U3Galois.Bykovskii.presentedHecke C S B (U3Galois.GlobalHecke.secondRepresentatives hN p)
        (U3Galois.Bykovskii.presentedTau C S B ⋯ v)
U3Galois.Bykovskii.evaluateCertificate_correct {n : Nat} {K : Type} [Lean.Grind.Field K]
  (C : U3Galois.GlobalHecke.Character (↑n) K) (hn : U3Galois.GlobalHecke.PrimeLevel ↑n)
  (B : U3Galois.Bykovskii.Presentation K) (inv chi phi : Array Nat) (hi : U3Galois.Bykovskii.InverseTable n inv)
  (encode : K → Nat) (decode : Nat → K) (hcode : ∀ (a : K), decode (encode a) = a)
  (hchi : ∀ (r : Fin n), chi[↑r]! = encode (C.value ↑↑r))
  (hf :
    U3Galois.Bykovskii.FiniteModule.FiniteRelations C (U3Galois.Bykovskii.transversal n hn)
      (U3Galois.Bykovskii.coordinateValue decode phi))
  (fuel : Nat) (A : U3Galois.Mat3Z) (x : K)
  (he : U3Galois.Bykovskii.evaluateCertificate decode inv chi phi fuel A = some x) :
  x =
    (U3Galois.Bykovskii.dualOfCoordinates C (U3Galois.Bykovskii.transversal n hn) B
          (U3Galois.Bykovskii.coordinateValue decode phi) hf).apply
      (U3Galois.GlobalHecke.Coinvariants.ofCycle (U3Galois.Building.modularSymbol A))
U3Galois.Bykovskii.certificate_hecke_value {n : Nat} {K : Type} [Lean.Grind.Field K]
  (C : U3Galois.GlobalHecke.Character (↑n) K) (hn : U3Galois.GlobalHecke.PrimeLevel ↑n)
  (B : U3Galois.Bykovskii.Presentation K) (inv chi phi : Array Nat) (hi : U3Galois.Bykovskii.InverseTable n inv)
  (encode : K → Nat) (decode : Nat → K) (hcode : ∀ (a : K), decode (encode a) = a)
  (hchi : ∀ (r : Fin n), chi[↑r]! = encode (C.value ↑↑r))
  (hf :
    U3Galois.Bykovskii.FiniteModule.FiniteRelations C (U3Galois.Bykovskii.transversal n hn)
      (U3Galois.Bykovskii.coordinateValue decode phi))
  {D : U3Galois.HeckeCosets.LevelMatrix ↑n} (R : U3Galois.HeckeCosets.Representatives D) (A : U3Galois.Bykovskii.Frame)
  (fuel : Nat) (value : U3Galois.HeckeCosets.LevelMatrix ↑n → K)
  (he :
    ∀ (X : U3Galois.HeckeCosets.LevelMatrix ↑n),
      X ∈ R.entries →
        U3Galois.Bykovskii.evaluateCertificate decode inv chi phi fuel (X.val.mul A.val) = some (value X)) :
  (U3Galois.Bykovskii.dualHecke C R
          (U3Galois.Bykovskii.dualOfCoordinates C (U3Galois.Bykovskii.transversal n hn) B
            (U3Galois.Bykovskii.coordinateValue decode phi) hf)).apply
      (U3Galois.Bykovskii.geometric C A) =
    U3Galois.sumOver (fun X => C.weight X * value X) R.entries
U3Galois.Bykovskii.dual_intertwining {N : Int} {K : Type} [Lean.Grind.Field K] (C : U3Galois.GlobalHecke.Character N K)
  (hN : 0 < N) (p : U3Galois.GlobalHecke.GoodIndex N) (F : U3Galois.Bykovskii.Dual C) :
  U3Galois.Bykovskii.dualTau C ⋯ (U3Galois.Bykovskii.dualT1 C hN p F) =
    U3Galois.Bykovskii.dualScale C (C.value p.value)
      (U3Galois.Bykovskii.dualT2 C hN p (U3Galois.Bykovskii.dualTau C ⋯ F))
U3Galois.Bykovskii.dual_eigenvalue_symmetry {N : Int} {K : Type} [Lean.Grind.Field K]
  (C : U3Galois.GlobalHecke.Character N K) (hN : 0 < N) (p₀ : U3Galois.GlobalHecke.GoodIndex N) (a₀ b₀ : K)
  (F : U3Galois.Bykovskii.Dual C) (hF : ∃ x, F.apply x ≠ 0)
  (ha : U3Galois.Bykovskii.dualT1 C hN p₀ F = U3Galois.Bykovskii.dualScale C a₀ F)
  (hb : U3Galois.Bykovskii.dualT2 C hN p₀ F = U3Galois.Bykovskii.dualScale C b₀ F)
  (hn : C.value p₀.value * b₀ = C.sigma.apply a₀)
  (h₁₁ :
    ∀ (p : U3Galois.GlobalHecke.GoodIndex N),
      U3Galois.Bykovskii.dualT1 C hN p₀ (U3Galois.Bykovskii.dualT1 C hN p F) =
        U3Galois.Bykovskii.dualT1 C hN p (U3Galois.Bykovskii.dualT1 C hN p₀ F))
  (h₂₁ :
    ∀ (p : U3Galois.GlobalHecke.GoodIndex N),
      U3Galois.Bykovskii.dualT2 C hN p₀ (U3Galois.Bykovskii.dualT1 C hN p F) =
        U3Galois.Bykovskii.dualT1 C hN p (U3Galois.Bykovskii.dualT2 C hN p₀ F))
  (h₁₂ :
    ∀ (p : U3Galois.GlobalHecke.GoodIndex N),
      U3Galois.Bykovskii.dualT1 C hN p₀ (U3Galois.Bykovskii.dualT2 C hN p F) =
        U3Galois.Bykovskii.dualT2 C hN p (U3Galois.Bykovskii.dualT1 C hN p₀ F))
  (h₂₂ :
    ∀ (p : U3Galois.GlobalHecke.GoodIndex N),
      U3Galois.Bykovskii.dualT2 C hN p₀ (U3Galois.Bykovskii.dualT2 C hN p F) =
        U3Galois.Bykovskii.dualT2 C hN p (U3Galois.Bykovskii.dualT2 C hN p₀ F))
  (hline :
    ∀ (G : U3Galois.Bykovskii.Dual C),
      U3Galois.Bykovskii.dualT1 C hN p₀ G = U3Galois.Bykovskii.dualScale C a₀ G →
        U3Galois.Bykovskii.dualT2 C hN p₀ G = U3Galois.Bykovskii.dualScale C b₀ G →
          ∃ r, G = U3Galois.Bykovskii.dualScale C r F) :
  (∃ r, U3Galois.Bykovskii.dualTau C ⋯ F = U3Galois.Bykovskii.dualScale C r F ∧ C.sigma.apply r * r = 1) ∧
    ∀ (p : U3Galois.GlobalHecke.GoodIndex N),
      ∃ a b,
        U3Galois.Bykovskii.dualT1 C hN p F = U3Galois.Bykovskii.dualScale C a F ∧
          U3Galois.Bykovskii.dualT2 C hN p F = U3Galois.Bykovskii.dualScale C b F ∧
            C.value p.value * b = C.sigma.apply a
U3Galois.Bykovskii.cosetAndChi223 (A : U3Galois.Bykovskii.Frame) :
  U3Galois.cosetAndChi 223 (U3Galois.buildInvN 223) U3Galois.chi_N223 A.val =
    (((U3Galois.Bykovskii.transversal 223 U3Galois.Bykovskii.prime223).index A).code,
      U3Galois.Bykovskii.encode64
        (U3Galois.Bykovskii.weight U3Galois.Bykovskii.character223
          (U3Galois.Bykovskii.transversal 223 U3Galois.Bykovskii.prime223) A))
U3Galois.Bykovskii.geometricDual223_inverse (B : U3Galois.Bykovskii.Presentation U3Galois.UnitaryDescent.Field64) :
  Function.LeftInverse U3Galois.Bykovskii.restrictDual223 (U3Galois.Bykovskii.geometricDual223 B) ∧
    Function.RightInverse U3Galois.Bykovskii.restrictDual223 (U3Galois.Bykovskii.geometricDual223 B)
U3Galois.Bykovskii.geometric_coordinates223 (B : U3Galois.Bykovskii.Presentation U3Galois.UnitaryDescent.Field64) :
  Function.LeftInverse (U3Galois.Bykovskii.liftCoordinates223 B) U3Galois.Bykovskii.restrictCoordinates223 ∧
    Function.RightInverse (U3Galois.Bykovskii.liftCoordinates223 B) U3Galois.Bykovskii.restrictCoordinates223
U3Galois.Bykovskii.phi223_nonzero (B : U3Galois.Bykovskii.Presentation U3Galois.UnitaryDescent.Field64) :
  ∃ x, (U3Galois.Bykovskii.phi223 B).apply x ≠ 0
U3Galois.Bykovskii.phi223_reduction (B : U3Galois.Bykovskii.Presentation U3Galois.UnitaryDescent.Field64)
  (A : U3Galois.Mat3Z) (r : U3Galois.Bykovskii.Reduction A) :
  U3Galois.Bykovskii.Reduction.scalarValue U3Galois.Bykovskii.phiLeaf223 r =
    (U3Galois.Bykovskii.phi223 B).apply (U3Galois.GlobalHecke.Coinvariants.ofCycle (U3Galois.Building.modularSymbol A))
U3Galois.Bykovskii.phi223_hecke (B : U3Galois.Bykovskii.Presentation U3Galois.UnitaryDescent.Field64)
  {D : U3Galois.HeckeCosets.LevelMatrix 223} (R : U3Galois.HeckeCosets.Representatives D) (A : U3Galois.Bykovskii.Frame)
  (r : (X : U3Galois.HeckeCosets.LevelMatrix 223) → U3Galois.Bykovskii.Reduction (X.val.mul A.val)) :
  (U3Galois.Bykovskii.dualHecke U3Galois.Bykovskii.character223 R (U3Galois.Bykovskii.phi223 B)).apply
      (U3Galois.Bykovskii.geometric U3Galois.Bykovskii.character223 A) =
    U3Galois.sumOver
      (fun X =>
        U3Galois.Bykovskii.character223.weight X *
          U3Galois.Bykovskii.Reduction.scalarValue U3Galois.Bykovskii.phiLeaf223 (r X))
      R.entries
U3Galois.Bykovskii.phi223_intertwining (B : U3Galois.Bykovskii.Presentation U3Galois.UnitaryDescent.Field64)
  (p : U3Galois.GlobalHecke.GoodIndex 223) :
  U3Galois.Bykovskii.dualTau U3Galois.Bykovskii.character223 ⋯
      (U3Galois.Bykovskii.dualT1 U3Galois.Bykovskii.character223 ⋯ p (U3Galois.Bykovskii.phi223 B)) =
    U3Galois.Bykovskii.dualScale U3Galois.Bykovskii.character223 (U3Galois.Bykovskii.character223.value p.value)
      (U3Galois.Bykovskii.dualT2 U3Galois.Bykovskii.character223 ⋯ p
        (U3Galois.Bykovskii.dualTau U3Galois.Bykovskii.character223 ⋯ (U3Galois.Bykovskii.phi223 B)))
```

### Exact dependencies from `#print axioms`

The concrete 41-coordinate reconstruction uses the existing numerical `Level223` certificates. Their compiler-backed checks appear in the output below.

```text
'U3Galois.Bykovskii.finite_presentation' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3Galois.Bykovskii.cosetAndChi_eq_normalization' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3Galois.Bykovskii.reduction_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3Galois.Bykovskii.Reduction.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3Galois.Bykovskii.hecke_on_reduced' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3Galois.Bykovskii.tau_on_reduced' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3Galois.Bykovskii.presented_intertwining' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3Galois.Bykovskii.evaluateCertificate_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3Galois.Bykovskii.certificate_hecke_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3Galois.Bykovskii.dual_intertwining' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3Galois.Bykovskii.dual_eigenvalue_symmetry' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3Galois.Bykovskii.cosetAndChi223' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3Galois.Bykovskii.geometricDual223_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3Galois.Bykovskii.geometric_coordinates223' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 U3Galois.Level223.forms_basis._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_signed._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_size._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_threeTerm._native.native_decide.ax_1_1✝,
 U3Galois.Level223.pivot_or_basis._native.native_decide.ax_1_1✝]
'U3Galois.Bykovskii.phi223_nonzero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 U3Galois.Level223.forms_basis._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_signed._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_size._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_threeTerm._native.native_decide.ax_1_1✝]
'U3Galois.Bykovskii.phi223_reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 U3Galois.Level223.forms_signed._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_size._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_threeTerm._native.native_decide.ax_1_1✝]
'U3Galois.Bykovskii.phi223_hecke' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 U3Galois.Level223.forms_signed._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_size._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_threeTerm._native.native_decide.ax_1_1✝]
'U3Galois.Bykovskii.phi223_intertwining' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 U3Galois.Level223.forms_signed._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_size._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_threeTerm._native.native_decide.ax_1_1✝]
```

### Exact level-223 signatures

```lean
U3Galois.HeckeAtThree.firstAt3 : U3Galois.HeckeCosets.Representatives (U3Galois.HeckeCosets.first 3)
U3Galois.HeckeAtThree.firstAt3_raw :
  List.map Subtype.val U3Galois.HeckeAtThree.firstAt3.entries = (U3Galois.heckeRepsTp1 3).toList
U3Galois.HeckeAtThree.secondAt3 : U3Galois.HeckeCosets.Representatives (U3Galois.HeckeCosets.second 3)
U3Galois.HeckeAtThree.secondAt3_raw :
  List.map Subtype.val U3Galois.HeckeAtThree.secondAt3.entries = (U3Galois.heckeRepsTpp 3).toList
U3Galois.Bykovskii.first_at3_replay (i j : Fin 41) :
  U3Galois.Bykovskii.replayEntry223 U3Galois.HeckeAtThree.firstAt3.entries i j =
    some (U3Galois.Bykovskii.decode64 U3Galois.T3_N223[↑i]![↑j]!)
U3Galois.Bykovskii.second_at3_replay (i j : Fin 41) :
  U3Galois.Bykovskii.replayEntry223 U3Galois.HeckeAtThree.secondAt3.entries i j =
    some (U3Galois.Bykovskii.decode64 U3Galois.B3_N223[↑i]![↑j]!)
U3Galois.Bykovskii.matrix_action_of_replay223 (B : U3Galois.Bykovskii.Presentation U3Galois.UnitaryDescent.Field64)
  {D : U3Galois.HeckeCosets.LevelMatrix 223} (R : U3Galois.HeckeCosets.Representatives D) (M : Array (Array Nat))
  (ok :
    ∀ (i j : Fin 41), U3Galois.Bykovskii.replayEntry223 R.entries i j = some (U3Galois.Bykovskii.decode64 M[↑i]![↑j]!))
  (F : U3Galois.Bykovskii.Dual U3Galois.Bykovskii.character223) (j : Fin 41) :
  {
      code :=
        U3Galois.Bykovskii.restrictCoordinates223 (U3Galois.Bykovskii.dualHecke U3Galois.Bykovskii.character223 R F)
          j } =
    U3Galois.sumOver
      (fun i => { code := U3Galois.Bykovskii.restrictCoordinates223 F i } * U3Galois.Bykovskii.decode64 M[↑i]![↑j]!)
      (List.finRange 41)
U3Galois.Bykovskii.row_eigenline_of_inverse {K : Type} [Lean.Grind.Field K] {n : Nat}
  (T : Fin (n + 1) → Fin (n + 1) → K) (I : Fin n → Fin n → K) (a : K) (phi : Fin (n + 1) → K)
  (phiLast : phi (Fin.last n) ≠ 0) (ephi : ∀ (j : Fin (n + 1)), U3Galois.Bykovskii.rowAction T phi j = a * phi j)
  (inv :
    ∀ (i j : Fin n),
      U3Galois.Bykovskii.rowAction I (fun k => T i.castSucc k.castSucc - if i = k then a else 0) j =
        if i = j then 1 else 0)
  (x : Fin (n + 1) → K) (ex : ∀ (j : Fin (n + 1)), U3Galois.Bykovskii.rowAction T x j = a * x j) :
  ∃ r, ∀ (j : Fin (n + 1)), x j = r * phi j
U3Galois.Bykovskii.phi223_first_eigen (B : U3Galois.Bykovskii.Presentation U3Galois.UnitaryDescent.Field64) :
  U3Galois.Bykovskii.dualT1 U3Galois.Bykovskii.character223 ⋯ U3Galois.Bykovskii.goodThree223
      (U3Galois.Bykovskii.phi223 B) =
    U3Galois.Bykovskii.dualScale U3Galois.Bykovskii.character223 U3Galois.Bykovskii.firstEigenvalue223
      (U3Galois.Bykovskii.phi223 B)
U3Galois.Bykovskii.phi223_second_eigen (B : U3Galois.Bykovskii.Presentation U3Galois.UnitaryDescent.Field64) :
  U3Galois.Bykovskii.dualT2 U3Galois.Bykovskii.character223 ⋯ U3Galois.Bykovskii.goodThree223
      (U3Galois.Bykovskii.phi223 B) =
    U3Galois.Bykovskii.dualScale U3Galois.Bykovskii.character223 U3Galois.Bykovskii.secondEigenvalue223
      (U3Galois.Bykovskii.phi223 B)
U3Galois.Bykovskii.geometric_eigenline223 (B : U3Galois.Bykovskii.Presentation U3Galois.UnitaryDescent.Field64)
  (F : U3Galois.Bykovskii.Dual U3Galois.Bykovskii.character223)
  (h :
    U3Galois.Bykovskii.dualT1 U3Galois.Bykovskii.character223 ⋯ U3Galois.Bykovskii.goodThree223 F =
      U3Galois.Bykovskii.dualScale U3Galois.Bykovskii.character223 U3Galois.Bykovskii.firstEigenvalue223 F) :
  ∃ r, F = U3Galois.Bykovskii.dualScale U3Galois.Bykovskii.character223 r (U3Galois.Bykovskii.phi223 B)
U3Galois.Bykovskii.phi223_tau_line (B : U3Galois.Bykovskii.Presentation U3Galois.UnitaryDescent.Field64) :
  ∃ r,
    U3Galois.Bykovskii.dualTau U3Galois.Bykovskii.character223 ⋯ (U3Galois.Bykovskii.phi223 B) =
        U3Galois.Bykovskii.dualScale U3Galois.Bykovskii.character223 r (U3Galois.Bykovskii.phi223 B) ∧
      U3Galois.Bykovskii.character223.sigma.apply r * r = 1
U3Galois.Bykovskii.corollary32_level223 (B : U3Galois.Bykovskii.Presentation U3Galois.UnitaryDescent.Field64)
  (commutes : U3Galois.Bykovskii.CommutesAtThree223 (U3Galois.Bykovskii.phi223 B)) :
  have F := U3Galois.Bykovskii.phi223 B;
  (∃ r,
      U3Galois.Bykovskii.dualTau U3Galois.Bykovskii.character223 ⋯ F =
          U3Galois.Bykovskii.dualScale U3Galois.Bykovskii.character223 r F ∧
        U3Galois.Bykovskii.character223.sigma.apply r * r = 1) ∧
    ∀ (p : U3Galois.GlobalHecke.GoodIndex 223),
      ∃ a b,
        U3Galois.Bykovskii.dualT1 U3Galois.Bykovskii.character223 ⋯ p F =
            U3Galois.Bykovskii.dualScale U3Galois.Bykovskii.character223 a F ∧
          U3Galois.Bykovskii.dualT2 U3Galois.Bykovskii.character223 ⋯ p F =
              U3Galois.Bykovskii.dualScale U3Galois.Bykovskii.character223 b F ∧
            U3Galois.Bykovskii.character223.value p.value * b = U3Galois.Bykovskii.character223.sigma.apply a
def U3Galois.Bykovskii.CommutesAtThree223 : U3Galois.Bykovskii.Dual U3Galois.Bykovskii.character223 → Prop :=
fun F =>
  ∀ (p : U3Galois.GlobalHecke.GoodIndex 223),
    U3Galois.Bykovskii.dualT1 U3Galois.Bykovskii.character223 U3Galois.Bykovskii.CommutesAtThree223._proof_1
        U3Galois.Bykovskii.goodThree223
        (U3Galois.Bykovskii.dualT1 U3Galois.Bykovskii.character223 U3Galois.Bykovskii.CommutesAtThree223._proof_1 p F) =
      U3Galois.Bykovskii.dualT1 U3Galois.Bykovskii.character223 U3Galois.Bykovskii.CommutesAtThree223._proof_1 p
        (U3Galois.Bykovskii.dualT1 U3Galois.Bykovskii.character223 U3Galois.Bykovskii.CommutesAtThree223._proof_1
          U3Galois.Bykovskii.goodThree223 F)
```

### Level-223 axiom audit

The leading inverse block and the two initial eigenvalue equations use kernel reduction. The two full matrix replays use `native_decide` on exact equations with checked reduction traces. The coordinate reconstruction dependencies come from the earlier level-223 numerical certificates.

```text
'U3Galois.HeckeAtThree.firstAt3' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3Galois.HeckeAtThree.firstAt3_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3Galois.HeckeAtThree.secondAt3' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3Galois.HeckeAtThree.secondAt3_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3Galois.Bykovskii.first_at3_replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 U3Galois.Bykovskii.first_at3_replay._native.native_decide.ax_1_1,
 U3Galois.Level223.forms_signed._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_size._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_threeTerm._native.native_decide.ax_1_1✝]
'U3Galois.Bykovskii.second_at3_replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 U3Galois.Bykovskii.second_at3_replay._native.native_decide.ax_1_1,
 U3Galois.Level223.forms_signed._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_size._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_threeTerm._native.native_decide.ax_1_1✝]
'U3Galois.Bykovskii.matrix_action_of_replay223' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 U3Galois.Level223.forms_basis._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_signed._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_size._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_threeTerm._native.native_decide.ax_1_1✝,
 U3Galois.Level223.pivot_or_basis._native.native_decide.ax_1_1✝]
'U3Galois.Bykovskii.row_eigenline_of_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3Galois.Bykovskii.phi223_first_eigen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 U3Galois.Bykovskii.first_at3_replay._native.native_decide.ax_1_1,
 U3Galois.Level223.forms_basis._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_signed._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_size._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_threeTerm._native.native_decide.ax_1_1✝,
 U3Galois.Level223.pivot_or_basis._native.native_decide.ax_1_1✝]
'U3Galois.Bykovskii.phi223_second_eigen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 U3Galois.Bykovskii.second_at3_replay._native.native_decide.ax_1_1,
 U3Galois.Level223.forms_basis._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_signed._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_size._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_threeTerm._native.native_decide.ax_1_1✝,
 U3Galois.Level223.pivot_or_basis._native.native_decide.ax_1_1✝]
'U3Galois.Bykovskii.geometric_eigenline223' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 U3Galois.Bykovskii.first_at3_replay._native.native_decide.ax_1_1,
 U3Galois.Level223.forms_basis._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_signed._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_size._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_threeTerm._native.native_decide.ax_1_1✝,
 U3Galois.Level223.pivot_or_basis._native.native_decide.ax_1_1✝]
'U3Galois.Bykovskii.phi223_tau_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 U3Galois.Bykovskii.first_at3_replay._native.native_decide.ax_1_1,
 U3Galois.Bykovskii.second_at3_replay._native.native_decide.ax_1_1,
 U3Galois.Level223.forms_basis._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_signed._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_size._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_threeTerm._native.native_decide.ax_1_1✝,
 U3Galois.Level223.pivot_or_basis._native.native_decide.ax_1_1✝]
'U3Galois.Bykovskii.corollary32_level223' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 U3Galois.Bykovskii.first_at3_replay._native.native_decide.ax_1_1,
 U3Galois.Bykovskii.second_at3_replay._native.native_decide.ax_1_1,
 U3Galois.Level223.forms_basis._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_signed._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_size._native.native_decide.ax_1_1✝,
 U3Galois.Level223.forms_threeTerm._native.native_decide.ax_1_1✝,
 U3Galois.Level223.pivot_or_basis._native.native_decide.ax_1_1✝]
```
