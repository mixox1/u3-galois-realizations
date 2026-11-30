import U3Galois.CertificateCoordinates
import U3Galois.DualHeckeBridge

/-! Executable evaluation of an integral symbol from finite coordinates.
The evaluation theorem applies to an arbitrary certified reduction trace. -/
namespace U3Galois.Bykovskii
open Lean.Grind GlobalHecke Building HeckeCosets

section
variable {n : Nat} {K : Type} [CommRing K]

def Reduction.scalarValue (leaf : Frame → K) {A : Mat3Z} : Reduction A → K
  | .singular _ _ => 0
  | .integral U => leaf U
  | .swap _ r => - r.scalarValue leaf
  | .rescale _ _ _ _ _ _ _ r => r.scalarValue leaf
  | .subdivide _ _ _ _ r₀ r₁ r₂ => r₀.scalarValue leaf + (r₁.scalarValue leaf + r₂.scalarValue leaf)

def coordinateValue (decode : Nat → K) (phi : Array Nat) (i : Point n) : K :=
  decode phi[i.code]!

def certificateLeaf (decode : Nat → K) (inv chi phi : Array Nat) (A : Frame) : K :=
  let (i, ch) := cosetAndChi n inv chi A.val
  decode ch * decode phi[i]!

def evaluateCertificate (decode : Nat → K) (inv chi phi : Array Nat) (fuel : Nat)
    (A : Mat3Z) : Option K :=
  (reduceChecked fuel A).map (Reduction.scalarValue (certificateLeaf (n := n) decode inv chi phi))

end

noncomputable section
variable {n : Nat} {K : Type} [Field K] (C : Character n K)
open scoped U3Galois.Bykovskii

theorem Reduction.scalarValue_correct (F : Dual C) (leaf : Frame → K)
    (hleaf : ∀ U, leaf U = F.apply (geometric C U)) {A : Mat3Z} (r : Reduction A) :
    r.scalarValue leaf = F.apply (Coinvariants.ofCycle (modularSymbol A)) := by
  induction r with
  | singular A h =>
    have he : modularSymbol (K := K) A = 0 := by simp [modularSymbol, Steinberg.matrixPush, h]
    change 0 = F.apply (Coinvariants.ofCycle (modularSymbol A))
    rw [he]
    exact F.zero.symm
  | integral U => exact hleaf U
  | swap A r ih =>
    change -(r.scalarValue leaf) = _
    rw [ih, modularSymbol_swap, Coinvariants.of_scale, F.scale]
    change -((-1 : K) * F.apply (Coinvariants.ofCycle (modularSymbol A))) = _
    grind
  | rescale A a b c ha hb hc r ih =>
    change r.scalarValue leaf = F.apply (Coinvariants.ofCycle (modularSymbol (A.mul (Mat3Z.diag a b c))))
    rw [modularSymbol_rescale A a b c ha hb hc]
    exact ih
  | subdivide a b c w r₀ r₁ r₂ h₀ h₁ h₂ =>
    change r₀.scalarValue leaf + (r₁.scalarValue leaf + r₂.scalarValue leaf) = _
    rw [h₀, h₁, h₂, ← F.add, ← F.add, ← Coinvariants.of_add, ← Coinvariants.of_add,
      ← modularSymbol_subdivide]

variable (hn : PrimeLevel n)

theorem certificateLeaf_correct (B : Presentation K) (inv chi phi : Array Nat)
    (hi : InverseTable n inv) (encode : K → Nat) (decode : Nat → K)
    (hcode : ∀ a, decode (encode a) = a)
    (hchi : ∀ r : Fin n, chi[r.val]! = encode (C.value r.val))
    (hf : FiniteModule.FiniteRelations C (transversal n hn) (coordinateValue decode phi))
    (A : Frame) :
    certificateLeaf (n := n) decode inv chi phi A =
      (dualOfCoordinates C (transversal n hn) B _ hf).apply (geometric C A) := by
  rw [certificateLeaf, cosetAndChi_eq_normalization hn C inv chi hi encode hchi]
  change decode (encode (weight C (transversal n hn) A)) *
    coordinateValue decode phi ((transversal n hn).index A) = _
  rw [hcode, geometric_normal C (transversal n hn)]
  rw [(dualOfCoordinates C (transversal n hn) B _ hf).scale, dualOfCoordinates_generator]
  rfl

/-- A successful scalar computation returns the value of the functional on
the actual geometric symbol. Its inputs describe the full finite presentation. -/
theorem evaluateCertificate_correct (B : Presentation K) (inv chi phi : Array Nat)
    (hi : InverseTable n inv) (encode : K → Nat) (decode : Nat → K)
    (hcode : ∀ a, decode (encode a) = a)
    (hchi : ∀ r : Fin n, chi[r.val]! = encode (C.value r.val))
    (hf : FiniteModule.FiniteRelations C (transversal n hn) (coordinateValue decode phi))
    (fuel : Nat) (A : Mat3Z) (x : K) (he : evaluateCertificate (n := n) decode inv chi phi fuel A = some x) :
    x = (dualOfCoordinates C (transversal n hn) B _ hf).apply (Coinvariants.ofCycle (modularSymbol A)) := by
  unfold evaluateCertificate at he
  cases hr : reduceChecked fuel A with
  | none => simp [hr] at he
  | some r =>
    rw [hr, Option.map_some, Option.some.injEq] at he
    exact he.symm.trans (r.scalarValue_correct C _ _ (certificateLeaf_correct C hn B inv chi phi hi
      encode decode hcode hchi hf))

/-- The recorded scalar evaluations recover the actual dual Hecke value
when indexed by a complete list of representatives of the double coset. -/
theorem certificate_hecke_value (B : Presentation K) (inv chi phi : Array Nat)
    (hi : InverseTable n inv) (encode : K → Nat) (decode : Nat → K)
    (hcode : ∀ a, decode (encode a) = a)
    (hchi : ∀ r : Fin n, chi[r.val]! = encode (C.value r.val))
    (hf : FiniteModule.FiniteRelations C (transversal n hn) (coordinateValue decode phi))
    {D : LevelMatrix n} (R : Representatives D) (A : Frame) (fuel : Nat)
    (value : LevelMatrix n → K)
    (he : ∀ X ∈ R.entries, evaluateCertificate (n := n) decode inv chi phi fuel (X.val.mul A.val) = some (value X)) :
    (dualHecke C R (dualOfCoordinates C (transversal n hn) B _ hf)).apply (geometric C A) =
      sumOver (fun X => C.weight X * value X) R.entries := by
  let F := dualOfCoordinates C (transversal n hn) B (coordinateValue decode phi) hf
  change F.apply (hecke C R (Coinvariants.ofCycle (modularSymbol A.val))) = _
  have hs := hecke_symbol C R A.val 1
  rw [Coinvariants.scale_one] at hs
  rw [hs, sumOver_hom F.apply F.zero F.add]
  apply sumOver_congr
  intro X hX
  rw [F.scale, Semiring.mul_one]
  change C.weight X * F.apply (Coinvariants.ofCycle (modularSymbol (X.val.mul A.val))) = _
  rw [← evaluateCertificate_correct C hn B inv chi phi hi encode decode hcode hchi hf _ _ _ (he X hX)]

#print axioms evaluateCertificate_correct
#print axioms certificate_hecke_value

end
end U3Galois.Bykovskii
