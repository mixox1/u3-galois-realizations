import U3Galois.Level223
import U3Galois.CertificateLevel223

/-! Transport the verified coordinate solution and the stored covector at
level 223 to the actual geometric coinvariants. -/
namespace U3Galois.Bykovskii
open Lean.Grind GlobalHecke Building HeckeCosets UnitaryDescent
open scoped U3Galois.Bykovskii
noncomputable section

private abbrev S223 := transversal 223 prime223

private theorem signed_member : ∀ (p : Fin 6) (a b c : Bool),
    (signedMatrix p a b c).det = 1 → signedMatrix p a b c ∈ Level223.signedPermutations := by
  decide +kernel

private theorem sign64 (w : SignedPermutation) : (w.sign : Field64) = 1 := by
  have hn : (-1 : Field64) = 1 := by decide +kernel
  change swapSign w.swaps = (1 : Field64)
  induction w.swaps with
  | nil => rfl
  | cons s l ih => simp [swapSign, hn, ih, Semiring.one_mul]

private theorem symbol223 (A : Frame) :
    (Level223.symbol A.val).1 = (S223.index A).code ∧
      (⟨(Level223.symbol A.val).2⟩ : Field64) = weight character223 S223 A := by
  have he := cosetAndChi223 A
  constructor
  · exact congrArg Prod.fst he
  · change decode64 (cosetAndChi 223 (buildInvN 223) chi_N223 A.val).2 = _
    rw [he]
    exact decode_encode64 _

private def pointValue (v : Level223.Dual) (i : Point 223) : Field64 := ⟨v.val i.code⟩

private theorem symbolValue (v : Level223.Dual) (A : Frame) :
    weight character223 S223 A * pointValue v (S223.index A) =
      (⟨SparseElimination.mul (Level223.symbol A.val).2 (v.val (Level223.symbol A.val).1)⟩ : Field64) := by
  obtain ⟨hi, hc⟩ := symbol223 A
  change weight character223 S223 A * (⟨v.val (S223.index A).code⟩ : Field64) = _
  rw [← hc, ← hi, SparseElimination.mul_eq]
  rfl

private theorem point_relations (v : Level223.Dual) :
    FiniteModule.FiniteRelations character223 S223 (pointValue v) where
  signed i w := by
    change weight character223 S223 (i.lift.mul w.frame) *
      pointValue v (S223.index (i.lift.mul w.frame)) = w.sign * pointValue v i
    rw [symbolValue, sign64, Semiring.one_mul]
    exact congrArg Encoded.mk (Level223.signed_at_point v i w.frame.val
      (signed_member w.permutation w.negative0 w.negative1 w.negative2 w.determinant))
  three i := by
    change pointValue v i + (weight character223 S223 (i.lift.mul rotation) *
      pointValue v (S223.index (i.lift.mul rotation)) +
      weight character223 S223 ((i.lift.mul rotation).mul rotation) *
      pointValue v (S223.index ((i.lift.mul rotation).mul rotation))) = 0
    rw [symbolValue, symbolValue]
    change pointValue v i +
      ((⟨SparseElimination.mul (Level223.symbol (i.lift.val.mul symbolRotation)).2
        (v.val (Level223.symbol (i.lift.val.mul symbolRotation)).1)⟩ : Field64) +
       ⟨SparseElimination.mul (Level223.symbol ((i.lift.val.mul symbolRotation).mul symbolRotation)).2
        (v.val (Level223.symbol ((i.lift.val.mul symbolRotation).mul symbolRotation)).1)⟩) = 0
    rw [Mat3Z.mul_assoc i.lift.val]
    exact congrArg Encoded.mk (Level223.three_at_point v i)

/-- Every solution of the verified level-223 presentation gives a
functional on the building coinvariants, with the exact finite values. -/
def geometricDual223 (B : Presentation Field64) (v : Level223.Dual) : Dual character223 :=
  dualOfCoordinates character223 S223 B (pointValue v) (point_relations v)

theorem geometricDual223_value (B : Presentation Field64) (v : Level223.Dual) (i : Point 223) :
    (geometricDual223 B v).apply (geometric character223 i.lift) = (⟨v.val i.code⟩ : Field64) :=
  dualOfCoordinates_generator character223 S223 B _ (point_relations v) i

private def rawValues (F : Dual character223) (i : Nat) : F64 :=
  if hi : i < Level223.cosetCount then
    (F.apply (geometric character223 (Point.ofCode (by decide) ⟨i,hi⟩).lift)).code
  else 0

private theorem raw_point (F : Dual character223) (p : Point 223) :
    rawValues F p.code = (F.apply (geometric character223 p.lift)).code := by
  unfold rawValues
  rw [dite_eq_left (show p.code < Level223.cosetCount from p.code_bound), Point.ofCode_code]

private theorem raw_symbol (F : Dual character223) (A : Frame) :
    (⟨SparseElimination.mul (Level223.symbol A.val).2
      (rawValues F (Level223.symbol A.val).1)⟩ : Field64) = F.apply (geometric character223 A) := by
  obtain ⟨hi,hc⟩ := symbol223 A
  rw [hi, raw_point, SparseElimination.mul_eq, geometric_normal character223 S223 A, F.scale, ← hc]
  rfl

private theorem signed_description (M : Mat3Z) (hM : M ∈ Level223.signedPermutations) :
    ∃ w : SignedPermutation, w.frame.val = M := by
  have hc : Level223.signedPermutations.all (fun A => decide
      (∃ (p : Fin 6) (a b c : Bool), signedMatrix p a b c = A ∧ A.det = 1)) = true := by
    decide +kernel
  obtain ⟨p,a,b,c,he,hd⟩ := _root_.of_decide_eq_true (List.all_eq_true.mp hc M hM)
  exact ⟨⟨p,a,b,c,he.symm ▸ hd⟩,he⟩

/-- Restrict an actual geometric covector to the full finite presentation. -/
def restrictDual223 (F : Dual character223) : Level223.Dual := ⟨rawValues F, by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hh : ¬ i < Level223.cosetCount := by omega
    simp [rawValues, hh, SparseElimination.zero]
  · intro i M hM
    let p : Point 223 := Point.ofCode (by decide) i
    have hp : p.code = i.val := Point.code_ofCode (by decide) i
    rw [← hp]
    simp only [Level223.signedRelation, Level223.lift_code, SparseElimination.eval_insert,
      SparseElimination.eval, SparseElimination.one_mul, SparseElimination.add_zero]
    obtain ⟨w, hw⟩ := signed_description M hM
    rw [← hw]
    have hs := (integral_symbol_relations (K := Field64)).signed p.lift w
    rw [sign64, Steinberg.scale_one] at hs
    have hs' : geometric character223 (p.lift.mul w.frame) = geometric character223 p.lift :=
      congrArg Coinvariants.ofCycle hs
    have he : (⟨rawValues F p.code⟩ : Field64) +
        ⟨SparseElimination.mul (Level223.symbol (p.lift.mul w.frame).val).2
          (rawValues F (Level223.symbol (p.lift.mul w.frame).val).1)⟩ = 0 := by
      rw [raw_point, raw_symbol, hs']
      exact congrArg Encoded.mk (SparseElimination.add_self (F.apply (geometric character223 p.lift)).code)
    exact congrArg Encoded.code he
  · intro i
    let p : Point 223 := Point.ofCode (by decide) i
    have hp : p.code = i.val := Point.code_ofCode (by decide) i
    rw [← hp]
    simp only [Level223.threeTerm, Level223.lift_code, SparseElimination.eval_insert,
      SparseElimination.eval, SparseElimination.one_mul, SparseElimination.add_zero]
    let A := p.lift.mul rotation
    let B := A.mul rotation
    have h₃ : p.lift.val.mul (symbolRotation.mul symbolRotation) = B.val :=
      (Mat3Z.mul_assoc _ _ _).symm
    let e := fun X : Mat3Z => SparseElimination.mul (Level223.symbol X).2 (rawValues F (Level223.symbol X).1)
    change f64Add (rawValues F p.code) (f64Add (e A.val)
      (e (p.lift.val.mul (symbolRotation.mul symbolRotation)))) = SparseElimination.zero
    rw [h₃]
    have he : (⟨rawValues F p.code⟩ : Field64) +
        (⟨SparseElimination.mul (Level223.symbol A.val).2 (rawValues F (Level223.symbol A.val).1)⟩ +
         ⟨SparseElimination.mul (Level223.symbol B.val).2 (rawValues F (Level223.symbol B.val).1)⟩) = 0 := by
      rw [raw_point, raw_symbol, raw_symbol]
      have h := congrArg (fun t => F.apply (Coinvariants.ofCycle t))
        ((integral_symbol_relations (K := Field64)).three p.lift)
      change F.apply (Coinvariants.ofCycle _) = F.apply 0 at h
      rw [Coinvariants.of_add, Coinvariants.of_add, F.add, F.add, F.zero] at h
      exact h
    exact congrArg Encoded.code he⟩

private theorem covector_ext (F G : Dual character223) (h : ∀ x, F.apply x = G.apply x) : F = G := by
  cases F
  cases G
  cases funext h
  rfl

theorem geometricDual223_inverse (B : Presentation Field64) :
    Function.LeftInverse restrictDual223 (geometricDual223 B) ∧
      Function.RightInverse restrictDual223 (geometricDual223 B) := by
  constructor
  · intro v
    apply Subtype.ext
    funext j
    by_cases hj : j < Level223.cosetCount
    · let p : Point 223 := Point.ofCode (by decide) ⟨j,hj⟩
      have hp : p.code = j := Point.code_ofCode (by decide) ⟨j,hj⟩
      change rawValues (geometricDual223 B v) j = v.val j
      rw [← hp, raw_point, geometricDual223_value]
    · change rawValues (geometricDual223 B v) j = v.val j
      rw [rawValues, dite_eq_right hj]
      exact (v.property.1 j (by omega)).symm
  · intro F
    let G := geometricDual223 B (restrictDual223 F)
    let T := toGeometry character223 S223
    have he (v : Coinvariants character223) : G.apply v = F.apply v := by
      have hf := FiniteModule.ext_on_generators character223 S223 (G.comp T) (F.comp T) (by
        intro i
        change G.apply (geometric character223 i.lift) = F.apply (geometric character223 i.lift)
        rw [show G.apply (geometric character223 i.lift) =
          (⟨rawValues F i.code⟩ : Field64) from geometricDual223_value B _ i, raw_point])
        ((fromGeometry character223 S223 B).apply v)
      change G.apply (T.apply ((fromGeometry character223 S223 B).apply v)) =
        F.apply (T.apply ((fromGeometry character223 S223 B).apply v)) at hf
      rw [(finite_presentation character223 S223 B).2 v] at hf
      exact hf
    exact covector_ext G F he

def phiCoordinates223 (j : Fin 41) : F64 := (decode64 phi_u3_8_N223_c1[j.val]!).code

def restrictCoordinates223 (F : Dual character223) : Level223.Coordinates :=
  Level223.restrict (restrictDual223 F)

def liftCoordinates223 (B : Presentation Field64) (v : Level223.Coordinates) : Dual character223 :=
  geometricDual223 B (Level223.reconstruct v)

theorem geometric_coordinates223 (B : Presentation Field64) :
    Function.LeftInverse (liftCoordinates223 B) restrictCoordinates223 ∧
      Function.RightInverse (liftCoordinates223 B) restrictCoordinates223 := by
  constructor
  · intro F
    unfold liftCoordinates223 restrictCoordinates223
    rw [Level223.reconstruct_restrict]
    exact (geometricDual223_inverse B).2 F
  · intro v
    unfold liftCoordinates223 restrictCoordinates223
    rw [(geometricDual223_inverse B).1]
    exact Level223.restrict_reconstruct v

def phi223 (B : Presentation Field64) : Dual character223 :=
  liftCoordinates223 B phiCoordinates223

def coordinateLeaf223 (x : Level223.Coordinates) (A : Frame) : Field64 :=
  let r := Level223.symbol A.val
  ⟨SparseElimination.mul r.2 ((Level223.reconstruct x).val r.1)⟩

def phiLeaf223 := coordinateLeaf223 phiCoordinates223

theorem coordinate_reduction223 (B : Presentation Field64) (x : Level223.Coordinates)
    (A : Mat3Z) (r : Reduction A) :
    r.scalarValue (coordinateLeaf223 x) =
      (liftCoordinates223 B x).apply (Coinvariants.ofCycle (modularSymbol A)) := by
  apply r.scalarValue_correct character223 (liftCoordinates223 B x) (coordinateLeaf223 x)
  intro U
  let v := Level223.reconstruct x
  change (⟨SparseElimination.mul (Level223.symbol U.val).2 (v.val (Level223.symbol U.val).1)⟩ : Field64) = _
  rw [← symbolValue v U, geometric_normal character223 S223 U, (liftCoordinates223 B x).scale]
  change _ = _ • (geometricDual223 B v).apply (geometric character223 (S223.index U).lift)
  rw [geometricDual223_value]
  rfl

theorem phi223_reduction (B : Presentation Field64) (A : Mat3Z) (r : Reduction A) :
    r.scalarValue phiLeaf223 = (phi223 B).apply (Coinvariants.ofCycle (modularSymbol A)) :=
  coordinate_reduction223 B phiCoordinates223 A r

theorem phi223_intertwining (B : Presentation Field64) (p : GoodIndex 223) :
    dualTau character223 (by decide) (dualT1 character223 (by decide) p (phi223 B)) =
      dualScale character223 (character223.value p.value)
        (dualT2 character223 (by decide) p (dualTau character223 (by decide) (phi223 B))) :=
  dual_intertwining character223 (by decide) p (phi223 B)

theorem phi223_hecke (B : Presentation Field64) {D : LevelMatrix 223} (R : Representatives D)
    (A : Frame) (r : ∀ X : LevelMatrix 223, Reduction (X.val.mul A.val)) :
    (dualHecke character223 R (phi223 B)).apply (geometric character223 A) =
      sumOver (fun X => character223.weight X * (r X).scalarValue phiLeaf223) R.entries := by
  let F := phi223 B
  change F.apply (hecke character223 R (Coinvariants.ofCycle (modularSymbol A.val))) = _
  have hs := hecke_symbol character223 R A.val 1
  rw [Coinvariants.scale_one] at hs
  rw [hs, sumOver_hom F.apply F.zero F.add]
  apply sumOver_congr
  intro X _
  rw [F.scale, Semiring.mul_one, phi223_reduction B _ (r X)]
  rfl

private def nonzeroIndex : Fin 41 := 19

set_option maxHeartbeats 0 in
private theorem phi_basis_index : Level223.basisIds[nonzeroIndex.val]! < Level223.cosetCount :=
  by decide +kernel

set_option maxHeartbeats 0 in
private theorem phi_basis_value : (phiCoordinates223 nonzeroIndex : F64) ≠ (0 : F64) :=
  by decide +kernel

theorem phi223_nonzero (B : Presentation Field64) : ∃ x, (phi223 B).apply x ≠ 0 := by
  let i : Fin Level223.cosetCount := ⟨Level223.basisIds[nonzeroIndex.val]!, phi_basis_index⟩
  let p : Point 223 := Point.ofCode (by decide) i
  refine ⟨geometric character223 p.lift, ?_⟩
  unfold phi223 liftCoordinates223
  rw [geometricDual223_value]
  have hp : p.code = i.val := Point.code_ofCode (by decide) i
  rw [hp]
  have he := congrFun (Level223.restrict_reconstruct phiCoordinates223) nonzeroIndex
  change (Level223.reconstruct phiCoordinates223).val i.val = phiCoordinates223 nonzeroIndex at he
  rw [he]
  exact fun hz => phi_basis_value (congrArg Encoded.code hz)

#print axioms geometricDual223_value
#print axioms geometricDual223_inverse
#print axioms geometric_coordinates223
#print axioms phi223_nonzero
#print axioms phi223_reduction
#print axioms phi223_intertwining
#print axioms phi223_hecke

end
end U3Galois.Bykovskii
