import U3Galois.HeckeAtThree
import U3Galois.CoordinateRank
import U3Galois.Level223Geometry

/-! Replay both stored matrices using the checked reduction and the complete
double-coset lists. The replay is on all 41 coordinate covectors. -/
namespace U3Galois.Bykovskii
open Lean.Grind GlobalHecke Building HeckeCosets UnitaryDescent HeckeAtThree
open scoped U3Galois.Bykovskii

private theorem basis_bound : ∀ i : Fin 41, Level223.basisIds[i.val]! < Level223.cosetCount := by
  decide +kernel

def basisPoint223 (i : Fin 41) : Point 223 :=
  Point.ofCode (by decide) ⟨Level223.basisIds[i.val]!,basis_bound i⟩

private theorem point_code (i : Fin 41) : (basisPoint223 i).code = Level223.basisIds[i.val]! :=
  Point.code_ofCode (by decide) _

noncomputable def basisVector223 (i : Fin 41) : Coinvariants character223 :=
  geometric character223 (basisPoint223 i).lift

theorem coordinate_at_basis223 (B : Presentation Field64) (F : Dual character223) (i : Fin 41) :
    F.apply (basisVector223 i) = (⟨restrictCoordinates223 F i⟩ : Field64) := by
  have he := geometricDual223_value B (restrictDual223 F) (basisPoint223 i)
  rw [(geometricDual223_inverse B).2 F, point_code] at he
  exact he

def deltaCoordinate223 (i : Fin 41) : Level223.Coordinates := fun j => if i = j then 1 else 0

noncomputable def deltaDual223 (B : Presentation Field64) (i : Fin 41) : Dual character223 :=
  liftCoordinates223 B (deltaCoordinate223 i)

private theorem delta_at_basis (B : Presentation Field64) (i j : Fin 41) :
    (deltaDual223 B i).apply (basisVector223 j) = if i = j then 1 else 0 := by
  rw [coordinate_at_basis223 B]
  unfold deltaDual223
  rw [(geometric_coordinates223 B).2]
  by_cases h : i = j <;> simp [deltaCoordinate223, h] <;> rfl

noncomputable section

private def linearExpansion (B : Presentation Field64) (c : Fin 41 → Field64) : Dual character223 where
  apply v := sumOver (fun i => c i * (deltaDual223 B i).apply v) (List.finRange 41)
  zero := by
    simp only [Linear.zero, Semiring.mul_zero]
    induction List.finRange 41 with
    | nil => rfl
    | cons a l ih => simp only [sumOver, ih, Semiring.add_zero]
  add v w := by simp only [Linear.add, Semiring.left_distrib, sumOver_add]
  scale a v := by
    simp only [Linear.scale]
    change sumOver (fun i => c i * (a * (deltaDual223 B i).apply v)) _ =
      a * sumOver (fun i => c i * (deltaDual223 B i).apply v) _
    rw [sumOver_hom (a * ·) (Semiring.mul_zero _) (Semiring.left_distrib _)]
    apply sumOver_congr
    intro i _
    grind

theorem coordinate_expansion223 (B : Presentation Field64) (F : Dual character223) (v : Coinvariants character223) :
    F.apply v = sumOver (fun i => (⟨restrictCoordinates223 F i⟩ : Field64) *
      (deltaDual223 B i).apply v) (List.finRange 41) := by
  let c : Fin 41 → Field64 := fun i => ⟨restrictCoordinates223 F i⟩
  let G := linearExpansion B c
  have eq_coords : restrictCoordinates223 F = restrictCoordinates223 G := by
    funext j
    have e : G.apply (basisVector223 j) = c j := by
      change sumOver (fun i => c i * (deltaDual223 B i).apply (basisVector223 j)) _ = c j
      simp only [delta_at_basis]
      calc
        _ = sumOver (fun i => if i = j then c i else 0) (List.finRange 41) := by
          apply sumOver_congr
          intro i _
          by_cases h : i = j <;> simp [h, Semiring.mul_one, Semiring.mul_zero]
        _ = _ := sum_at_index c j _ (List.nodup_finRange _) (List.mem_finRange _)
    rw [coordinate_at_basis223 B] at e
    exact (congrArg Encoded.code e).symm
  have eq : F = G := (geometric_coordinates223 B).1.injective eq_coords
  exact congrArg (fun F' : Dual character223 => F'.apply v) eq

end

def replaySum223 (x : Level223.Coordinates) (A : Mat3Z) :
    List (LevelMatrix 223) → Option Field64
  | [] => some 0
  | X :: xs => do
    let r ← reduceChecked 12 (X.val.mul A)
    let rest ← replaySum223 x A xs
    return character223.weight X * r.scalarValue (coordinateLeaf223 x) + rest

def replayEntry223 (reps : List (LevelMatrix 223)) (i j : Fin 41) : Option Field64 :=
  replaySum223 (deltaCoordinate223 i) (basisPoint223 j).lift.val reps

noncomputable section

private theorem replaySum_val (B : Presentation Field64) (x : Level223.Coordinates) (A : Mat3Z)
    (rs : List (LevelMatrix 223)) (v : Field64) (e : replaySum223 x A rs = some v) :
    v = sumOver (fun X => character223.weight X * (liftCoordinates223 B x).apply
      (Coinvariants.ofCycle (modularSymbol (X.val.mul A)))) rs := by
  induction rs generalizing v with
  | nil => exact (Option.some.inj e).symm
  | cons X rs ih =>
    cases er : reduceChecked 12 (X.val.mul A) with
    | none => simp [replaySum223, er] at e
    | some r =>
      cases et : replaySum223 x A rs with
      | none => simp [replaySum223, er, et] at e
      | some y =>
        have hs : character223.weight X * r.scalarValue (coordinateLeaf223 x) + y = v := by
          simpa [replaySum223, er, et] using e
        rw [← hs, sumOver, coordinate_reduction223 B x, ih y et]

theorem replayEntry_geometric223 (B : Presentation Field64) {D : LevelMatrix 223}
    (R : Representatives D) (i j : Fin 41) (v : Field64) (e : replayEntry223 R.entries i j = some v) :
    (dualHecke character223 R (deltaDual223 B i)).apply (basisVector223 j) = v := by
  let F := deltaDual223 B i
  change F.apply (hecke character223 R (Coinvariants.ofCycle (modularSymbol (basisPoint223 j).lift.val))) = v
  have he := hecke_symbol character223 R (basisPoint223 j).lift.val 1
  rw [Coinvariants.scale_one] at he
  rw [he, sumOver_hom F.apply F.zero F.add]
  rw [replaySum_val B _ _ _ _ e]
  apply sumOver_congr
  intro X _
  rw [F.scale, Semiring.mul_one]
  rfl

theorem matrix_action_of_replay223 (B : Presentation Field64) {D : LevelMatrix 223}
    (R : Representatives D) (M : Array (Array Nat))
    (ok : ∀ i j : Fin 41, replayEntry223 R.entries i j = some (decode64 M[i.val]![j.val]!))
    (F : Dual character223) (j : Fin 41) :
    (⟨restrictCoordinates223 (dualHecke character223 R F) j⟩ : Field64) =
      sumOver (fun i : Fin 41 => (⟨restrictCoordinates223 F i⟩ : Field64) *
        decode64 M[i.val]![j.val]!) (List.finRange 41) := by
  rw [← coordinate_at_basis223 B]
  change F.apply (hecke character223 R (basisVector223 j)) = _
  rw [coordinate_expansion223 B F]
  apply sumOver_congr
  intro i _
  exact congrArg ((⟨restrictCoordinates223 F i⟩ : Field64) * ·)
    (replayEntry_geometric223 B R i j _ (ok i j))

set_option maxHeartbeats 0 in
theorem first_at3_replay : ∀ i j : Fin 41,
    replayEntry223 firstAt3.entries i j = some (decode64 T3_N223[i.val]![j.val]!) := by
  native_decide

set_option maxHeartbeats 0 in
theorem second_at3_replay : ∀ i j : Fin 41,
    replayEntry223 secondAt3.entries i j = some (decode64 B3_N223[i.val]![j.val]!) := by
  native_decide

#print axioms matrix_action_of_replay223
#print axioms first_at3_replay
#print axioms second_at3_replay

end
end U3Galois.Bykovskii
