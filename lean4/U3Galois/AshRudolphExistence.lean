import U3Galois.AshRudolph

/-! Determinant descent for the Ash–Rudolph subdivision. -/
namespace U3Galois.Bykovskii
open Lean.Grind Building

private def divided (v : Vec) (d : Int) : Vec := ⟨v.x/d, v.y/d, v.z/d⟩
private def remainder (v : Vec) (d : Int) : Vec := ⟨v.x%d, v.y%d, v.z%d⟩
private def divides (d : Int) (v : Vec) : Prop := d ∣ v.x ∧ d ∣ v.y ∧ d ∣ v.z

private theorem divided_eq (v : Vec) (d : Int) (h : divides d v) :
    (divided v d).scale d = v := by
  obtain ⟨hx, hy, hz⟩ := h
  cases v
  simp only [divided, Vec.scale, Vec.mk.injEq]
  constructor
  · rw [Int.mul_comm, Int.ediv_mul_cancel hx]
  constructor
  · rw [Int.mul_comm, Int.ediv_mul_cancel hy]
  · rw [Int.mul_comm, Int.ediv_mul_cancel hz]

private theorem adj_column (A : Mat3Z) (hd : 1 < A.det) :
    ∃ u e : Vec, apply A u = e.scale A.det ∧ ¬ divides A.det u := by
  let M := A.cof.transpose
  let d := A.det
  have he : A.mul M = Mat3Z.smul d Mat3Z.id := Mat3Z.mul_adj _
  by_cases h0 : divides d (column0 M)
  · by_cases h1 : divides d (column1 M)
    · by_cases h2 : divides d (column2 M)
      · let Q := columnMatrix (divided (column0 M) d) (divided (column1 M) d) (divided (column2 M) d)
        have hq : Mat3Z.smul d Q = M := by
          have h : Mat3Z.smul d Q = columnMatrix ((divided (column0 M) d).scale d)
              ((divided (column1 M) d).scale d) ((divided (column2 M) d).scale d) := rfl
          rw [h, divided_eq _ _ h0, divided_eq _ _ h1, divided_eq _ _ h2, columnMatrix_eq]
        have hA : A.mul Q = Mat3Z.id := by
          apply Mat3Z.smul_injective (c := d) (by dsimp [d]; omega)
          rw [← Mat3Z.mul_smul, hq, he]
        have hn := congrArg Mat3Z.det hA
        rw [Mat3Z.det_mul] at hn
        have hdiv : A.det ∣ 1 := ⟨Q.det, hn.symm⟩
        have := Int.le_of_dvd (by decide : (0 : Int) < 1) hdiv
        omega
      · exact ⟨column2 M, ⟨0,0,1⟩, by
          have h := congrArg column2 he
          simpa [apply, column2, Mat3Z.mul, Mat3Z.smul, Mat3Z.id, Vec.scale] using h, h2⟩
    · exact ⟨column1 M, ⟨0,1,0⟩, by
        have h := congrArg column1 he
        simpa [apply, column1, Mat3Z.mul, Mat3Z.smul, Mat3Z.id, Vec.scale] using h, h1⟩
  · exact ⟨column0 M, ⟨1,0,0⟩, by
      have h := congrArg column0 he
      simpa [apply, column0, Mat3Z.mul, Mat3Z.smul, Mat3Z.id, Vec.scale] using h, h0⟩

private def difference (a b : Vec) : Vec := ⟨a.x-b.x, a.y-b.y, a.z-b.z⟩

private theorem residue_column (A : Mat3Z) (hd : 1 < A.det) :
    ∃ (c : Vec) (w : RayRep), apply A c = w.val.scale A.det ∧
      (0 ≤ c.x ∧ c.x < A.det) ∧ (0 ≤ c.y ∧ c.y < A.det) ∧ (0 ≤ c.z ∧ c.z < A.det) := by
  obtain ⟨u, e, he, hu⟩ := adj_column A hd
  let d := A.det
  let c := remainder u d
  let v := difference e (apply A (divided u d))
  have rel (a : Int) : a % d = a-d*(a/d) := by
    have := Int.emod_add_mul_ediv a d
    omega
  have hc : c = difference u ((divided u d).scale d) := by
    simp only [c, remainder, difference, divided, Vec.scale, rel]
  have distribute (x y : Vec) : apply A (difference x y) = difference (apply A x) (apply A y) := by
    simp only [apply, difference]
    congr 1 <;> grind
  have heq : apply A c = v.scale d := by
    rw [hc, distribute, apply_scale, he]
    simp only [v, difference, Vec.scale]
    congr 1 <;> grind
  have hcn : c ≠ Vec.zero := by
    intro hz
    apply hu
    exact ⟨Int.dvd_iff_emod_eq_zero.mpr (congrArg Vec.x hz),
      Int.dvd_iff_emod_eq_zero.mpr (congrArg Vec.y hz), Int.dvd_iff_emod_eq_zero.mpr (congrArg Vec.z hz)⟩
  have hv : v ≠ Vec.zero := by
    intro hz
    apply apply_ne_zero A (by omega) hcn
    rw [heq, hz]
    simp [Vec.zero, Vec.scale]
  have hr (a : Int) : 0 ≤ a % d ∧ a % d < A.det :=
    ⟨Int.emod_nonneg _ (by dsimp [d]; omega), Int.emod_lt_of_pos _ (by dsimp [d]; omega)⟩
  exact ⟨c, ⟨v, hv⟩, heq, hr u.x, hr u.y, hr u.z⟩

private theorem replacement_determinants (A : Mat3Z) (hd : A.det ≠ 0) (c w : Vec)
    (he : apply A c = w.scale A.det) :
    (columnMatrix w (column1 A) (column2 A)).det = c.x ∧
    (columnMatrix (column0 A) w (column2 A)).det = c.y ∧
    (columnMatrix (column0 A) (column1 A) w).det = c.z := by
  have h0 (u : Vec) : (columnMatrix (apply A u) (column1 A) (column2 A)).det = u.x * A.det := by
    simp only [columnMatrix, Mat3Z.det, column1, column2, apply]
    grind
  have h1 (u : Vec) : (columnMatrix (column0 A) (apply A u) (column2 A)).det = u.y * A.det := by
    simp only [columnMatrix, Mat3Z.det, column0, column2, apply]
    grind
  have h2 (u : Vec) : (columnMatrix (column0 A) (column1 A) (apply A u)).det = u.z * A.det := by
    simp only [columnMatrix, Mat3Z.det, column0, column1, apply]
    grind
  have s0 (v : Vec) (d : Int) : (columnMatrix (v.scale d) (column1 A) (column2 A)).det =
      (columnMatrix v (column1 A) (column2 A)).det * d := by
    simp only [columnMatrix, Mat3Z.det, column1, column2, Vec.scale]
    grind
  have s1 (v : Vec) (d : Int) : (columnMatrix (column0 A) (v.scale d) (column2 A)).det =
      (columnMatrix (column0 A) v (column2 A)).det * d := by
    simp only [columnMatrix, Mat3Z.det, column0, column2, Vec.scale]
    grind
  have s2 (v : Vec) (d : Int) : (columnMatrix (column0 A) (column1 A) (v.scale d)).det =
      (columnMatrix (column0 A) (column1 A) v).det * d := by
    simp only [columnMatrix, Mat3Z.det, column0, column1, Vec.scale]
    grind
  refine ⟨Int.eq_of_mul_eq_mul_right hd ?_, Int.eq_of_mul_eq_mul_right hd ?_,
    Int.eq_of_mul_eq_mul_right hd ?_⟩
  · rw [← s0, ← he, h0]
  · rw [← s1, ← he, h1]
  · rw [← s2, ← he, h2]

private theorem reduce_positive (A : Mat3Z) (hd : 0 < A.det)
    (recur : ∀ B : Mat3Z, B.det.natAbs < A.det.natAbs → Nonempty (Reduction B)) :
    Nonempty (Reduction A) := by
  by_cases h : A.det = 1
  · exact ⟨.integral ⟨A,h⟩⟩
  obtain ⟨c, w, he, h₀, h₁, h₂⟩ := residue_column A (by omega)
  have hn : A.det ≠ 0 := by omega
  obtain ⟨ed₀, ed₁, ed₂⟩ := replacement_determinants A hn c w.val he
  let a : RayRep := ⟨column0 A, by
    simpa [column0, apply] using apply_ne_zero A hn (v := ⟨1,0,0⟩) (by simp [Vec.zero])⟩
  let b : RayRep := ⟨column1 A, by
    simpa [column1, apply] using apply_ne_zero A hn (v := ⟨0,1,0⟩) (by simp [Vec.zero])⟩
  let z : RayRep := ⟨column2 A, by
    simpa [column2, apply] using apply_ne_zero A hn (v := ⟨0,0,1⟩) (by simp [Vec.zero])⟩
  obtain ⟨r₀⟩ := recur (columnMatrix w.val b.val z.val) (by
    change (columnMatrix _ (column1 A) (column2 A)).det.natAbs < _
    rw [ed₀]
    exact Int.natAbs_lt_natAbs_of_nonneg_of_lt h₀.1 h₀.2)
  obtain ⟨r₁⟩ := recur (columnMatrix a.val w.val z.val) (by
    change (columnMatrix (column0 A) _ (column2 A)).det.natAbs < _
    rw [ed₁]
    exact Int.natAbs_lt_natAbs_of_nonneg_of_lt h₁.1 h₁.2)
  obtain ⟨r₂⟩ := recur (columnMatrix a.val b.val w.val) (by
    change (columnMatrix (column0 A) (column1 A) _).det.natAbs < _
    rw [ed₂]
    exact Int.natAbs_lt_natAbs_of_nonneg_of_lt h₂.1 h₂.2)
  have hr : Reduction (columnMatrix a.val b.val z.val) := .subdivide a b z w r₀ r₁ r₂
  change Reduction (columnMatrix (column0 A) (column1 A) (column2 A)) at hr
  rw [columnMatrix_eq] at hr
  exact ⟨hr⟩

/-- The determinant decreases at every subdivision. No fuel bound is assumed. -/
theorem reduction_exists (A : Mat3Z) : Nonempty (Reduction A) := by
  have h (n : Nat) : ∀ B : Mat3Z, B.det.natAbs = n → Nonempty (Reduction B) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro B hB
      by_cases hz : B.det = 0
      · exact ⟨.singular B hz⟩
      by_cases hp : 0 < B.det
      · exact reduce_positive B hp (fun D hD => ih _ (hB ▸ hD) D rfl)
      · let D := B.mul AdjacentSwap.firstPair.matrix
        have hd : D.det = - B.det := by
          change (B.mul AdjacentSwap.firstPair.matrix).det = _
          rw [Mat3Z.det_mul, show AdjacentSwap.firstPair.matrix.det = -1 by decide]
          omega
        have hd' : D.det.natAbs = n := by rw [hd, Int.natAbs_neg, hB]
        obtain ⟨r⟩ := reduce_positive D (by omega)
          (fun E hE => ih _ (hd' ▸ hE) E rfl)
        exact ⟨.swap B r⟩
  exact h A.det.natAbs A rfl

private def nonzeroVector (v : Vec) : Option {w : RayRep // w.val = v} :=
  if h : v.x = 0 ∧ v.y = 0 ∧ v.z = 0 then none
  else some ⟨⟨v, by intro e; apply h; rw [e]; exact ⟨rfl, rfl, rfl⟩⟩, rfl⟩

private def replacement (A : Mat3Z) : Option RayRep :=
  let U := A.cof.transpose
  let tryColumn (u : Vec) := (nonzeroVector (divided (apply A (remainder u A.det)) A.det)).map Subtype.val
  (tryColumn (column0 U)).orElse (fun _ =>
    (tryColumn (column1 U)).orElse (fun _ => tryColumn (column2 U)))

/-- An executable generator of reduction witnesses. Failure is explicit.
Every successful result has a typed trace accepted by `Reduction.sound`. -/
def reduceChecked : (fuel : Nat) → (A : Mat3Z) → Option (Reduction A)
  | 0, _ => none
  | fuel+1, A =>
    if h : A.det = 0 then some (.singular A h)
    else if A.det < 0 then (reduceChecked fuel (A.mul AdjacentSwap.firstPair.matrix)).map (.swap A)
    else if h : A.det = 1 then some (.integral ⟨A, h⟩)
    else do
      let a ← nonzeroVector (column0 A)
      let b ← nonzeroVector (column1 A)
      let c ← nonzeroVector (column2 A)
      let w ← replacement A
      have eq : columnMatrix a.val.val b.val.val c.val.val = A := by
        rw [a.property, b.property, c.property, columnMatrix_eq]
      let r₀ ← reduceChecked fuel (columnMatrix w.val b.val.val c.val.val)
      let r₁ ← reduceChecked fuel (columnMatrix a.val.val w.val c.val.val)
      let r₂ ← reduceChecked fuel (columnMatrix a.val.val b.val.val w.val)
      return eq ▸ Reduction.subdivide a.val b.val c.val w r₀ r₁ r₂

#print axioms reduction_exists

end U3Galois.Bykovskii
