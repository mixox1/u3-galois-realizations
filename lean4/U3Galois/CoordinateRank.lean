import U3Galois.DualHeckeBridge

/-! A right inverse of the leading block of T-aI implies that its left
kernel is a line, once a kernel vector has a nonzero last coordinate. -/
namespace U3Galois.Bykovskii
open Lean.Grind
open scoped U3Galois.Bykovskii

variable {K : Type} [Field K]

theorem sum_at_index {n : Nat}
    (c : Fin n → K) (j : Fin n) (l : List (Fin n)) (nodup : l.Nodup) (mem : j ∈ l) :
    sumOver (fun i => if i = j then c i else 0) l = c j := by
  have zeros (s : List (Fin n)) (h : j ∉ s) :
      sumOver (fun i => if i = j then c i else 0) s = 0 := by
    induction s with
    | nil => rfl
    | cons a t ih =>
      have hn : a ≠ j := by intro e; exact h (e ▸ List.mem_cons_self ..)
      have ht : j ∉ t := fun ht => h (List.mem_cons_of_mem _ ht)
      rw [sumOver, ite_eq_right hn, ih ht, Semiring.add_zero]
  induction l with
  | nil => cases mem
  | cons a t ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nodup
    by_cases h : a = j
    · subst a
      rw [sumOver, ite_eq_left rfl, zeros t hn, Semiring.add_zero]
    · have hmem : j ∈ t := (List.mem_cons.mp mem).resolve_left (Ne.symm h)
      rw [sumOver, ite_eq_right h, ih ht hmem, Semiring.add_comm 0, Semiring.add_zero]

def rowAction {n : Nat} (T : Fin n → Fin n → K) (x : Fin n → K) (j : Fin n) : K :=
  sumOver (fun i => x i * T i j) (List.finRange n)

private theorem sum_zero {I : Type} (l : List I) : sumOver (fun _ => (0 : K)) l = 0 := by
  induction l with
  | nil => rfl
  | cons _ l ih => simp only [sumOver, ih, Semiring.add_zero]

private theorem sum_sub {I : Type} (l : List I) (f g : I → K) :
    sumOver (fun i => f i - g i) l = sumOver f l - sumOver g l := by
  induction l with
  | nil => change 0 = (0 : K) - 0; grind
  | cons i l ih => simp only [sumOver, ih]; grind

private theorem sum_interchange {I J : Type} (l : List I) (m : List J) (f : I → J → K) :
    sumOver (fun j => sumOver (fun i => f i j) l) m =
      sumOver (fun i => sumOver (f i) m) l := by
  induction l with
  | nil => exact sum_zero _
  | cons i l ih => simp only [sumOver, sumOver_add, ih]

private theorem row_assoc {n : Nat} (A B : Fin n → Fin n → K) (x : Fin n → K) (j : Fin n) :
    rowAction B (rowAction A x) j =
      rowAction (fun i k => rowAction B (A i) k) x j := by
  unfold rowAction
  calc
    _ = sumOver (fun k : Fin n => sumOver (fun i : Fin n => x i * A i k * B k j) (List.finRange n))
      (List.finRange n) := by
        apply sumOver_congr
        intro k _
        exact sumOver_hom (· * B k j) (Semiring.zero_mul _) (fun x y => Semiring.right_distrib x y _)
          _ _
    _ = sumOver (fun i : Fin n => sumOver (fun k : Fin n => x i * A i k * B k j) (List.finRange n))
      (List.finRange n) := sum_interchange _ _ _
    _ = _ := by
      apply sumOver_congr
      intro i _
      rw [sumOver_hom (x i * ·) (Semiring.mul_zero _) (Semiring.left_distrib _)]
      apply sumOver_congr
      intro k _
      exact Semiring.mul_assoc _ _ _

/-- The stored determinant witness is used as a right inverse of an actual
block over the coefficient field. The statement concerns every left
eigenvector on the full coordinate space. -/
theorem row_eigenline_of_inverse {n : Nat} (T : Fin (n+1) → Fin (n+1) → K)
    (I : Fin n → Fin n → K) (a : K) (phi : Fin (n+1) → K)
    (phiLast : phi (Fin.last n) ≠ 0) (ephi : ∀ j, rowAction T phi j = a * phi j)
    (inv : ∀ i j : Fin n, rowAction I (fun k =>
      T i.castSucc k.castSucc - (if i = k then a else 0)) j = if i = j then 1 else 0)
    (x : Fin (n+1) → K) (ex : ∀ j, rowAction T x j = a * x j) :
    ∃ r : K, ∀ j, x j = r * phi j := by
  let r := x (Fin.last n) * (phi (Fin.last n))⁻¹
  let w := fun i => x i - r * phi i
  have hr : r * phi (Fin.last n) = x (Fin.last n) := by
    change (x (Fin.last n) * (phi (Fin.last n))⁻¹) * phi (Fin.last n) = _
    rw [Semiring.mul_assoc, Field.inv_mul_cancel phiLast, Semiring.mul_one]
  have hwlast : w (Fin.last n) = 0 := by dsimp [w]; rw [hr]; grind
  have hw (j) : rowAction T w j = a * w j := by
    unfold rowAction w
    calc
      _ = sumOver (fun i => x i * T i j - (r * (phi i * T i j))) (List.finRange (n+1)) := by
        apply sumOver_congr
        intro i _
        grind
      _ = _ := by
        rw [sum_sub, ← sumOver_hom (r * ·) (Semiring.mul_zero _) (Semiring.left_distrib _)]
        have hx := ex j
        have hp := ephi j
        unfold rowAction at hx hp
        rw [hx, hp]
        grind
  let u := fun i : Fin n => w i.castSucc
  let A := fun i j : Fin n => T i.castSucc j.castSucc - (if i = j then a else 0)
  have hz (j : Fin n) : rowAction A u j = 0 := by
    have hs := hw j.castSucc
    unfold rowAction at hs
    rw [List.finRange_succ_last, sumOver_append, sumOver_map] at hs
    simp only [sumOver, hwlast, Semiring.zero_mul, Semiring.add_zero] at hs
    change sumOver (fun i : Fin n => w i.castSucc *
      (T i.castSucc j.castSucc - (if i = j then a else 0))) (List.finRange n) = 0
    calc
      _ = sumOver (fun i : Fin n => w i.castSucc * T i.castSucc j.castSucc -
          (if i = j then w i.castSucc * a else 0)) (List.finRange n) := by
        apply sumOver_congr
        intro i _
        by_cases h : i = j <;> simp only [h, ite_true, ite_false] <;> grind
      _ = _ := by
        rw [sum_sub, hs, sum_at_index _ j _ (List.nodup_finRange _) (List.mem_finRange _)]
        grind
  have hu (j : Fin n) : u j = 0 := by
    have hh := row_assoc A I u j
    have hzi : rowAction I (rowAction A u) j = 0 := by
      change sumOver (fun i : Fin n => rowAction A u i * I i j) (List.finRange n) = 0
      simp only [hz, Semiring.zero_mul, sum_zero]
    rw [hzi] at hh
    -- Rewrite only the inner products of the right-hand matrix multiplication.
    have hi (i k : Fin n) : rowAction I (A i) k = if i = k then 1 else 0 := inv i k
    have he : rowAction (fun i k => rowAction I (A i) k) u j = u j := by
      unfold rowAction
      calc
        _ = sumOver (fun i => if i = j then u i else 0) (List.finRange n) := by
          apply sumOver_congr
          intro i _
          change u i * rowAction I (A i) j = _
          rw [hi]
          by_cases h : i = j <;> simp [h, Semiring.mul_one, Semiring.mul_zero]
        _ = _ := sum_at_index u j _ (List.nodup_finRange _) (List.mem_finRange _)
    rw [he] at hh
    exact hh.symm
  refine ⟨r, fun j => Fin.lastCases hr.symm (fun i => ?_) j⟩
  have h := hu i
  change x i.castSucc - r * phi i.castSucc = 0 at h
  grind

#print axioms row_eigenline_of_inverse

end U3Galois.Bykovskii
