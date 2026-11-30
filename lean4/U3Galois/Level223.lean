import U3Galois.BykovskiiCerts
import U3Galois.SparseElimination
import U3Galois.ProjectiveRows

/-!
The full finite Bykovskii presentation at level 223, in dual form.
Every normalized projective point is a generator. The defining equations
include every determinant-one signed permutation and every three-term relation.
-/

namespace U3Galois.Level223

open SparseElimination

local infixl:65 " +₆₄ " => f64Add

def cosetCount : Nat := 223 * 223 + 223 + 1
abbrev Coordinates := Fin 41 → F64

private def fromNat (a : Nat) : F64 := ⟨a % 64, Nat.mod_lt _ (by decide)⟩

private def liftAt (i : Nat) : Mat3Z :=
  if h : i < cosetCount then (Bykovskii.Point.ofCode (n := 223) (by decide) ⟨i,h⟩).lift.val
  else default

theorem lift_code (i : Bykovskii.Point 223) : liftAt i.code = i.lift.val := by
  unfold liftAt
  rw [dite_eq_left (show i.code < cosetCount from i.code_bound), Bykovskii.Point.ofCode_code]

private def inverses := buildInvN 223

def symbol (M : Mat3Z) : Nat × F64 :=
  let (i, ch) := cosetAndChi 223 inverses chi_N223 M
  (i, fromNat ch)

def signedPermutations : List Mat3Z :=
  (buildW48.filter fun (M, _) => M.det == 1).toList.map Prod.fst

-- Ordering the orbit representatives last keeps the elimination sparse.
-- This array only chooses which equations to start elimination with.
private def orbitRepresentatives : Array Bool := Id.run do
  let mut visited := Array.replicate cosetCount false
  let mut representatives := Array.replicate cosetCount false
  for i in [:cosetCount] do
    if visited[i]! then continue
    representatives := representatives.set! i true
    for w in signedPermutations do
      let (j, _) := symbol ((liftAt i).mul w)
      visited := visited.set! j true
  return representatives

@[irreducible] private def key (i : Nat) : Nat :=
  if orbitRepresentatives[i]! then cosetCount + i else i

def signedRelation (i : Nat) (w : Mat3Z) : Row :=
  let (j, ch) := symbol ((liftAt i).mul w)
  -- In characteristic two the permutation sign is 1.
  insert key i one (insert key j ch [])

private def rotation : Mat3Z :=
  { a00 := 0, a01 := -1, a02 := 0, a10 := 1, a11 := -1, a12 := 0,
    a20 := 0, a21 := 0, a22 := 1 }

def threeTerm (i : Nat) : Row :=
  let M := liftAt i
  let (j, chJ) := symbol (M.mul rotation)
  let (k, chK) := symbol (M.mul (rotation.mul rotation))
  insert key i one (insert key j chJ (insert key k chK []))

def IsDualSolution (v : Nat → F64) : Prop :=
  (∀ i ≥ cosetCount, v i = zero) ∧
  (∀ i : Fin cosetCount, ∀ w ∈ signedPermutations, eval v (signedRelation i.val w) = zero) ∧
  (∀ i : Fin cosetCount, eval v (threeTerm i.val) = zero)

abbrev Dual := {v : Nat → F64 // IsDualSolution v}

theorem signed_at_point (v : Dual) (i : Bykovskii.Point 223) (w : Mat3Z)
    (hw : w ∈ signedPermutations) :
    mul (symbol (i.lift.val.mul w)).2 (v.val (symbol (i.lift.val.mul w)).1) = v.val i.code := by
  have h := v.property.2.1 ⟨i.code, i.code_bound⟩ w hw
  simp only [signedRelation, lift_code, eval_insert, eval, one_mul, add_zero] at h
  apply add_right_cancel _ _ (v.val i.code)
  rw [f64_add_comm _ (v.val i.code), h, add_self]

theorem three_at_point (v : Dual) (i : Bykovskii.Point 223) :
    v.val i.code +₆₄
      (mul (symbol (i.lift.val.mul rotation)).2 (v.val (symbol (i.lift.val.mul rotation)).1) +₆₄
        mul (symbol (i.lift.val.mul (rotation.mul rotation))).2
          (v.val (symbol (i.lift.val.mul (rotation.mul rotation))).1)) = zero := by
  have h := v.property.2.2 ⟨i.code, i.code_bound⟩
  simpa only [threeTerm, lift_code, eval_insert, eval, one_mul, add_zero] using h

private def inputRows : List Row :=
  (((List.range cosetCount).filter fun i => orbitRepresentatives[i]!).flatMap
    fun i => signedPermutations.map (signedRelation i)) ++
  (pivotSources_N223.toList.filter (· < cosetCount)).map threeTerm

private theorem inputRows_sound (v : Dual) : ∀ r ∈ inputRows, eval v.val r = zero := by
  intro r hr
  have hm := List.mem_append.mp hr
  rcases hm with h | h
  · obtain ⟨i, hi, hrow⟩ := List.mem_flatMap.mp h
    have hi' := List.mem_range.mp (List.mem_filter.mp hi).1
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hrow
    exact v.property.2.1 ⟨i, hi'⟩ w hw
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact v.property.2.2 ⟨i, of_decide_eq_true (List.mem_filter.mp hi).2⟩

private def emptyPivots : Array Row := Array.replicate cosetCount []

private def elimination : Option (Array Row) :=
  eliminate key cosetCount inputRows emptyPivots

-- Keep the large computation out of routine elaboration.
@[irreducible] private def pivots : Array Row := elimination.getD #[]

private theorem pivots_sound (v : Dual) (i : Nat) : eval v.val pivots[i]! = zero := by
  unfold pivots
  cases he : elimination with
  | none =>
    simp [Option.getD]
    rfl
  | some rows =>
    change eval v.val rows[i]! = zero
    apply eliminate_sound key cosetCount inputRows emptyPivots rows v.val (inputRows_sound v) _ he
    intro j
    by_cases h : j < cosetCount
    · simp [emptyPivots, h, getElem!_pos, eval]
    · rw [getElem!_neg]
      · rfl
      · simpa [emptyPivots] using h

@[irreducible] def basisIds : Array Nat :=
  basis_N223.map fun (a, b, c) => (symbol (liftCoset a b c)).1

def restrict (v : Dual) (j : Fin 41) : F64 := v.val basisIds[j.val]!

private def higher (i j : Nat) : Bool := decide (j < cosetCount ∧ key i < key j)

private def HasPivot (i : Nat) : Row → Prop
  | (j, a) :: tail => j = i ∧ a = one ∧ tail.all (fun t => higher i t.1) = true
  | [] => False

private instance (i : Nat) (row : Row) : Decidable (HasPivot i row) :=
  match row with
  | [] => inferInstanceAs (Decidable False)
  | (j, a) :: tail =>
    inferInstanceAs (Decidable (j = i ∧ a = one ∧ tail.all (fun t => higher i t.1) = true))

set_option maxHeartbeats 0 in
private theorem pivot_or_basis : ∀ i : Fin cosetCount,
    HasPivot i.val pivots[i.val]! ∨ ∃ j : Fin 41, basisIds[j.val]! = i.val := by
  native_decide

private theorem key_lt (i : Nat) (hi : i < cosetCount) : key i < 2 * cosetCount := by
  unfold key
  split <;> omega

private theorem pivot_equations (i : Nat) (row : Row) (v w : Nat → F64)
    (hp : HasPivot i row) (hv : eval v row = zero) (hw : eval w row = zero) :
    ∃ tail : Row, (∀ t ∈ tail, t.1 < cosetCount ∧ key i < key t.1) ∧
      v i +₆₄ eval v tail = zero ∧ w i +₆₄ eval w tail = zero := by
  cases row with
  | nil => exact False.elim hp
  | cons term tail =>
    obtain ⟨j, a⟩ := term
    obtain ⟨hindex, hscalar, hall⟩ := hp
    subst j
    subst a
    simp only [eval, one_mul] at hv hw
    refine ⟨tail, ?_, hv, hw⟩
    intro t ht
    simpa [higher] using List.all_eq_true.mp hall t ht

private theorem agree (v w : Dual) (h : restrict v = restrict w) :
    ∀ i : Nat, v.val i = w.val i := by
  apply agree_of_triangular cosetCount key v.val w.val key_lt
  · intro i hi
    rw [v.property.1 i hi, w.property.1 i hi]
  · intro i hi
    rcases pivot_or_basis ⟨i, hi⟩ with hp | ⟨j, hj⟩
    · exact Or.inr (pivot_equations i _ v.val w.val hp (pivots_sound v i) (pivots_sound w i))
    · change basisIds[j.val]! = i at hj
      have h' := congrFun h j
      change v.val basisIds[j.val]! = w.val basisIds[j.val]! at h'
      exact Or.inl (by simpa only [hj] using h')

@[irreducible] private def forms : Array Row := Id.run do
  let mut coords := Array.replicate cosetCount []
  for j in [:basisIds.size] do
    coords := coords.set! basisIds[j]! [(j, one)]
  for isRep in [true, false] do
    for offset in [:cosetCount] do
      let i := cosetCount - 1 - offset
      if orbitRepresentatives[i]! != isRep then continue
      if let _ :: tail := pivots[i]! then
        coords := coords.set! i (combine coords tail)
  return coords

set_option maxHeartbeats 0 in
private theorem forms_size : forms.size = cosetCount := by native_decide

set_option maxHeartbeats 0 in
private theorem forms_basis : ∀ j : Fin 41, forms[basisIds[j.val]!]! = [(j.val, one)] := by
  native_decide

set_option maxHeartbeats 0 in
private theorem forms_signed : ∀ i : Fin cosetCount,
    signedPermutations.all (fun w => combine forms (signedRelation i.val w) == []) = true := by
  native_decide

set_option maxHeartbeats 0 in
private theorem forms_threeTerm : ∀ i : Fin cosetCount, combine forms (threeTerm i.val) = [] := by
  native_decide

private def extend (x : Coordinates) (i : Nat) : F64 :=
  if h : i < 41 then x ⟨i, h⟩ else zero

private def coordinateFunction (x : Coordinates) (i : Nat) : F64 :=
  eval (extend x) forms[i]!

private theorem coordinateFunction_sound (x : Coordinates) : IsDualSolution (coordinateFunction x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hi' : ¬ i < forms.size := by rw [forms_size]; omega
    rw [coordinateFunction, getElem!_neg forms i hi']
    rfl
  · intro i w hw
    have hz := List.all_eq_true.mp (forms_signed i) w hw
    change eval (fun j => eval (extend x) forms[j]!) (signedRelation i.val w) = zero
    rw [← eval_combine, (beq_iff_eq.mp hz : combine forms (signedRelation i.val w) = []), eval]
  · intro i
    change eval (fun j => eval (extend x) forms[j]!) (threeTerm i.val) = zero
    rw [← eval_combine, forms_threeTerm, eval]

def reconstruct (x : Coordinates) : Dual := ⟨coordinateFunction x, coordinateFunction_sound x⟩

theorem restrict_reconstruct (x : Coordinates) : restrict (reconstruct x) = x := by
  funext j
  simp [restrict, reconstruct, coordinateFunction, forms_basis, eval, one_mul, add_zero, extend, j.isLt]

theorem reconstruct_restrict (v : Dual) : reconstruct (restrict v) = v := by
  apply Subtype.ext
  funext i
  exact agree _ _ (restrict_reconstruct (restrict v)) i

-- An arbitrary assignment to the 41 listed basis symbols extends uniquely to
-- the whole dual presentation. The two inverse theorems hold for all assignments.
theorem full_dual_coordinates :
    Function.LeftInverse reconstruct restrict ∧ Function.RightInverse reconstruct restrict :=
  ⟨reconstruct_restrict, restrict_reconstruct⟩

private def coordinateValues (j : Fin 41) : Array Nat :=
  let v := reconstruct (fun k => if j = k then one else zero)
  Array.ofFn fun i : Fin cosetCount => (v.val i.val).val

private def heckeEntry (values : Array Nat) (reps : Array Mat3Z) (M : Mat3Z) :
    Option Nat := do
  let mut total := 0
  for alpha in reps do
    let weight := n64Inv chi_N223[(alpha.a22 % 223).toNat]!
    let value ← ashRudolphEval ops64 223 inverses chi_N223 values (alpha.mul M)
    total := n64Add total (n64Mul weight value)
  return total

def heckeMatrix (reps : Array Mat3Z) : Option (Array (Array Nat)) := do
  let mut rows := Array.mkEmpty 41
  for j in List.finRange 41 do
    let values := coordinateValues j
    let mut row := Array.mkEmpty 41
    for (a, b, c) in basis_N223 do
      row := row.push (← heckeEntry values reps (liftCoset a b c))
    rows := rows.push row
  return rows

set_option maxHeartbeats 0 in
theorem hecke_at_three :
    heckeMatrix (heckeRepsTp1 3) = some T3_N223 ∧
    heckeMatrix (heckeRepsTpp 3) = some B3_N223 := by
  native_decide

#print axioms full_dual_coordinates
#print axioms hecke_at_three

end U3Galois.Level223
