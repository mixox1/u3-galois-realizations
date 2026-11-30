import U3Galois.FiniteFields

/-! Sparse row elimination with a soundness proof for the equations it derives. -/

namespace U3Galois.SparseElimination

abbrev Row := List (Nat × F64)

def zero : F64 := ⟨0, by decide⟩
def one : F64 := ⟨1, by decide⟩

private def mulTable : Vector (Vector F64 64) 64 :=
  Vector.ofFn fun i => Vector.ofFn fun j => f64Mul i j

def mul (a b : F64) : F64 := mulTable[a.val][b.val]

theorem mul_eq (a b : F64) : mul a b = f64Mul a b := by
  simp [mul, mulTable]

private def invTable : Vector F64 64 := Vector.ofFn f64Inv

local infixl:65 " +₆₄ " => f64Add
local infixl:70 " *₆₄ " => mul

private theorem add_assoc : ∀ a b c : F64, (a +₆₄ b) +₆₄ c = a +₆₄ (b +₆₄ c) := f64_add_assoc
theorem add_zero : ∀ a : F64, a +₆₄ zero = a := by decide +kernel
theorem zero_add (a : F64) : zero +₆₄ a = a := (f64_add_comm zero a).trans (add_zero a)
theorem add_self : ∀ a : F64, a +₆₄ a = zero := by decide +kernel
theorem mul_zero : ∀ a : F64, a *₆₄ zero = zero := by
  simp only [mul_eq]
  decide +kernel
theorem zero_mul : ∀ a : F64, zero *₆₄ a = zero := by
  simp only [mul_eq]
  decide +kernel
theorem one_mul : ∀ a : F64, one *₆₄ a = a := by
  simp only [mul_eq]
  decide +kernel
theorem add_right_cancel (a b c : F64) (h : a +₆₄ c = b +₆₄ c) : a = b := by
  have h' := congrArg (fun x => x +₆₄ c) h
  simpa only [add_assoc, add_self, add_zero] using h'
private theorem mul_assoc : ∀ a b c : F64, (a *₆₄ b) *₆₄ c = a *₆₄ (b *₆₄ c) := by
  simpa only [mul_eq] using f64_mul_assoc
private theorem add_mul : ∀ a b c : F64, (a +₆₄ b) *₆₄ c = a *₆₄ c +₆₄ b *₆₄ c := by
  intro a b c
  rw [mul_eq, mul_eq, mul_eq, f64_mul_comm (f64Add a b) c, f64_mul_comm a c, f64_mul_comm b c]
  exact f64_mul_add c a b
private theorem mul_add : ∀ a b c : F64, a *₆₄ (b +₆₄ c) = a *₆₄ b +₆₄ a *₆₄ c := by
  simpa only [mul_eq] using f64_mul_add

instance : Std.Associative f64Add := ⟨add_assoc⟩
instance : Std.Commutative f64Add := ⟨f64_add_comm⟩

def eval (v : Nat → F64) : Row → F64
  | [] => zero
  | (i, a) :: rest => a *₆₄ v i +₆₄ eval v rest

theorem eval_congr (v w : Nat → F64) (row : Row)
    (h : ∀ t ∈ row, v t.1 = w t.1) : eval v row = eval w row := by
  induction row with
  | nil => rfl
  | cons term rest ih =>
    obtain ⟨i, a⟩ := term
    rw [eval, eval, h (i, a) (by simp), ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

theorem agree_of_triangular (n : Nat) (key : Nat → Nat) (v w : Nat → F64)
    (hkey : ∀ i < n, key i < 2 * n)
    (houtside : ∀ i ≥ n, v i = w i)
    (hstep : ∀ i < n, v i = w i ∨ ∃ tail : Row,
      (∀ t ∈ tail, t.1 < n ∧ key i < key t.1) ∧
      v i +₆₄ eval v tail = zero ∧ w i +₆₄ eval w tail = zero) :
    ∀ i, v i = w i := by
  have agreeUpTo (bound : Nat) : ∀ i, 2 * n - key i ≤ bound → v i = w i := by
    induction bound with
    | zero =>
      intro i hi
      by_cases h : i < n
      · have := hkey i h
        omega
      · exact houtside i (by omega)
    | succ bound ih =>
      intro i hi
      by_cases h : i < n
      · rcases hstep i h with heq | ⟨tail, ht, hv, hw⟩
        · exact heq
        · have he : eval v tail = eval w tail := by
            apply eval_congr
            intro t hm
            obtain ⟨hlt, horder⟩ := ht t hm
            have := hkey _ hlt
            exact ih _ (by omega)
          apply add_right_cancel _ _ (eval w tail)
          rw [← he, hv, he, hw]
      · exact houtside i (by omega)
  exact fun i => agreeUpTo _ i (Nat.le_refl _)

def insert (key : Nat → Nat) (i : Nat) (a : F64) : Row → Row
  | [] => if a = zero then [] else [(i, a)]
  | (j, b) :: rest =>
    if i = j then
      let c := a +₆₄ b
      if c = zero then rest else (j, c) :: rest
    else if key i < key j then
      if a = zero then (j, b) :: rest else (i, a) :: (j, b) :: rest
    else
      (j, b) :: insert key i a rest

private theorem eval_insert (key : Nat → Nat) (v : Nat → F64) (i : Nat) (a : F64)
    (row : Row) : eval v (insert key i a row) = a *₆₄ v i +₆₄ eval v row := by
  induction row with
  | nil =>
    by_cases ha : a = zero
    · simp [insert, eval, ha, zero_mul, zero_add]
    · simp [insert, eval, ha]
  | cons term rest ih =>
    obtain ⟨j, b⟩ := term
    by_cases hij : i = j
    · subst i
      by_cases hsum : a +₆₄ b = zero
      · simp [insert, hsum, eval]
        rw [← add_assoc, ← add_mul, hsum, zero_mul, zero_add]
      · simp [insert, eval, hsum, add_mul, add_assoc]
    · by_cases hkey : key i < key j
      · by_cases ha : a = zero
        · simp [insert, eval, hij, hkey, ha, zero_mul, zero_add]
        · simp [insert, eval, hij, hkey, ha]
      · simp only [insert, ite_eq_right hij, ite_eq_right hkey, eval, ih]
        ac_rfl

private def scale (a : F64) (row : Row) : Row :=
  row.map fun (i, b) => (i, a *₆₄ b)

private theorem eval_scale (v : Nat → F64) (a : F64) (row : Row) :
    eval v (scale a row) = a *₆₄ eval v row := by
  induction row with
  | nil => exact (mul_zero a).symm
  | cons term rest ih =>
    obtain ⟨i, b⟩ := term
    change (a *₆₄ b) *₆₄ v i +₆₄ eval v (scale a rest) =
      a *₆₄ (b *₆₄ v i +₆₄ eval v rest)
    rw [ih, mul_add, mul_assoc]

private theorem eval_append (v : Nat → F64) (row other : Row) :
    eval v (row ++ other) = eval v row +₆₄ eval v other := by
  induction row with
  | nil => exact (zero_add _).symm
  | cons term rest ih =>
    obtain ⟨i, a⟩ := term
    simp [eval, ih, add_assoc]

-- The caller supplies the sum of the lengths. The fallback still denotes
-- the sum of the two rows, so soundness does not require a fuel invariant.
private def merge (key : Nat → Nat) : Nat → Row → Row → Row
  | 0, row, other => row ++ other
  | _ + 1, [], other => other
  | _ + 1, row, [] => row
  | fuel + 1, row@((i, a) :: rest), other@((j, b) :: tail) =>
    if i = j then
      insert key i (a +₆₄ b) (merge key fuel rest tail)
    else if key i < key j then
      (i, a) :: merge key fuel rest other
    else
      (j, b) :: merge key fuel row tail

private theorem eval_merge (key : Nat → Nat) (v : Nat → F64) (fuel : Nat)
    (row other : Row) : eval v (merge key fuel row other) = eval v row +₆₄ eval v other := by
  induction fuel generalizing row other with
  | zero => exact eval_append v row other
  | succ fuel ih =>
    cases row with
    | nil => simp [merge, eval, zero_add]
    | cons term rest =>
      obtain ⟨i, a⟩ := term
      cases other with
      | nil => simp [merge, eval, add_zero]
      | cons term tail =>
        obtain ⟨j, b⟩ := term
        by_cases hij : i = j
        · subst j
          simp [merge, eval_insert, ih, eval, add_mul]
          ac_rfl
        · by_cases hkey : key i < key j
          · simp [merge, hij, hkey, eval, ih, add_assoc]
          · simp [merge, hij, hkey, eval, ih]
            ac_rfl

def addScaled (key : Nat → Nat) (a : F64) (row other : Row) : Row :=
  if a = zero then row else merge key (row.length + other.length) row (scale a other)

theorem eval_addScaled (key : Nat → Nat) (v : Nat → F64) (a : F64) (row other : Row) :
    eval v (addScaled key a row other) = eval v row +₆₄ a *₆₄ eval v other := by
  by_cases h : a = zero
  · simp [addScaled, h, zero_mul, add_zero]
  · simp [addScaled, h, eval_merge, eval_scale]

def combine (coords : Array Row) : Row → Row
  | [] => []
  | (i, a) :: rest => addScaled id a (combine coords rest) coords[i]!

theorem eval_combine (coords : Array Row) (x : Nat → F64) (row : Row) :
    eval x (combine coords row) = eval (fun i => eval x coords[i]!) row := by
  induction row with
  | nil => rfl
  | cons term rest ih =>
    obtain ⟨i, a⟩ := term
    rw [combine, eval_addScaled, ih, eval, f64_add_comm]

private def reduce (key : Nat → Nat) (pivots : Array Row) : Nat → Row → Option Row
  | 0, _ => none
  | _ + 1, [] => some []
  | fuel + 1, (i, a) :: rest =>
    let row := (i, a) :: rest
    match pivots[i]! with
    | [] => some row
    | pivot@(_ :: _) => reduce key pivots fuel (addScaled key a row pivot)

private theorem reduce_sound (key : Nat → Nat) (pivots : Array Row) (v : Nat → F64)
    (hp : ∀ i : Nat, eval v pivots[i]! = zero) (fuel : Nat) (row out : Row)
    (h : reduce key pivots fuel row = some out) : eval v out = eval v row := by
  induction fuel generalizing row with
  | zero => simp [reduce] at h
  | succ fuel ih =>
    cases row with
    | nil =>
      have he : [] = out := by simpa [reduce] using h
      rw [← he]
    | cons term rest =>
      obtain ⟨i, a⟩ := term
      cases he : pivots[i]! with
      | nil =>
        have he' : (i, a) :: rest = out := by simpa [reduce, he] using h
        rw [← he']
      | cons hd tl =>
        simp only [reduce, he] at h
        rw [ih _ h, eval_addScaled, ← he, hp, mul_zero, add_zero]

private def storePivot (pivots : Array Row) (out : Row) : Array Row :=
  match out with
  | [] => pivots
  | (i, a) :: rest => pivots.set! i (scale invTable[a.val] ((i, a) :: rest))

private theorem storePivot_sound (pivots : Array Row) (v : Nat → F64) (out : Row)
    (hp : ∀ i : Nat, eval v pivots[i]! = zero) (hout : eval v out = zero) :
    ∀ i : Nat, eval v (storePivot pivots out)[i]! = zero := by
  cases out with
  | nil => exact hp
  | cons term rest =>
    obtain ⟨j, a⟩ := term
    intro i
    by_cases hi : i = j
    · subst i
      by_cases hj : j < pivots.size
      · simp [storePivot, getElem!_pos, hj, eval_scale, hout, mul_zero]
      · simpa [storePivot, Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt hj)] using hp j
    · by_cases hb : i < pivots.size
      · simpa [storePivot, getElem!_pos, hb, Ne.symm hi] using hp i
      · simpa [storePivot, getElem!_neg, hb] using hp i

def eliminate (key : Nat → Nat) (fuel : Nat) :
    List Row → Array Row → Option (Array Row)
  | [], pivots => some pivots
  | row :: rest, pivots => do
    let row ← reduce key pivots fuel row
    eliminate key fuel rest (storePivot pivots row)

theorem eliminate_sound (key : Nat → Nat) (fuel : Nat) (rows : List Row)
    (pivots out : Array Row) (v : Nat → F64)
    (hr : ∀ r ∈ rows, eval v r = zero) (hp : ∀ i : Nat, eval v pivots[i]! = zero)
    (h : eliminate key fuel rows pivots = some out) : ∀ i : Nat, eval v out[i]! = zero := by
  induction rows generalizing pivots with
  | nil =>
    have he : pivots = out := by simpa [eliminate] using h
    subst out
    exact hp
  | cons row rest ih =>
    cases hred : reduce key pivots fuel row with
    | none => simp [eliminate, hred] at h
    | some result =>
      apply ih (storePivot pivots result) (fun r hm => hr r (List.mem_cons_of_mem _ hm))
      · exact storePivot_sound pivots v result hp
          ((reduce_sound key pivots v hp fuel row result hred).trans (hr row (by simp)))
      · simpa [eliminate, hred] using h

end U3Galois.SparseElimination
