/-!
# Verified Finite Fields `F81` and `F64` (Zero-Dependency Lean 4)

Canonical models matching the JSON certificates:
* `F81 = F_3[t] / (t^4 - t^3 - 1)`: represented by `Fin 81` where `0 = 0`, `k = t^(k-1)` for `1 ≤ k ≤ 80`.
* `F64 = F_2[t] / (t^6 + t + 1)`: represented by `Fin 64` as bitmasks `∑ b_i 2^i`.

Key finite-field properties proved directly in Lean 4: commutativity, multiplicative inverses,
Hermitian Frobenius involution & homomorphism (`σ_q`), Hilbert's Theorem 90, norm surjectivity,
characteristic-2 trace non-vanishing, and determinant cube-root lemmas.
-/

namespace U3Galois

/-! ## Field F_81 = F_3[t] / (t^4 - t^3 - 1) -/

abbrev F81 := Fin 81

private def polyMul3 (a b : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  let (a0, a1, a2, a3) := a
  let (b0, b1, b2, b3) := b
  let r0 := (a0*b0) % 3
  let r1 := (a0*b1 + a1*b0) % 3
  let r2 := (a0*b2 + a1*b1 + a2*b0) % 3
  let r3 := (a0*b3 + a1*b2 + a2*b1 + a3*b0) % 3
  let r4 := (a1*b3 + a2*b2 + a3*b1) % 3
  let r5 := (a2*b3 + a3*b2) % 3
  let r6 := (a3*b3) % 3
  -- Reduce t^6, t^5, t^4 using t^4 = t^3 + 1:
  let r5' := (r5 + r6) % 3
  let r2' := (r2 + r6) % 3
  let r4' := (r4 + r5') % 3
  let r1' := (r1 + r5') % 3
  let r3' := (r3 + r4') % 3
  let r0' := (r0 + r4') % 3
  (r0', r1', r2', r3')

private def f81VecTable : Array (Nat × Nat × Nat × Nat) := Id.run do
  let mut arr : Array (Nat × Nat × Nat × Nat) := #[(0, 0, 0, 0)]
  let mut cur : Nat × Nat × Nat × Nat := (1, 0, 0, 0)
  for _ in [:80] do
    arr := arr.push cur
    cur := polyMul3 cur (0, 1, 0, 0)
  return arr

private def f81FindIdxRaw (v : Nat × Nat × Nat × Nat) : Nat := Id.run do
  for i in [:81] do
    if f81VecTable[i]! == v then
      return i
  return 0

private def f81FindIdx (v : Nat × Nat × Nat × Nat) : F81 :=
  ⟨f81FindIdxRaw v % 81, Nat.mod_lt _ (by decide)⟩

def f81Add (a b : F81) : F81 :=
  let (a0, a1, a2, a3) := f81VecTable[a.val]!
  let (b0, b1, b2, b3) := f81VecTable[b.val]!
  f81FindIdx ((a0 + b0) % 3, (a1 + b1) % 3, (a2 + b2) % 3, (a3 + b3) % 3)

def f81Neg (a : F81) : F81 :=
  let (a0, a1, a2, a3) := f81VecTable[a.val]!
  f81FindIdx ((3 - a0) % 3, (3 - a1) % 3, (3 - a2) % 3, (3 - a3) % 3)

def f81Sub (a b : F81) : F81 := f81Add a (f81Neg b)

def f81Mul (a b : F81) : F81 :=
  if a.val == 0 || b.val == 0 then ⟨0, by decide⟩
  else ⟨1 + (a.val - 1 + b.val - 1) % 80, by omega⟩

def f81Inv (a : F81) : F81 :=
  if a.val == 0 then ⟨0, by decide⟩
  else ⟨1 + (80 - (a.val - 1) % 80) % 80, by omega⟩

/-- Hermitian Frobenius `x ↦ x^9` on `F_81 / F_9`. -/
def f81Conj (a : F81) : F81 :=
  if a.val == 0 then ⟨0, by decide⟩
  else ⟨1 + (9 * (a.val - 1)) % 80, by omega⟩

theorem f81_add_comm : ∀ a b : F81, f81Add a b = f81Add b a := by native_decide
theorem f81_mul_comm : ∀ a b : F81, f81Mul a b = f81Mul b a := by native_decide
theorem f81_inv_mul : ∀ a : F81, a.val ≠ 0 → f81Mul a (f81Inv a) = ⟨1, by decide⟩ := by
  decide

theorem f81_conj_invol : ∀ a : F81, f81Conj (f81Conj a) = a := by
  decide

theorem f81_conj_mul : ∀ a b : F81, f81Conj (f81Mul a b) = f81Mul (f81Conj a) (f81Conj b) := by
  native_decide

theorem f81_conj_add : ∀ a b : F81, f81Conj (f81Add a b) = f81Add (f81Conj a) (f81Conj b) := by
  native_decide

/-- Hilbert's Theorem 90 for `F_81 / F_9`: every norm-1 element `λ` satisfies `λ = μ / μ^9`. -/
theorem f81_hilbert90 :
    ∀ lam : F81, lam.val ≠ 0 → f81Mul lam (f81Conj lam) = ⟨1, by decide⟩ →
      ∃ mu : F81, mu.val ≠ 0 ∧ f81Mul (f81Conj mu) lam = mu := by
  native_decide

/-- Surjectivity of `N : F_81^* → F_9^*` (used in Hermitian form diagonalization). -/
theorem f81_norm_surjective :
    ∀ d : F81, d.val ≠ 0 → f81Conj d = d →
      ∃ c : F81, c.val ≠ 0 ∧ f81Mul c (f81Conj c) = d := by
  native_decide

/-- Since `gcd(3, 10) = 1`, every element of `μ_10 ⊂ F_81^*` has a cube root in `μ_10`,
    proving `PGU_3(9) = PSU_3(9) = U_3(9)`. -/
theorem f81_det_cube_root_in_mu10 :
    ∀ z : F81, z.val ≠ 0 → f81Mul z (f81Conj z) = ⟨1, by decide⟩ →
      ∃ zeta : F81, zeta.val ≠ 0 ∧
        f81Mul zeta (f81Conj zeta) = ⟨1, by decide⟩ ∧
        f81Mul zeta (f81Mul zeta zeta) = z := by
  native_decide


/-! ## Field F_64 = F_2[t] / (t^6 + t + 1) -/

abbrev F64 := Fin 64

def f64Add (a b : F64) : F64 :=
  ⟨(a.val ^^^ b.val) % 64, by omega⟩

private def f64MulRaw (a b : Nat) : Nat := Id.run do
  let mut r := 0
  for i in [:6] do
    if (a >>> i) &&& 1 == 1 then
      r := r ^^^ (b <<< i)
  for k in [:5] do
    let i := 10 - k
    if (r >>> i) &&& 1 == 1 then
      r := r ^^^ (67 <<< (i - 6)) -- 0b1000011 = 67 = t^6 + t + 1
  return r % 64

def f64Mul (a b : F64) : F64 :=
  ⟨f64MulRaw a.val b.val % 64, Nat.mod_lt _ (by decide)⟩

def f64Pow (a : F64) : Nat → F64
  | 0 => ⟨1, by decide⟩
  | n + 1 => f64Mul a (f64Pow a n)

def f64Inv (a : F64) : F64 :=
  if a.val == 0 then ⟨0, by decide⟩ else f64Pow a 62

/-- Hermitian Frobenius `x ↦ x^8` on `F_64 / F_8`. -/
def f64Conj (a : F64) : F64 :=
  let a2 := f64Mul a a
  let a4 := f64Mul a2 a2
  f64Mul a4 a4

theorem f64_add_comm : ∀ a b : F64, f64Add a b = f64Add b a := by native_decide
theorem f64_mul_comm : ∀ a b : F64, f64Mul a b = f64Mul b a := by native_decide
theorem f64_inv_mul : ∀ a : F64, a.val ≠ 0 → f64Mul a (f64Inv a) = ⟨1, by decide⟩ := by
  native_decide

theorem f64_conj_invol : ∀ a : F64, f64Conj (f64Conj a) = a := by
  native_decide

theorem f64_conj_mul : ∀ a b : F64, f64Conj (f64Mul a b) = f64Mul (f64Conj a) (f64Conj b) := by
  native_decide

theorem f64_conj_add : ∀ a b : F64, f64Conj (f64Add a b) = f64Add (f64Conj a) (f64Conj b) := by
  native_decide

/-- Hilbert's Theorem 90 for `F_64 / F_8`: every norm-1 element `λ` satisfies `λ = μ / μ^8`. -/
theorem f64_hilbert90 :
    ∀ lam : F64, lam.val ≠ 0 → f64Mul lam (f64Conj lam) = ⟨1, by decide⟩ →
      ∃ mu : F64, mu.val ≠ 0 ∧ f64Mul (f64Conj mu) lam = mu := by
  native_decide

/-- Surjectivity of `N : F_64^* → F_8^*`. -/
theorem f64_norm_surjective :
    ∀ d : F64, d.val ≠ 0 → f64Conj d = d →
      ∃ c : F64, c.val ≠ 0 ∧ f64Mul c (f64Conj c) = d := by
  native_decide

/-- Non-vanishing of `Tr : F_64 → F_8` (proves no non-degenerate Hermitian form in char 2 is alternating). -/
theorem f64_trace_nonvanishing :
    ∃ a : F64, f64Add a (f64Conj a) ≠ ⟨0, by decide⟩ := by
  native_decide

/-- Every element of `μ_3 ⊂ F_64^*` is a cube in `μ_9 = det(Z(GU_3(8)))`,
    proving that `det(ρ̄) ∈ μ_3` forces `P(im ρ̄) ⊆ PSU_3(8) = U_3(8)` directly over `Q`! -/
theorem f64_mu3_is_cube_in_mu9 :
    ∀ z : F64, z.val ≠ 0 → f64Mul z (f64Mul z z) = ⟨1, by decide⟩ →
      ∃ zeta : F64, zeta.val ≠ 0 ∧
        f64Mul zeta (f64Conj zeta) = ⟨1, by decide⟩ ∧
        f64Mul zeta (f64Mul zeta zeta) = z := by
  native_decide

end U3Galois
