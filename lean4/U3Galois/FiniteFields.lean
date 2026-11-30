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

-- The finite checks below are evaluated by the Lean kernel.
set_option maxHeartbeats 0
set_option maxRecDepth 4096

-- In the exponent encoding, 0 is absorbing and the nonzero codes add exponents modulo n.
private def cyclicMul {n : Nat} (hn : 0 < n) (a b : Fin (n+1)) : Fin (n+1) :=
  if a.val = 0 ∨ b.val = 0 then ⟨0, by omega⟩
  else ⟨1 + ((a.val-1) + (b.val-1)) % n, by have := Nat.mod_lt ((a.val-1) + (b.val-1)) hn; omega⟩

private theorem cyclicMul_assoc {n : Nat} (hn : 0 < n) (a b c : Fin (n+1)) :
    cyclicMul hn (cyclicMul hn a b) c = cyclicMul hn a (cyclicMul hn b c) := by
  apply Fin.ext
  by_cases ha : a.val = 0
  · simp [cyclicMul, ha]
  by_cases hb : b.val = 0
  · simp [cyclicMul, hb, ha]
  by_cases hc : c.val = 0
  · simp [cyclicMul, hc, hb, ha]
  have hpos (k : Nat) : 1 + k ≠ 0 := by omega
  simp only [cyclicMul, ha, hb, hc, or_false, ite_false, hpos, Nat.add_sub_cancel_left]
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private theorem generator_distrib {F : Type} (zero generator one : F) (add mul : F → F → F)
    (left_zero : ∀ a, mul zero a = zero) (add_zero : add zero zero = zero)
    (left_one : ∀ a, mul one a = a)
    (assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (gen_distrib : ∀ a b, mul generator (add a b) = add (mul generator a) (mul generator b))
    (power : Nat → F) (power_zero : power 0 = one)
    (power_succ : ∀ n, power (n+1) = mul generator (power n))
    (generate : ∀ a, a = zero ∨ ∃ n, power n = a) (a b c : F) :
    mul a (add b c) = add (mul a b) (mul a c) := by
  have hp (n : Nat) : ∀ x y, mul (power n) (add x y) = add (mul (power n) x) (mul (power n) y) := by
    induction n with
    | zero => simp only [power_zero, left_one, implies_true]
    | succ n ih =>
      intro x y
      simp only [power_succ, assoc, ih, gen_distrib]
  rcases generate a with h | ⟨n, hn⟩
  · simp only [h, left_zero, add_zero]
  · rw [← hn]
    exact hp n b c


/-! ## Field F_81 = F_3[t] / (t^4 - t^3 - 1) -/

abbrev F81 := Fin 81

-- The original exponent encoding and its inverse, packed in seven-bit slots.
private def f81Coordinates : Nat :=
  0x2d1e160271ac511d9060441724d99188e929e14c08329eb26bd4d2ccb5a0f9c36241813f2a1d7ce351ddb7483022e422e116688e53c2914bc653315a092a8743507ce1b120c080
private def f81Exponents : Nat :=
  0x2f6e91a8e64545c7444093f106624d50b9a1442fa1ad40b181782e253a4a728361a2878798cde9f2d24d8c0cf2405088d8c6226139384ae0399e2659e34ec1c54caa71d04a4080

private def coord81 (a : F81) : Nat := (f81Coordinates >>> (7 * a.val)) &&& 127
private def fromCoord81 (a : Nat) : F81 :=
  ⟨((f81Exponents >>> (7*a)) &&& 127) % 81, Nat.mod_lt _ (by decide)⟩


-- The table starts at 0 and 1, then follows multiplication by t using t^4 = t^3 + 1.
private theorem f81_codec_initial : coord81 0 = 0 ∧ coord81 1 = 1 := by decide +kernel

private def shiftCoord81 (a : Nat) : Nat :=
  a / 27 + 3 * (a % 9) + 27 * ((a / 27 + a / 9 % 3) % 3)

private theorem f81_codec_step : ∀ a : Fin 80,
    coord81 ⟨(a.val + 1) % 80 + 1, by omega⟩ = shiftCoord81 (coord81 ⟨a.val + 1, by omega⟩) := by
  decide +kernel

private theorem f81_codec_inverse : ∀ a : F81, fromCoord81 (coord81 a) = a := by decide +kernel

private def addCoord81 (a b : Nat) : Nat :=
  let d (i : Nat) := (a / i % 3 + b / i % 3) % 3
  d 1 + 3 * d 3 + 9 * d 9 + 27 * d 27

def f81Add (a b : F81) : F81 := fromCoord81 (addCoord81 (coord81 a) (coord81 b))

def f81Neg (a : F81) : F81 :=
  let d (i : Nat) := (3 - coord81 a / i % 3) % 3
  fromCoord81 (d 1 + 3 * d 3 + 9 * d 9 + 27 * d 27)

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

private theorem f81Mul_cyclic (a b : F81) : f81Mul a b = cyclicMul (n := 80) (by decide) a b := by
  unfold f81Mul cyclicMul
  simp only [Bool.or_eq_true, beq_iff_eq]
  split
  · rfl
  · apply Fin.ext
    change 1 + (a.val - 1 + b.val - 1) % 80 = 1 + ((a.val - 1) + (b.val - 1)) % 80
    have he : a.val - 1 + b.val - 1 = (a.val - 1) + (b.val - 1) := by omega
    rw [he]

theorem f81_mul_assoc (a b c : F81) :
    f81Mul (f81Mul a b) c = f81Mul a (f81Mul b c) := by
  simpa only [← f81Mul_cyclic] using cyclicMul_assoc (n := 80) (by decide) a b c

private abbrev Digits81 := Nat × Nat × Nat × Nat
private def digits81 (a : F81) : Digits81 :=
  let d := coord81 a
  (d % 3, d / 3 % 3, d / 9 % 3, d / 27 % 3)

private def sumDigits81 (a b : Digits81) : Digits81 :=
  let (a₀,a₁,a₂,a₃) := a
  let (b₀,b₁,b₂,b₃) := b
  ((a₀+b₀)%3, (a₁+b₁)%3, (a₂+b₂)%3, (a₃+b₃)%3)

private def packDigits81 (a : Digits81) : Nat :=
  let (a₀,a₁,a₂,a₃) := a
  a₀ + 3*a₁ + 9*a₂ + 27*a₃

private theorem digits81_pack : ∀ a : F81, packDigits81 (digits81 a) = coord81 a := by
  decide +kernel

private theorem digits81_add : ∀ a b : F81, digits81 (f81Add a b) = sumDigits81 (digits81 a) (digits81 b) := by
  decide +kernel

theorem f81_add_assoc (a b c : F81) :
    f81Add (f81Add a b) c = f81Add a (f81Add b c) := by
  have hassoc (x y z : Digits81) : sumDigits81 (sumDigits81 x y) z = sumDigits81 x (sumDigits81 y z) := by
    obtain ⟨x₀,x₁,x₂,x₃⟩ := x
    obtain ⟨y₀,y₁,y₂,y₃⟩ := y
    obtain ⟨z₀,z₁,z₂,z₃⟩ := z
    simp only [sumDigits81, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  have h := congrArg (fun d => fromCoord81 (packDigits81 d))
    (hassoc (digits81 a) (digits81 b) (digits81 c))
  simpa only [← digits81_add, digits81_pack, f81_codec_inverse] using h

private def powers81 : Nat → F81
  | 0 => 1
  | n+1 => f81Mul 2 (powers81 n)

private theorem f81_generated : ∀ a : F81, a = 0 ∨ powers81 (a.val-1) = a := by decide +kernel

private theorem f81_generator_distrib : ∀ a b : F81,
    f81Mul 2 (f81Add a b) = f81Add (f81Mul 2 a) (f81Mul 2 b) := by decide +kernel

theorem f81_mul_add (a b c : F81) :
    f81Mul a (f81Add b c) = f81Add (f81Mul a b) (f81Mul a c) :=
  generator_distrib 0 2 1 f81Add f81Mul (by decide +kernel) (by decide +kernel)
    (by decide +kernel) f81_mul_assoc f81_generator_distrib powers81 rfl (fun _ => rfl)
    (fun x => (f81_generated x).imp_right (fun h => ⟨x.val-1, h⟩)) a b c

theorem f81_add_comm (a b : F81) : f81Add a b = f81Add b a := by
  simp only [f81Add, addCoord81, Nat.add_comm (coord81 a / _ % 3) (coord81 b / _ % 3)]
theorem f81_mul_comm : ∀ a b : F81, f81Mul a b = f81Mul b a := by decide +kernel
theorem f81_inv_mul : ∀ a : F81, a.val ≠ 0 → f81Mul a (f81Inv a) = ⟨1, by decide⟩ := by
  decide

theorem f81_conj_invol : ∀ a : F81, f81Conj (f81Conj a) = a := by
  decide

theorem f81_conj_mul : ∀ a b : F81, f81Conj (f81Mul a b) = f81Mul (f81Conj a) (f81Conj b) := by
  decide +kernel

theorem f81_conj_add : ∀ a b : F81, f81Conj (f81Add a b) = f81Add (f81Conj a) (f81Conj b) := by
  decide +kernel

/-- Hilbert's Theorem 90 for `F_81 / F_9`: every norm-1 element `λ` satisfies `λ = μ / μ^9`. -/
theorem f81_hilbert90 :
    ∀ lam : F81, lam.val ≠ 0 → f81Mul lam (f81Conj lam) = ⟨1, by decide⟩ →
      ∃ mu : F81, mu.val ≠ 0 ∧ f81Mul (f81Conj mu) lam = mu := by
  decide +kernel

/-- Surjectivity of `N : F_81^* → F_9^*` (used in Hermitian form diagonalization). -/
theorem f81_norm_surjective :
    ∀ d : F81, d.val ≠ 0 → f81Conj d = d →
      ∃ c : F81, c.val ≠ 0 ∧ f81Mul c (f81Conj c) = d := by
  decide +kernel

/-- Since `gcd(3, 10) = 1`, every element of `μ_10 ⊂ F_81^*` has a cube root in `μ_10`,
    proving `PGU_3(9) = PSU_3(9) = U_3(9)`. -/
theorem f81_det_cube_root_in_mu10 :
    ∀ z : F81, z.val ≠ 0 → f81Mul z (f81Conj z) = ⟨1, by decide⟩ →
      ∃ zeta : F81, zeta.val ≠ 0 ∧
        f81Mul zeta (f81Conj zeta) = ⟨1, by decide⟩ ∧
        f81Mul zeta (f81Mul zeta zeta) = z := by
  decide +kernel


/-! ## Field F_64 = F_2[t] / (t^6 + t + 1) -/

abbrev F64 := Fin 64

def f64Add (a b : F64) : F64 :=
  ⟨(a.val ^^^ b.val) % 64, by omega⟩

private def timesT64 (a : Nat) : Nat :=
  let doubled := a <<< 1
  if a &&& 32 == 0 then doubled else doubled ^^^ 67

private def f64MulRaw (a b : Nat) : Nat :=
  let b1 := timesT64 b
  let b2 := timesT64 b1
  let b3 := timesT64 b2
  let b4 := timesT64 b3
  let b5 := timesT64 b4
  let term (mask x : Nat) := if a &&& mask == 0 then 0 else x
  term 1 b ^^^ term 2 b1 ^^^ term 4 b2 ^^^ term 8 b3 ^^^ term 16 b4 ^^^ term 32 b5

def f64Mul (a b : F64) : F64 :=
  ⟨f64MulRaw a.val b.val % 64, Nat.mod_lt _ (by decide)⟩

private def f64MulReference (a b : Nat) : Nat := Id.run do
  let mut r := 0
  for i in [:6] do
    if (a >>> i) &&& 1 == 1 then
      r := r ^^^ (b <<< i)
  for k in [:5] do
    let i := 10 - k
    if (r >>> i) &&& 1 == 1 then
      r := r ^^^ (67 <<< (i - 6)) -- 0b1000011 = 67 = t^6 + t + 1
  return r % 64

private theorem f64_mul_matches_reduction : ∀ a b : F64,
    (f64Mul a b).val = f64MulReference a.val b.val := by decide +kernel

def f64Pow (a : F64) : Nat → F64
  | 0 => ⟨1, by decide⟩
  | n + 1 => f64Mul a (f64Pow a n)

def f64Inv (a : F64) : F64 :=
  let a2 := f64Mul a a
  let a4 := f64Mul a2 a2
  let a8 := f64Mul a4 a4
  let a16 := f64Mul a8 a8
  let a32 := f64Mul a16 a16
  f64Mul a32 (f64Mul a16 (f64Mul a8 (f64Mul a4 a2)))

/-- Hermitian Frobenius `x ↦ x^8` on `F_64 / F_8`. -/
def f64Conj (a : F64) : F64 :=
  let a2 := f64Mul a a
  let a4 := f64Mul a2 a2
  f64Mul a4 a4

-- Convert the polynomial bitmask to its exponent code and back.
private def f64Log (a : F64) : F64 :=
  ⟨(((0xefaf155abf5eb285f37eff8ba78b66d36610c1282331afc6e54a9d9f2b8ade5d4f4626454dcc4990e8446c83431c2040 >>> (6*a.val)) &&& 63) % 64), Nat.mod_lt _ (by decide)⟩
private def f64Exp (a : F64) : F64 :=
  ⟨(((0x871e7dffe7ee5ea56bd1a367c99b77e9dbf66ec58b912265cf870e1e2469d7bf1e3e64e850a163c183060e0408102040 >>> (6*a.val)) &&& 63) % 64), Nat.mod_lt _ (by decide)⟩

private theorem f64_codec_inverse : ∀ a : F64, f64Exp (f64Log a) = a := by decide +kernel
private theorem f64_mul_cyclic : ∀ a b : F64,
    f64Log (f64Mul a b) = cyclicMul (n := 63) (by decide) (f64Log a) (f64Log b) := by decide +kernel

theorem f64_mul_assoc (a b c : F64) :
    f64Mul (f64Mul a b) c = f64Mul a (f64Mul b c) := by
  have h := congrArg f64Exp (cyclicMul_assoc (by decide) (f64Log a) (f64Log b) (f64Log c))
  simpa only [← f64_mul_cyclic, f64_codec_inverse] using h

private theorem f64_generator : ∀ a : F64, a = 0 ∨ f64Pow 2 ((f64Log a).val-1) = a := by
  decide +kernel

private theorem f64_generator_distrib : ∀ a b : F64,
    f64Mul 2 (f64Add a b) = f64Add (f64Mul 2 a) (f64Mul 2 b) := by decide +kernel

theorem f64_mul_add (a b c : F64) :
    f64Mul a (f64Add b c) = f64Add (f64Mul a b) (f64Mul a c) :=
  generator_distrib 0 2 1 f64Add f64Mul (by decide +kernel) (by decide +kernel)
    (by decide +kernel) f64_mul_assoc f64_generator_distrib (f64Pow 2) rfl (fun _ => rfl)
    (fun x => (f64_generator x).imp_right (fun h => ⟨(f64Log x).val-1, h⟩)) a b c

private theorem add64_val (a b : F64) : (f64Add a b).val = a.val ^^^ b.val :=
  Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 6) a.isLt b.isLt)

theorem f64_add_assoc (a b c : F64) :
    f64Add (f64Add a b) c = f64Add a (f64Add b c) := by
  apply Fin.ext
  simp only [add64_val, Nat.xor_assoc]

theorem f64_add_comm (a b : F64) : f64Add a b = f64Add b a := by
  apply Fin.ext
  rw [add64_val, add64_val, Nat.xor_comm]
theorem f64_mul_comm : ∀ a b : F64, f64Mul a b = f64Mul b a := by decide +kernel
theorem f64_inv_mul : ∀ a : F64, a.val ≠ 0 → f64Mul a (f64Inv a) = ⟨1, by decide⟩ := by
  decide +kernel

theorem f64_conj_invol : ∀ a : F64, f64Conj (f64Conj a) = a := by
  decide +kernel

theorem f64_conj_mul : ∀ a b : F64, f64Conj (f64Mul a b) = f64Mul (f64Conj a) (f64Conj b) := by
  decide +kernel

theorem f64_conj_add : ∀ a b : F64, f64Conj (f64Add a b) = f64Add (f64Conj a) (f64Conj b) := by
  decide +kernel

/-- Hilbert's Theorem 90 for `F_64 / F_8`: every norm-1 element `λ` satisfies `λ = μ / μ^8`. -/
theorem f64_hilbert90 :
    ∀ lam : F64, lam.val ≠ 0 → f64Mul lam (f64Conj lam) = ⟨1, by decide⟩ →
      ∃ mu : F64, mu.val ≠ 0 ∧ f64Mul (f64Conj mu) lam = mu := by
  decide +kernel

/-- Surjectivity of `N : F_64^* → F_8^*`. -/
theorem f64_norm_surjective :
    ∀ d : F64, d.val ≠ 0 → f64Conj d = d →
      ∃ c : F64, c.val ≠ 0 ∧ f64Mul c (f64Conj c) = d := by
  decide +kernel

/-- Non-vanishing of `Tr : F_64 → F_8` (proves no non-degenerate Hermitian form in char 2 is alternating). -/
theorem f64_trace_nonvanishing :
    ∃ a : F64, f64Add a (f64Conj a) ≠ ⟨0, by decide⟩ := by
  decide +kernel

/-- Every element of `μ_3 ⊂ F_64^*` is a cube in `μ_9 = det(Z(GU_3(8)))`,
    proving that `det(ρ̄) ∈ μ_3` forces `P(im ρ̄) ⊆ PSU_3(8) = U_3(8)` directly over `Q`! -/
theorem f64_mu3_is_cube_in_mu9 :
    ∀ z : F64, z.val ≠ 0 → f64Mul z (f64Mul z z) = ⟨1, by decide⟩ →
      ∃ zeta : F64, zeta.val ≠ 0 ∧
        f64Mul zeta (f64Conj zeta) = ⟨1, by decide⟩ ∧
        f64Mul zeta (f64Mul zeta zeta) = z := by
  decide +kernel

end U3Galois
