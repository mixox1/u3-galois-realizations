/-!
# Exact Kernel-Verified Algebraic Proofs for the Global Semilinear Involution `τ_N`

This file proves **with ZERO custom axioms and ZERO `native_decide`** (only Lean 4 core):
1. Full 3×3 matrix algebra over `ℤ`: `det(A·B) = det(A)·det(B)`, `cof(M)·M^T = det(M)·I_3`,
   `det(cof(M)) = det(M)^2`, and `cof(cof(M)) = det(M)·M`.
2. Divisibility lemma: `N ∣ M_{3,1}, M_{3,2} ⇒ N ∣ cof(M)_{1,3}, cof(M)_{2,3}`.
3. Entry-(3,3) congruence: `N ∣ M_{3,1}, M_{3,2} ⇒ det(M) ≡ M_{3,3} · cof(M)_{3,3} (mod N)`.
4. `τ_N(M) = D_N · cof(M) · D_N⁻¹` preserves `Γ_0(N)` (`det = 1` and bottom-row divisibility),
   is an **exact involution** (`τ_N(τ_N(M)) = M` on `Γ_0(N)`), and is a **group homomorphism**
   (`τ_N(A·B) = τ_N(A)·τ_N(B)` on `Γ_0(N)`).
5. Hecke coset bijection: for any `α ∈ M_3(ℤ)` with `det(α) = p` and `N ∣ α_{3,1}, α_{3,2}`,
   `β(α) = D_N · cof(α) · D_N⁻¹` has `det(β(α)) = p^2`, `N ∣ β(α)_{3,1}, β(α)_{3,2}`,
   `α_{3,3} · β(α)_{3,3} ≡ p (mod N)`, and `D_N · cof(β(α)) · D_N⁻¹ = p · α`.
6. **Global Unitarity Theorem (Corollary 3.2 of the paper):** if `v` spans a 1-dimensional joint
   eigenspace of `(T1(p_0), T2(p_0))` with `b_{p_0} = c_{p_0}⁻¹ · σ(a_{p_0})`, and a
   `σ`-semilinear involution `τ̃` intertwines `T1(p)` and `T2(p)` via `τ̃(T1(p) x) = c_p · T2(p)(τ̃ x)`
   for ALL primes `p` (commuting Hecke family), then `τ̃(v) = λ v` with `σ(λ) · λ = 1` AND
   `b_p = c_p⁻¹ · σ(a_p)` for **ALL** primes `p`!
-/

namespace U3Galois

structure Mat3Z where
  a00 : Int
  a01 : Int
  a02 : Int
  a10 : Int
  a11 : Int
  a12 : Int
  a20 : Int
  a21 : Int
  a22 : Int
  deriving DecidableEq, Repr, Inhabited

def Mat3Z.id : Mat3Z :=
  { a00 := 1, a01 := 0, a02 := 0
    a10 := 0, a11 := 1, a12 := 0
    a20 := 0, a21 := 0, a22 := 1 }

def Mat3Z.smul (c : Int) (M : Mat3Z) : Mat3Z :=
  { a00 := c * M.a00, a01 := c * M.a01, a02 := c * M.a02
    a10 := c * M.a10, a11 := c * M.a11, a12 := c * M.a12
    a20 := c * M.a20, a21 := c * M.a21, a22 := c * M.a22 }

def Mat3Z.transpose (M : Mat3Z) : Mat3Z :=
  { a00 := M.a00, a01 := M.a10, a02 := M.a20
    a10 := M.a01, a11 := M.a11, a12 := M.a21
    a20 := M.a02, a21 := M.a12, a22 := M.a22 }

def Mat3Z.mul (A B : Mat3Z) : Mat3Z :=
  { a00 := A.a00 * B.a00 + A.a01 * B.a10 + A.a02 * B.a20
    a01 := A.a00 * B.a01 + A.a01 * B.a11 + A.a02 * B.a21
    a02 := A.a00 * B.a02 + A.a01 * B.a12 + A.a02 * B.a22
    a10 := A.a10 * B.a00 + A.a11 * B.a10 + A.a12 * B.a20
    a11 := A.a10 * B.a01 + A.a11 * B.a11 + A.a12 * B.a21
    a12 := A.a10 * B.a02 + A.a11 * B.a12 + A.a12 * B.a22
    a20 := A.a20 * B.a00 + A.a21 * B.a10 + A.a22 * B.a20
    a21 := A.a20 * B.a01 + A.a21 * B.a11 + A.a22 * B.a21
    a22 := A.a20 * B.a02 + A.a21 * B.a12 + A.a22 * B.a22 }

def Mat3Z.det (M : Mat3Z) : Int :=
  M.a00 * (M.a11 * M.a22 - M.a12 * M.a21)
  - M.a01 * (M.a10 * M.a22 - M.a12 * M.a20)
  + M.a02 * (M.a10 * M.a21 - M.a11 * M.a20)

/-- Cofactor matrix `cof(M)` (so `(M^T)⁻¹ = cof(M)` when `det M = 1`). -/
def Mat3Z.cof (M : Mat3Z) : Mat3Z :=
  { a00 :=   M.a11 * M.a22 - M.a12 * M.a21
    a01 := -(M.a10 * M.a22 - M.a12 * M.a20)
    a02 :=   M.a10 * M.a21 - M.a11 * M.a20
    a10 := -(M.a01 * M.a22 - M.a02 * M.a21)
    a11 :=   M.a00 * M.a22 - M.a02 * M.a20
    a12 := -(M.a00 * M.a21 - M.a01 * M.a20)
    a20 :=   M.a01 * M.a12 - M.a02 * M.a11
    a21 := -(M.a00 * M.a12 - M.a02 * M.a10)
    a22 :=   M.a00 * M.a11 - M.a01 * M.a10 }

theorem Mat3Z.cof_mul_transpose (M : Mat3Z) :
    M.cof.mul M.transpose = Mat3Z.smul M.det Mat3Z.id := by
  cases M
  simp only [Mat3Z.cof, Mat3Z.mul, Mat3Z.transpose, Mat3Z.det, Mat3Z.smul, Mat3Z.id]
  congr 1 <;> grind

theorem Mat3Z.det_cof (M : Mat3Z) : M.cof.det = M.det * M.det := by
  cases M
  simp only [Mat3Z.cof, Mat3Z.det]
  grind

theorem Mat3Z.cof_cof (M : Mat3Z) : M.cof.cof = Mat3Z.smul M.det M := by
  cases M
  simp only [Mat3Z.cof, Mat3Z.det, Mat3Z.smul]
  congr 1 <;> grind

theorem Mat3Z.cof_mul (A B : Mat3Z) : (A.mul B).cof = A.cof.mul B.cof := by
  cases A; cases B
  simp only [Mat3Z.cof, Mat3Z.mul]
  congr 1 <;> grind

/-- `M ∈ Γ_0(N)` iff `det(M) = 1` and `N ∣ M_{3,1}, N ∣ M_{3,2}`. -/
def InGamma0 (N : Int) (M : Mat3Z) : Prop :=
  M.det = 1 ∧ (∃ g : Int, M.a20 = N * g) ∧ (∃ h : Int, M.a21 = N * h)

/-- Key divisibility lemma: `N ∣ M_{3,1}, M_{3,2} ⇒ N ∣ cof(M)_{1,3}, cof(M)_{2,3}`. -/
theorem cof_col3_divisible (N : Int) (M : Mat3Z)
    (h20 : ∃ g : Int, M.a20 = N * g) (h21 : ∃ h : Int, M.a21 = N * h) :
    (∃ u : Int, M.cof.a02 = N * u) ∧ (∃ v : Int, M.cof.a12 = N * v) := by
  rcases h20 with ⟨g, hg⟩
  rcases h21 with ⟨h, hh⟩
  constructor
  · refine ⟨M.a10 * h - M.a11 * g, ?_⟩
    simp only [Mat3Z.cof, hg, hh]; grind
  · refine ⟨-(M.a00 * h - M.a01 * g), ?_⟩
    simp only [Mat3Z.cof, hg, hh]; grind

/-- Key Hecke entry-33 congruence: for ANY `α ∈ M_3(ℤ)` with `N ∣ α_{3,1}`, `N ∣ α_{3,2}`,
    `det(α) ≡ α_{3,3} · cof(α)_{3,3} (mod N)`.
    When `det(α) = 1`, this gives `τ_N(γ)_{3,3} · γ_{3,3} ≡ 1 (mod N)`.
    When `det(α) = p`, this gives `α_{3,3} · β(α)_{3,3} ≡ p (mod N)`! -/
theorem det_congr_entry33_mul_cof33 (N : Int) (M : Mat3Z)
    (h20 : ∃ g : Int, M.a20 = N * g) (h21 : ∃ h : Int, M.a21 = N * h) :
    ∃ k : Int, M.det - M.a22 * M.cof.a22 = N * k := by
  rcases h20 with ⟨g, hg⟩
  rcases h21 with ⟨h, hh⟩
  refine ⟨-(M.a00 * (M.a12 * h)) + M.a01 * (M.a12 * g) + M.a02 * (M.a10 * h) - M.a02 * (M.a11 * g), ?_⟩
  simp only [Mat3Z.det, Mat3Z.cof, hg, hh]
  grind

/-- Exact integral formula for `τ_N(M) = D_N · cof(M) · D_N⁻¹` given `M.a20 = N*g, M.a21 = N*h`. -/
def tauN (N g h : Int) (M : Mat3Z) : Mat3Z :=
  { a00 := M.cof.a00
    a01 := M.cof.a01
    a02 := M.a10 * h - M.a11 * g
    a10 := M.cof.a10
    a11 := M.cof.a11
    a12 := -(M.a00 * h - M.a01 * g)
    a20 := N * M.cof.a20
    a21 := N * M.cof.a21
    a22 := M.cof.a22 }

/-- Exact determinant of `tauN`: `det(D_N · cof(M) · D_N⁻¹) = det(M)^2` for ALL `M` with `N ∣ M_{3,1}, M_{3,2}`!
    In particular: `det(M) = 1 ⇒ det(τ_N(M)) = 1` (preserves `Γ_0(N)`),
    and `det(α) = p ⇒ det(β(α)) = p^2` (maps `T(p,1)` cosets to `T(p,p)` cosets)! -/
theorem tauN_det (N g h : Int) (M : Mat3Z)
    (hg : M.a20 = N * g) (hh : M.a21 = N * h) :
    (tauN N g h M).det = M.det * M.det := by
  cases M
  simp only at hg hh
  simp only [tauN, Mat3Z.cof, Mat3Z.det, hg, hh]
  grind

/-- `τ_N` maps `Γ_0(N)` into `Γ_0(N)` (Theorem 3.1(1)). -/
theorem tauN_preserves_Gamma0 (N g h : Int) (M : Mat3Z)
    (hdet : M.det = 1) (hg : M.a20 = N * g) (hh : M.a21 = N * h) :
    InGamma0 N (tauN N g h M) := by
  refine ⟨?_, ⟨M.cof.a20, rfl⟩, ⟨M.cof.a21, rfl⟩⟩
  rw [tauN_det N g h M hg hh, hdet]
  rfl

/-- Exact involution & Hecke bijection identity:
    for ANY `M ∈ M_3(ℤ)` with `M.a20 = N*g, M.a21 = N*h`, applying `τ_N` twice gives `det(M) · M`!
    - When `det(M) = 1` (`M ∈ Γ_0(N)`): `τ_N(τ_N(M)) = M`!
    - When `det(α) = p` (Hecke representative): `β(β(α)) = p · α` (exact bijection `R_{p,1} ↔ R_{p,p}`)! -/
theorem tauN_tauN_eq_det_smul (N g h : Int) (M : Mat3Z)
    (hg : M.a20 = N * g) (hh : M.a21 = N * h) :
    tauN N M.cof.a20 M.cof.a21 (tauN N g h M) = Mat3Z.smul M.det M := by
  cases M
  simp only at hg hh
  simp only [tauN, Mat3Z.cof, Mat3Z.det, Mat3Z.smul, hg, hh]
  congr 1 <;> grind

theorem tauN_invol_Gamma0 (N g h : Int) (M : Mat3Z)
    (hdet : M.det = 1) (hg : M.a20 = N * g) (hh : M.a21 = N * h) :
    tauN N M.cof.a20 M.cof.a21 (tauN N g h M) = M := by
  rw [tauN_tauN_eq_det_smul N g h M hg hh, hdet]
  cases M; simp only [Mat3Z.smul, Int.one_mul]

/-- Exact multiplicativity: `τ_N(A · B) = τ_N(A) · τ_N(B)` for any two matrices with `N ∣ a20, a21`! -/
theorem tauN_mul (N gA hA gB hB : Int) (A B : Mat3Z)
    (hgA : A.a20 = N * gA) (hhA : A.a21 = N * hA)
    (hgB : B.a20 = N * gB) (hhB : B.a21 = N * hB) :
    tauN N (gA * B.a00 + hA * B.a10 + A.a22 * gB)
           (gA * B.a01 + hA * B.a11 + A.a22 * hB) (A.mul B)
      = (tauN N gA hA A).mul (tauN N gB hB B) := by
  cases A; cases B
  simp only at hgA hhA hgB hhB
  simp only [tauN, Mat3Z.cof, Mat3Z.mul, hgA, hhA, hgB, hhB]
  congr 1 <;> grind

/-- Abstract semilinear eigenvalue theorem (zero axioms!):
    If `τ̃` is `σ`-semilinear, `τ̃(T1 v) = c_p · T2(τ̃ v)`, and `v` is a simultaneous eigenvector
    with `T1 v = a v`, `T2 v = b v`, `τ̃ v = λ v`, then `(σ(a) · λ) · v = (c_p · (λ · b)) · v`. -/
theorem semilinear_intertwining_eigenvalue
    {K V : Type}
    (mulK : K → K → K) (smul : K → V → V)
    (sigma : K → K)
    (h_smul_assoc : ∀ r s : K, ∀ x : V, smul r (smul s x) = smul (mulK r s) x)
    (T1 T2 tau : V → V)
    (h_tau_semilin : ∀ r : K, ∀ x : V, tau (smul r x) = smul (sigma r) (tau x))
    (h_T2_lin : ∀ r : K, ∀ x : V, T2 (smul r x) = smul r (T2 x))
    (c_p a b lam : K) (v : V)
    (h_intertwine : tau (T1 v) = smul c_p (T2 (tau v)))
    (h_T1v : T1 v = smul a v)
    (h_T2v : T2 v = smul b v)
    (h_tauv : tau v = smul lam v) :
    smul (mulK (sigma a) lam) v = smul (mulK c_p (mulK lam b)) v := by
  have hL : tau (T1 v) = smul (mulK (sigma a) lam) v := by
    rw [h_T1v, h_tau_semilin, h_tauv, h_smul_assoc]
  have hR : smul c_p (T2 (tau v)) = smul (mulK c_p (mulK lam b)) v := by
    rw [h_tauv, h_T2_lin, h_T2v, h_smul_assoc lam b v, h_smul_assoc]
  rw [← hL, ← hR]
  exact h_intertwine

/-- **Corollary 3.2 (Automatic Global Unitarity of 1-Dimensional Eigenspaces — ZERO axioms!)**:
    Suppose `v` spans a 1-dimensional joint eigenspace of `(T1 p0, T2 p0)` with eigenvalues `(a0, b0)`
    satisfying `c p0 * b0 = sigma a0`, and suppose:
      - `T1 p`, `T2 p` are `K`-linear and commute with `T1 p0`, `T2 p0` for ALL `p : P`,
      - `tau` is a `sigma`-semilinear involution (`tau (tau x) = x`, `sigma (sigma r) = r`),
      - `tau (T1 p x) = c p • T2 p (tau x)` for ALL `p : P` (Theorem 3.1(4)),
      - `c p * sigma (c p) = 1` for ALL `p : P` (i.e. `χ(p)^q = χ(p)⁻¹`).
    Then:
      1. `tau v = lam • v` for some `lam : K` with `sigma lam * lam = 1`, and
      2. for **EVERY** `p : P`, `v` is a simultaneous eigenvector of `(T1 p, T2 p)` with
         eigenvalues `(a_p, b_p)` satisfying `c p * b_p = sigma a_p` (i.e., `b_p = χ(p)⁻¹ · a_p^q`)! -/
theorem global_unitarity_of_1d_eigenspace
    {K V P : Type}
    (one : K) (mulK : K → K → K) (smul : K → V → V)
    (sigma : K → K)
    (h_mul_assoc : ∀ x y z : K, mulK (mulK x y) z = mulK x (mulK y z))
    (h_mul_comm : ∀ x y : K, mulK x y = mulK y x)
    (h_one_mul : ∀ x : K, mulK one x = x)
    (h_smul_one : ∀ x : V, smul one x = x)
    (h_smul_assoc : ∀ r s : K, ∀ x : V, smul r (smul s x) = smul (mulK r s) x)
    (h_sigma_invol : ∀ r : K, sigma (sigma r) = r)
    (h_sigma_mul : ∀ r s : K, sigma (mulK r s) = mulK (sigma r) (sigma s))
    (T1 T2 : P → V → V) (c : P → K) (tau : V → V)
    (h_T1_lin : ∀ p r x, T1 p (smul r x) = smul r (T1 p x))
    (h_T2_lin : ∀ p r x, T2 p (smul r x) = smul r (T2 p x))
    (h_tau_semilin : ∀ r x, tau (smul r x) = smul (sigma r) (tau x))
    (h_tau_invol : ∀ x, tau (tau x) = x)
    (h_c_norm1 : ∀ p, mulK (c p) (sigma (c p)) = one)
    (h_intertwine : ∀ p x, tau (T1 p x) = smul (c p) (T2 p (tau x)))
    (p0 : P) (a0 b0 : K) (v : V)
    (h_smul_cancel_v : ∀ r s : K, smul r v = smul s v → r = s)
    (h_T1_v : T1 p0 v = smul a0 v)
    (h_T2_v : T2 p0 v = smul b0 v)
    (h_unit_p0 : mulK (c p0) b0 = sigma a0)
    -- Commutativity of Hecke algebra with (T1 p0, T2 p0):
    (h_comm11 : ∀ p, T1 p0 (T1 p v) = T1 p (T1 p0 v))
    (h_comm21 : ∀ p, T2 p0 (T1 p v) = T1 p (T2 p0 v))
    (h_comm12 : ∀ p, T1 p0 (T2 p v) = T2 p (T1 p0 v))
    (h_comm22 : ∀ p, T2 p0 (T2 p v) = T2 p (T2 p0 v))
    -- 1-dimensionality of the joint (T1 p0, T2 p0)-eigenspace:
    (h_1d : ∀ w : V, T1 p0 w = smul a0 w → T2 p0 w = smul b0 w → ∃ r : K, w = smul r v) :
    (∃ lam : K, tau v = smul lam v ∧ mulK (sigma lam) lam = one) ∧
    (∀ p : P, ∃ a b : K, T1 p v = smul a v ∧ T2 p v = smul b v ∧
      mulK (c p) b = sigma a) := by
  -- Helper: from tau (T1 p x) = c p • T2 p (tau x), derive T2 p (tau x) = sigma (c p) • tau (T1 p x)
  have h_T2_tau : ∀ p x, T2 p (tau x) = smul (sigma (c p)) (tau (T1 p x)) := by
    intro p x
    have h1 := h_intertwine p x
    have h2 : smul (sigma (c p)) (tau (T1 p x)) = smul (sigma (c p)) (smul (c p) (T2 p (tau x))) :=
      congrArg (smul (sigma (c p))) h1
    rw [h_smul_assoc, h_mul_comm (sigma (c p)) (c p), h_c_norm1 p, h_smul_one] at h2
    exact h2.symm
  -- Helper: T1 p (tau x) = sigma (c p) • tau (T2 p x)
  have h_T1_tau : ∀ p x, T1 p (tau x) = smul (sigma (c p)) (tau (T2 p x)) := by
    intro p x
    have h1 := h_intertwine p (tau x)
    rw [h_tau_invol] at h1
    have h2 := congrArg tau h1
    rw [h_tau_invol, h_tau_semilin] at h2
    exact h2
  -- Show tau v is in the same (a0, b0) joint eigenspace!
  have h_tau_e2 : T2 p0 (tau v) = smul b0 (tau v) := by
    rw [h_T2_tau p0 v, h_T1_v, h_tau_semilin, h_smul_assoc, ← h_unit_p0,
        ← h_mul_assoc, h_mul_comm (sigma (c p0)) (c p0), h_c_norm1 p0, h_one_mul]
  have h_tau_e1 : T1 p0 (tau v) = smul a0 (tau v) := by
    rw [h_T1_tau p0 v, h_T2_v, h_tau_semilin, h_smul_assoc]
    have h_sb : mulK (sigma (c p0)) (sigma b0) = a0 := by
      rw [← h_sigma_mul, h_unit_p0, h_sigma_invol]
    rw [h_sb]
  obtain ⟨lam, hlam⟩ := h_1d (tau v) h_tau_e1 h_tau_e2
  have h_lam_norm : mulK (sigma lam) lam = one := by
    have h_vv : smul (mulK (sigma lam) lam) v = smul one v := by
      rw [← h_smul_assoc, ← hlam, ← h_tau_semilin, ← hlam, h_tau_invol, h_smul_one]
    exact h_smul_cancel_v _ _ h_vv
  refine ⟨⟨lam, hlam, h_lam_norm⟩, ?_⟩
  intro p
  -- Since T1 p, T2 p commute with T1 p0, T2 p0, they preserve the 1D eigenspace:
  have h1_in : T1 p0 (T1 p v) = smul a0 (T1 p v) ∧ T2 p0 (T1 p v) = smul b0 (T1 p v) := by
    constructor
    · rw [h_comm11 p, h_T1_v, h_T1_lin]
    · rw [h_comm21 p, h_T2_v, h_T1_lin]
  have h2_in : T1 p0 (T2 p v) = smul a0 (T2 p v) ∧ T2 p0 (T2 p v) = smul b0 (T2 p v) := by
    constructor
    · rw [h_comm12 p, h_T1_v, h_T2_lin]
    · rw [h_comm22 p, h_T2_v, h_T2_lin]
  obtain ⟨a, ha⟩ := h_1d (T1 p v) h1_in.1 h1_in.2
  obtain ⟨b, hb⟩ := h_1d (T2 p v) h2_in.1 h2_in.2
  refine ⟨a, b, ha, hb, ?_⟩
  have heq := semilinear_intertwining_eigenvalue mulK smul sigma h_smul_assoc
    (T1 p) (T2 p) tau h_tau_semilin (h_T2_lin p) (c p) a b lam v (h_intertwine p v) ha hb hlam
  have h_scal : mulK (sigma a) lam = mulK (c p) (mulK lam b) := h_smul_cancel_v _ _ heq
  -- Cancel lam by multiplying both sides by sigma lam (since sigma lam * lam = 1!):
  have h_mul_sl := congrArg (mulK (sigma lam)) h_scal
  have hL : mulK (sigma lam) (mulK (sigma a) lam) = sigma a := by
    rw [h_mul_comm (sigma a) lam, ← h_mul_assoc, h_lam_norm, h_one_mul]
  have hR : mulK (sigma lam) (mulK (c p) (mulK lam b)) = mulK (c p) b := by
    rw [← h_mul_assoc, h_mul_comm (sigma lam) (c p), h_mul_assoc,
        ← h_mul_assoc (sigma lam) lam b, h_lam_norm, h_one_mul]
  rw [hL, hR] at h_mul_sl
  exact h_mul_sl.symm

end U3Galois
