import U3Galois.Hermitian3

/-! Orthonormal bases for nonsingular Hermitian forms in dimension three.
The polarization argument works without dividing by two. -/

namespace U3Galois.UnitaryDescent
open Lean.Grind Mat3
variable {K : Type} [Field K]

def pair (σ : CoefficientInvolution K) (H : Mat3 K) (x y : Vec3 K) : K :=
  Vec3.dot x (H.apply (Vec3.conj σ y))

theorem pair_add_left (σ : CoefficientInvolution K) (H : Mat3 K) (x y z : Vec3 K) :
    pair σ H (x.add y) z = pair σ H x z + pair σ H y z := by
  simp only [pair, Vec3.dot, Vec3.add]; grind
theorem pair_sub_left (σ : CoefficientInvolution K) (H : Mat3 K) (x y z : Vec3 K) :
    pair σ H (x.sub y) z = pair σ H x z - pair σ H y z := by
  simp only [pair, Vec3.dot, Vec3.sub]; grind
theorem pair_scale_left (σ : CoefficientInvolution K) (H : Mat3 K) (a : K) (x y : Vec3 K) :
    pair σ H (x.scale a) y = a * pair σ H x y := by
  simp only [pair, Vec3.dot, Vec3.scale]; grind
theorem pair_add_right (σ : CoefficientInvolution K) (H : Mat3 K) (x y z : Vec3 K) :
    pair σ H x (y.add z) = pair σ H x y + pair σ H x z := by
  simp only [pair, Vec3.dot, Vec3.add, Vec3.conj, Mat3.apply, σ.add]; grind
theorem pair_sub_right (σ : CoefficientInvolution K) (H : Mat3 K) (x y z : Vec3 K) :
    pair σ H x (y.sub z) = pair σ H x y - pair σ H x z := by
  simp only [pair, Vec3.dot, Vec3.sub, Vec3.conj, Mat3.apply, σ.sub]; grind
theorem pair_scale_right (σ : CoefficientInvolution K) (H : Mat3 K) (a : K) (x y : Vec3 K) :
    pair σ H x (y.scale a) = σ.apply a * pair σ H x y := by
  simp only [pair, Vec3.dot, Vec3.scale, Vec3.conj, Mat3.apply, σ.mul]; grind
theorem pair_zero_left (σ : CoefficientInvolution K) (H : Mat3 K) (x : Vec3 K) :
    pair σ H Vec3.zero x = 0 := by simp [pair, Vec3.dot, Vec3.zero, Semiring.zero_mul, Semiring.add_zero]
theorem pair_zero_right (σ : CoefficientInvolution K) (H : Mat3 K) (x : Vec3 K) :
    pair σ H x Vec3.zero = 0 := by
  have h : Vec3.conj σ (Vec3.zero : Vec3 K) = Vec3.zero := by simp [Vec3.conj, Vec3.zero, σ.zero]
  unfold pair
  rw [h, apply_zero_vec]
  simp [Vec3.dot, Vec3.zero, Semiring.mul_zero, Semiring.add_zero]

theorem pair_star (σ : CoefficientInvolution K) (H : Mat3 K) (x y : Vec3 K) :
    σ.apply (pair σ H x y) = pair σ (star σ H) y x := by
  simp only [pair, Vec3.dot, Vec3.conj, Mat3.apply, star, conj, transpose, σ.mul, σ.add, σ.involution]
  grind

theorem pair_hermitian (σ : CoefficientInvolution K) (H : Mat3 K) (hH : Hermitian σ H)
    (x y : Vec3 K) : σ.apply (pair σ H x y) = pair σ H y x := by
  rw [pair_star, show star σ H = H from hH]

private theorem pair_nondegenerate (σ : CoefficientInvolution K) (H : Mat3 K) (hd : H.det ≠ 0)
    (x : Vec3 K) (h : ∀ y, pair σ H x y = 0) : x = Vec3.zero := by
  have h₀ := h Vec3.e0
  have h₁ := h Vec3.e1
  have h₂ := h Vec3.e2
  have hv : H.transpose.apply x = Vec3.zero := by
    simp only [pair, Vec3.e0, Vec3.e1, Vec3.e2, Vec3.dot, Vec3.conj, Mat3.apply, σ.one, σ.zero] at h₀ h₁ h₂
    simp only [transpose, Mat3.apply, Vec3.zero, Vec3.mk.injEq]
    grind
  have he := congrArg H.transpose.inverse.apply hv
  rw [← apply_mul, inv_mul _ (by rw [det_transpose]; exact hd), apply_one, apply_zero_vec] at he
  exact he

def NormSurjectivity (σ : CoefficientInvolution K) : Prop :=
  ∀ d : K, d ≠ 0 → σ.apply d = d → ∃ a : K, a * σ.apply a = d

private theorem norm_on_image (σ : CoefficientInvolution K) (H : Mat3 K) (hd : H.det ≠ 0)
    (s : K) (hs : σ.apply s ≠ s) (P : Vec3 K → Vec3 K)
    (hadd : ∀ x y, P (x.add y) = (P x).add (P y))
    (hscale : ∀ x, P (x.scale s) = (P x).scale s)
    (hpair : ∀ x y, pair σ H (P x) (P y) = pair σ H (P x) y)
    (hnz : ∃ x, P x ≠ Vec3.zero) :
    ∃ x, pair σ H (P x) (P x) ≠ 0 := by
  classical
  by_cases he : ∃ x, pair σ H (P x) (P x) ≠ 0
  · exact he
  · exfalso
    have allzero (x : Vec3 K) : pair σ H (P x) (P x) = 0 := by
      by_cases ht : pair σ H (P x) (P x) = 0
      · exact ht
      · exact False.elim (he ⟨x, ht⟩)
    obtain ⟨x, hx⟩ := hnz
    apply hx
    apply pair_nondegenerate σ H hd
    intro y
    have h₁ := allzero (x.add y)
    have h₂ := allzero (x.add (y.scale s))
    simp only [hadd, hscale, pair_add_left, pair_add_right, pair_scale_left, pair_scale_right,
      allzero] at h₁ h₂
    have hh : (σ.apply s - s) * pair σ H (P x) (P y) = 0 := by grind
    rw [← hpair x y]
    rcases Field.of_mul_eq_zero hh with h | h
    · exact False.elim (hs (by grind))
    · exact h

private theorem unit_on_image (σ : CoefficientInvolution K) (H : Mat3 K) (hH : Hermitian σ H)
    (hnorm : NormSurjectivity σ) (P : Vec3 K → Vec3 K)
    (h : ∃ x, pair σ H (P x) (P x) ≠ 0) :
    ∃ x a, pair σ H ((P x).scale a) ((P x).scale a) = 1 := by
  obtain ⟨x, hx⟩ := h
  let d := pair σ H (P x) (P x)
  have hfix : σ.apply d = d := pair_hermitian σ H hH (P x) (P x)
  have hi : d⁻¹ ≠ 0 := fun h => hx (Field.inv_eq_zero_iff.mp h)
  have hf : σ.apply d⁻¹ = d⁻¹ := by rw [σ.apply_inv, hfix]
  obtain ⟨a, ha⟩ := hnorm d⁻¹ hi hf
  refine ⟨x, a, ?_⟩
  rw [pair_scale_left, pair_scale_right, ← Semiring.mul_assoc]
  change (a * σ.apply a) * d = 1
  rw [ha, Field.inv_mul_cancel hx]

private def projection (σ : CoefficientInvolution K) (H : Mat3 K)
    (u v x : Vec3 K) : Vec3 K :=
  (x.sub (u.scale (pair σ H x u))).sub (v.scale (pair σ H x v))

private theorem projection_add (σ : CoefficientInvolution K) (H : Mat3 K)
    (u v x y : Vec3 K) :
    projection σ H u v (x.add y) = (projection σ H u v x).add (projection σ H u v y) := by
  simp only [projection, pair_add_left]
  simp only [Vec3.add, Vec3.sub, Vec3.scale]
  congr 1 <;> grind

private theorem projection_scale (σ : CoefficientInvolution K) (H : Mat3 K)
    (u v x : Vec3 K) (s : K) :
    projection σ H u v (x.scale s) = (projection σ H u v x).scale s := by
  simp only [projection, pair_scale_left]
  simp only [Vec3.sub, Vec3.scale]
  congr 1 <;> grind

private theorem projection_orthogonal (σ : CoefficientInvolution K) (H : Mat3 K)
    (hH : Hermitian σ H) (u v : Vec3 K) (hu : pair σ H u u = 1)
    (huv : pair σ H u v = 0) (hv : pair σ H v v = 1 ∨ v = Vec3.zero) (x : Vec3 K) :
    pair σ H (projection σ H u v x) u = 0 ∧ pair σ H (projection σ H u v x) v = 0 := by
  have hvu : pair σ H v u = 0 := by
    rw [← pair_hermitian σ H hH u v, huv, σ.zero]
  constructor
  · simp only [projection, pair_sub_left, pair_scale_left, hu, hvu]
    grind
  · rcases hv with hv | rfl
    · simp only [projection, pair_sub_left, pair_scale_left, huv, hv]
      grind
    · exact pair_zero_right σ H _

private theorem projection_pair (σ : CoefficientInvolution K) (H : Mat3 K)
    (hH : Hermitian σ H) (u v : Vec3 K) (hu : pair σ H u u = 1)
    (huv : pair σ H u v = 0) (hv : pair σ H v v = 1 ∨ v = Vec3.zero) (x y : Vec3 K) :
    pair σ H (projection σ H u v x) (projection σ H u v y) =
      pair σ H (projection σ H u v x) y := by
  obtain ⟨h₁, h₂⟩ := projection_orthogonal σ H hH u v hu huv hv x
  change pair σ H (projection σ H u v x)
      ((y.sub (u.scale (pair σ H y u))).sub (v.scale (pair σ H y v))) = _
  rw [pair_sub_right, pair_sub_right, pair_scale_right, pair_scale_right, h₁, h₂]
  grind

omit [Field K] in
private theorem matrix_eq_of_columns (A B : Mat3 K)
    (h₀ : A.col0 = B.col0) (h₁ : A.col1 = B.col1) (h₂ : A.col2 = B.col2) : A = B := by
  cases A; cases B
  simp only [col0, col1, col2, Vec3.mk.injEq, Mat3.mk.injEq] at *
  grind

private theorem projection_nonzero (σ : CoefficientInvolution K) (H : Mat3 K)
    (u v : Vec3 K) : ∃ x, projection σ H u v x ≠ Vec3.zero := by
  classical
  by_cases h : ∃ x, projection σ H u v x ≠ Vec3.zero
  · exact h
  · exfalso
    let M := ofColumns u v (Vec3.zero : Vec3 K)
    let co (x : Vec3 K) : Vec3 K := ⟨pair σ H x u, pair σ H x v, 0⟩
    let N := ofColumns (co Vec3.e0) (co Vec3.e1) (co Vec3.e2)
    have hclose (x : Vec3 K) : M.apply (co x) = x := by
      have hz : projection σ H u v x = Vec3.zero := by
        by_cases hx : projection σ H u v x = Vec3.zero
        · exact hx
        · exact False.elim (h ⟨x, hx⟩)
      have hx := congrArg Vec3.x hz
      have hy := congrArg Vec3.y hz
      have hz' := congrArg Vec3.z hz
      simp only [projection, Vec3.sub, Vec3.scale, Vec3.zero] at hx hy hz'
      cases x
      simp only [M, co, ofColumns, Mat3.apply, Vec3.zero]
      congr 1 <;> grind
    have he : M.mul N = Mat3.one :=
      matrix_eq_of_columns _ _ (by rw [col0_mul]; exact hclose Vec3.e0)
        (by rw [col1_mul]; exact hclose Vec3.e1) (by rw [col2_mul]; exact hclose Vec3.e2)
    have hm : M.det = 0 := by simp only [M, ofColumns, det, Vec3.zero]; grind
    have hdet := congrArg Mat3.det he
    rw [det_mul, hm, Semiring.zero_mul, det_one] at hdet
    exact Field.zero_ne_one hdet

private theorem unit_in_complement (σ : CoefficientInvolution K) (H : Mat3 K)
    (hd : H.det ≠ 0) (hH : Hermitian σ H) (s : K) (hs : σ.apply s ≠ s)
    (hnorm : NormSurjectivity σ) (u v : Vec3 K) (hu : pair σ H u u = 1)
    (huv : pair σ H u v = 0) (hv : pair σ H v v = 1 ∨ v = Vec3.zero) :
    ∃ w : Vec3 K, pair σ H w w = 1 ∧ pair σ H w u = 0 ∧ pair σ H w v = 0 := by
  let P := projection σ H u v
  have hn := norm_on_image σ H hd s hs P (projection_add σ H u v)
    (fun x => projection_scale σ H u v x s) (projection_pair σ H hH u v hu huv hv)
    (projection_nonzero σ H u v)
  obtain ⟨x, a, ha⟩ := unit_on_image σ H hH hnorm P hn
  obtain ⟨h₁,h₂⟩ := projection_orthogonal σ H hH u v hu huv hv x
  refine ⟨(P x).scale a, ha, ?_, ?_⟩
  · rw [pair_scale_left, show pair σ H (P x) u = 0 from h₁, Semiring.mul_zero]
  · rw [pair_scale_left, show pair σ H (P x) v = 0 from h₂, Semiring.mul_zero]

theorem congruence_columns (σ : CoefficientInvolution K) (H : Mat3 K) (u v w : Vec3 K) :
    let P := ofColumns u v w
    (P.transpose.mul H).mul (conj σ P) =
      ⟨pair σ H u u, pair σ H u v, pair σ H u w, pair σ H v u, pair σ H v v, pair σ H v w,
       pair σ H w u, pair σ H w v, pair σ H w w⟩ := by
  simp only [ofColumns, transpose, mul, conj, pair, Vec3.dot, Mat3.apply, Vec3.conj]
  congr 1 <;> grind

/-- Congruence to the identity, by Hermitian Gram--Schmidt over a field
whose quadratic norm is onto the nonzero fixed scalars. -/
theorem exists_orthonormal_basis (σ : CoefficientInvolution K) (H : Mat3 K)
    (hd : H.det ≠ 0) (hH : Hermitian σ H) (hnontriv : ∃ s, σ.apply s ≠ s)
    (hnorm : NormSurjectivity σ) :
    ∃ P : InvertibleMat3 K, (P.val.transpose.mul H).mul (conj σ P.val) = Mat3.one := by
  obtain ⟨s, hs⟩ := hnontriv
  have hn := norm_on_image σ H hd s hs id (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    ⟨Vec3.e0, by
      intro he
      have h := congrArg Vec3.x he
      exact Field.zero_ne_one h.symm⟩
  obtain ⟨x, a, ha⟩ := unit_on_image σ H hH hnorm id hn
  let u := x.scale a
  have hu : pair σ H u u = 1 := ha
  obtain ⟨v, hv, hvu, _⟩ := unit_in_complement σ H hd hH s hs hnorm u Vec3.zero hu
    (pair_zero_right σ H u) (Or.inr rfl)
  have huv : pair σ H u v = 0 := by rw [← pair_hermitian σ H hH v u, hvu, σ.zero]
  obtain ⟨w, hw, hwu, hwv⟩ := unit_in_complement σ H hd hH s hs hnorm u v hu huv (Or.inl hv)
  have huw : pair σ H u w = 0 := by rw [← pair_hermitian σ H hH w u, hwu, σ.zero]
  have hvw : pair σ H v w = 0 := by rw [← pair_hermitian σ H hH w v, hwv, σ.zero]
  let P := ofColumns u v w
  have hP : (P.transpose.mul H).mul (conj σ P) = Mat3.one := by
    rw [show P = ofColumns u v w from rfl, congruence_columns, hu, huv, huw, hvu, hv, hvw, hwu, hwv, hw]
    rfl
  have hPdet : P.det ≠ 0 := by
    intro hz
    have h := congrArg Mat3.det hP
    rw [det_mul, det_mul, det_transpose, hz, Semiring.zero_mul, Semiring.zero_mul, det_one] at h
    exact Field.zero_ne_one h
  exact ⟨⟨P, hPdet⟩, hP⟩

end U3Galois.UnitaryDescent
