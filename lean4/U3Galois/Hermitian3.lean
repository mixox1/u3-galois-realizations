import U3Galois.Matrix3Field

/-! Hermitian normalization and projective determinant descent in rank three. -/

namespace U3Galois
open Lean.Grind

theorem CoefficientInvolution.apply_inv {K : Type} [Field K] (σ : CoefficientInvolution K)
    (a : K) : σ.apply a⁻¹ = (σ.apply a)⁻¹ := by
  by_cases ha : a = 0
  · rw [ha, Field.inv_zero, σ.zero, Field.inv_zero]
  · apply Field.eq_inv_of_mul_eq_one
    rw [← σ.mul, Field.inv_mul_cancel ha, σ.one]

namespace UnitaryDescent
open Mat3
variable {K G : Type} [Field K]

def Preserves (σ : CoefficientInvolution K) (A H : Mat3 K) : Prop :=
  (A.transpose.mul H).mul (conj σ A) = H

def Hermitian (σ : CoefficientInvolution K) (H : Mat3 K) : Prop := star σ H = H

def ScalarCommutant (A : G → Mat3 K) : Prop :=
  ∀ X : Mat3 K, (∀ g, (A g).mul X = X.mul (A g)) → ∃ a : K, X = Mat3.one.scale a

theorem scale_injective_of_det (H : Mat3 K) (hH : H.det ≠ 0) :
    Function.Injective (fun a : K => H.scale a) := by
  intro x y he
  have h := congrArg (fun M : Mat3 K => M.mul H.inverse) he
  change (H.scale x).mul H.inverse = (H.scale y).mul H.inverse at h
  rw [scale_mul, scale_mul, mul_inv H hH] at h
  have hc := congrArg Mat3.a00 h
  simpa [Mat3.scale, Mat3.one, Semiring.mul_one] using hc

theorem transpose_mul_dual (A : Mat3 K) (ha : A.det ≠ 0) : A.transpose.mul A.dual = Mat3.one := by
  have h := congrArg Mat3.transpose (Mat3.adj_mul A)
  change (A.cof.transpose.mul A).transpose = (Mat3.one.scale A.det).transpose at h
  rw [transpose_mul, transpose_twice, transpose_scale] at h
  rw [dual, mul_scale, h, scale_scale, Field.inv_mul_cancel ha, scale_one]
  rfl

theorem preserves_of_intertwiner (σ : CoefficientInvolution K) (A H : Mat3 K)
    (ha : A.det ≠ 0) (h : A.dual.mul H = H.mul (conj σ A)) : Preserves σ A H := by
  unfold Preserves
  rw [mul_assoc, ← h, ← mul_assoc, transpose_mul_dual A ha, one_mul]

theorem preserves_scale (σ : CoefficientInvolution K) (A H : Mat3 K) (a : K)
    (h : Preserves σ A H) : Preserves σ A (H.scale a) := by
  unfold Preserves at *
  rw [mul_scale, scale_mul, h]

theorem preserves_star (σ : CoefficientInvolution K) (A H : Mat3 K)
    (h : Preserves σ A H) : Preserves σ A (star σ H) := by
  have he := congrArg (star σ) h
  unfold Preserves at h ⊢
  change star σ ((A.transpose.mul H).mul (conj σ A)) = star σ H at he
  have h₁ : star σ (conj σ A) = A.transpose := by simp [star]
  have h₂ : star σ A.transpose = conj σ A := by simp [star, conj_transpose]
  simpa only [star_mul, h₁, h₂, ← mul_assoc] using he

private theorem invariant_forms_proportional (σ : CoefficientInvolution K) (A : G → Mat3 K)
    (hA : ∀ g, (A g).det ≠ 0) (hscalar : ScalarCommutant A) (H J : Mat3 K) (hH : H.det ≠ 0)
    (h₁ : ∀ g, Preserves σ (A g) H) (h₂ : ∀ g, Preserves σ (A g) J) :
    ∃ a : K, J = H.scale a := by
  let X := H.inverse.mul J
  have hX : H.mul X = J := by rw [show X = H.inverse.mul J from rfl, ← mul_assoc, mul_inv H hH, one_mul]
  have hc (g : G) : (conj σ (A g)).mul X = X.mul (conj σ (A g)) := by
    have hn : ((A g).transpose.mul H).det ≠ 0 := by
      rw [det_mul, det_transpose]
      exact fun h => (Field.of_mul_eq_zero h).elim (hA g) hH
    apply left_cancel _ hn
    rw [← mul_assoc _ (conj σ (A g)) X, show ((A g).transpose.mul H).mul (conj σ (A g)) = H from h₁ g,
      hX, ← mul_assoc, mul_assoc (A g).transpose H X, hX]
    exact (h₂ g).symm
  have hc' (g : G) : (A g).mul (conj σ X) = (conj σ X).mul (A g) := by
    have he := congrArg (conj σ) (hc g)
    simpa only [conj_mul, conj_twice] using he
  obtain ⟨s, hs⟩ := hscalar _ hc'
  have he : X = Mat3.one.scale (σ.apply s) := by
    have hh := congrArg (conj σ) hs
    simpa only [conj_twice, conj_scale, conj_one] using hh
  refine ⟨σ.apply s, ?_⟩
  rw [← hX, he, mul_scale, mul_one]

/-- The quadratic Hilbert 90 equation, with the trace-zero case handled
using a nonfixed scalar. This proof applies in characteristic two. -/
theorem normalize_scalar (σ : CoefficientInvolution K) (hnontriv : ∃ b, σ.apply b ≠ b)
    (lam : K) (hlam : σ.apply lam * lam = 1) :
    ∃ mu : K, mu ≠ 0 ∧ σ.apply mu * lam = mu := by
  by_cases h : 1 + lam = 0
  · obtain ⟨b, hb⟩ := hnontriv
    refine ⟨b - σ.apply b, ?_, ?_⟩
    · intro hz
      apply hb
      grind
    · rw [σ.sub, σ.involution]
      have hl : lam = -1 := by grind
      rw [hl]
      grind
  · refine ⟨1 + lam, h, ?_⟩
    rw [σ.add, σ.one, Semiring.right_distrib, Semiring.one_mul, hlam]
    exact Semiring.add_comm _ _

theorem exists_invariant_hermitian (σ : CoefficientInvolution K) (hnontriv : ∃ b, σ.apply b ≠ b)
    (A : G → Mat3 K) (hA : ∀ g, (A g).det ≠ 0) (hscalar : ScalarCommutant A)
    (H : Mat3 K) (hH : H.det ≠ 0) (hinv : ∀ g, Preserves σ (A g) H) :
    ∃ J : Mat3 K, J.det ≠ 0 ∧ Hermitian σ J ∧ ∀ g, Preserves σ (A g) J := by
  obtain ⟨lam, hlam⟩ := invariant_forms_proportional σ A hA hscalar H (star σ H) hH hinv
    (fun g => preserves_star σ (A g) H (hinv g))
  have hnorm : σ.apply lam * lam = 1 := by
    have he := congrArg (star σ) hlam
    rw [star_twice, star_scale, hlam, scale_scale] at he
    exact (scale_injective_of_det H hH ((scale_one H).trans he)).symm
  obtain ⟨mu, hmu, hmueq⟩ := normalize_scalar σ hnontriv lam hnorm
  refine ⟨H.scale mu, ?_, ?_, fun g => preserves_scale σ (A g) H mu (hinv g)⟩
  · rw [det_scale]
    intro hz
    rcases Field.of_mul_eq_zero hz with hz | hz
    · rcases Field.of_mul_eq_zero hz with hz | hz
      · exact (Field.of_mul_eq_zero hz).elim hmu hmu
      · exact hmu hz
    · exact hH hz
  · unfold Hermitian
    rw [star_scale, hlam, scale_scale, hmueq]

def Unitary (σ : CoefficientInvolution K) (A : Mat3 K) : Prop := Preserves σ A Mat3.one
def SpecialUnitary (σ : CoefficientInvolution K) (A : Mat3 K) : Prop := Unitary σ A ∧ A.det = 1
def NormOne (σ : CoefficientInvolution K) (a : K) : Prop := a * σ.apply a = 1
def NormCube (σ : CoefficientInvolution K) (d : K) : Prop :=
  ∃ a : K, NormOne σ a ∧ a*a*a = d

theorem norm_one_ne_zero (σ : CoefficientInvolution K) {a : K} (h : NormOne σ a) : a ≠ 0 := by
  intro ha
  unfold NormOne at h
  rw [ha, Semiring.zero_mul] at h
  exact Field.zero_ne_one h

theorem norm_one_inv (σ : CoefficientInvolution K) {a : K} (h : NormOne σ a) : NormOne σ a⁻¹ := by
  unfold NormOne at *
  rw [σ.apply_inv, ← Field.inv_mul, h, Field.inv_one]

theorem det_norm_one (σ : CoefficientInvolution K) (A : Mat3 K) (h : Unitary σ A) :
    NormOne σ A.det := by
  have hd := congrArg Mat3.det h
  unfold NormOne
  change ((A.transpose.mul Mat3.one).mul (conj σ A)).det = (Mat3.one : Mat3 K).det at hd
  simpa only [det_mul, det_transpose, det_conj, det_one, Semiring.mul_one] using hd

theorem unitary_rescale (σ : CoefficientInvolution K) (A : Mat3 K) (a : K)
    (h : Unitary σ A) (ha : NormOne σ a) : Unitary σ (A.scale a) := by
  unfold Unitary Preserves at *
  unfold NormOne at ha
  rw [transpose_scale, conj_scale, scale_mul, mul_scale, scale_mul, scale_scale,
    CommSemiring.mul_comm (σ.apply a), ha, scale_one]
  exact h

abbrev InvertibleMat3 (K : Type) [Field K] := {A : Mat3 K // A.det ≠ 0}

def ScalarEquivalent (A B : InvertibleMat3 K) : Prop :=
  ∃ a : K, a ≠ 0 ∧ B.val = A.val.scale a

private theorem scalar_refl (A : InvertibleMat3 K) : ScalarEquivalent A A :=
  ⟨1, fun h => Field.zero_ne_one h.symm, (scale_one _).symm⟩

private theorem scalar_symm {A B : InvertibleMat3 K} (h : ScalarEquivalent A B) : ScalarEquivalent B A := by
  obtain ⟨a, ha, he⟩ := h
  refine ⟨a⁻¹, fun h => ha (Field.inv_eq_zero_iff.mp h), ?_⟩
  rw [he, scale_scale, Field.inv_mul_cancel ha, scale_one]

private theorem scalar_trans {A B C : InvertibleMat3 K}
    (h₁ : ScalarEquivalent A B) (h₂ : ScalarEquivalent B C) : ScalarEquivalent A C := by
  obtain ⟨a, ha, he⟩ := h₁
  obtain ⟨b, hb, hf⟩ := h₂
  exact ⟨b*a, fun h => (Field.of_mul_eq_zero h).elim hb ha, by rw [hf, he, scale_scale]⟩

def scalarSetoid (K : Type) [Field K] : Setoid (InvertibleMat3 K) :=
  ⟨ScalarEquivalent, scalar_refl, scalar_symm, scalar_trans⟩

abbrev ProjectiveMat3 (K : Type) [Field K] := Quotient (scalarSetoid K)
def project (A : InvertibleMat3 K) : ProjectiveMat3 K := Quotient.mk _ A

/-- The image of the determinant-one unitary matrices in the projective
linear group, realized using its scalar-equivalence classes. -/
def InPSU (σ : CoefficientInvolution K) (x : ProjectiveMat3 K) : Prop :=
  ∃ A : InvertibleMat3 K, SpecialUnitary σ A.val ∧ project A = x

theorem projective_of_norm_cube (σ : CoefficientInvolution K) (A : InvertibleMat3 K)
    (h : Unitary σ A.val) (hd : NormCube σ A.val.det) : InPSU σ (project A) := by
  obtain ⟨ζ, hn, hζ⟩ := hd
  have hζnz := norm_one_ne_zero σ hn
  have hB : (A.val.scale ζ⁻¹).det = 1 := by
    rw [det_scale, ← hζ, ← Field.inv_mul, ← Field.inv_mul]
    apply Field.inv_mul_cancel
    intro he
    rcases Field.of_mul_eq_zero he with he | he
    · exact (Field.of_mul_eq_zero he).elim hζnz hζnz
    · exact hζnz he
  let B : InvertibleMat3 K := ⟨A.val.scale ζ⁻¹, by rw [hB]; exact fun h => Field.zero_ne_one h.symm⟩
  refine ⟨B, ⟨unitary_rescale σ A.val ζ⁻¹ h (norm_one_inv σ hn), hB⟩, ?_⟩
  exact (@Quotient.sound _ (scalarSetoid K) A B
    ⟨ζ⁻¹, fun hz => hζnz (Field.inv_eq_zero_iff.mp hz), rfl⟩).symm

theorem projective_iff_norm_cube (σ : CoefficientInvolution K) (A : InvertibleMat3 K)
    (hA : Unitary σ A.val) : InPSU σ (project A) ↔ NormCube σ A.val.det := by
  refine ⟨?_, projective_of_norm_cube σ A hA⟩
  rintro ⟨B, ⟨hB, hd⟩, he⟩
  have hBA : ScalarEquivalent B A := Quotient.exact he
  obtain ⟨c, _, hc⟩ := scalar_symm hBA
  have hn : NormOne σ c := by
    unfold Unitary Preserves at hA hB
    rw [hc, transpose_scale, conj_scale, scale_mul, mul_scale, scale_mul, scale_scale, hA] at hB
    have h := congrArg Mat3.a00 hB
    unfold NormOne
    simpa only [Mat3.scale, Mat3.one, Semiring.mul_one, CommSemiring.mul_comm (σ.apply c)] using h
  refine ⟨c⁻¹, norm_one_inv σ hn, ?_⟩
  rw [hc, det_scale] at hd
  rw [← Field.inv_mul, ← Field.inv_mul]
  symm
  rw [CommSemiring.mul_comm] at hd
  exact Field.eq_inv_of_mul_eq_one hd

end UnitaryDescent
end U3Galois
