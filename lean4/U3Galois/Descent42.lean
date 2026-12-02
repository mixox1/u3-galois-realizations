import U3Galois.Orthonormal3

/-! The unitary descent on a coefficient-field model of the residual
representation. This file gives explicit interfaces for the two applications
of arithmetic comparison used in Proposition 4.2. -/

namespace U3Galois.UnitaryDescent
open Lean.Grind Mat3
variable {K G P : Type} [Field K]

def conjugate (Q : InvertibleMat3 K) (A : Mat3 K) : Mat3 K :=
  (Q.val.inverse.mul A).mul Q.val

theorem conjugate_commutes (Q : InvertibleMat3 K) (A : Mat3 K) :
    Q.val.mul (conjugate Q A) = A.mul Q.val := by
  rw [conjugate, ← mul_assoc Q.val _ Q.val, ← mul_assoc Q.val Q.val.inverse A,
    mul_inv _ Q.property, one_mul]

theorem conjugate_mul (Q : InvertibleMat3 K) (A B : Mat3 K) :
    conjugate Q (A.mul B) = (conjugate Q A).mul (conjugate Q B) := by
  apply left_cancel Q.val Q.property
  rw [conjugate_commutes Q (A.mul B), ← mul_assoc Q.val, conjugate_commutes Q A,
    mul_assoc A Q.val, conjugate_commutes Q B, ← mul_assoc]

theorem det_conjugate (Q : InvertibleMat3 K) (A : Mat3 K) : (conjugate Q A).det = A.det := by
  have hh := congrArg Mat3.det (conjugate_commutes Q A)
  rw [det_mul, det_mul, CommSemiring.mul_comm A.det] at hh
  have h := congrArg (Q.val.det⁻¹ * ·) hh
  simpa only [← Semiring.mul_assoc, Field.inv_mul_cancel Q.property, Semiring.one_mul] using h

private theorem preserves_conjugate (σ : CoefficientInvolution K) (H A : Mat3 K)
    (Q : InvertibleMat3 K) (hA : Preserves σ A H)
    (hQ : (Q.val.transpose.mul H).mul (conj σ Q.val) = Mat3.one) :
    Unitary σ (conjugate Q A) := by
  let B := conjugate Q A
  have he := conjugate_commutes Q A
  have ht : B.transpose.mul Q.val.transpose = Q.val.transpose.mul A.transpose := by
    have h := congrArg Mat3.transpose he
    simpa only [transpose_mul] using h
  have hc : (conj σ Q.val).mul (conj σ B) = (conj σ A).mul (conj σ Q.val) := by
    have h := congrArg (conj σ) he
    simpa only [conj_mul] using h
  unfold Unitary Preserves
  change (B.transpose.mul Mat3.one).mul (conj σ B) = Mat3.one
  calc
    _ = ((B.transpose.mul Q.val.transpose).mul H).mul ((conj σ Q.val).mul (conj σ B)) := by
      rw [← hQ]
      simp only [mul_assoc]
    _ = ((Q.val.transpose.mul A.transpose).mul H).mul ((conj σ A).mul (conj σ Q.val)) := by rw [ht, hc]
    _ = (Q.val.transpose.mul ((A.transpose.mul H).mul (conj σ A))).mul (conj σ Q.val) := by
      simp only [mul_assoc]
    _ = _ := by
      rw [show (A.transpose.mul H).mul (conj σ A) = H from hA]
      exact hQ

/-- A single invariant nonsingular Hermitian form and a common change of basis
to the identity form, valid for the entire matrix family. -/
structure UnitaryModel (σ : CoefficientInvolution K) (A : G → Mat3 K) where
  form : InvertibleMat3 K
  hermitian : Hermitian σ form.val
  invariant : ∀ g, Preserves σ (A g) form.val
  basis : InvertibleMat3 K
  orthonormal : (basis.val.transpose.mul form.val).mul (conj σ basis.val) = Mat3.one

theorem UnitaryModel.unitary {σ : CoefficientInvolution K} {A : G → Mat3 K}
    (M : UnitaryModel σ A) (g : G) : Unitary σ (conjugate M.basis (A g)) :=
  preserves_conjugate σ M.form.val (A g) M.basis (M.invariant g) M.orthonormal

def UnitaryModel.matrix {σ : CoefficientInvolution K} {A : G → Mat3 K}
    (M : UnitaryModel σ A) (g : G) : InvertibleMat3 K :=
  ⟨conjugate M.basis (A g), norm_one_ne_zero σ (det_norm_one σ _ (M.unitary g))⟩

theorem UnitaryModel.matrix_mul [Mul G] {σ : CoefficientInvolution K} {A : G → Mat3 K}
    (M : UnitaryModel σ A) (hmul : ∀ g k, A (g*k) = (A g).mul (A k)) (g k : G) :
    (M.matrix (g*k)).val = (M.matrix g).val.mul (M.matrix k).val := by
  change conjugate M.basis (A (g*k)) = (conjugate M.basis (A g)).mul (conjugate M.basis (A k))
  rw [hmul, conjugate_mul]

theorem UnitaryModel.projective_image {σ : CoefficientInvolution K} {A : G → Mat3 K}
    (M : UnitaryModel σ A) (hcube : ∀ g, NormCube σ (A g).det) (g : G) :
    InPSU σ (project (M.matrix g)) := by
  apply projective_of_norm_cube σ _ (M.unitary g)
  change NormCube σ (conjugate M.basis (A g)).det
  rw [det_conjugate]
  exact hcube g

theorem unitary_model_of_intertwiner (σ : CoefficientInvolution K) (A : G → Mat3 K)
    (hA : ∀ g, (A g).det ≠ 0) (hscalar : ScalarCommutant A)
    (hnontriv : ∃ b, σ.apply b ≠ b) (hnorm : NormSurjectivity σ)
    (H : InvertibleMat3 K) (hH : ∀ g, (A g).dual.mul H.val = H.val.mul (conj σ (A g))) :
    Nonempty (UnitaryModel σ A) := by
  obtain ⟨J, hd, hJ, hi⟩ := exists_invariant_hermitian σ hnontriv A hA hscalar H.val H.property
    (fun g => preserves_of_intertwiner σ (A g) H.val (hA g) (hH g))
  obtain ⟨Q, hQ⟩ := exists_orthonormal_basis σ J hd hJ hnontriv hnorm
  exact ⟨⟨⟨J, hd⟩, hJ, hi, Q, hQ⟩⟩

structure CubicCoeffs (K : Type) where
  first : K
  second : K
  determinant : K

def coefficients (A : Mat3 K) : CubicCoeffs K := ⟨A.trace, A.second, A.det⟩

def Compatible (σ : CoefficientInvolution K) (A : Mat3 K) : Prop :=
  A.second = A.det * σ.apply A.trace ∧ NormOne σ A.det

/-- The cyclotomic normalization of the two Hecke eigenvalues in (5).
The scale p is fixed by the coefficient Frobenius. -/
theorem compatible_of_hecke (σ : CoefficientInvolution K) (A : Mat3 K)
    (p a b chi : K) (hp : σ.apply p = p) (hchi : NormOne σ chi)
    (hhecke : chi*b = σ.apply a)
    (h₁ : A.trace = p⁻¹*a) (h₂ : A.second = p⁻¹*b) (hd : A.det = chi⁻¹) :
    Compatible σ A := by
  have hk := norm_one_ne_zero σ hchi
  have hb : b = chi⁻¹ * σ.apply a := by
    rw [← hhecke, ← Semiring.mul_assoc, Field.inv_mul_cancel hk, Semiring.one_mul]
  refine ⟨?_, hd ▸ norm_one_inv σ hchi⟩
  rw [h₁, h₂, hd, σ.mul, σ.apply_inv, hp, hb]
  grind

theorem dual_coefficients (σ : CoefficientInvolution K) (A : Mat3 K)
    (hnz : A.det ≠ 0) (h : Compatible σ A) :
    coefficients A.dual = coefficients (conj σ A) := by
  obtain ⟨hb, hd⟩ := h
  have hi : A.det⁻¹ = σ.apply A.det :=
    (Field.eq_inv_of_mul_eq_one (by
      unfold NormOne at hd
      simpa only [CommSemiring.mul_comm (σ.apply A.det)] using hd)).symm
  have h₁ : A.dual.trace = (conj σ A).trace := by
    rw [trace_dual, trace_conj, hb, ← Semiring.mul_assoc, Field.inv_mul_cancel hnz, Semiring.one_mul]
  have h₂ : A.dual.second = (conj σ A).second := by
    rw [second_dual A hnz, second_conj, hb, σ.mul, σ.involution, hi]
  have h₃ : A.dual.det = (conj σ A).det := by rw [det_dual A hnz, det_conj, hi]
  simp only [coefficients, h₁, h₂, h₃]

private theorem trace_comm (A B : Mat3 K) : (A.mul B).trace = (B.mul A).trace := by
  simp only [trace, mul]; grind
private theorem cof_mul (A B : Mat3 K) : (A.mul B).cof = A.cof.mul B.cof := by
  simp only [cof, mul]; congr 1 <;> grind
private theorem trace_cof (A : Mat3 K) : A.cof.trace = A.second := by
  simp only [trace, second, cof]; grind

private theorem similar_trace (A B : Mat3 K) (Q : InvertibleMat3 K)
    (h : A.mul Q.val = Q.val.mul B) : A.trace = B.trace := by
  calc
    _ = ((A.mul Q.val).mul Q.val.inverse).trace := by
      rw [mul_assoc, mul_inv _ Q.property, mul_one]
    _ = ((Q.val.mul B).mul Q.val.inverse).trace := by rw [h]
    _ = (Q.val.inverse.mul (Q.val.mul B)).trace := trace_comm _ _
    _ = _ := by rw [← mul_assoc, inv_mul _ Q.property, one_mul]

theorem coefficients_similar (A B : Mat3 K) (Q : InvertibleMat3 K)
    (h : A.mul Q.val = Q.val.mul B) : coefficients A = coefficients B := by
  have h₁ := similar_trace A B Q h
  have hcof : A.cof.mul Q.val.cof = Q.val.cof.mul B.cof :=
    by simpa only [cof_mul] using congrArg Mat3.cof h
  have hn : Q.val.cof.det ≠ 0 := by
    rw [det_cof]
    exact fun he => (Field.of_mul_eq_zero he).elim Q.property Q.property
  have h₂ := similar_trace A.cof B.cof ⟨Q.val.cof, hn⟩ hcof
  change A.cof.trace = B.cof.trace at h₂
  rw [trace_cof, trace_cof] at h₂
  have hm : A.det * Q.val.det = Q.val.det * B.det := by
    simpa only [det_mul] using congrArg Mat3.det h
  have h₃ : A.det = B.det := by
    rw [CommSemiring.mul_comm A.det] at hm
    have he := congrArg (Q.val.det⁻¹ * ·) hm
    simpa only [← Semiring.mul_assoc, Field.inv_mul_cancel Q.property, Semiring.one_mul] using he
  simp only [coefficients, h₁, h₂, h₃]

/-- Every represented element is conjugate to a sampled Frobenius. For a
finite-image representation this is the input furnished by Chebotarev. -/
def FrobeniusCoverage (A : G → Mat3 K) (frob : P → G) : Prop :=
  ∀ g, ∃ p : P, ∃ Q : InvertibleMat3 K, (A g).mul Q.val = Q.val.mul (A (frob p))

theorem determinant_from_frobenius (A : G → Mat3 K) (frob : P → G) (h : FrobeniusCoverage A frob)
    (property : K → Prop) (hp : ∀ p, property (A (frob p)).det) (g : G) :
    property (A g).det := by
  obtain ⟨p, Q, hQ⟩ := h g
  have he := congrArg CubicCoeffs.determinant (coefficients_similar _ _ Q hQ)
  change (A g).det = (A (frob p)).det at he
  rw [he]
  exact hp p

/-- The Brauer--Nesbitt comparison used by Proposition 4.2, stated over the
coefficient field model. The equality premise concerns all three cubic
coefficients and all elements of the representation domain. -/
def DualComparison (σ : CoefficientInvolution K) (A : G → Mat3 K) : Prop :=
  (∀ g, coefficients (A g).dual = coefficients (conj σ (A g))) →
    ∃ H : InvertibleMat3 K, ∀ g, (A g).dual.mul H.val = H.val.mul (conj σ (A g))

theorem unitary_model_of_frobenius (σ : CoefficientInvolution K) (A : G → Mat3 K)
    (hA : ∀ g, (A g).det ≠ 0) (hscalar : ScalarCommutant A)
    (hnontriv : ∃ b, σ.apply b ≠ b) (hnorm : NormSurjectivity σ)
    (frob : P → G) (hcover : FrobeniusCoverage A frob)
    (hFrob : ∀ p, Compatible σ (A (frob p))) (hcompare : DualComparison σ A) :
    Nonempty (UnitaryModel σ A) := by
  have hcompat (g : G) : Compatible σ (A g) := by
    obtain ⟨p, Q, hQ⟩ := hcover g
    have he := coefficients_similar _ _ Q hQ
    obtain ⟨h₁, h₂, h₃⟩ := CubicCoeffs.mk.inj he
    unfold Compatible NormOne at *
    rw [h₁, h₂, h₃]
    exact hFrob p
  obtain ⟨H, hH⟩ := hcompare (fun g => dual_coefficients σ (A g) (hA g) (hcompat g))
  exact unitary_model_of_intertwiner σ A hA hscalar hnontriv hnorm H hH

#print axioms unitary_model_of_frobenius
#print axioms UnitaryModel.projective_image

end U3Galois.UnitaryDescent
