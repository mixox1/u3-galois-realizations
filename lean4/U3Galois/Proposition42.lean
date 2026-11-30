import U3Galois.CoefficientDescent

/-! Proposition 4.2 from a residual matrix representation, with the exact
outputs of the cited arithmetic comparisons stated as inputs. -/

namespace U3Galois.UnitaryDescent
open Lean.Grind Mat3
variable {K L G P : Type} [Field K] [Field L]

def CubicCoeffs.map (inc : FieldMap K L) (c : CubicCoeffs K) : CubicCoeffs L :=
  ⟨inc.apply c.first, inc.apply c.second, inc.apply c.determinant⟩

theorem coefficients_map (inc : FieldMap K L) (A : Mat3 K) :
    coefficients (A.map inc) = (coefficients A).map inc := by
  simp [coefficients, CubicCoeffs.map, Mat3.map, trace, second, det, inc.add, inc.mul, inc.sub]

theorem CubicCoeffs.map_injective (inc : FieldMap K L) :
    Function.Injective (CubicCoeffs.map inc) := by
  intro x y h
  cases x; cases y
  simp only [CubicCoeffs.map, CubicCoeffs.mk.injEq] at h ⊢
  exact ⟨inc.injective h.1, inc.injective h.2.1, inc.injective h.2.2⟩

def CoefficientModel (inc : FieldMap K L) (A : G → Mat3 L)
    (Q : InvertibleMat3 L) (B : G → Mat3 K) : Prop :=
  ∀ g, ((B g).map inc).mul Q.val = Q.val.mul (A g)

def CoefficientComparison (f : FieldMap L L) (A : G → Mat3 L) : Prop :=
  (∀ g, coefficients ((A g).map f) = coefficients (A g)) →
    ∃ P : InvertibleMat3 L, ∀ g, ((A g).map f).mul P.val = P.val.mul (A g)

/-- Frobenius conjugacy classes meet every conjugacy class in the represented
image. The conjugating matrix is itself in the image. -/
def FrobeniusImageCoverage (A : G → Mat3 L) (frob : P → G) : Prop :=
  ∀ g, ∃ p k, (A g).mul (A k) = (A k).mul (A (frob p))

structure FrobeniusPolynomials (inc : FieldMap K L) (σ : CoefficientInvolution K)
    (A : G → Mat3 L) (frob : P → G) where
  cubic : P → CubicCoeffs K
  coefficients_eq : ∀ p, coefficients (A (frob p)) = (cubic p).map inc
  symmetry : ∀ p, (cubic p).second = (cubic p).determinant * σ.apply (cubic p).first
  norm : ∀ p, NormOne σ (cubic p).determinant

theorem CoefficientModel.multiplicative [Mul G] (inc : FieldMap K L) (A : G → Mat3 L)
    (hmul : ∀ g k, A (g*k) = (A g).mul (A k)) (Q : InvertibleMat3 L) (B : G → Mat3 K)
    (hB : CoefficientModel inc A Q B) (g k : G) : B (g*k) = (B g).mul (B k) := by
  apply Mat3.map_injective inc
  apply right_cancel Q.val Q.property
  calc
    _ = Q.val.mul (A (g*k)) := hB (g*k)
    _ = (Q.val.mul (A g)).mul (A k) := by rw [hmul, mul_assoc]
    _ = ((B g).map inc).mul (Q.val.mul (A k)) := by rw [← hB g, mul_assoc]
    _ = (((B g).mul (B k)).map inc).mul Q.val := by rw [← hB k, map_mul, mul_assoc]

private theorem model_coefficients (inc : FieldMap K L) (A : G → Mat3 L)
    (Q : InvertibleMat3 L) (B : G → Mat3 K) (hB : CoefficientModel inc A Q B) (g : G) :
    (coefficients (B g)).map inc = coefficients (A g) := by
  rw [← coefficients_map]
  exact coefficients_similar _ _ Q (hB g)

private theorem model_scalar (inc : FieldMap K L) (A : G → Mat3 L)
    (hA : ScalarCommutant A) (Q : InvertibleMat3 L) (B : G → Mat3 K)
    (hB : CoefficientModel inc A Q B) : ScalarCommutant B := by
  intro X hX
  let D := X.map inc
  let Y := conjugate Q D
  have hY : Q.val.mul Y = D.mul Q.val := conjugate_commutes Q D
  have hy (g : G) : (A g).mul Y = Y.mul (A g) := by
    have hx : ((B g).map inc).mul D = D.mul ((B g).map inc) := by
      simpa only [map_mul] using congrArg (Mat3.map inc) (hX g)
    apply left_cancel Q.val Q.property
    calc
      _ = (((B g).map inc).mul Q.val).mul Y := by rw [← mul_assoc Q.val, hB g]
      _ = ((B g).map inc).mul (D.mul Q.val) := by rw [mul_assoc, hY]
      _ = (D.mul ((B g).map inc)).mul Q.val := by rw [← mul_assoc, hx]
      _ = (D.mul Q.val).mul (A g) := by rw [mul_assoc, hB g, ← mul_assoc]
      _ = _ := by rw [← hY, mul_assoc]
  obtain ⟨c, hc⟩ := hA Y hy
  have hD : D = Mat3.one.scale c := by
    apply right_cancel Q.val Q.property
    rw [← hY, hc, mul_scale, mul_one, scale_mul, one_mul]
  have he := congrArg Mat3.a00 hD
  change inc.apply X.a00 = c*1 at he
  rw [Semiring.mul_one] at he
  refine ⟨X.a00, Mat3.map_injective inc ?_⟩
  rw [map_scale, map_one, he]
  exact hD

private theorem model_frobenius_coverage (inc : FieldMap K L) (A : G → Mat3 L)
    (Q : InvertibleMat3 L) (B : G → Mat3 K) (hB : CoefficientModel inc A Q B)
    (hdet : ∀ g, (B g).det ≠ 0) (frob : P → G) (hcover : FrobeniusImageCoverage A frob) :
    FrobeniusCoverage B frob := by
  intro g
  obtain ⟨p, k, hk⟩ := hcover g
  refine ⟨p, ⟨B k, hdet k⟩, ?_⟩
  change (B g).mul (B k) = (B k).mul (B (frob p))
  apply Mat3.map_injective inc
  apply right_cancel Q.val Q.property
  rw [map_mul, map_mul, mul_assoc _ _ Q.val, mul_assoc _ _ Q.val, hB k, hB (frob p),
    ← mul_assoc _ Q.val, ← mul_assoc _ Q.val, hB g, hB k,
    mul_assoc Q.val, mul_assoc Q.val, hk]

private theorem coefficients_fixed_at_frobenius (f : FieldMap L L) (inc : FieldMap K L)
    (himage : ∀ a : K, f.apply (inc.apply a) = inc.apply a)
    (A : G → Mat3 L) (hA : ∀ g, (A g).det ≠ 0)
    (σ : CoefficientInvolution K) (frob : P → G) (samples : FrobeniusPolynomials inc σ A frob)
    (hcover : FrobeniusImageCoverage A frob) (g : G) :
    coefficients ((A g).map f) = coefficients (A g) := by
  obtain ⟨p, k, hk⟩ := hcover g
  have hcoef := (coefficients_similar (A g) _ ⟨A k, hA k⟩ hk).trans (samples.coefficients_eq p)
  rw [coefficients_map, hcoef]
  simp only [CubicCoeffs.map, himage]

/-- The residual representation, its Frobenius coefficient comparison,
the cyclic norm and Hilbert 90, and the dual comparison are explicit
inputs. Both the coefficient-field model and the unitary change of basis
are constructed in this theorem. -/
theorem proposition42 [Mul G] (f : FieldMap L L) (inc : FieldMap K L) (m : Nat)
    (hperiod : ∀ X : Mat3 L, matrixPower f X m = X)
    (himage : ∀ a : K, f.apply (inc.apply a) = inc.apply a)
    (hfixed : ∀ a : L, f.apply a = a → ∃ b : K, inc.apply b = a)
    (hcyclicNorm : CyclicNormSurjectivity f m) (h90 : MatrixHilbert90 f m)
    (A : G → Mat3 L) (hA : ∀ g, (A g).det ≠ 0) (hscalar : ScalarCommutant A)
    (hmul : ∀ g k, A (g*k) = (A g).mul (A k))
    (σ : CoefficientInvolution K) (hnontriv : ∃ a, σ.apply a ≠ a)
    (hnorm : NormSurjectivity σ) (frob : P → G) (samples : FrobeniusPolynomials inc σ A frob)
    (hcover : FrobeniusImageCoverage A frob)
    (hcoeff : CoefficientComparison f A)
    (hdual : ∀ Q B, CoefficientModel inc A Q B → DualComparison σ B) :
    ∃ Q B, CoefficientModel inc A Q B ∧ ∃ M : UnitaryModel σ B,
      (∀ g k, (M.matrix (g*k)).val = (M.matrix g).val.mul (M.matrix k).val) ∧
      ((∀ p, NormCube σ (samples.cubic p).determinant) →
        ∀ g, InPSU σ (project (M.matrix g))) := by
  obtain ⟨intertwiner, hi⟩ := hcoeff
    (coefficients_fixed_at_frobenius f inc himage A hA σ frob samples hcover)
  obtain ⟨Q, B, he⟩ :=
    coefficient_field_model f inc m hperiod hfixed hcyclicNorm h90 A hscalar intertwiner hi
  have hB (g : G) : ((B g).map inc).mul Q.val = Q.val.mul (A g) := by
    rw [he g, mul_assoc, inv_mul _ Q.property, mul_one]
  have hdet (g : G) : (B g).det ≠ 0 := by
    have e := congrArg CubicCoeffs.determinant (model_coefficients inc A Q B hB g)
    change inc.apply (B g).det = (A g).det at e
    intro hz
    rw [hz, inc.zero] at e
    exact hA g e.symm
  have hBMul := CoefficientModel.multiplicative inc A hmul Q B hB
  have hBcover := model_frobenius_coverage inc A Q B hB hdet frob hcover
  have hBcoeff (p : P) : coefficients (B (frob p)) = samples.cubic p :=
    CubicCoeffs.map_injective inc
      ((model_coefficients inc A Q B hB (frob p)).trans (samples.coefficients_eq p))
  have hBcompat (p : P) : Compatible σ (B (frob p)) := by
    have h₁ := congrArg CubicCoeffs.first (hBcoeff p)
    have h₂ := congrArg CubicCoeffs.second (hBcoeff p)
    have h₃ := congrArg CubicCoeffs.determinant (hBcoeff p)
    change (B (frob p)).trace = (samples.cubic p).first at h₁
    change (B (frob p)).second = (samples.cubic p).second at h₂
    change (B (frob p)).det = (samples.cubic p).determinant at h₃
    unfold Compatible
    rw [h₁, h₂, h₃]
    exact ⟨samples.symmetry p, samples.norm p⟩
  obtain ⟨M⟩ := unitary_model_of_frobenius σ B hdet (model_scalar inc A hscalar Q B hB)
    hnontriv hnorm frob hBcover hBcompat (hdual Q B hB)
  refine ⟨Q, B, hB, M, M.matrix_mul hBMul, ?_⟩
  intro hc g
  apply M.projective_image _ g
  apply determinant_from_frobenius B frob hBcover (NormCube σ)
  intro p
  have e := congrArg CubicCoeffs.determinant (hBcoeff p)
  change (B (frob p)).det = (samples.cubic p).determinant at e
  rw [e]
  exact hc p

#print axioms proposition42

end U3Galois.UnitaryDescent
