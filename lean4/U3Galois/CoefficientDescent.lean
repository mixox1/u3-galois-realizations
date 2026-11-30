import U3Galois.Descent42

/-! The cyclic cocycle calculation in the coefficient-field descent of
Proposition 4.2. The norm and nonabelian Hilbert 90 enter as explicit
theorem interfaces. -/

namespace U3Galois.UnitaryDescent
open Lean.Grind Mat3
variable {K L G : Type} [Field K] [Field L]

structure FieldMap (K L : Type) [Field K] [Field L] where
  apply : K → L
  zero : apply 0 = 0
  one : apply 1 = 1
  add : ∀ a b, apply (a+b) = apply a + apply b
  mul : ∀ a b, apply (a*b) = apply a * apply b
  injective : Function.Injective apply

theorem FieldMap.nonzero (f : FieldMap K L) {a : K} (ha : a ≠ 0) : f.apply a ≠ 0 :=
  fun h => ha (f.injective (h.trans f.zero.symm))
theorem FieldMap.neg (f : FieldMap K L) (a : K) : f.apply (-a) = -f.apply a := by
  have h := f.add (-a) a
  rw [Ring.neg_add_cancel, f.zero] at h
  grind
theorem FieldMap.sub (f : FieldMap K L) (a b : K) :
    f.apply (a-b) = f.apply a - f.apply b := by
  rw [Ring.sub_eq_add_neg, f.add, f.neg, ← Ring.sub_eq_add_neg]
theorem FieldMap.inv (f : FieldMap K L) (a : K) : f.apply a⁻¹ = (f.apply a)⁻¹ := by
  by_cases h : a = 0
  · rw [h, Field.inv_zero, f.zero, Field.inv_zero]
  · apply Field.eq_inv_of_mul_eq_one
    rw [← f.mul, Field.inv_mul_cancel h, f.one]

def Mat3.map (f : FieldMap K L) (A : Mat3 K) : Mat3 L :=
  ⟨f.apply A.a00, f.apply A.a01, f.apply A.a02, f.apply A.a10, f.apply A.a11, f.apply A.a12,
   f.apply A.a20, f.apply A.a21, f.apply A.a22⟩

theorem Mat3.map_mul (f : FieldMap K L) (A B : Mat3 K) :
    (A.mul B).map f = (A.map f).mul (B.map f) := by simp [map, mul, f.add, f.mul]
theorem Mat3.map_scale (f : FieldMap K L) (a : K) (A : Mat3 K) :
    (A.scale a).map f = (A.map f).scale (f.apply a) := by simp [map, scale, f.mul]
theorem Mat3.map_one (f : FieldMap K L) : (Mat3.one : Mat3 K).map f = Mat3.one := by
  simp [map, Mat3.one, f.one, f.zero]
theorem Mat3.map_det (f : FieldMap K L) (A : Mat3 K) :
    (A.map f).det = f.apply A.det := by simp [map, det, f.mul, f.add, f.sub]

theorem Mat3.map_injective (f : FieldMap K L) : Function.Injective (Mat3.map f) := by
  intro A B h
  cases A; cases B
  simp only [map, Mat3.mk.injEq] at h ⊢
  and_intros <;> apply f.injective <;> grind

def matrixPower (f : FieldMap L L) (A : Mat3 L) : Nat → Mat3 L
  | 0 => A
  | n+1 => (matrixPower f A n).map f

def scalarProduct (f : FieldMap L L) (a : L) : Nat → L
  | 0 => 1
  | n+1 => f.apply (scalarProduct f a n) * a

def cyclicProduct (f : FieldMap L L) (P : Mat3 L) : Nat → Mat3 L
  | 0 => Mat3.one
  | n+1 => ((cyclicProduct f P n).map f).mul P

private theorem cyclicProduct_tail (f : FieldMap L L) (P : Mat3 L) (n : Nat) :
    cyclicProduct f P (n+1) = (matrixPower f P n).mul (cyclicProduct f P n) := by
  induction n with
  | zero => simp [cyclicProduct, matrixPower, map_one]
  | succ n ih =>
    change ((cyclicProduct f P (n+1)).map f).mul P =
      ((matrixPower f P n).map f).mul (((cyclicProduct f P n).map f).mul P)
    rw [ih, map_mul, mul_assoc]

private theorem cyclicProduct_scale (f : FieldMap L L) (P : Mat3 L) (a : L) (n : Nat) :
    cyclicProduct f (P.scale a) n = (cyclicProduct f P n).scale (scalarProduct f a n) := by
  induction n with
  | zero => simp [cyclicProduct, scalarProduct]
  | succ n ih =>
    rw [cyclicProduct, ih, map_scale, scale_mul, mul_scale, scale_scale]
    rfl

private theorem cyclicProduct_det_ne (f : FieldMap L L) (P : Mat3 L) (hd : P.det ≠ 0) (n : Nat) :
    (cyclicProduct f P n).det ≠ 0 := by
  induction n with
  | zero => simpa [cyclicProduct, det_one] using (fun h : (1 : L) = 0 => Field.zero_ne_one h.symm)
  | succ n ih =>
    rw [cyclicProduct, det_mul, map_det]
    exact fun h => (Field.of_mul_eq_zero h).elim (f.nonzero ih) hd

private theorem cyclic_intertwiner (f : FieldMap L L) (P A : Mat3 L)
    (h : (A.map f).mul P = P.mul A) (n : Nat) :
    (matrixPower f A n).mul (cyclicProduct f P n) = (cyclicProduct f P n).mul A := by
  induction n with
  | zero => simp [matrixPower, cyclicProduct]
  | succ n ih =>
    change ((matrixPower f A n).map f).mul (((cyclicProduct f P n).map f).mul P) =
      (((cyclicProduct f P n).map f).mul P).mul A
    rw [← mul_assoc, ← map_mul, ih, map_mul, mul_assoc, h, ← mul_assoc]

def CyclicNormSurjectivity (f : FieldMap L L) (m : Nat) : Prop :=
  ∀ a : L, a ≠ 0 → f.apply a = a → ∃ b : L, b ≠ 0 ∧ scalarProduct f b m = a

def MatrixHilbert90 (f : FieldMap L L) (m : Nat) : Prop :=
  ∀ P : InvertibleMat3 L, cyclicProduct f P.val m = Mat3.one →
    ∃ Q : InvertibleMat3 L, (Q.val.map f).mul P.val = Q.val

/-- This is the coefficient-field calculation after the Frobenius
intertwiner has been obtained. Matrix Hilbert 90 is applied to the
normalized cocycle constructed in the proof. -/
theorem fixed_conjugate (f : FieldMap L L) (m : Nat)
    (hperiod : ∀ A : Mat3 L, matrixPower f A m = A)
    (hnorm : CyclicNormSurjectivity f m) (h90 : MatrixHilbert90 f m)
    (A : G → Mat3 L) (hscalar : ScalarCommutant A)
    (P : InvertibleMat3 L) (heq : ∀ g, ((A g).map f).mul P.val = P.val.mul (A g)) :
    ∃ Q : InvertibleMat3 L, ∀ g,
      (((Q.val.mul (A g)).mul Q.val.inverse).map f) = (Q.val.mul (A g)).mul Q.val.inverse := by
  let C := cyclicProduct f P.val m
  have hc (g : G) : (A g).mul C = C.mul (A g) := by
    have he := cyclic_intertwiner f P.val (A g) (heq g) m
    rw [hperiod] at he
    exact he
  obtain ⟨c, hc⟩ := hscalar C hc
  have hcnz : c ≠ 0 := by
    intro hz
    have h := cyclicProduct_det_ne f P.val P.property m
    change C.det ≠ 0 at h
    rw [hc, hz, scale_zero, det_zero] at h
    exact h rfl
  have hfix : f.apply c = c := by
    have hh := cyclicProduct_tail f P.val m
    change (C.map f).mul P.val = (matrixPower f P.val m).mul C at hh
    rw [hperiod, hc, map_scale, map_one, scale_mul, one_mul, mul_scale, mul_one] at hh
    exact scale_injective_of_det P.val P.property hh
  have hi : c⁻¹ ≠ 0 := fun h => hcnz (Field.inv_eq_zero_iff.mp h)
  obtain ⟨a, ha, hprod⟩ := hnorm c⁻¹ hi (by rw [f.inv, hfix])
  let R : InvertibleMat3 L := ⟨P.val.scale a, by
    rw [det_scale]
    intro hz
    have nonzero (x y : L) (hx : x ≠ 0) (hy : y ≠ 0) : x*y ≠ 0 :=
      fun h => (Field.of_mul_eq_zero h).elim hx hy
    exact nonzero _ _ (nonzero _ _ (nonzero _ _ ha ha) ha) P.property hz⟩
  have hR : cyclicProduct f R.val m = Mat3.one := by
    change cyclicProduct f (P.val.scale a) m = Mat3.one
    rw [cyclicProduct_scale, hprod]
    change C.scale c⁻¹ = Mat3.one
    rw [hc, scale_scale, Field.inv_mul_cancel hcnz, scale_one]
  obtain ⟨Q, hQ⟩ := h90 R hR
  refine ⟨Q, fun g => ?_⟩
  let B := (Q.val.mul (A g)).mul Q.val.inverse
  have hB : B.mul Q.val = Q.val.mul (A g) := by
    rw [show B = (Q.val.mul (A g)).mul Q.val.inverse from rfl,
      mul_assoc, inv_mul _ Q.property, mul_one]
  have hBR : (B.map f).mul (Q.val.map f) = (Q.val.map f).mul ((A g).map f) := by
    simpa only [map_mul] using congrArg (Mat3.map f) hB
  have hAR : ((A g).map f).mul R.val = R.val.mul (A g) := by
    change ((A g).map f).mul (P.val.scale a) = (P.val.scale a).mul (A g)
    rw [mul_scale, scale_mul, heq]
  have hc' : (B.map f).mul Q.val = B.mul Q.val := by
    calc
      _ = ((B.map f).mul (Q.val.map f)).mul R.val := by rw [mul_assoc, hQ]
      _ = ((Q.val.map f).mul ((A g).map f)).mul R.val := by rw [hBR]
      _ = (Q.val.map f).mul (R.val.mul (A g)) := by rw [mul_assoc, hAR]
      _ = Q.val.mul (A g) := by rw [← mul_assoc, hQ]
      _ = _ := hB.symm
  have he := congrArg (·.mul Q.val.inverse) hc'
  rw [mul_assoc (B.map f), mul_assoc B, mul_inv _ Q.property, mul_one, mul_one] at he
  exact he

theorem exists_matrix_over_fixed_field (f : FieldMap L L) (inc : FieldMap K L)
    (hfixed : ∀ a : L, f.apply a = a → ∃ b : K, inc.apply b = a)
    (B : Mat3 L) (hB : B.map f = B) : ∃ A : Mat3 K, A.map inc = B := by
  obtain ⟨a00, h00⟩ := hfixed _ (congrArg Mat3.a00 hB)
  obtain ⟨a01, h01⟩ := hfixed _ (congrArg Mat3.a01 hB)
  obtain ⟨a02, h02⟩ := hfixed _ (congrArg Mat3.a02 hB)
  obtain ⟨a10, h10⟩ := hfixed _ (congrArg Mat3.a10 hB)
  obtain ⟨a11, h11⟩ := hfixed _ (congrArg Mat3.a11 hB)
  obtain ⟨a12, h12⟩ := hfixed _ (congrArg Mat3.a12 hB)
  obtain ⟨a20, h20⟩ := hfixed _ (congrArg Mat3.a20 hB)
  obtain ⟨a21, h21⟩ := hfixed _ (congrArg Mat3.a21 hB)
  obtain ⟨a22, h22⟩ := hfixed _ (congrArg Mat3.a22 hB)
  refine ⟨⟨a00,a01,a02,a10,a11,a12,a20,a21,a22⟩, ?_⟩
  change inc.apply a00 = B.a00 at h00
  change inc.apply a01 = B.a01 at h01
  change inc.apply a02 = B.a02 at h02
  change inc.apply a10 = B.a10 at h10
  change inc.apply a11 = B.a11 at h11
  change inc.apply a12 = B.a12 at h12
  change inc.apply a20 = B.a20 at h20
  change inc.apply a21 = B.a21 at h21
  change inc.apply a22 = B.a22 at h22
  cases B
  simp only [Mat3.map, h00, h01, h02, h10, h11, h12, h20, h21, h22]

theorem coefficient_field_model (f : FieldMap L L) (inc : FieldMap K L) (m : Nat)
    (hperiod : ∀ A : Mat3 L, matrixPower f A m = A)
    (hfixed : ∀ a : L, f.apply a = a → ∃ b : K, inc.apply b = a)
    (hnorm : CyclicNormSurjectivity f m) (h90 : MatrixHilbert90 f m)
    (A : G → Mat3 L) (hscalar : ScalarCommutant A)
    (P : InvertibleMat3 L) (heq : ∀ g, ((A g).map f).mul P.val = P.val.mul (A g)) :
    ∃ Q : InvertibleMat3 L, ∃ B : G → Mat3 K, ∀ g,
      (B g).map inc = (Q.val.mul (A g)).mul Q.val.inverse := by
  obtain ⟨Q, hQ⟩ := fixed_conjugate f m hperiod hnorm h90 A hscalar P heq
  let h (g : G) := exists_matrix_over_fixed_field f inc hfixed _ (hQ g)
  exact ⟨Q, fun g => Classical.choose (h g), fun g => Classical.choose_spec (h g)⟩

#print axioms coefficient_field_model

end U3Galois.UnitaryDescent
