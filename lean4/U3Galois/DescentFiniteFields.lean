import U3Galois.Descent42
import U3Galois.FiniteFields

/-! Adapters from the existing finite fields to the field interface used
by the algebraic proof of Proposition 4.2. -/

namespace U3Galois.UnitaryDescent
open Lean.Grind

structure FieldTable (n : Nat) where
  zero : Fin n
  one : Fin n
  add : Fin n → Fin n → Fin n
  mul : Fin n → Fin n → Fin n
  neg : Fin n → Fin n
  inv : Fin n → Fin n

structure FieldLaws {n : Nat} (T : FieldTable n) : Prop where
  addZero : ∀ a, T.add a T.zero = a
  addComm : ∀ a b, T.add a b = T.add b a
  addAssoc : ∀ a b c, T.add (T.add a b) c = T.add a (T.add b c)
  mulAssoc : ∀ a b c, T.mul (T.mul a b) c = T.mul a (T.mul b c)
  mulOne : ∀ a, T.mul a T.one = a
  mulComm : ∀ a b, T.mul a b = T.mul b a
  distrib : ∀ a b c, T.mul a (T.add b c) = T.add (T.mul a b) (T.mul a c)
  zeroMul : ∀ a, T.mul T.zero a = T.zero
  negCancel : ∀ a, T.add (T.neg a) a = T.zero
  negZero : T.neg T.zero = T.zero
  negNeg : ∀ a, T.neg (T.neg a) = a
  negMul : ∀ a b, T.mul (T.neg a) b = T.neg (T.mul a b)
  zeroNeOne : T.zero ≠ T.one
  invZero : T.inv T.zero = T.zero
  mulInv : ∀ a, a ≠ T.zero → T.mul a (T.inv a) = T.one
  invOne : T.inv T.one = T.one
  invInv : ∀ a, T.inv (T.inv a) = a

/-- A tagged carrier keeps the extension-field operations separate from
the existing arithmetic instances on Fin. -/
structure Encoded {n : Nat} (T : FieldTable n) where
  code : Fin n
  deriving DecidableEq

private def embedNat {n : Nat} (T : FieldTable n) : Nat → Fin n
  | 0 => T.zero
  | 1 => T.one
  | k+2 => T.add (embedNat T (k+1)) T.one

private def embedInt {n : Nat} (T : FieldTable n) : Int → Fin n
  | .ofNat k => embedNat T k
  | .negSucc k => T.neg (embedNat T (k+1))

private theorem embedInt_neg {n : Nat} (T : FieldTable n) (h : FieldLaws T) (i : Int) :
    embedInt T (-i) = T.neg (embedInt T i) := by
  cases i with
  | ofNat k =>
    cases k with
    | zero => exact h.negZero.symm
    | succ k => rfl
  | negSucc k => exact (h.negNeg (embedNat T (k+1))).symm

private def powNat {n : Nat} (T : FieldTable n) (a : Fin n) : Nat → Fin n
  | 0 => T.one
  | k+1 => T.mul (powNat T a k) a

private def powInt {n : Nat} (T : FieldTable n) (a : Fin n) : Int → Fin n
  | .ofNat k => powNat T a k
  | .negSucc k => T.inv (powNat T a (k+1))

private theorem powInt_neg {n : Nat} (T : FieldTable n) (h : FieldLaws T) (a : Fin n) (i : Int) :
    powInt T a (-i) = T.inv (powInt T a i) := by
  cases i with
  | ofNat k =>
    cases k with
    | zero => exact h.invOne.symm
    | succ k => rfl
  | negSucc k => exact (h.invInv (powNat T a (k+1))).symm

@[instance_reducible] private def checkedField {n : Nat} (T : FieldTable n) (h : FieldLaws T) :
    Field (Encoded T) where
  add a b := ⟨T.add a.code b.code⟩
  mul a b := ⟨T.mul a.code b.code⟩
  neg a := ⟨T.neg a.code⟩
  sub a b := ⟨T.add a.code (T.neg b.code)⟩
  inv a := ⟨T.inv a.code⟩
  div a b := ⟨T.mul a.code (T.inv b.code)⟩
  natCast := ⟨fun k => ⟨embedNat T k⟩⟩
  intCast := ⟨fun k => ⟨embedInt T k⟩⟩
  ofNat k := ⟨⟨embedNat T k⟩⟩
  nsmul := ⟨fun k a => ⟨T.mul (embedNat T k) a.code⟩⟩
  zsmul := ⟨fun k a => ⟨T.mul (embedInt T k) a.code⟩⟩
  npow := ⟨fun a k => ⟨powNat T a.code k⟩⟩
  zpow := ⟨fun a k => ⟨powInt T a.code k⟩⟩
  add_zero a := congrArg Encoded.mk (h.addZero a.code)
  add_comm a b := congrArg Encoded.mk (h.addComm a.code b.code)
  add_assoc a b c := congrArg Encoded.mk (h.addAssoc a.code b.code c.code)
  mul_assoc a b c := congrArg Encoded.mk (h.mulAssoc a.code b.code c.code)
  mul_one a := congrArg Encoded.mk (h.mulOne a.code)
  one_mul a := congrArg Encoded.mk ((h.mulComm _ _).trans (h.mulOne a.code))
  mul_comm a b := congrArg Encoded.mk (h.mulComm a.code b.code)
  left_distrib a b c := congrArg Encoded.mk (h.distrib a.code b.code c.code)
  right_distrib a b c := by
    apply congrArg Encoded.mk
    change T.mul (T.add a.code b.code) c.code = T.add (T.mul a.code c.code) (T.mul b.code c.code)
    rw [h.mulComm (T.add a.code b.code), h.distrib, h.mulComm c.code a.code, h.mulComm c.code b.code]
  zero_mul a := congrArg Encoded.mk (h.zeroMul a.code)
  mul_zero a := congrArg Encoded.mk ((h.mulComm _ _).trans (h.zeroMul a.code))
  neg_add_cancel a := congrArg Encoded.mk (h.negCancel a.code)
  sub_eq_add_neg _ _ := rfl
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ k := by
    cases k with
    | zero => exact congrArg Encoded.mk ((h.addComm _ _).trans (h.addZero _)).symm
    | succ k => rfl
  intCast_ofNat _ := rfl
  intCast_neg k := congrArg Encoded.mk (embedInt_neg T h k)
  neg_zsmul k a := congrArg Encoded.mk
    ((congrArg (T.mul · a.code) (embedInt_neg T h k)).trans (h.negMul _ _))
  div_eq_mul_inv _ _ := rfl
  zero_ne_one he := h.zeroNeOne (congrArg Encoded.code he)
  inv_zero := congrArg Encoded.mk h.invZero
  mul_inv_cancel {a} ha := congrArg Encoded.mk (h.mulInv a.code (fun he => ha (by cases a; cases he; rfl)))
  zpow_zero _ := rfl
  zpow_succ _ _ := rfl
  zpow_neg a k := congrArg Encoded.mk (powInt_neg T h a.code k)

def table64 : FieldTable 64 := ⟨0, 1, f64Add, f64Mul, id, f64Inv⟩
def table81 : FieldTable 81 := ⟨0, 1, f81Add, f81Mul, f81Neg, f81Inv⟩

set_option maxHeartbeats 0 in
private theorem laws64 : FieldLaws table64 where
  addZero := by decide +kernel
  addComm := f64_add_comm
  addAssoc := f64_add_assoc
  mulAssoc := f64_mul_assoc
  mulOne := by decide +kernel
  mulComm := f64_mul_comm
  distrib := f64_mul_add
  zeroMul := by decide +kernel
  negCancel := by decide +kernel
  negZero := rfl
  negNeg _ := rfl
  negMul _ _ := rfl
  zeroNeOne := by decide
  invZero := by decide
  mulInv a ha := f64_inv_mul a (fun hz => ha (Fin.ext hz))
  invOne := by decide +kernel
  invInv := by decide +kernel

set_option maxHeartbeats 0 in
private theorem laws81 : FieldLaws table81 where
  addZero := by decide +kernel
  addComm := f81_add_comm
  addAssoc := f81_add_assoc
  mulAssoc := f81_mul_assoc
  mulOne := by decide +kernel
  mulComm := f81_mul_comm
  distrib := f81_mul_add
  zeroMul := by decide +kernel
  negCancel := by decide +kernel
  negZero := by decide +kernel
  negNeg := by decide +kernel
  negMul := by decide +kernel
  zeroNeOne := by decide
  invZero := by decide
  mulInv a ha := f81_inv_mul a (fun hz => ha (Fin.ext hz))
  invOne := by decide
  invInv := by decide +kernel

abbrev Field64 := Encoded table64
abbrev Field81 := Encoded table81

instance : Field Field64 := checkedField table64 laws64
instance : Field Field81 := checkedField table81 laws81

def sigma64 : CoefficientInvolution Field64 where
  apply a := ⟨f64Conj a.code⟩
  zero := by decide +kernel
  one := by decide +kernel
  add a b := congrArg Encoded.mk (f64_conj_add a.code b.code)
  mul a b := congrArg Encoded.mk (f64_conj_mul a.code b.code)
  involution a := congrArg Encoded.mk (f64_conj_invol a.code)

def sigma81 : CoefficientInvolution Field81 where
  apply a := ⟨f81Conj a.code⟩
  zero := by decide
  one := by decide
  add a b := congrArg Encoded.mk (f81_conj_add a.code b.code)
  mul a b := congrArg Encoded.mk (f81_conj_mul a.code b.code)
  involution a := congrArg Encoded.mk (f81_conj_invol a.code)

theorem sigma64_nontrivial : ∃ a, sigma64.apply a ≠ a := ⟨⟨2⟩, by decide +kernel⟩
theorem sigma81_nontrivial : ∃ a, sigma81.apply a ≠ a := ⟨⟨2⟩, by decide⟩

theorem norm64_surjective : NormSurjectivity sigma64 := by
  rintro ⟨d⟩ hn hf
  have he : d.val ≠ 0 := fun h => hn (congrArg Encoded.mk (Fin.ext h))
  obtain ⟨a, _, ha⟩ := f64_norm_surjective d he (congrArg Encoded.code hf)
  exact ⟨⟨a⟩, congrArg Encoded.mk ha⟩

theorem norm81_surjective : NormSurjectivity sigma81 := by
  rintro ⟨d⟩ hn hf
  have he : d.val ≠ 0 := fun h => hn (congrArg Encoded.mk (Fin.ext h))
  obtain ⟨a, _, ha⟩ := f81_norm_surjective d he (congrArg Encoded.code hf)
  exact ⟨⟨a⟩, congrArg Encoded.mk ha⟩

theorem cube64_of_order_three (d : Field64) (hd : d*d*d = 1) : NormCube sigma64 d := by
  have h0 : d ≠ 0 := by
    intro h
    rw [h, Semiring.zero_mul, Semiring.zero_mul] at hd
    exact Field.zero_ne_one hd
  have hn : d.code.val ≠ 0 := fun h => h0 (by cases d; exact congrArg Encoded.mk (Fin.ext h))
  have hd' : d*(d*d) = 1 := by rwa [← Semiring.mul_assoc]
  obtain ⟨a, _, ha, hc⟩ := f64_mu3_is_cube_in_mu9 d.code hn (congrArg Encoded.code hd')
  refine ⟨⟨a⟩, congrArg Encoded.mk ha, ?_⟩
  rw [Semiring.mul_assoc]
  exact congrArg Encoded.mk hc

theorem cube81_of_norm_one (d : Field81) (hd : NormOne sigma81 d) : NormCube sigma81 d := by
  have h0 := norm_one_ne_zero sigma81 hd
  have hn : d.code.val ≠ 0 := fun h => h0 (by cases d; exact congrArg Encoded.mk (Fin.ext h))
  have h' : d * sigma81.apply d = 1 := hd
  obtain ⟨a, _, ha, hc⟩ := f81_det_cube_root_in_mu10 d.code hn (congrArg Encoded.code h')
  refine ⟨⟨a⟩, congrArg Encoded.mk ha, ?_⟩
  rw [Semiring.mul_assoc]
  exact congrArg Encoded.mk hc

theorem UnitaryModel.image_q8 {G : Type} {A : G → Mat3 Field64} (M : UnitaryModel sigma64 A)
    (hc : ∀ g, (A g).det * (A g).det * (A g).det = 1) (g : G) :
    InPSU sigma64 (project (M.matrix g)) :=
  M.projective_image (fun g => cube64_of_order_three _ (hc g)) g

theorem UnitaryModel.image_q9 {G : Type} {A : G → Mat3 Field81} (M : UnitaryModel sigma81 A)
    (g : G) : InPSU sigma81 (project (M.matrix g)) := by
  apply M.projective_image _ g
  intro x
  have h := det_norm_one sigma81 _ (M.unitary x)
  rw [det_conjugate] at h
  exact cube81_of_norm_one _ h

theorem unitary_descent_q8 {G P : Type} (A : G → Mat3 Field64) (frob : P → G)
    (hA : ∀ g, (A g).det ≠ 0) (hscalar : ScalarCommutant A)
    (hcover : FrobeniusCoverage A frob) (hFrob : ∀ p, Compatible sigma64 (A (frob p)))
    (hcube : ∀ p, (A (frob p)).det * (A (frob p)).det * (A (frob p)).det = 1)
    (hcompare : DualComparison sigma64 A) :
    ∃ M : UnitaryModel sigma64 A, ∀ g, InPSU sigma64 (project (M.matrix g)) := by
  obtain ⟨M⟩ := unitary_model_of_frobenius sigma64 A hA hscalar sigma64_nontrivial
    norm64_surjective frob hcover hFrob hcompare
  exact ⟨M, M.image_q8 (determinant_from_frobenius A frob hcover (fun a => a*a*a = 1) hcube)⟩

theorem unitary_descent_q9 {G P : Type} (A : G → Mat3 Field81) (frob : P → G)
    (hA : ∀ g, (A g).det ≠ 0) (hscalar : ScalarCommutant A)
    (hcover : FrobeniusCoverage A frob) (hFrob : ∀ p, Compatible sigma81 (A (frob p)))
    (hcompare : DualComparison sigma81 A) :
    ∃ M : UnitaryModel sigma81 A, ∀ g, InPSU sigma81 (project (M.matrix g)) := by
  obtain ⟨M⟩ := unitary_model_of_frobenius sigma81 A hA hscalar sigma81_nontrivial
    norm81_surjective frob hcover hFrob hcompare
  exact ⟨M, M.image_q9⟩

#print axioms UnitaryModel.image_q8
#print axioms UnitaryModel.image_q9
#print axioms unitary_descent_q8
#print axioms unitary_descent_q9

end U3Galois.UnitaryDescent
