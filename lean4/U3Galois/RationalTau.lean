import U3Galois.Building

/-! The exact rational-matrix involution in Theorem 3.1(1), before
projectivization. A common denominator represents each rational matrix. -/

namespace U3Galois.RationalTau
open Building HeckeCosets

structure Fraction where
  num : Mat3Z
  den : Int
  nonsingular : num.det ≠ 0
  den_nonzero : den ≠ 0

def Same (a b : Fraction) : Prop :=
  Mat3Z.smul b.den a.num = Mat3Z.smul a.den b.num

private theorem same_refl (a : Fraction) : Same a a := rfl
private theorem same_symm {a b : Fraction} (h : Same a b) : Same b a := h.symm

private theorem same_trans {a b c : Fraction} (h₁ : Same a b) (h₂ : Same b c) : Same a c := by
  change Mat3Z.smul c.den a.num = Mat3Z.smul a.den c.num
  apply Mat3Z.smul_injective b.den_nonzero
  calc
    _ = Mat3Z.smul c.den (Mat3Z.smul b.den a.num) := by
      rw [Mat3Z.smul_smul, Mat3Z.smul_smul, Int.mul_comm b.den c.den]
    _ = Mat3Z.smul c.den (Mat3Z.smul a.den b.num) := congrArg (Mat3Z.smul c.den) h₁
    _ = Mat3Z.smul a.den (Mat3Z.smul c.den b.num) := by
      rw [Mat3Z.smul_smul, Mat3Z.smul_smul, Int.mul_comm c.den a.den]
    _ = Mat3Z.smul a.den (Mat3Z.smul b.den c.num) := congrArg (Mat3Z.smul a.den) h₂
    _ = _ := by rw [Mat3Z.smul_smul, Mat3Z.smul_smul, Int.mul_comm a.den b.den]

def fractionSetoid : Setoid Fraction := ⟨Same, same_refl, same_symm, same_trans⟩
abbrev GL3 := Quotient fractionSetoid
def ofFraction (a : Fraction) : GL3 := Quotient.mk fractionSetoid a

theorem sound {a b : Fraction} (h : Same a b) : ofFraction a = ofFraction b :=
  @Quotient.sound _ fractionSetoid a b h

def Fraction.mul (a b : Fraction) : Fraction :=
  ⟨a.num.mul b.num, a.den*b.den, by
    rw [Mat3Z.det_mul]
    exact Int.mul_ne_zero a.nonsingular b.nonsingular,
    Int.mul_ne_zero a.den_nonzero b.den_nonzero⟩

def Fraction.inverseTranspose (a : Fraction) : Fraction :=
  ⟨Mat3Z.smul a.den a.num.cof, a.num.det, by
    rw [Mat3Z.det_smul]
    exact Int.mul_ne_zero
      (Int.mul_ne_zero (Int.mul_ne_zero a.den_nonzero a.den_nonzero) a.den_nonzero)
      (cof_ne_zero _ a.nonsingular),
    a.nonsingular⟩

private theorem mul_scaled (a b : Int) (A B : Mat3Z) :
    (Mat3Z.smul a A).mul (Mat3Z.smul b B) = Mat3Z.smul (a*b) (A.mul B) := by
  rw [Mat3Z.smul_mul, Mat3Z.mul_smul, Mat3Z.smul_smul]

private theorem mul_respects {a b c d : Fraction} (h₁ : Same a b) (h₂ : Same c d) :
    Same (a.mul c) (b.mul d) := by
  change Mat3Z.smul (b.den*d.den) (a.num.mul c.num) = Mat3Z.smul (a.den*c.den) (b.num.mul d.num)
  rw [← mul_scaled, ← mul_scaled, h₁, h₂]

private theorem inverseTranspose_respects {a b : Fraction} (h : Same a b) :
    Same a.inverseTranspose b.inverseTranspose := by
  have hcof := congrArg Mat3Z.cof h
  have hdet := congrArg Mat3Z.det h
  rw [Mat3Z.cof_smul, Mat3Z.cof_smul] at hcof
  rw [Mat3Z.det_smul, Mat3Z.det_smul] at hdet
  change Mat3Z.smul b.num.det (Mat3Z.smul a.den a.num.cof) =
    Mat3Z.smul a.num.det (Mat3Z.smul b.den b.num.cof)
  apply Mat3Z.smul_injective (Int.mul_ne_zero a.den_nonzero a.den_nonzero)
  calc
    _ = Mat3Z.smul (a.num.det*b.den) (Mat3Z.smul (b.den*b.den) a.num.cof) := by
      simp only [Mat3Z.smul_smul]
      congr 1 <;> grind
    _ = Mat3Z.smul (a.num.det*b.den) (Mat3Z.smul (a.den*a.den) b.num.cof) :=
      congrArg (Mat3Z.smul (a.num.det*b.den)) hcof
    _ = _ := by simp only [Mat3Z.smul_smul]; congr 1 <;> grind

def mul (x y : GL3) : GL3 :=
  Quotient.lift (fun a => Quotient.lift (fun b => ofFraction (a.mul b))
    (fun _ _ h => sound (mul_respects (same_refl a) h)) y)
    (by
      intro a b h
      induction y using Quotient.inductionOn with
      | _ c => exact sound (mul_respects h (same_refl c))) x

def inverseTranspose : GL3 → GL3 :=
  Quotient.lift (fun a => ofFraction a.inverseTranspose) (fun _ _ h => sound (inverseTranspose_respects h))

def integral (A : Mat3Z) (ha : A.det ≠ 0) : GL3 := ofFraction ⟨A, 1, ha, by decide⟩
def one : GL3 := integral Mat3Z.id (by decide)

theorem mul_assoc (x y z : GL3) : mul (mul x y) z = mul x (mul y z) := by
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b =>
      induction z using Quotient.inductionOn with
      | _ c =>
        apply sound
        change Mat3Z.smul (a.den*(b.den*c.den)) ((a.num.mul b.num).mul c.num) =
          Mat3Z.smul ((a.den*b.den)*c.den) (a.num.mul (b.num.mul c.num))
        rw [Mat3Z.mul_assoc, Int.mul_assoc]

@[simp] theorem one_mul (x : GL3) : mul one x = x := by
  induction x using Quotient.inductionOn with
  | _ a =>
    apply sound
    change Mat3Z.smul a.den (Mat3Z.id.mul a.num) = Mat3Z.smul (1*a.den) a.num
    rw [Mat3Z.id_mul, Int.one_mul]

@[simp] theorem mul_one (x : GL3) : mul x one = x := by
  induction x using Quotient.inductionOn with
  | _ a =>
    apply sound
    change Mat3Z.smul a.den (a.num.mul Mat3Z.id) = Mat3Z.smul (a.den*1) a.num
    rw [Mat3Z.mul_id, Int.mul_one]

theorem inverseTranspose_mul (x y : GL3) :
    inverseTranspose (mul x y) = mul (inverseTranspose x) (inverseTranspose y) := by
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b =>
      apply sound
      change Mat3Z.smul (a.num.det*b.num.det) (Mat3Z.smul (a.den*b.den) (a.num.mul b.num).cof) =
        Mat3Z.smul (a.num.mul b.num).det ((Mat3Z.smul a.den a.num.cof).mul (Mat3Z.smul b.den b.num.cof))
      rw [Mat3Z.det_mul, Mat3Z.cof_mul, mul_scaled]

@[simp] theorem inverseTranspose_twice (x : GL3) : inverseTranspose (inverseTranspose x) = x := by
  induction x using Quotient.inductionOn with
  | _ a =>
    apply sound
    change Mat3Z.smul a.den (Mat3Z.smul a.num.det (Mat3Z.smul a.den a.num.cof).cof) =
      Mat3Z.smul (Mat3Z.smul a.den a.num.cof).det a.num
    rw [Mat3Z.cof_smul, Mat3Z.cof_cof, Mat3Z.det_smul, Mat3Z.det_cof]
    simp only [Mat3Z.smul_smul]
    congr 1 <;> grind

def diagonal (N : Int) (hN : N ≠ 0) : GL3 := integral (levelDiagonal N) ((level_det N).symm ▸ hN)

private theorem diagonal_right_inverse (N : Int) (hN : N ≠ 0) :
    mul (diagonal N hN) (inverseTranspose (diagonal N hN)) = one := by
  apply sound
  change Mat3Z.smul 1 ((levelDiagonal N).mul (Mat3Z.smul 1 (levelDiagonal N).cof)) =
    Mat3Z.smul (1*(levelDiagonal N).det) Mat3Z.id
  rw [Mat3Z.one_smul, Mat3Z.one_smul, Int.one_mul, level_det, diagonal_mul_cof]

private theorem diagonal_left_inverse (N : Int) (hN : N ≠ 0) :
    mul (inverseTranspose (diagonal N hN)) (diagonal N hN) = one := by
  apply sound
  change Mat3Z.smul 1 ((Mat3Z.smul 1 (levelDiagonal N).cof).mul (levelDiagonal N)) =
    Mat3Z.smul ((levelDiagonal N).det*1) Mat3Z.id
  rw [Mat3Z.one_smul, Mat3Z.one_smul, Int.mul_one, level_det, diagonal_cof_mul]

/-- Here inverse transpose of the symmetric diagonal is its inverse. -/
def tau (N : Int) (hN : N ≠ 0) (x : GL3) : GL3 :=
  mul (mul (diagonal N hN) (inverseTranspose x)) (inverseTranspose (diagonal N hN))

theorem tau_twice (N : Int) (hN : N ≠ 0) (x : GL3) :
    tau N hN (tau N hN x) = x := by
  let D := diagonal N hN
  let E := inverseTranspose D
  change mul (mul D (inverseTranspose (mul (mul D (inverseTranspose x)) E))) E = x
  rw [inverseTranspose_mul, inverseTranspose_mul, inverseTranspose_twice]
  change mul (mul D (mul (mul E x) (inverseTranspose E))) E = x
  rw [show inverseTranspose E = D from inverseTranspose_twice D]
  rw [← mul_assoc D (mul E x) D, ← mul_assoc D E x, show mul D E = one from diagonal_right_inverse N hN,
    one_mul, mul_assoc x D E, show mul D E = one from diagonal_right_inverse N hN, mul_one]

theorem tau_mul (N : Int) (hN : N ≠ 0) (x y : GL3) :
    tau N hN (mul x y) = mul (tau N hN x) (tau N hN y) := by
  let D := diagonal N hN
  let E := inverseTranspose D
  let X := inverseTranspose x
  let Y := inverseTranspose y
  change mul (mul D (inverseTranspose (mul x y))) E =
    mul (mul (mul D X) E) (mul (mul D Y) E)
  rw [inverseTranspose_mul]
  change mul (mul D (mul X Y)) E = mul (mul (mul D X) E) (mul (mul D Y) E)
  rw [← mul_assoc (mul (mul D X) E) (mul D Y) E, mul_assoc (mul D X) E (mul D Y),
    ← mul_assoc E D Y, show mul E D = one from diagonal_left_inverse N hN, one_mul,
    mul_assoc D X Y]

theorem tau_integral_gamma {N : Int} (hN : N ≠ 0) (A : LevelMatrix N) (ha : A.IsGamma) :
    tau N hN (integral A.val (by change A.val.det = 1 at ha; rw [ha]; decide)) =
      integral A.tau.val (by
        have ht : A.tau.val.det = 1 := A.gamma_tau hN ha
        rw [ht]
        decide) := by
  apply sound
  change Mat3Z.smul 1 (((levelDiagonal N).mul (Mat3Z.smul 1 A.val.cof)).mul
    (Mat3Z.smul 1 (levelDiagonal N).cof)) =
    Mat3Z.smul ((1*A.val.det)*(levelDiagonal N).det) A.tau.val
  change A.val.det = 1 at ha
  rw [Mat3Z.one_smul, Mat3Z.one_smul, Mat3Z.one_smul, ha, Int.one_mul, Int.one_mul, level_det,
    ← level_tau_mul_diagonal hN A, Mat3Z.mul_assoc, diagonal_mul_cof,
    Mat3Z.mul_smul, Mat3Z.mul_id]

private theorem scaled_nonsingular (A : Mat3Z) (a : Int) (ha : a ≠ 0) (hA : A.det ≠ 0) :
    (Mat3Z.smul a A).det ≠ 0 := by
  rw [Mat3Z.det_smul]
  exact Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero ha ha) ha) hA

/-- The literal rational action on the same building used for Steinberg
cycles. The common denominator acts by a projectively trivial scalar. -/
def buildingAction : GL3 → Vertex → Vertex :=
  Quotient.lift (fun a => Building.act a.num a.nonsingular) (by
    intro a b h
    have he : Same a b := h
    funext x
    exact (act_smul a.num b.den b.den_nonzero a.nonsingular
      (scaled_nonsingular _ _ b.den_nonzero a.nonsingular) x).symm.trans
      ((act_congr (scaled_nonsingular _ _ b.den_nonzero a.nonsingular)
        (scaled_nonsingular _ _ a.den_nonzero b.nonsingular) he x).trans
        (act_smul b.num a.den a.den_nonzero b.nonsingular
          (scaled_nonsingular _ _ a.den_nonzero b.nonsingular) x)))

theorem buildingAction_mul (x y : GL3) (v : Vertex) :
    buildingAction (mul x y) v = buildingAction x (buildingAction y v) := by
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b => exact act_mul _ _ a.nonsingular b.nonsingular (a.mul b).nonsingular v

theorem buildingAction_tau (N : Int) (hN : N ≠ 0) (x : GL3) (v : Vertex) :
    duality N hN (buildingAction x v) = buildingAction (tau N hN x) (duality N hN v) := by
  induction x using Quotient.inductionOn with
  | _ a =>
    let d : Fraction := ⟨levelDiagonal N, 1, (level_det N).symm ▸ hN, by decide⟩
    let b := (d.mul a.inverseTranspose).mul d.inverseTranspose
    have he : tau N hN (ofFraction a) = ofFraction b := rfl
    change duality N hN (buildingAction (ofFraction a) v) =
      buildingAction (tau N hN (ofFraction a)) (duality N hN v)
    rw [he]
    change duality N hN (Building.act a.num a.nonsingular v) =
      Building.act b.num b.nonsingular (duality N hN v)
    have hn : b.num = Mat3Z.smul a.den (projectiveTau N a.num) := by
      change ((levelDiagonal N).mul (Mat3Z.smul a.den a.num.cof)).mul
        (Mat3Z.smul 1 (levelDiagonal N).cof) = _
      rw [Mat3Z.one_smul, Mat3Z.mul_smul, Mat3Z.smul_mul, projectiveTau]
    have hp : (projectiveTau N a.num).det ≠ 0 := by
      intro hz
      have h := b.nonsingular
      rw [hn, Mat3Z.det_smul, hz, Int.mul_zero] at h
      exact h rfl
    have hs := scaled_nonsingular _ _ a.den_nonzero hp
    calc
      _ = Building.act (projectiveTau N a.num) hp (duality N hN v) :=
        duality_equivariant hN hN _ _ a.nonsingular hp (projectiveTau_mul_diagonal N a.num) v
      _ = Building.act (Mat3Z.smul a.den (projectiveTau N a.num)) hs (duality N hN v) :=
        (act_smul _ _ a.den_nonzero hp hs _).symm
      _ = _ := act_congr hs b.nonsingular hn.symm _

#print axioms tau_twice
#print axioms buildingAction_tau

end U3Galois.RationalTau
