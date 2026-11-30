import U3Galois.HeckeCosets

/-! The rank-two rational building in homogeneous coordinates. Lines are
integer rays and planes are dual rays, with incidence given by the dot product.
Nonzero integer proportionality permits arbitrary rational scaling. -/

namespace U3Galois

theorem Mat3Z.cof_smul (a : Int) (A : Mat3Z) :
    (Mat3Z.smul a A).cof = Mat3Z.smul (a * a) A.cof := by
  cases A; simp only [Mat3Z.smul, Mat3Z.cof]; congr 1 <;> grind

theorem Mat3Z.det_smul (a : Int) (A : Mat3Z) :
    (Mat3Z.smul a A).det = a * a * a * A.det := by
  cases A; simp only [Mat3Z.smul, Mat3Z.det]; grind

theorem Mat3Z.diag_mul (a b c d e f : Int) :
    (Mat3Z.diag a b c).mul (Mat3Z.diag d e f) = Mat3Z.diag (a*d) (b*e) (c*f) := by
  simp [Mat3Z.diag, Mat3Z.mul]

namespace Building

structure Vec where
  x : Int
  y : Int
  z : Int

def Vec.zero : Vec := ⟨0, 0, 0⟩
def Vec.scale (c : Int) (v : Vec) : Vec := ⟨c * v.x, c * v.y, c * v.z⟩
def Vec.dot (v w : Vec) : Int := v.x * w.x + v.y * w.y + v.z * w.z

@[simp] theorem Vec.scale_one (v : Vec) : v.scale 1 = v := by cases v; simp [Vec.scale]
@[simp] theorem Vec.scale_zero_vec (c : Int) : Vec.zero.scale c = Vec.zero := by simp [Vec.scale, Vec.zero]

theorem Vec.scale_scale (a b : Int) (v : Vec) : (v.scale b).scale a = v.scale (a * b) := by
  cases v; simp [Vec.scale, Int.mul_assoc]

theorem Vec.scale_injective {a : Int} (ha : a ≠ 0) : Function.Injective (Vec.scale a) := by
  intro v w h
  cases v; cases w
  simp only [Vec.scale, Vec.mk.injEq] at h ⊢
  grind [Int.eq_of_mul_eq_mul_left]

theorem Vec.dot_comm (v w : Vec) : v.dot w = w.dot v := by simp [Vec.dot]; grind

theorem Vec.dot_scale (v w : Vec) (a b : Int) :
    (v.scale a).dot (w.scale b) = (a * b) * v.dot w := by
  simp [Vec.scale, Vec.dot]; grind

def apply (A : Mat3Z) (v : Vec) : Vec :=
  ⟨A.a00*v.x + A.a01*v.y + A.a02*v.z,
   A.a10*v.x + A.a11*v.y + A.a12*v.z,
   A.a20*v.x + A.a21*v.y + A.a22*v.z⟩

@[simp] theorem apply_zero (A : Mat3Z) : apply A Vec.zero = Vec.zero := by simp [apply, Vec.zero]
@[simp] theorem apply_id (v : Vec) : apply Mat3Z.id v = v := by cases v; simp [apply, Mat3Z.id]

theorem apply_scale (A : Mat3Z) (a : Int) (v : Vec) :
    apply A (v.scale a) = (apply A v).scale a := by
  simp only [apply, Vec.scale]; congr 1 <;> grind

theorem apply_smul (A : Mat3Z) (a : Int) (v : Vec) :
    apply (Mat3Z.smul a A) v = (apply A v).scale a := by
  simp only [apply, Vec.scale, Mat3Z.smul]; congr 1 <;> grind

theorem apply_mul (A B : Mat3Z) (v : Vec) : apply (A.mul B) v = apply A (apply B v) := by
  simp only [apply, Mat3Z.mul]; congr 1 <;> grind

theorem apply_ne_zero (A : Mat3Z) (ha : A.det ≠ 0) {v : Vec} (hv : v ≠ Vec.zero) :
    apply A v ≠ Vec.zero := by
  intro he
  have h := congrArg (apply A.cof.transpose) he
  rw [← apply_mul, Mat3Z.adj_mul, apply_smul, apply_id, apply_zero] at h
  exact hv (Vec.scale_injective ha (h.trans (Vec.scale_zero_vec A.det).symm))

theorem dot_apply_cof (A : Mat3Z) (v w : Vec) :
    (apply A v).dot (apply A.cof w) = A.det * v.dot w := by
  simp only [apply, Vec.dot, Mat3Z.cof, Mat3Z.det]; grind

abbrev RayRep := {v : Vec // v ≠ Vec.zero}

def Proportional (v w : RayRep) : Prop :=
  ∃ a b : Int, a ≠ 0 ∧ b ≠ 0 ∧ v.val.scale a = w.val.scale b

private theorem prop_refl (v : RayRep) : Proportional v v :=
  ⟨1, 1, by decide, by decide, rfl⟩

private theorem prop_symm {v w : RayRep} (h : Proportional v w) : Proportional w v := by
  obtain ⟨a, b, ha, hb, he⟩ := h
  exact ⟨b, a, hb, ha, he.symm⟩

private theorem prop_trans {u v w : RayRep} (h : Proportional u v) (k : Proportional v w) :
    Proportional u w := by
  obtain ⟨a, b, ha, hb, he⟩ := h
  obtain ⟨c, d, hc, hd, hf⟩ := k
  refine ⟨c * a, b * d, Int.mul_ne_zero hc ha, Int.mul_ne_zero hb hd, ?_⟩
  calc
    u.val.scale (c * a) = (u.val.scale a).scale c := (Vec.scale_scale c a _).symm
    _ = (v.val.scale b).scale c := congrArg (Vec.scale c) he
    _ = (v.val.scale c).scale b := by rw [Vec.scale_scale, Vec.scale_scale, Int.mul_comm c b]
    _ = (w.val.scale d).scale b := congrArg (Vec.scale b) hf
    _ = w.val.scale (b * d) := Vec.scale_scale b d _

def raySetoid : Setoid RayRep := ⟨Proportional, prop_refl, prop_symm, prop_trans⟩
abbrev Ray := Quotient raySetoid
def ray (v : RayRep) : Ray := Quotient.mk raySetoid v

theorem ray_eq {v w : RayRep} (h : Proportional v w) : ray v = ray w :=
  @Quotient.sound _ raySetoid v w h

theorem ray_scale (v : RayRep) (a : Int) (ha : a ≠ 0) :
    ray ⟨v.val.scale a, fun h => v.property (Vec.scale_injective ha
      (h.trans (Vec.scale_zero_vec a).symm))⟩ = ray v :=
  ray_eq ⟨1, a, by decide, ha, Vec.scale_one _⟩

def rayAct (A : Mat3Z) (ha : A.det ≠ 0) : Ray → Ray :=
  Quotient.lift (fun v : RayRep => ray ⟨apply A v.val, apply_ne_zero A ha v.property⟩)
    (by
      intro v w h
      obtain ⟨a, b, ha', hb', he⟩ := (show Proportional v w from h)
      apply ray_eq
      refine ⟨a, b, ha', hb', ?_⟩
      simpa only [apply_scale] using congrArg (apply A) he)

theorem rayAct_congr {A B : Mat3Z} (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (h : A = B) (x : Ray) : rayAct A ha x = rayAct B hb x := by
  subst B
  rfl

theorem rayAct_mul (A B : Mat3Z) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (hab : (A.mul B).det ≠ 0) (x : Ray) :
    rayAct (A.mul B) hab x = rayAct A ha (rayAct B hb x) := by
  induction x using Quotient.inductionOn with
  | _ v =>
    exact congrArg ray (Subtype.ext (apply_mul A B v.val))

theorem rayAct_id (h : Mat3Z.id.det ≠ 0) (x : Ray) : rayAct Mat3Z.id h x = x := by
  induction x using Quotient.inductionOn with
  | _ v => exact congrArg ray (Subtype.ext (apply_id v.val))

theorem rayAct_smul (A : Mat3Z) (c : Int) (hc : c ≠ 0) (ha : A.det ≠ 0)
    (hca : (Mat3Z.smul c A).det ≠ 0) (x : Ray) :
    rayAct (Mat3Z.smul c A) hca x = rayAct A ha x := by
  induction x using Quotient.inductionOn with
  | _ v =>
    apply ray_eq
    exact ⟨1, c, by decide, hc, (Vec.scale_one _).trans (apply_smul A c v.val)⟩

private theorem incidence_congr {v v' w w' : RayRep}
    (hv : Proportional v v') (hw : Proportional w w') :
    v.val.dot w.val = 0 ↔ v'.val.dot w'.val = 0 := by
  obtain ⟨a, b, ha, hb, he⟩ := hv
  obtain ⟨c, d, hc, hd, hf⟩ := hw
  have e : (a * c) * v.val.dot w.val = (b * d) * v'.val.dot w'.val := by
    rw [← Vec.dot_scale, ← Vec.dot_scale, he, hf]
  constructor <;> intro h
  · rw [h, Int.mul_zero] at e
    exact (Int.mul_eq_zero.mp e.symm).resolve_left (Int.mul_ne_zero hb hd)
  · rw [h, Int.mul_zero] at e
    exact (Int.mul_eq_zero.mp e).resolve_left (Int.mul_ne_zero ha hc)

def Incident (v w : Ray) : Prop :=
  (Quotient.lift (fun a : RayRep =>
    Quotient.lift (fun b : RayRep => a.val.dot b.val = 0)
      (fun _ _ h => propext (incidence_congr (prop_refl a) h)))
    (by intro _ _ h; funext b; induction b using Quotient.inductionOn with
        | _ b => exact propext (incidence_congr h (prop_refl b)))) v w

theorem incident_comm (x y : Ray) : Incident x y ↔ Incident y x := by
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b =>
      change a.val.dot b.val = 0 ↔ b.val.dot a.val = 0
      rw [Vec.dot_comm a.val b.val]

theorem incident_act (A : Mat3Z) (ha : A.det ≠ 0) (hc : A.cof.det ≠ 0) (x y : Ray) :
    Incident (rayAct A ha x) (rayAct A.cof hc y) ↔ Incident x y := by
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b =>
      change (apply A a.val).dot (apply A.cof b.val) = 0 ↔ a.val.dot b.val = 0
      rw [dot_apply_cof]
      simp [Int.mul_eq_zero, ha]

abbrev Vertex := Sum Ray Ray

def Adjacent : Vertex → Vertex → Prop
  | .inl v, .inr w => Incident v w
  | .inr w, .inl v => Incident v w
  | _, _ => False

theorem cof_ne_zero (A : Mat3Z) (ha : A.det ≠ 0) : A.cof.det ≠ 0 := by
  rw [Mat3Z.det_cof]
  exact Int.mul_ne_zero ha ha

def act (A : Mat3Z) (ha : A.det ≠ 0) : Vertex → Vertex
  | .inl v => .inl (rayAct A ha v)
  | .inr w => .inr (rayAct A.cof (cof_ne_zero A ha) w)

theorem act_adjacent (A : Mat3Z) (ha : A.det ≠ 0) (v w : Vertex) :
    Adjacent (act A ha v) (act A ha w) ↔ Adjacent v w := by
  cases v <;> cases w
  · rfl
  · exact incident_act A ha _ _ _
  · exact incident_act A ha _ _ _
  · rfl

theorem act_mul (A B : Mat3Z) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (hab : (A.mul B).det ≠ 0) (x : Vertex) :
    act (A.mul B) hab x = act A ha (act B hb x) := by
  cases x with
  | inl v => exact congrArg Sum.inl (rayAct_mul A B ha hb hab v)
  | inr w =>
    apply congrArg Sum.inr
    have hc : (A.cof.mul B.cof).det ≠ 0 := by
      rw [Mat3Z.det_mul]
      exact Int.mul_ne_zero (cof_ne_zero _ ha) (cof_ne_zero _ hb)
    exact (rayAct_congr _ hc (Mat3Z.cof_mul A B) w).trans (rayAct_mul A.cof B.cof _ _ hc w)

theorem act_id (h : Mat3Z.id.det ≠ 0) (x : Vertex) : act Mat3Z.id h x = x := by
  cases x with
  | inl v => exact congrArg Sum.inl (rayAct_id h v)
  | inr w => exact congrArg Sum.inr (rayAct_id (cof_ne_zero Mat3Z.id h) w)

theorem act_smul (A : Mat3Z) (c : Int) (hc : c ≠ 0) (ha : A.det ≠ 0)
    (hca : (Mat3Z.smul c A).det ≠ 0) (x : Vertex) :
    act (Mat3Z.smul c A) hca x = act A ha x := by
  cases x with
  | inl v => exact congrArg Sum.inl (rayAct_smul A c hc ha hca v)
  | inr w =>
    apply congrArg Sum.inr
    have hd : (Mat3Z.smul (c*c) A.cof).det ≠ 0 := by
      rw [← Mat3Z.cof_smul]
      exact cof_ne_zero _ hca
    exact (rayAct_congr _ hd (Mat3Z.cof_smul c A) w).trans
      (rayAct_smul A.cof (c*c) (Int.mul_ne_zero hc hc) _ hd w)

theorem act_congr {A B : Mat3Z} (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (h : A = B) (x : Vertex) : act A ha x = act B hb x := by
  subst B
  rfl

private theorem det_mul_ne (A B : Mat3Z) (ha : A.det ≠ 0) (hb : B.det ≠ 0) :
    (A.mul B).det ≠ 0 := by
  rw [Mat3Z.det_mul]
  exact Int.mul_ne_zero ha hb

structure Automorphism where
  forward : Vertex → Vertex
  backward : Vertex → Vertex
  left_inv : Function.LeftInverse backward forward
  right_inv : Function.RightInverse backward forward
  adjacent : ∀ v w, Adjacent (forward v) (forward w) ↔ Adjacent v w

private theorem inverse_at (A B : Mat3Z) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (c : Int) (hc : c ≠ 0) (he : A.mul B = Mat3Z.smul c Mat3Z.id) (x : Vertex) :
    act A ha (act B hb x) = x := by
  have hid : Mat3Z.id.det ≠ 0 := by decide
  have hcid : (Mat3Z.smul c Mat3Z.id).det ≠ 0 := he ▸ det_mul_ne A B ha hb
  calc
    _ = act (A.mul B) (det_mul_ne A B ha hb) x := (act_mul A B ha hb _ x).symm
    _ = act (Mat3Z.smul c Mat3Z.id) hcid x := act_congr _ _ he x
    _ = act Mat3Z.id hid x := act_smul _ c hc _ _ x
    _ = x := act_id _ x

def matrixAutomorphism (A : Mat3Z) (ha : A.det ≠ 0) : Automorphism where
  forward := act A ha
  backward := act A.cof.transpose (by rw [Mat3Z.det_transpose]; exact cof_ne_zero A ha)
  left_inv := inverse_at A.cof.transpose A _ ha A.det ha (Mat3Z.adj_mul A)
  right_inv := inverse_at A A.cof.transpose ha _ A.det ha (Mat3Z.mul_adj A)
  adjacent := act_adjacent A ha

def levelDiagonal (N : Int) : Mat3Z := Mat3Z.diag 1 1 N

theorem level_det (N : Int) : (levelDiagonal N).det = N := by simp [levelDiagonal]

theorem diagonal_cof_mul (N : Int) :
    (levelDiagonal N).cof.mul (levelDiagonal N) = Mat3Z.smul N Mat3Z.id := by
  simp only [levelDiagonal, Mat3Z.cof_diag, Mat3Z.diag_mul]
  simp [Mat3Z.diag, Mat3Z.smul, Mat3Z.id]

theorem diagonal_mul_cof (N : Int) :
    (levelDiagonal N).mul (levelDiagonal N).cof = Mat3Z.smul N Mat3Z.id := by
  simp only [levelDiagonal, Mat3Z.cof_diag, Mat3Z.diag_mul]
  simp [Mat3Z.diag, Mat3Z.smul, Mat3Z.id]

def duality (N : Int) (hN : N ≠ 0) : Vertex → Vertex
  | .inl v => .inr (rayAct (levelDiagonal N).cof (cof_ne_zero _ ((level_det N).symm ▸ hN)) v)
  | .inr w => .inl (rayAct (levelDiagonal N) ((level_det N).symm ▸ hN) w)

theorem duality_involution (N : Int) (hN : N ≠ 0) (x : Vertex) :
    duality N hN (duality N hN x) = x := by
  have hid : Mat3Z.id.det ≠ 0 := by decide
  have hd : (levelDiagonal N).det ≠ 0 := (level_det N).symm ▸ hN
  have hc := cof_ne_zero _ hd
  have hs : (Mat3Z.smul N Mat3Z.id).det ≠ 0 := by
    rw [Mat3Z.det_smul]
    exact Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero hN hN) hN) hid
  cases x with
  | inl v =>
    apply congrArg Sum.inl
    exact (rayAct_mul _ _ hd hc (det_mul_ne _ _ hd hc) v).symm.trans
      ((rayAct_congr (det_mul_ne _ _ hd hc) hs (diagonal_mul_cof N) v).trans
        ((rayAct_smul _ N hN hid hs v).trans (rayAct_id hid v)))
  | inr w =>
    apply congrArg Sum.inr
    exact (rayAct_mul _ _ hc hd (det_mul_ne _ _ hc hd) w).symm.trans
      ((rayAct_congr (det_mul_ne _ _ hc hd) hs (diagonal_cof_mul N) w).trans
        ((rayAct_smul _ N hN hid hs w).trans (rayAct_id hid w)))

def dualityAutomorphism (N : Int) (hN : N ≠ 0) : Automorphism where
  forward := duality N hN
  backward := duality N hN
  left_inv := duality_involution N hN
  right_inv := duality_involution N hN
  adjacent := by
    intro x y
    cases x <;> cases y
    · rfl
    · exact (incident_act (levelDiagonal N) _ _ _ _).trans (incident_comm _ _)
    · exact (incident_act (levelDiagonal N) _ _ _ _).trans (incident_comm _ _)
    · rfl

open HeckeCosets

theorem level_tau_mul_diagonal {N : Int} (hN : N ≠ 0) (A : LevelMatrix N) :
    A.tau.val.mul (levelDiagonal N) = (levelDiagonal N).mul A.val.cof := by
  obtain ⟨g, hg⟩ := A.property.1
  obtain ⟨h, hh⟩ := A.property.2
  rw [A.tau_eq hN hg hh]
  simp only [levelDiagonal, Mat3Z.diag, Mat3Z.mul, tauN, Mat3Z.cof, hg, hh]
  simp only [Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one, Int.add_zero, Int.zero_add]
  congr 1 <;> grind

/-- An integral representative of projective conjugate inverse transpose for an
arbitrary rational matrix represented by a nonsingular integer matrix. -/
def projectiveTau (N : Int) (A : Mat3Z) : Mat3Z :=
  ((levelDiagonal N).mul A.cof).mul (levelDiagonal N).cof

theorem projectiveTau_mul_diagonal (N : Int) (A : Mat3Z) :
    (projectiveTau N A).mul (levelDiagonal N) =
      Mat3Z.smul N ((levelDiagonal N).mul A.cof) := by
  rw [projectiveTau, Mat3Z.mul_assoc, diagonal_cof_mul, Mat3Z.mul_smul, Mat3Z.mul_id]

theorem duality_equivariant {N c : Int} (hN : N ≠ 0) (hc : c ≠ 0)
    (A B : Mat3Z) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (he : B.mul (levelDiagonal N) = Mat3Z.smul c ((levelDiagonal N).mul A.cof)) (x : Vertex) :
    duality N hN (act A ha x) = act B hb (duality N hN x) := by
  let D := levelDiagonal N
  have hd : D.det ≠ 0 := by simpa [D, level_det] using hN
  have hcof : B.cof.mul D.cof = Mat3Z.smul (c*c*A.det) (D.cof.mul A) := by
    have h := congrArg Mat3Z.cof he
    change (B.mul D).cof = (Mat3Z.smul c (D.mul A.cof)).cof at h
    rw [Mat3Z.cof_mul, Mat3Z.cof_smul, Mat3Z.cof_mul, Mat3Z.cof_cof, Mat3Z.mul_smul] at h
    have hs : Mat3Z.smul (c*c) (Mat3Z.smul A.det (D.cof.mul A)) =
        Mat3Z.smul (c*c*A.det) (D.cof.mul A) := by
      generalize D.cof.mul A = M
      cases M; simp [Mat3Z.smul, Int.mul_assoc]
    exact h.trans hs
  cases x with
  | inl v =>
    apply congrArg Sum.inr
    have hn : (c*c*A.det) ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero hc hc) ha
    have hleft := det_mul_ne D.cof A (cof_ne_zero _ hd) ha
    have hright := det_mul_ne B.cof D.cof (cof_ne_zero _ hb) (cof_ne_zero _ hd)
    have hs : (Mat3Z.smul (c*c*A.det) (D.cof.mul A)).det ≠ 0 := hcof ▸ hright
    exact (rayAct_mul D.cof A _ ha hleft v).symm.trans
      ((rayAct_smul _ _ hn hleft hs v).symm.trans
        ((rayAct_congr hs hright hcof.symm v).trans (rayAct_mul B.cof D.cof _ _ hright v)))
  | inr w =>
    apply congrArg Sum.inl
    have hleft := det_mul_ne D A.cof hd (cof_ne_zero _ ha)
    have hright := det_mul_ne B D hb hd
    have hs : (Mat3Z.smul c (D.mul A.cof)).det ≠ 0 := he ▸ hright
    exact (rayAct_mul D A.cof hd _ hleft w).symm.trans
      ((rayAct_smul _ c hc hleft hs w).symm.trans
        ((rayAct_congr hs hright he.symm w).trans (rayAct_mul B D hb hd hright w)))

end Building
end U3Galois
