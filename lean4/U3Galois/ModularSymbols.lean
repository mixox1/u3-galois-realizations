import U3Galois.SteinbergCycles

/-! Oriented apartment cycles, the column relations, and the formula for
duality on modular symbols. -/

namespace U3Galois.Building
open Lean.Grind Steinberg

noncomputable section
variable {K : Type} [CommRing K]

private def oriented (a b x y : Vertex) : K :=
  indicator a x * indicator b y - indicator b x * indicator a y

private def hexCoeff (a b c d e f x y : Vertex) : K :=
  oriented a b x y + (oriented b c x y + (oriented c d x y +
    (oriented d e x y + (oriented e f x y + oriented f a x y))))

private def hexagon (a b c d e f : Vertex)
    (h₀ : Adjacent a b) (h₁ : Adjacent b c) (h₂ : Adjacent c d)
    (h₃ : Adjacent d e) (h₄ : Adjacent e f) (h₅ : Adjacent f a) : Steinberg K :=
  ⟨hexCoeff a b c d e f,
    ⟨[(⟨a,b,h₀⟩,1), (⟨b,c,h₁⟩,1), (⟨c,d,h₂⟩,1),
      (⟨d,e,h₃⟩,1), (⟨e,f,h₄⟩,1), (⟨f,a,h₅⟩,1)], by
      intro x y
      simp [coefficients, sumOver, edgeCoeff, hexCoeff, oriented, Semiring.one_mul, Semiring.add_zero],
      by
        intro x
        simp only [boundary, sumOver, edgeBoundary, Semiring.one_mul, Semiring.add_zero]
        grind⟩⟩

private def e₀ : RayRep :=
  ⟨⟨1,0,0⟩, by intro h; have he := congrArg Vec.x h; contradiction⟩
private def e₁ : RayRep :=
  ⟨⟨0,1,0⟩, by intro h; have he := congrArg Vec.y h; contradiction⟩
private def e₂ : RayRep :=
  ⟨⟨0,0,1⟩, by intro h; have he := congrArg Vec.z h; contradiction⟩
private def t : RayRep :=
  ⟨⟨-1,-1,0⟩, by intro h; have he := congrArg Vec.x h; contradiction⟩
private def n : RayRep :=
  ⟨⟨-1,1,0⟩, by intro h; have he := congrArg Vec.x h; contradiction⟩

private def line (x : RayRep) : Vertex := .inl (ray x)
private def plane (x : RayRep) : Vertex := .inr (ray x)

def standardSymbol : Steinberg K :=
  hexagon (line e₀) (plane e₂) (line e₁) (plane e₀) (line e₂) (plane e₁)
    rfl rfl rfl rfl rfl rfl

/-- The symbol of a frame, with the cyclic orientation used in the paper. -/
def modularSymbol (A : Mat3Z) : Steinberg K := matrixPush A standardSymbol

theorem modularSymbol_mul (A B : Mat3Z) :
    modularSymbol (K := K) (A.mul B) = matrixPush A (modularSymbol B) :=
  matrixPush_mul A B standardSymbol

private theorem push_std_value (g : Automorphism) (x y : Vertex) :
    (push g (standardSymbol (K := K))).val x y =
      hexCoeff (g.forward (line e₀)) (g.forward (plane e₂)) (g.forward (line e₁))
        (g.forward (plane e₀)) (g.forward (line e₂)) (g.forward (plane e₁)) x y := by
  change hexCoeff _ _ _ _ _ _ (g.backward x) (g.backward y) = _
  simp only [hexCoeff, oriented, ← indicator_transport]

private theorem symbol_value (A : Mat3Z) (ha : A.det ≠ 0) (x y : Vertex) :
    (modularSymbol (K := K) A).val x y =
      hexCoeff (act A ha (line e₀)) (act A ha (plane e₂)) (act A ha (line e₁))
        (act A ha (plane e₀)) (act A ha (line e₂)) (act A ha (plane e₁)) x y := by
  rw [modularSymbol, matrixPush_of_det A ha]
  exact push_std_value (matrixAutomorphism A ha) x y

private theorem ray_image (A : Mat3Z) (ha : A.det ≠ 0) (v w : RayRep)
    (s : Int) (hs : s ≠ 0) (he : apply A v.val = w.val.scale s) :
    rayAct A ha (ray v) = ray w := by
  apply ray_eq
  exact ⟨1, s, by decide, hs, (Vec.scale_one _).trans he⟩

private theorem line_image (A : Mat3Z) (ha : A.det ≠ 0) (v w : RayRep)
    (s : Int) (hs : s ≠ 0) (he : apply A v.val = w.val.scale s) :
    act A ha (line v) = line w :=
  congrArg Sum.inl (ray_image A ha v w s hs he)

private theorem plane_image (A : Mat3Z) (ha : A.det ≠ 0) (v w : RayRep)
    (s : Int) (hs : s ≠ 0) (he : apply A.cof v.val = w.val.scale s) :
    act A ha (plane v) = plane w :=
  congrArg Sum.inr (ray_image A.cof (cof_ne_zero A ha) v w s hs he)

private theorem std_coeff_fixed (σ : CoefficientInvolution K) :
    mapCoefficients σ standardSymbol = standardSymbol := by
  apply ext
  intro x y
  change σ.apply (hexCoeff _ _ _ _ _ _ x y) = hexCoeff _ _ _ _ _ _ x y
  have hf (a b : Vertex) : σ.apply (indicator a b) = (indicator a b : K) := by
    by_cases h : a = b <;> simp [indicator, h, σ.zero, σ.one]
  simp only [hexCoeff, oriented, σ.add, σ.mul, σ.sub, hf]

private theorem duality_one_std :
    push (dualityAutomorphism 1 (by decide)) (standardSymbol (K := K)) = standardSymbol := by
  have hone : (1 : Int) ≠ 0 := by decide
  have hl (v : RayRep) : duality 1 hone (line v) = plane v :=
    congrArg Sum.inr (rayAct_id (by decide) _)
  have hp (v : RayRep) : duality 1 hone (plane v) = line v :=
    congrArg Sum.inl (rayAct_id (by decide) _)
  apply ext
  intro x y
  rw [push_std_value]
  change hexCoeff (duality 1 hone (line e₀)) (duality 1 hone (plane e₂))
    (duality 1 hone (line e₁)) (duality 1 hone (plane e₀))
    (duality 1 hone (line e₂)) (duality 1 hone (plane e₁)) x y = _
  simp only [hl, hp]
  change hexCoeff (plane e₀) (line e₂) (plane e₁) (line e₀) (plane e₂) (line e₁) x y =
    hexCoeff (line e₀) (plane e₂) (line e₁) (plane e₀) (line e₂) (plane e₁) x y
  simp only [hexCoeff]
  grind

private theorem duality_std (N : Int) (hN : N ≠ 0) :
    push (dualityAutomorphism N hN) (standardSymbol (K := K)) =
      modularSymbol (levelDiagonal N) := by
  have hd : (levelDiagonal N).det ≠ 0 := (level_det N).symm ▸ hN
  let g := matrixAutomorphism (levelDiagonal N) hd
  let i := dualityAutomorphism 1 (by decide)
  calc
    _ = push (g.comp i) standardSymbol := by
      apply push_congr
      intro x
      cases x with
      | inl v =>
        change Sum.inr (rayAct (levelDiagonal N).cof (cof_ne_zero _ hd) v) =
          (Sum.inr (rayAct (levelDiagonal N).cof (cof_ne_zero _ hd)
            (rayAct Mat3Z.id (by decide) v)) : Vertex)
        rw [rayAct_id]
      | inr w =>
        change Sum.inl (rayAct (levelDiagonal N) hd w) =
          (Sum.inl (rayAct (levelDiagonal N) hd (rayAct Mat3Z.id (by decide) w)) : Vertex)
        rw [rayAct_id]
    _ = push g (push i standardSymbol) := push_comp g i standardSymbol
    _ = modularSymbol (levelDiagonal N) := by
      rw [show push i (standardSymbol (K := K)) = standardSymbol from duality_one_std]
      exact (matrixPush_of_det _ hd standardSymbol).symm

/-- The apartment formula of Theorem 3.1(2), with the cofactor representative
of inverse transpose. Scalar factors have trivial building action. -/
theorem tau_modularSymbol (N : Int) (hN : N ≠ 0) (σ : CoefficientInvolution K)
    (A : Mat3Z) (ha : A.det ≠ 0) :
    tauCycle N hN σ (modularSymbol A) = modularSymbol ((levelDiagonal N).mul A.cof) := by
  let D := levelDiagonal N
  have hd : D.det ≠ 0 := (level_det N).symm ▸ hN
  have hcofD := cof_ne_zero D hd
  have hcofA := cof_ne_zero A ha
  have hDA : (D.mul A.cof).det ≠ 0 := by
    rw [Mat3Z.det_mul]
    exact Int.mul_ne_zero hd hcofA
  have hB : (projectiveTau N A).det ≠ 0 := by
    unfold projectiveTau
    rw [Mat3Z.det_mul]
    exact Int.mul_ne_zero hDA hcofD
  have step :
      push (dualityAutomorphism N hN) (push (matrixAutomorphism A ha) (standardSymbol (K := K))) =
        push (matrixAutomorphism (projectiveTau N A) hB)
          (push (dualityAutomorphism N hN) standardSymbol) := by
    rw [← push_comp, ← push_comp]
    apply push_congr
    exact duality_equivariant hN hN A _ ha hB (projectiveTau_mul_diagonal N A)
  rw [tauCycle, modularSymbol, matrixPush_of_det _ ha, mapCoefficients_push, std_coeff_fixed,
    step, duality_std, ← matrixPush_of_det _ hB]
  change matrixPush (projectiveTau N A) (matrixPush D standardSymbol) =
    matrixPush (D.mul A.cof) standardSymbol
  rw [← matrixPush_mul, projectiveTau_mul_diagonal, matrixPush_smul _ N hN hDA]

def symbolRotation : Mat3Z :=
  { a00 := 0, a01 := -1, a02 := 0, a10 := 1, a11 := -1, a12 := 0,
    a20 := 0, a21 := 0, a22 := 1 }

private theorem rotation_value (x y : Vertex) :
    (modularSymbol (K := K) symbolRotation).val x y =
      hexCoeff (line e₁) (plane e₂) (line t) (plane n) (line e₂) (plane e₀) x y := by
  let U := symbolRotation
  have hu : U.det ≠ 0 := by decide
  rw [symbol_value U hu x y]
  rw [line_image U hu e₀ e₁ 1 (by decide) rfl, plane_image U hu e₂ e₂ 1 (by decide) rfl,
    line_image U hu e₁ t 1 (by decide) rfl, plane_image U hu e₀ n 1 (by decide) rfl,
    line_image U hu e₂ e₂ 1 (by decide) rfl, plane_image U hu e₁ e₀ (-1) (by decide) rfl]

private theorem rotation_sq_value (x y : Vertex) :
    (modularSymbol (K := K) (symbolRotation.mul symbolRotation)).val x y =
      hexCoeff (line t) (plane e₂) (line e₀) (plane e₁) (line e₂) (plane n) x y := by
  let U := symbolRotation.mul symbolRotation
  have hu : U.det ≠ 0 := by decide
  rw [symbol_value U hu x y]
  rw [line_image U hu e₀ t 1 (by decide) rfl, plane_image U hu e₂ e₂ 1 (by decide) rfl,
    line_image U hu e₁ e₀ 1 (by decide) rfl, plane_image U hu e₀ e₁ (-1) (by decide) rfl,
    line_image U hu e₂ e₂ 1 (by decide) rfl, plane_image U hu e₁ n (-1) (by decide) rfl]

theorem modularSymbol_three_term (A : Mat3Z) :
    modularSymbol (K := K) A + modularSymbol (A.mul symbolRotation) +
      modularSymbol (A.mul (symbolRotation.mul symbolRotation)) = 0 := by
  have h :
      standardSymbol (K := K) + modularSymbol symbolRotation +
        modularSymbol (symbolRotation.mul symbolRotation) = 0 := by
    apply ext
    intro x y
    change hexCoeff _ _ _ _ _ _ x y + (modularSymbol symbolRotation).val x y +
      (modularSymbol (symbolRotation.mul symbolRotation)).val x y = (0 : K)
    rw [rotation_value, rotation_sq_value]
    change hexCoeff (line e₀) (plane e₂) (line e₁) (plane e₀) (line e₂) (plane e₁) x y +
      hexCoeff (line e₁) (plane e₂) (line t) (plane n) (line e₂) (plane e₀) x y +
      hexCoeff (line t) (plane e₂) (line e₀) (plane e₁) (line e₂) (plane n) x y = 0
    simp only [hexCoeff, oriented]
    grind
  rw [modularSymbol_mul, modularSymbol_mul]
  change matrixPush A standardSymbol + _ + _ = _
  rw [← matrixPush_add, ← matrixPush_add, h, matrixPush_zero]

inductive AdjacentSwap where
  | firstPair
  | lastPair

def AdjacentSwap.matrix : AdjacentSwap → Mat3Z
  | .firstPair => ⟨0,1,0,1,0,0,0,0,1⟩
  | .lastPair => ⟨1,0,0,0,0,1,0,1,0⟩

private theorem swap_std (s : AdjacentSwap) :
    modularSymbol s.matrix = (-1 : K) • (standardSymbol (K := K)) := by
  apply ext
  intro x y
  cases s with
  | firstPair =>
    let A := AdjacentSwap.firstPair.matrix
    have ha : A.det ≠ 0 := by decide
    rw [symbol_value A ha x y]
    rw [line_image A ha e₀ e₁ 1 (by decide) rfl, plane_image A ha e₂ e₂ (-1) (by decide) rfl,
      line_image A ha e₁ e₀ 1 (by decide) rfl, plane_image A ha e₀ e₁ (-1) (by decide) rfl,
      line_image A ha e₂ e₂ 1 (by decide) rfl, plane_image A ha e₁ e₀ (-1) (by decide) rfl]
    change hexCoeff (line e₁) (plane e₂) (line e₀) (plane e₁) (line e₂) (plane e₀) x y =
      (-1 : K) * hexCoeff (line e₀) (plane e₂) (line e₁) (plane e₀) (line e₂) (plane e₁) x y
    simp only [hexCoeff, oriented]
    grind
  | lastPair =>
    let A := AdjacentSwap.lastPair.matrix
    have ha : A.det ≠ 0 := by decide
    rw [symbol_value A ha x y]
    rw [line_image A ha e₀ e₀ 1 (by decide) rfl, plane_image A ha e₂ e₁ (-1) (by decide) rfl,
      line_image A ha e₁ e₂ 1 (by decide) rfl, plane_image A ha e₀ e₀ (-1) (by decide) rfl,
      line_image A ha e₂ e₁ 1 (by decide) rfl, plane_image A ha e₁ e₂ (-1) (by decide) rfl]
    change hexCoeff (line e₀) (plane e₁) (line e₂) (plane e₀) (line e₁) (plane e₂) x y =
      (-1 : K) * hexCoeff (line e₀) (plane e₂) (line e₁) (plane e₀) (line e₂) (plane e₁) x y
    simp only [hexCoeff, oriented]
    grind

theorem modularSymbol_swap (A : Mat3Z) (s : AdjacentSwap) :
    modularSymbol (K := K) (A.mul s.matrix) = (-1 : K) • modularSymbol A := by
  rw [modularSymbol_mul, swap_std, matrixPush_scale]
  rfl

private theorem diag_std (a b c : Int) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    modularSymbol (K := K) (Mat3Z.diag a b c) = standardSymbol := by
  let A := Mat3Z.diag a b c
  have hd : A.det ≠ 0 := by
    rw [show A.det = a*b*c from Mat3Z.det_diag a b c]
    exact Int.mul_ne_zero (Int.mul_ne_zero ha hb) hc
  apply ext
  intro x y
  rw [symbol_value A hd x y]
  rw [line_image A hd e₀ e₀ a ha (by simp [A, apply, Mat3Z.diag, e₀, Vec.scale]),
    plane_image A hd e₂ e₂ (a*b) (Int.mul_ne_zero ha hb) (by
      simp [A, apply, Mat3Z.diag, Mat3Z.cof, e₂, Vec.scale]),
    line_image A hd e₁ e₁ b hb (by simp [A, apply, Mat3Z.diag, e₁, Vec.scale]),
    plane_image A hd e₀ e₀ (b*c) (Int.mul_ne_zero hb hc) (by
      simp [A, apply, Mat3Z.diag, Mat3Z.cof, e₀, Vec.scale]),
    line_image A hd e₂ e₂ c hc (by simp [A, apply, Mat3Z.diag, e₂, Vec.scale]),
    plane_image A hd e₁ e₁ (a*c) (Int.mul_ne_zero ha hc) (by
      simp [A, apply, Mat3Z.diag, Mat3Z.cof, e₁, Vec.scale])]
  rfl

theorem modularSymbol_rescale (A : Mat3Z) (a b c : Int) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    modularSymbol (K := K) (A.mul (Mat3Z.diag a b c)) = modularSymbol A := by
  rw [modularSymbol_mul, diag_std a b c ha hb hc]
  rfl

def swapProduct : List AdjacentSwap → Mat3Z
  | [] => Mat3Z.id
  | s :: w => s.matrix.mul (swapProduct w)

def swapSign : List AdjacentSwap → K
  | [] => 1
  | _ :: w => (-1 : K) * swapSign w

/-- Signed permutations are generated by adjacent swaps and nonzero
rescalings of columns. The sign here is the permutation sign. -/
theorem modularSymbol_signed_permutation (A : Mat3Z) (w : List AdjacentSwap)
    (a b c : Int) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    modularSymbol (K := K) ((A.mul (swapProduct w)).mul (Mat3Z.diag a b c)) =
      swapSign (K := K) w • modularSymbol (K := K) A := by
  rw [modularSymbol_rescale _ a b c ha hb hc]
  induction w generalizing A with
  | nil => rw [swapProduct, Mat3Z.mul_id, swapSign, scale_one]
  | cons s w ih =>
    rw [swapProduct, ← Mat3Z.mul_assoc, ih, modularSymbol_swap, ← scale_mul, swapSign,
      CommSemiring.mul_comm (swapSign (K := K) w)]

/-! A frame is the sum of the three frames obtained by replacing one
column by a given nonzero vector. Cofactor normals identify the plane
vertices in both the nonsingular and singular cases. -/

def columnMatrix (a b c : Vec) : Mat3Z :=
  ⟨a.x,b.x,c.x,a.y,b.y,c.y,a.z,b.z,c.z⟩

def column0 (A : Mat3Z) : Vec := ⟨A.a00,A.a10,A.a20⟩
def column1 (A : Mat3Z) : Vec := ⟨A.a01,A.a11,A.a21⟩
def column2 (A : Mat3Z) : Vec := ⟨A.a02,A.a12,A.a22⟩

theorem columnMatrix_eq (A : Mat3Z) :
    columnMatrix (column0 A) (column1 A) (column2 A) = A := by cases A; rfl

private def cross (a b : Vec) : Vec :=
  ⟨a.y*b.z-a.z*b.y, a.z*b.x-a.x*b.z, a.x*b.y-a.y*b.x⟩

private theorem cross_swap (a b : Vec) : cross b a = (cross a b).scale (-1) := by
  simp only [cross, Vec.scale]
  congr 1 <;> grind

private theorem cross_normal (a b c : Vec) :
    cross (cross a b) (cross b c) = b.scale (columnMatrix a b c).det := by
  simp only [cross, Vec.scale, columnMatrix, Mat3Z.det]
  congr 1 <;> grind

private theorem det_rotate (a b c : Vec) : (columnMatrix b c a).det = (columnMatrix a b c).det := by
  simp only [columnMatrix, Mat3Z.det]
  grind

private theorem vec_eq_zero (v : Vec) (hx : v.x = 0) (hy : v.y = 0) (hz : v.z = 0) :
    v = Vec.zero := by cases v; simp_all [Vec.zero]

private theorem proportional_of_cross (a b : RayRep) (h : cross a.val b.val = Vec.zero) :
    Proportional a b := by
  have hx := congrArg Vec.x h
  have hy := congrArg Vec.y h
  have hz := congrArg Vec.z h
  change a.val.y*b.val.z-a.val.z*b.val.y = 0 at hx
  change a.val.z*b.val.x-a.val.x*b.val.z = 0 at hy
  change a.val.x*b.val.y-a.val.y*b.val.x = 0 at hz
  by_cases hx' : a.val.x = 0
  · by_cases hy' : a.val.y = 0
    · have ha : a.val.z ≠ 0 := by
        intro h
        exact a.property (vec_eq_zero a.val hx' hy' h)
      have hb : b.val.z ≠ 0 := by
        intro h
        have hbx := (Int.mul_eq_zero.mp (show a.val.z*b.val.x = 0 by simpa [hx'] using hy)).resolve_left ha
        have hby := (Int.mul_eq_zero.mp (show a.val.z*b.val.y = 0 by simpa [hy'] using hx)).resolve_left ha
        exact b.property (vec_eq_zero b.val hbx hby h)
      refine ⟨b.val.z, a.val.z, hb, ha, ?_⟩
      simp only [Vec.scale]
      congr 1 <;> grind
    · have hb : b.val.y ≠ 0 := by
        intro h
        have hbx := (Int.mul_eq_zero.mp (show a.val.y*b.val.x = 0 by simpa [hx'] using hz)).resolve_left hy'
        have hbz := (Int.mul_eq_zero.mp (show a.val.y*b.val.z = 0 by simpa [h] using hx)).resolve_left hy'
        exact b.property (vec_eq_zero b.val hbx h hbz)
      refine ⟨b.val.y, a.val.y, hb, hy', ?_⟩
      simp only [Vec.scale]
      congr 1 <;> grind
  · have hb : b.val.x ≠ 0 := by
      intro h
      have hby := (Int.mul_eq_zero.mp (show a.val.x*b.val.y = 0 by simpa [h] using hz)).resolve_left hx'
      have hbz := (Int.mul_eq_zero.mp (show a.val.x*b.val.z = 0 by simpa [h] using hy)).resolve_left hx'
      exact b.property (vec_eq_zero b.val h hby hbz)
    refine ⟨b.val.x, a.val.x, hb, hx', ?_⟩
    simp only [Vec.scale]
    congr 1 <;> grind

private theorem normal_ne_zero (a b c : Vec) (h : (columnMatrix a b c).det ≠ 0) :
    cross a b ≠ Vec.zero := by
  intro he
  have hh : (cross a b).dot c = (columnMatrix a b c).det := by
    simp only [cross, Vec.dot, columnMatrix, Mat3Z.det]
    grind
  rw [he] at hh
  have h0 : Vec.zero.dot c = 0 := by simp [Vec.zero, Vec.dot]
  exact h (hh.symm.trans h0)

private def rayDifference (a b : RayRep) (n : Ray) (u v : Vertex) : K :=
  oriented (line a) (.inr n) u v - oriented (line b) (.inr n) u v

private def pathCoeff (a b : RayRep) (u v : Vertex) : K := by
  classical
  exact if hn : cross a.val b.val ≠ Vec.zero then
    rayDifference a b (ray ⟨cross a.val b.val, hn⟩) u v
  else 0

private theorem path_normal (a b : RayRep) (n : Ray) (u v : Vertex)
    (h : ∀ hn : cross a.val b.val ≠ Vec.zero, ray ⟨cross a.val b.val, hn⟩ = n) :
    pathCoeff a b u v = (rayDifference a b n u v : K) := by
  unfold pathCoeff
  split
  · next hn => rw [h hn]
  · next hn =>
    have he : line a = line b := congrArg Sum.inl
      (ray_eq (proportional_of_cross a b (Classical.not_not.mp hn)))
    rw [rayDifference, he]
    grind

private theorem path_reverse (a b : RayRep) (u v : Vertex) :
    pathCoeff a b u v + pathCoeff b a u v = (0 : K) := by
  by_cases hn : cross a.val b.val = Vec.zero
  · have hk : cross b.val a.val = Vec.zero := by rw [cross_swap, hn]; rfl
    simp [pathCoeff, hn, hk, Semiring.add_zero]
  · have hk : cross b.val a.val ≠ Vec.zero := by
      rw [cross_swap]
      intro h
      exact hn (Vec.scale_injective (a := -1) (by decide) (h.trans (show Vec.zero = Vec.zero.scale (-1) from rfl)))
    have he : ray ⟨cross b.val a.val, hk⟩ = ray ⟨cross a.val b.val, hn⟩ := by
      apply ray_eq
      refine ⟨1, -1, by decide, by decide, ?_⟩
      change (cross b.val a.val).scale 1 = (cross a.val b.val).scale (-1)
      rw [Vec.scale_one, cross_swap]
    rw [pathCoeff, dite_eq_left hn, pathCoeff, dite_eq_left hk, he]
    unfold rayDifference
    grind

private theorem normals_eq (a b c : RayRep)
    (hd : (columnMatrix a.val b.val c.val).det = 0)
    (h₁ : cross a.val b.val ≠ Vec.zero) (h₂ : cross b.val c.val ≠ Vec.zero) :
    ray ⟨cross a.val b.val, h₁⟩ = ray ⟨cross b.val c.val, h₂⟩ := by
  apply ray_eq
  apply proportional_of_cross
  change cross (cross a.val b.val) (cross b.val c.val) = Vec.zero
  rw [cross_normal, hd]
  simp [Vec.scale, Vec.zero]

private theorem triangle_of_normal (a b c : RayRep) (u v : Vertex) (n : Ray)
    (ha : ∀ h, ray ⟨cross a.val b.val, h⟩ = n)
    (hb : ∀ h, ray ⟨cross b.val c.val, h⟩ = n)
    (hc : ∀ h, ray ⟨cross c.val a.val, h⟩ = n) :
    pathCoeff a b u v + (pathCoeff b c u v + pathCoeff c a u v) = (0 : K) := by
  rw [path_normal a b n u v ha, path_normal b c n u v hb, path_normal c a n u v hc]
  unfold rayDifference
  grind

private theorem triangle_singular (a b c : RayRep) (u v : Vertex)
    (hd : (columnMatrix a.val b.val c.val).det = 0) :
    pathCoeff a b u v + (pathCoeff b c u v + pathCoeff c a u v) = (0 : K) := by
  have hd₂ := (det_rotate a.val b.val c.val).trans hd
  have hd₃ := (det_rotate b.val c.val a.val).trans hd₂
  by_cases ha : cross a.val b.val ≠ Vec.zero
  · refine triangle_of_normal a b c u v (ray ⟨_, ha⟩) (fun _ => rfl) ?_ ?_
    · intro hb
      exact (normals_eq a b c hd ha hb).symm
    · intro hc
      exact normals_eq c a b hd₃ hc ha
  · by_cases hb : cross b.val c.val ≠ Vec.zero
    · refine triangle_of_normal a b c u v (ray ⟨_, hb⟩) (fun h => False.elim (ha h)) (fun _ => rfl) ?_
      intro hc
      exact (normals_eq b c a hd₂ hb hc).symm
    · by_cases hc : cross c.val a.val ≠ Vec.zero
      · exact triangle_of_normal a b c u v (ray ⟨_, hc⟩) (fun h => False.elim (ha h))
          (fun h => False.elim (hb h)) (fun _ => rfl)
      · simp [pathCoeff, ha, hb, hc, Semiring.add_zero]

private theorem symbol_triangle (a b c : RayRep) (u v : Vertex) :
    (modularSymbol (K := K) (columnMatrix a.val b.val c.val)).val u v =
      pathCoeff a b u v + (pathCoeff b c u v + pathCoeff c a u v) := by
  let A := columnMatrix a.val b.val c.val
  by_cases hd : A.det = 0
  · have hz : modularSymbol (K := K) A = 0 := by simp [modularSymbol, matrixPush, hd]
    change (modularSymbol (K := K) A).val u v = _
    rw [hz]
    exact (triangle_singular a b c u v hd).symm
  · have h₁ := normal_ne_zero a.val b.val c.val hd
    have h₂ := normal_ne_zero b.val c.val a.val (by rw [det_rotate]; exact hd)
    have h₃ := normal_ne_zero c.val a.val b.val (by rw [det_rotate, det_rotate]; exact hd)
    change (modularSymbol (K := K) A).val u v = _
    rw [symbol_value A hd u v]
    rw [line_image A hd e₀ a 1 (by decide) (by simp [A, apply, columnMatrix, e₀, Vec.scale]),
      line_image A hd e₁ b 1 (by decide) (by simp [A, apply, columnMatrix, e₁, Vec.scale]),
      line_image A hd e₂ c 1 (by decide) (by simp [A, apply, columnMatrix, e₂, Vec.scale])]
    rw [plane_image A hd e₂ ⟨_,h₁⟩ 1 (by decide)
          (by simp [A, apply, columnMatrix, Mat3Z.cof, cross, e₂, Vec.scale] <;> grind),
      plane_image A hd e₀ ⟨_,h₂⟩ 1 (by decide)
          (by simp [A, apply, columnMatrix, Mat3Z.cof, cross, e₀, Vec.scale] <;> grind),
      plane_image A hd e₁ ⟨_,h₃⟩ 1 (by decide)
          (by simp [A, apply, columnMatrix, Mat3Z.cof, cross, e₁, Vec.scale] <;> grind)]
    simp only [pathCoeff, dite_eq_left h₁, dite_eq_left h₂, dite_eq_left h₃, rayDifference, hexCoeff, plane, oriented]
    grind

/-- The Ash–Rudolph subdivision identity, allowing singular replacement
frames, which contribute zero. -/
theorem modularSymbol_subdivide (a b c w : RayRep) :
    modularSymbol (K := K) (columnMatrix a.val b.val c.val) =
      modularSymbol (columnMatrix w.val b.val c.val) +
        (modularSymbol (columnMatrix a.val w.val c.val) +
          modularSymbol (columnMatrix a.val b.val w.val)) := by
  apply ext
  intro u v
  change (modularSymbol (K := K) _).val u v = (modularSymbol (K := K) _).val u v +
    ((modularSymbol (K := K) _).val u v + (modularSymbol (K := K) _).val u v)
  simp only [symbol_triangle]
  have h₁ := path_reverse (K := K) a w u v
  have h₂ := path_reverse (K := K) b w u v
  have h₃ := path_reverse (K := K) c w u v
  grind

#print axioms modularSymbol_subdivide

#print axioms tau_modularSymbol
#print axioms modularSymbol_three_term
#print axioms modularSymbol_signed_permutation

end
end U3Galois.Building
