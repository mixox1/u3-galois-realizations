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

#print axioms tau_modularSymbol
#print axioms modularSymbol_three_term
#print axioms modularSymbol_signed_permutation

end
end U3Galois.Building
