import U3Galois.Building
import Init.Grind.Module.Basic

/-! The Steinberg module as the finite one-cycles of the rank-two building.
The building is a graph, so its first homology has no two-boundaries.
The equivalent antisymmetric description records the coefficient in both
directions of an edge, with opposite signs. -/

namespace U3Galois
open Lean.Grind

def sumOver {α V : Type} [AddCommMonoid V] (f : α → V) : List α → V
  | [] => 0
  | x :: xs => f x + sumOver f xs

theorem sumOver_congr {α V : Type} [AddCommMonoid V] {f g : α → V} (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : sumOver f xs = sumOver g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sumOver, sumOver, h x (by simp), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumOver_map {α β V : Type} [AddCommMonoid V] (l : List α) (g : α → β) (f : β → V) :
    sumOver f (l.map g) = sumOver (fun a => f (g a)) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumOver, ih]

theorem sumOver_append {α V : Type} [AddCommMonoid V] (xs ys : List α) (f : α → V) :
    sumOver f (xs ++ ys) = sumOver f xs + sumOver f ys := by
  induction xs with
  | nil => simp [sumOver, AddCommMonoid.add_comm 0 (sumOver f ys), AddCommMonoid.add_zero]
  | cons x xs ih => simp only [List.cons_append, sumOver, ih, AddCommMonoid.add_assoc]

theorem sumOver_perm {α V : Type} [AddCommMonoid V] {xs ys : List α} (h : xs.Perm ys)
    (f : α → V) : sumOver f xs = sumOver f ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sumOver, ih]
  | swap x y l =>
    simp only [sumOver, ← AddCommMonoid.add_assoc]
    rw [AddCommMonoid.add_comm (f y) (f x)]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem sumOver_hom {α V W : Type} [AddCommMonoid V] [AddCommMonoid W]
    (g : V → W) (hz : g 0 = 0) (ha : ∀ x y, g (x+y) = g x + g y)
    (f : α → V) (xs : List α) : g (sumOver f xs) = sumOver (fun a => g (f a)) xs := by
  induction xs with
  | nil => exact hz
  | cons x xs ih => simp only [sumOver, ha, ih]

theorem sumOver_add {α V : Type} [AddCommMonoid V] (xs : List α) (f g : α → V) :
    sumOver (fun x => f x + g x) xs = sumOver f xs + sumOver g xs := by
  induction xs with
  | nil => exact (AddCommMonoid.add_zero _).symm
  | cons x xs ih =>
    simp only [sumOver, ih]
    rw [AddCommMonoid.add_assoc (f x) (g x), ← AddCommMonoid.add_assoc (g x),
      AddCommMonoid.add_comm (g x) (sumOver f xs), AddCommMonoid.add_assoc (sumOver f xs),
      ← AddCommMonoid.add_assoc (f x)]

structure CoefficientInvolution (K : Type) [CommRing K] where
  apply : K → K
  zero : apply 0 = 0
  one : apply 1 = 1
  add : ∀ x y, apply (x + y) = apply x + apply y
  mul : ∀ x y, apply (x * y) = apply x * apply y
  involution : ∀ x, apply (apply x) = x

theorem CoefficientInvolution.neg {K : Type} [CommRing K] (σ : CoefficientInvolution K)
    (x : K) : σ.apply (-x) = -σ.apply x := by
  have h := σ.add (-x) x
  rw [Ring.neg_add_cancel, σ.zero] at h
  grind

theorem CoefficientInvolution.sub {K : Type} [CommRing K] (σ : CoefficientInvolution K)
    (x y : K) : σ.apply (x-y) = σ.apply x - σ.apply y := by
  rw [Ring.sub_eq_add_neg, σ.add, σ.neg, ← Ring.sub_eq_add_neg]

namespace Building

def Automorphism.comp (g h : Automorphism) : Automorphism where
  forward := g.forward ∘ h.forward
  backward := h.backward ∘ g.backward
  left_inv x := by
    change h.backward (g.backward (g.forward (h.forward x))) = x
    rw [g.left_inv (h.forward x), h.left_inv x]
  right_inv x := by
    change g.forward (h.forward (h.backward (g.backward x))) = x
    rw [h.right_inv (g.backward x), g.right_inv x]
  adjacent x y := (g.adjacent _ _).trans (h.adjacent _ _)

structure DirectedEdge where
  src : Vertex
  tgt : Vertex
  incident : Adjacent src tgt

def DirectedEdge.map (g : Automorphism) (e : DirectedEdge) : DirectedEdge :=
  ⟨g.forward e.src, g.forward e.tgt, (g.adjacent _ _).mpr e.incident⟩

noncomputable section
variable {K : Type} [CommRing K]

local instance : AddCommMonoid K where
  zero := 0
  add := (· + ·)
  add_zero := Semiring.add_zero
  add_comm := Semiring.add_comm
  add_assoc := Semiring.add_assoc

open Classical in
def indicator (v w : Vertex) : K := if v = w then 1 else 0

def edgeCoeff (e : DirectedEdge) (x y : Vertex) : K :=
  indicator e.src x * indicator e.tgt y - indicator e.tgt x * indicator e.src y

def edgeBoundary (e : DirectedEdge) (x : Vertex) : K := indicator e.src x - indicator e.tgt x

abbrev ChainTerms (K : Type) := List (DirectedEdge × K)

def coefficients (l : ChainTerms K) (x y : Vertex) : K :=
  sumOver (fun e => e.2 * edgeCoeff e.1 x y) l

def boundary (l : ChainTerms K) (x : Vertex) : K :=
  sumOver (fun e => e.2 * edgeBoundary e.1 x) l

/-- A finite antisymmetric edge function with zero boundary. The list is a
finite presentation of the chain, and does not occur in the equality type. -/
abbrev Steinberg (K : Type) [CommRing K] :=
  { f : Vertex → Vertex → K //
    ∃ l : ChainTerms K, (∀ x y, coefficients l x y = f x y) ∧ ∀ x, boundary l x = 0 }

namespace Steinberg

theorem ext {v w : Steinberg K} (h : ∀ x y, v.val x y = w.val x y) : v = w :=
  Subtype.ext (funext fun x => funext (h x))

def zero : Steinberg K := ⟨fun _ _ => 0, ⟨[], fun _ _ => rfl, fun _ => rfl⟩⟩

def add (v w : Steinberg K) : Steinberg K := ⟨fun x y => v.val x y + w.val x y, by
  obtain ⟨l, hl, hbl⟩ := v.property
  obtain ⟨m, hm, hbm⟩ := w.property
  refine ⟨l ++ m, ?_, ?_⟩
  · intro x y
    unfold coefficients at *
    rw [sumOver_append, hl, hm]
  · intro x
    unfold boundary at *
    rw [sumOver_append, hbl, hbm, Semiring.add_zero]⟩

instance : AddCommMonoid (Steinberg K) where
  zero := zero
  add := add
  add_zero v := ext (fun x y => Semiring.add_zero (v.val x y))
  add_comm v w := ext (fun x y => Semiring.add_comm (v.val x y) (w.val x y))
  add_assoc v w u := ext (fun x y => Semiring.add_assoc (v.val x y) (w.val x y) (u.val x y))

private theorem sum_scaledTerms (a : K) (l : ChainTerms K) (f : DirectedEdge → K) :
    sumOver (fun e => e.2 * f e.1) (l.map fun e => (e.1, a * e.2)) =
      a * sumOver (fun e => e.2 * f e.1) l := by
  rw [sumOver_map, sumOver_hom (a * ·) (Semiring.mul_zero a) (Semiring.left_distrib a)]
  exact sumOver_congr l (fun e _ => Semiring.mul_assoc a e.2 (f e.1))

def scale (a : K) (v : Steinberg K) : Steinberg K := ⟨fun x y => a * v.val x y, by
  obtain ⟨l, hl, hb⟩ := v.property
  refine ⟨l.map fun e => (e.1, a * e.2), ?_, ?_⟩
  · intro x y
    unfold coefficients at *
    rw [sum_scaledTerms a l (fun e => edgeCoeff e x y), hl x y]
  · intro x
    unfold boundary at *
    rw [sum_scaledTerms a l (fun e => edgeBoundary e x), hb x, Semiring.mul_zero]⟩

instance : SMul K (Steinberg K) := ⟨scale⟩

theorem scale_zero (a : K) : a • (0 : Steinberg K) = 0 :=
  ext (fun _ _ => Semiring.mul_zero a)

theorem scale_one (v : Steinberg K) : (1 : K) • v = v :=
  ext (fun x y => Semiring.one_mul (v.val x y))

theorem scale_mul (a b : K) (v : Steinberg K) : (a*b) • v = a • (b • v) :=
  ext (fun x y => Semiring.mul_assoc a b (v.val x y))

theorem scale_add (a : K) (v w : Steinberg K) : a • (v+w) = a • v + a • w :=
  ext (fun x y => Semiring.left_distrib a (v.val x y) (w.val x y))

theorem indicator_transport (g : Automorphism) (x y : Vertex) :
    (indicator (K := K) (g.forward x) y) = indicator x (g.backward y) := by
  have h : g.forward x = y ↔ x = g.backward y := by
    constructor
    · intro he
      rw [← he, g.left_inv]
    · intro he
      rw [he, g.right_inv]
  by_cases he : g.forward x = y
  · simp only [indicator, ite_eq_left he, ite_eq_left (h.mp he)]
  · simp only [indicator, ite_eq_right he, ite_eq_right (fun e => he (h.mpr e))]

def push (g : Automorphism) (v : Steinberg K) : Steinberg K :=
  ⟨fun x y => v.val (g.backward x) (g.backward y), by
    obtain ⟨l, hl, hb⟩ := v.property
    refine ⟨l.map fun e => (e.1.map g, e.2), ?_, ?_⟩
    · intro x y
      change coefficients (l.map fun e => (e.1.map g, e.2)) x y = v.val (g.backward x) (g.backward y)
      rw [← hl (g.backward x) (g.backward y)]
      unfold coefficients
      rw [sumOver_map]
      exact sumOver_congr l (fun e _ => by
        simp only [edgeCoeff, DirectedEdge.map, indicator_transport])
    · intro x
      unfold boundary at *
      rw [sumOver_map, ← hb (g.backward x)]
      exact sumOver_congr l (fun e _ => by
        simp only [edgeBoundary, DirectedEdge.map, indicator_transport])⟩

theorem push_zero (g : Automorphism) : push g (0 : Steinberg K) = 0 := ext (fun _ _ => rfl)
theorem push_add (g : Automorphism) (v w : Steinberg K) : push g (v+w) = push g v + push g w :=
  ext (fun _ _ => rfl)
theorem push_scale (g : Automorphism) (a : K) (v : Steinberg K) : push g (a • v) = a • push g v :=
  ext (fun _ _ => rfl)

theorem push_comp (g h : Automorphism) (v : Steinberg K) : push (g.comp h) v = push g (push h v) :=
  ext (fun _ _ => rfl)

theorem push_congr {g h : Automorphism} (he : ∀ x, g.forward x = h.forward x)
    (v : Steinberg K) : push g v = push h v := by
  have hb (x : Vertex) : g.backward x = h.backward x := by
    have he' := he (g.backward x)
    rw [g.right_inv] at he'
    exact (h.left_inv (g.backward x)).symm.trans (congrArg h.backward he'.symm)
  exact ext (fun x y => by simp only [push, hb])

theorem push_id (g : Automorphism) (he : ∀ x, g.forward x = x)
    (v : Steinberg K) : push g v = v := by
  have hb (x : Vertex) : g.backward x = x := (he (g.backward x)).symm.trans (g.right_inv x)
  exact ext (fun x y => by simp only [push, hb])

private theorem indicator_map (σ : CoefficientInvolution K) (x y : Vertex) :
    σ.apply (indicator x y) = indicator x y := by
  by_cases h : x = y <;> simp [indicator, h, σ.one, σ.zero]

def mapCoefficients (σ : CoefficientInvolution K) (v : Steinberg K) : Steinberg K :=
  ⟨fun x y => σ.apply (v.val x y), by
    obtain ⟨l, hl, hb⟩ := v.property
    refine ⟨l.map fun e => (e.1, σ.apply e.2), ?_, ?_⟩
    · intro x y
      change coefficients (l.map fun e => (e.1, σ.apply e.2)) x y = σ.apply (v.val x y)
      rw [← hl x y]
      unfold coefficients
      rw [sumOver_map, sumOver_hom σ.apply σ.zero σ.add]
      exact sumOver_congr l (fun e _ => by
        simp only [edgeCoeff, σ.mul, σ.sub, indicator_map])
    · intro x
      unfold boundary at *
      rw [← σ.zero, ← hb x, sumOver_map, sumOver_hom σ.apply σ.zero σ.add]
      exact sumOver_congr l (fun e _ => by
        simp only [edgeBoundary, σ.mul, σ.sub, indicator_map])⟩

theorem mapCoefficients_zero (σ : CoefficientInvolution K) :
    mapCoefficients σ (0 : Steinberg K) = 0 := ext (fun _ _ => σ.zero)
theorem mapCoefficients_add (σ : CoefficientInvolution K) (v w : Steinberg K) :
    mapCoefficients σ (v+w) = mapCoefficients σ v + mapCoefficients σ w :=
  ext (fun x y => σ.add (v.val x y) (w.val x y))
theorem mapCoefficients_scale (σ : CoefficientInvolution K) (a : K) (v : Steinberg K) :
    mapCoefficients σ (a • v) = σ.apply a • mapCoefficients σ v :=
  ext (fun x y => σ.mul a (v.val x y))
theorem mapCoefficients_twice (σ : CoefficientInvolution K) (v : Steinberg K) :
    mapCoefficients σ (mapCoefficients σ v) = v := ext (fun x y => σ.involution (v.val x y))
theorem mapCoefficients_push (σ : CoefficientInvolution K) (g : Automorphism) (v : Steinberg K) :
    mapCoefficients σ (push g v) = push g (mapCoefficients σ v) := ext (fun _ _ => rfl)

/-- Extending by zero at singular matrices keeps the finite sum definitions
independent of proof arguments. All Hecke representatives are nonsingular. -/
def matrixPush (A : Mat3Z) (v : Steinberg K) : Steinberg K :=
  if h : A.det ≠ 0 then push (matrixAutomorphism A h) v else 0

theorem matrixPush_of_det (A : Mat3Z) (h : A.det ≠ 0) (v : Steinberg K) :
    matrixPush A v = push (matrixAutomorphism A h) v := by simp [matrixPush, h]

theorem matrixPush_zero (A : Mat3Z) : matrixPush A (0 : Steinberg K) = 0 := by
  by_cases h : A.det = 0 <;> simp [matrixPush, h, push_zero]

theorem matrixPush_add (A : Mat3Z) (v w : Steinberg K) :
    matrixPush A (v+w) = matrixPush A v + matrixPush A w := by
  by_cases h : A.det = 0 <;> simp [matrixPush, h, push_add, AddCommMonoid.add_zero]

theorem matrixPush_scale (A : Mat3Z) (a : K) (v : Steinberg K) :
    matrixPush A (a • v) = a • matrixPush A v := by
  by_cases h : A.det = 0 <;> simp [matrixPush, h, push_scale, scale_zero]

theorem matrixPush_id (v : Steinberg K) : matrixPush Mat3Z.id v = v := by
  rw [matrixPush_of_det _ (by decide)]
  exact push_id _ (act_id (by decide)) v

theorem matrixPush_mul (A B : Mat3Z) (v : Steinberg K) :
    matrixPush (A.mul B) v = matrixPush A (matrixPush B v) := by
  by_cases ha : A.det = 0
  · simp [matrixPush, Mat3Z.det_mul, ha]
  by_cases hb : B.det = 0
  · have hz : matrixPush B v = 0 := by simp [matrixPush, hb]
    simp only [hz, matrixPush_zero]
    simp [matrixPush, Mat3Z.det_mul, hb]
  · have hab : (A.mul B).det ≠ 0 := by
      rw [Mat3Z.det_mul]
      exact Int.mul_ne_zero ha hb
    rw [matrixPush_of_det _ hab, matrixPush_of_det _ ha, matrixPush_of_det _ hb, ← push_comp]
    exact push_congr (act_mul A B ha hb hab) v

theorem matrixPush_smul (A : Mat3Z) (c : Int) (hc : c ≠ 0) (ha : A.det ≠ 0)
    (v : Steinberg K) : matrixPush (Mat3Z.smul c A) v = matrixPush A v := by
  have hs : (Mat3Z.smul c A).det ≠ 0 := by
    rw [Mat3Z.det_smul]
    exact Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero hc hc) hc) ha
  rw [matrixPush_of_det _ hs, matrixPush_of_det _ ha]
  exact push_congr (act_smul A c hc ha hs) v

def tauCycle (N : Int) (hN : N ≠ 0) (σ : CoefficientInvolution K) (v : Steinberg K) : Steinberg K :=
  push (dualityAutomorphism N hN) (mapCoefficients σ v)

theorem tauCycle_zero (N : Int) (hN : N ≠ 0) (σ : CoefficientInvolution K) :
    tauCycle N hN σ (0 : Steinberg K) = 0 := by
  rw [tauCycle, mapCoefficients_zero, push_zero]

theorem tauCycle_add (N : Int) (hN : N ≠ 0) (σ : CoefficientInvolution K) (v w : Steinberg K) :
    tauCycle N hN σ (v+w) = tauCycle N hN σ v + tauCycle N hN σ w := by
  rw [tauCycle, mapCoefficients_add, push_add]
  rfl

theorem tauCycle_scale (N : Int) (hN : N ≠ 0) (σ : CoefficientInvolution K)
    (a : K) (v : Steinberg K) :
    tauCycle N hN σ (a • v) = σ.apply a • tauCycle N hN σ v := by
  rw [tauCycle, mapCoefficients_scale, push_scale]
  rfl

theorem tauCycle_twice (N : Int) (hN : N ≠ 0) (σ : CoefficientInvolution K) (v : Steinberg K) :
    tauCycle N hN σ (tauCycle N hN σ v) = v := by
  apply ext
  intro x y
  change σ.apply (σ.apply (v.val (duality N hN (duality N hN x))
    (duality N hN (duality N hN y)))) = _
  rw [σ.involution, duality_involution, duality_involution]

open HeckeCosets in
theorem tauCycle_act {N : Int} (hN : N ≠ 0) (σ : CoefficientInvolution K)
    (A : LevelMatrix N) (ha : A.val.det ≠ 0) (v : Steinberg K) :
    tauCycle N hN σ (matrixPush A.val v) =
      matrixPush A.tau.val (tauCycle N hN σ v) := by
  have hb : A.tau.val.det ≠ 0 := by
    rw [A.tau_det hN]
    exact Int.mul_ne_zero ha ha
  rw [matrixPush_of_det _ ha, matrixPush_of_det _ hb]
  simp only [tauCycle, mapCoefficients_push, ← push_comp]
  apply push_congr
  exact duality_equivariant hN (by decide : (1 : Int) ≠ 0) _ _ ha hb
    (by rw [Mat3Z.one_smul]; exact level_tau_mul_diagonal hN A)

end Steinberg
end
end Building
end U3Galois
