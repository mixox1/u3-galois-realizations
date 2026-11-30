import U3Galois.BykovskiiBridge

/-! A reduction witness records the subdivision, orientation and column
rescaling steps. Evaluation lands in the finite Bykovskii module. -/
namespace U3Galois.Bykovskii
open Lean.Grind Building GlobalHecke HeckeCosets
open FiniteModule
noncomputable section

inductive Reduction : Mat3Z → Type where
  | singular (A : Mat3Z) (h : A.det = 0) : Reduction A
  | integral (A : Frame) : Reduction A.val
  | swap (A : Mat3Z) (r : Reduction (A.mul AdjacentSwap.firstPair.matrix)) : Reduction A
  | rescale (A : Mat3Z) (a b c : Int) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
      (r : Reduction A) : Reduction (A.mul (Mat3Z.diag a b c))
  | subdivide (a b c w : RayRep)
      (r₀ : Reduction (columnMatrix w.val b.val c.val))
      (r₁ : Reduction (columnMatrix a.val w.val c.val))
      (r₂ : Reduction (columnMatrix a.val b.val w.val)) :
      Reduction (columnMatrix a.val b.val c.val)

variable {N : Int} {K I : Type} [CommRing K]
variable (C : Character N K) (S : Transversal N I)

def Reduction.evaluate {A : Mat3Z} : Reduction A → FiniteModule C S
  | .singular _ _ => 0
  | .integral U => reduced C S U
  | .swap _ r => (-1 : K) • r.evaluate
  | .rescale _ _ _ _ _ _ _ r => r.evaluate
  | .subdivide _ _ _ _ r₀ r₁ r₂ => r₀.evaluate + (r₁.evaluate + r₂.evaluate)

theorem Reduction.sound {A : Mat3Z} (r : Reduction A) :
    (toGeometry C S).apply (r.evaluate C S) = Coinvariants.ofCycle (modularSymbol A) := by
  let F := toGeometry C S
  induction r with
  | singular A h =>
    have he : modularSymbol (K := K) A = 0 := by simp [modularSymbol, Steinberg.matrixPush, h]
    change F.apply 0 = Coinvariants.ofCycle (modularSymbol A)
    rw [F.zero, he]
    rfl
  | integral U => exact toGeometry_reduced C S U
  | swap A r ih =>
    change F.apply ((-1 : K) • r.evaluate C S) = Coinvariants.ofCycle (modularSymbol A)
    rw [F.scale, ih, modularSymbol_swap, Coinvariants.of_scale, ← Coinvariants.scale_mul]
    have h : (-1 : K) * (-1) = 1 := by grind
    rw [h, Coinvariants.scale_one]
  | rescale A a b c ha hb hc r ih =>
    change F.apply (r.evaluate C S) = Coinvariants.ofCycle (modularSymbol (A.mul (Mat3Z.diag a b c)))
    rw [modularSymbol_rescale A a b c ha hb hc]
    exact ih
  | subdivide a b c w r₀ r₁ r₂ h₀ h₁ h₂ =>
    change F.apply (r₀.evaluate C S + (r₁.evaluate C S + r₂.evaluate C S)) = _
    rw [F.add, F.add, h₀, h₁, h₂]
    rw [← Coinvariants.of_add, ← Coinvariants.of_add, ← modularSymbol_subdivide]

theorem Reduction.fromGeometry_symbol (B : Presentation K) {A : Mat3Z} (r : Reduction A) :
    (fromGeometry C S B).apply (Coinvariants.ofCycle (modularSymbol A)) = r.evaluate C S := by
  rw [← r.sound C S]
  exact (finite_presentation C S B).1 _

def presentedHecke (B : Presentation K) {D : LevelMatrix N} (R : Representatives D)
    (v : FiniteModule C S) : FiniteModule C S :=
  (fromGeometry C S B).apply (hecke C R ((toGeometry C S).apply v))

def presentedTau (B : Presentation K) (hN : N ≠ 0) (v : FiniteModule C S) : FiniteModule C S :=
  (fromGeometry C S B).apply (Coinvariants.tau hN ((toGeometry C S).apply v))

theorem toGeometry_hecke (B : Presentation K) {D : LevelMatrix N} (R : Representatives D)
    (v : FiniteModule C S) :
    (toGeometry C S).apply (presentedHecke C S B R v) = hecke C R ((toGeometry C S).apply v) :=
  (finite_presentation C S B).2 _

theorem toGeometry_tau (B : Presentation K) (hN : N ≠ 0) (v : FiniteModule C S) :
    (toGeometry C S).apply (presentedTau C S B hN v) = Coinvariants.tau hN ((toGeometry C S).apply v) :=
  (finite_presentation C S B).2 _

/-- On a generator, the Hecke operator is the weighted sum of the reduced
frames. Each reduction can be chosen independently. -/
theorem hecke_on_reduced (B : Presentation K) {D : LevelMatrix N} (R : Representatives D)
    (A : Frame) (r : ∀ X : LevelMatrix N, Reduction (X.val.mul A.val)) (c : K) :
    presentedHecke C S B R (c • reduced C S A) =
      sumOver (fun X => (C.weight X * c) • (r X).evaluate C S) R.entries := by
  let F := fromGeometry C S B
  let G := toGeometry C S
  change F.apply (hecke C R (G.apply (c • reduced C S A))) = _
  rw [G.scale, show G.apply (reduced C S A) = geometric C A from toGeometry_reduced C S A]
  unfold geometric
  rw [hecke_symbol, sumOver_hom F.apply F.zero F.add]
  apply sumOver_congr
  intro X _
  rw [F.scale, show F.apply (Coinvariants.ofCycle (modularSymbol (X.val.mul A.val))) =
      (r X).evaluate C S from (r X).fromGeometry_symbol C S B]

theorem tau_on_reduced (B : Presentation K) (hN : N ≠ 0) (A : Frame)
    (r : Reduction ((levelDiagonal N).mul A.val.cof)) (c : K) :
    presentedTau C S B hN (c • reduced C S A) = C.sigma.apply c • r.evaluate C S := by
  let F := fromGeometry C S B
  let G := toGeometry C S
  change F.apply (Coinvariants.tau hN (G.apply (c • reduced C S A))) = _
  rw [G.scale, show G.apply (reduced C S A) = geometric C A from toGeometry_reduced C S A,
    Coinvariants.tau_scale, F.scale]
  change C.sigma.apply c • F.apply (Coinvariants.ofCycle (Steinberg.tauCycle N hN C.sigma
    (modularSymbol A.val))) = _
  rw [tau_modularSymbol N hN C.sigma A.val (by rw [A.property]; decide)]
  exact congrArg (C.sigma.apply c • ·) (r.fromGeometry_symbol C S B)

theorem presented_intertwining (B : Presentation K) (hN : 0 < N) (p : GoodIndex N)
    (v : FiniteModule C S) :
    presentedTau C S B (by omega) (presentedHecke C S B (firstRepresentatives hN p) v) =
      C.value p.value • presentedHecke C S B (secondRepresentatives hN p)
        (presentedTau C S B (by omega) v) := by
  let F := fromGeometry C S B
  let G := toGeometry C S
  have h (a b : FiniteModule C S) (he : G.apply a = G.apply b) : a = b :=
    ((finite_presentation C S B).1 a).symm.trans
      ((congrArg F.apply he).trans ((finite_presentation C S B).1 b))
  apply h
  change (toGeometry C S).apply _ = _
  rw [toGeometry_tau, toGeometry_hecke, (toGeometry C S).scale, toGeometry_hecke, toGeometry_tau]
  exact global_semilinear_hecke_intertwining C hN p _

#print axioms Reduction.sound
#print axioms hecke_on_reduced
#print axioms tau_on_reduced
#print axioms presented_intertwining

end
end U3Galois.Bykovskii
