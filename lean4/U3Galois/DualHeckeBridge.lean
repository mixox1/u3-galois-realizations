import U3Galois.AshRudolphExistence

/-! The contragredient Hecke action and the semilinear action on actual
linear functionals. -/
namespace U3Galois.Bykovskii
open Lean.Grind GlobalHecke HeckeCosets Building
noncomputable section
variable {N : Int} {K : Type} [Field K] (C : Character N K)

scoped instance : AddCommMonoid K where
  zero := 0
  add := (· + ·)
  add_zero := Semiring.add_zero
  add_comm := Semiring.add_comm
  add_assoc := Semiring.add_assoc

scoped instance : SMul K K := ⟨(· * ·)⟩

scoped instance : SpaceLaws K K where
  scale_zero := Semiring.mul_zero
  zero_scale := Semiring.zero_mul
  one_scale := Semiring.one_mul
  mul_scale := Semiring.mul_assoc
  add_scale := Semiring.right_distrib
  scale_add := Semiring.left_distrib

private theorem linear_ext {V : Type} [AddCommMonoid V] [SMul K V]
    (F G : Linear K V K) (h : ∀ x, F.apply x = G.apply x) : F = G := by
  cases F
  cases G
  cases funext h
  rfl

abbrev Dual := Linear K (Coinvariants C) K

def dualScale (a : K) (F : Dual C) : Dual C where
  apply x := a * F.apply x
  zero := by rw [F.zero, Semiring.mul_zero]
  add x y := by rw [F.add, Semiring.left_distrib]
  scale b x := by
    rw [F.scale]
    change a * (b*F.apply x) = b * (a*F.apply x)
    grind

private def heckeLinear {D : LevelMatrix N} (R : Representatives D) :
    Linear K (Coinvariants C) (Coinvariants C) where
  apply := hecke C R
  zero := by
    have h := hecke_scale C R (0 : K) (0 : Coinvariants C)
    simpa only [SpaceLaws.zero_scale] using h
  add := hecke_add C R
  scale := hecke_scale C R

def dualHecke {D : LevelMatrix N} (R : Representatives D) (F : Dual C) : Dual C :=
  F.comp (heckeLinear C R)

def dualTau (hN : N ≠ 0) (F : Dual C) : Dual C where
  apply x := C.sigma.apply (F.apply (Coinvariants.tau hN x))
  zero := by rw [Coinvariants.tau_zero, F.zero, C.sigma.zero]
  add x y := by rw [Coinvariants.tau_add, F.add, C.sigma.add]
  scale a x := by
    rw [Coinvariants.tau_scale, F.scale]
    change C.sigma.apply (C.sigma.apply a * F.apply (Coinvariants.tau hN x)) =
      a * C.sigma.apply (F.apply (Coinvariants.tau hN x))
    rw [C.sigma.mul, C.sigma.involution]

def dualT1 (hN : 0 < N) (p : GoodIndex N) : Dual C → Dual C :=
  dualHecke C (firstRepresentatives hN p)

def dualT2 (hN : 0 < N) (p : GoodIndex N) : Dual C → Dual C :=
  dualHecke C (secondRepresentatives hN p)

theorem dual_intertwining (hN : 0 < N) (p : GoodIndex N) (F : Dual C) :
    dualTau C (by omega) (dualT1 C hN p F) =
      dualScale C (C.value p.value) (dualT2 C hN p (dualTau C (by omega) F)) := by
  let h : N ≠ 0 := by omega
  apply linear_ext
  intro x
  have he := congrArg (Coinvariants.tau (C := C) h)
    (global_semilinear_hecke_intertwining C hN p (Coinvariants.tau h x))
  simp only [Coinvariants.tau_twice, Coinvariants.tau_scale] at he
  change C.sigma.apply (F.apply (T1 C hN p (Coinvariants.tau h x))) =
    C.value p.value * C.sigma.apply (F.apply (Coinvariants.tau h (T2 C hN p x)))
  rw [he, F.scale]
  change C.sigma.apply (C.sigma.apply (C.value p.value) *
    F.apply (Coinvariants.tau h (T2 C hN p x))) = _
  rw [C.sigma.mul, C.sigma.involution]

/-- Corollary 3.2 for a functional on the actual coinvariant quotient.
The global intertwining is inherited from Theorem 3.1. -/
theorem dual_eigenvalue_symmetry (hN : 0 < N) (p₀ : GoodIndex N) (a₀ b₀ : K) (F : Dual C)
    (hF : ∃ x, F.apply x ≠ 0)
    (ha : dualT1 C hN p₀ F = dualScale C a₀ F)
    (hb : dualT2 C hN p₀ F = dualScale C b₀ F)
    (hn : C.value p₀.value * b₀ = C.sigma.apply a₀)
    (h₁₁ : ∀ p, dualT1 C hN p₀ (dualT1 C hN p F) = dualT1 C hN p (dualT1 C hN p₀ F))
    (h₂₁ : ∀ p, dualT2 C hN p₀ (dualT1 C hN p F) = dualT1 C hN p (dualT2 C hN p₀ F))
    (h₁₂ : ∀ p, dualT1 C hN p₀ (dualT2 C hN p F) = dualT2 C hN p (dualT1 C hN p₀ F))
    (h₂₂ : ∀ p, dualT2 C hN p₀ (dualT2 C hN p F) = dualT2 C hN p (dualT2 C hN p₀ F))
    (hline : ∀ G, dualT1 C hN p₀ G = dualScale C a₀ G →
      dualT2 C hN p₀ G = dualScale C b₀ G → ∃ r : K, G = dualScale C r F) :
    (∃ r : K, dualTau C (by omega) F = dualScale C r F ∧ C.sigma.apply r * r = 1) ∧
    (∀ p, ∃ a b : K, dualT1 C hN p F = dualScale C a F ∧ dualT2 C hN p F = dualScale C b F ∧
      C.value p.value * b = C.sigma.apply a) := by
  let h : N ≠ 0 := by omega
  have h1 (G : Dual C) : dualScale C 1 G = G := linear_ext _ _ (fun x => Semiring.one_mul _)
  have hmul (r s : K) (G : Dual C) : dualScale C r (dualScale C s G) = dualScale C (r*s) G :=
    linear_ext _ _ (fun x => (Semiring.mul_assoc r s (G.apply x)).symm)
  have hsem (r : K) (G : Dual C) :
      dualTau C h (dualScale C r G) = dualScale C (C.sigma.apply r) (dualTau C h G) :=
    linear_ext _ _ (fun _ => C.sigma.mul _ _)
  have hi (G : Dual C) : dualTau C h (dualTau C h G) = G := by
    apply linear_ext
    intro x
    change C.sigma.apply (C.sigma.apply (G.apply (Coinvariants.tau h (Coinvariants.tau h x)))) = G.apply x
    rw [Coinvariants.tau_twice, C.sigma.involution]
  have hc (r s : K) (he : dualScale C r F = dualScale C s F) : r = s := by
    obtain ⟨x, hx⟩ := hF
    have e := congrArg (fun G : Dual C => G.apply x) he
    change r*F.apply x = s*F.apply x at e
    grind
  exact global_unitarity_of_1d_eigenspace 1 (· * ·) (dualScale C) C.sigma.apply
    Semiring.mul_assoc CommSemiring.mul_comm Semiring.one_mul h1 hmul C.sigma.involution C.sigma.mul
    (dualT1 C hN) (dualT2 C hN) (fun p => C.value p.value) (dualTau C h)
    (fun _ _ _ => linear_ext _ _ (fun _ => rfl)) (fun _ _ _ => linear_ext _ _ (fun _ => rfl)) hsem hi
    (fun p => C.unit_norm p.unit) (dual_intertwining C hN) p₀ a₀ b₀ F hc ha hb hn h₁₁ h₂₁ h₁₂ h₂₂ hline

variable {I : Type} (S : Transversal N I)

/-- A solution of the finite presentation gives a functional on the
geometric quotient with those exact coordinates. -/
def dualOfCoordinates (B : Presentation K) (f : I → K) (hf : FiniteModule.FiniteRelations C S f) :
    Dual C := (FiniteModule.lift C S f hf).comp (fromGeometry C S B)

theorem dualOfCoordinates_generator (B : Presentation K) (f : I → K)
    (hf : FiniteModule.FiniteRelations C S f) (i : I) :
    (dualOfCoordinates C S B f hf).apply (geometric C (S.lift i)) = f i := by
  change (FiniteModule.lift C S f hf).apply ((fromGeometry C S B).apply (geometric C (S.lift i))) = _
  rw [fromGeometry_symbol, FiniteModule.reduced_lift]
  rfl

theorem dualOfCoordinates_hecke (B : Presentation K) (f : I → K)
    (hf : FiniteModule.FiniteRelations C S f) {D : LevelMatrix N} (R : Representatives D)
    (A : Frame) (r : ∀ X : LevelMatrix N, Reduction (X.val.mul A.val)) :
    (dualHecke C R (dualOfCoordinates C S B f hf)).apply (geometric C A) =
      sumOver (fun X => C.weight X * (FiniteModule.lift C S f hf).apply ((r X).evaluate C S)) R.entries := by
  let F := FiniteModule.lift C S f hf
  change F.apply ((fromGeometry C S B).apply (hecke C R (geometric C A))) = _
  rw [← toGeometry_reduced C S A]
  change F.apply (presentedHecke C S B R (FiniteModule.reduced C S A)) = _
  rw [← SpaceLaws.one_scale (K := K) (FiniteModule.reduced C S A), hecke_on_reduced C S B R A r,
    sumOver_hom F.apply F.zero F.add]
  apply sumOver_congr
  intro X _
  rw [F.scale, Semiring.mul_one]
  rfl

#print axioms dual_intertwining
#print axioms dual_eigenvalue_symmetry
#print axioms dualOfCoordinates_hecke

end
end U3Galois.Bykovskii
