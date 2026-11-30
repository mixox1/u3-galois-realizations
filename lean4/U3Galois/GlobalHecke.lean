import U3Galois.ModularSymbols
import U3Galois.FiniteHeckeCosets

/-! The weighted Hecke action on twisted Steinberg coinvariants and its
global intertwining with the semilinear duality. -/

namespace U3Galois.GlobalHecke
open Lean.Grind HeckeCosets Building

def ResidueUnit (N a : Int) : Prop := ∃ b : Int, N ∣ a*b - 1

/-- Primality of the positive integer level, expressed by its divisors. -/
structure PrimeLevel (N : Int) : Prop where
  large : 1 < N
  divisors : ∀ d : Int, 0 < d → d ∣ N → d = 1 ∨ d = N

private theorem least_nat (P : Nat → Prop) (n : Nat) (h : ∃ k ≤ n, P k) :
    ∃ k ≤ n, P k ∧ ∀ j < k, ¬ P j := by
  classical
  induction n with
  | zero =>
    obtain ⟨k, hk, hp⟩ := h
    exact ⟨k, hk, hp, by intro j hj; omega⟩
  | succ n ih =>
    by_cases he : ∃ k ≤ n, P k
    · obtain ⟨k, hk, hp, hm⟩ := ih he
      exact ⟨k, by omega, hp, hm⟩
    · obtain ⟨k, hk, hp⟩ := h
      have hk' : k = n+1 := by
        by_cases hkn : k ≤ n
        · exact False.elim (he ⟨k, hkn, hp⟩)
        · omega
      exact ⟨k, hk, hp, fun j hj hP => he ⟨j, by omega, hP⟩⟩

/-- A nonzero residue at a prime level is invertible. This explicitly
connects the unit condition in the Hecke theorem with the good-prime condition. -/
theorem residueUnit_of_primeLevel {N p : Int} (hN : PrimeLevel N) (hp : ¬ N ∣ p) :
    ResidueUnit N p := by
  let Combination (d : Int) : Prop := ∃ x y : Int, d = p*x + N*y
  let P (d : Nat) : Prop := 0 < d ∧ Combination d
  have hNpos : 0 < N := by have h := hN.large; omega
  have hcast : (N.toNat : Int) = N := Int.toNat_of_nonneg (by omega)
  have hP : P N.toNat := by
    refine ⟨by omega, 0, 1, ?_⟩
    simp [hcast]
  obtain ⟨d, _, ⟨hd, hc⟩, hmin⟩ := least_nat P N.toNat ⟨N.toNat, Nat.le_refl _, hP⟩
  obtain ⟨x, y, hxy⟩ := hc
  have hdpos : 0 < (d : Int) := by omega
  have divides (a : Int) (ha : Combination a) : (d : Int) ∣ a := by
    obtain ⟨u, v, huv⟩ := ha
    let r := a % (d : Int)
    have hr : a % (d : Int) + (d : Int) * (a / (d : Int)) = a :=
      Int.emod_add_mul_ediv a d
    by_cases hz : r = 0
    · change a % (d : Int) = 0 at hz
      rw [hz, Int.zero_add] at hr
      exact ⟨a / (d : Int), hr.symm⟩
    · have hr₁ : 0 ≤ r := Int.emod_nonneg a (by omega)
      have hr₂ : r < (d : Int) := Int.emod_lt_of_pos a hdpos
      have hrCast : (r.toNat : Int) = r := Int.toNat_of_nonneg hr₁
      have hPr : P r.toNat := by
        refine ⟨by omega, u - x*(a/(d : Int)), v - y*(a/(d : Int)), ?_⟩
        change (r.toNat : Int) = _
        rw [hrCast]
        calc
          r = a - (d : Int)*(a/(d : Int)) := by
            change r + _ = a at hr
            omega
          _ = (p*u + N*v) - (p*x + N*y)*(a/(d : Int)) := by rw [← huv, ← hxy]
          _ = _ := by grind
      exact False.elim (hmin r.toNat (by omega) hPr)
  rcases hN.divisors d hdpos (divides N ⟨0, 1, by simp⟩) with h | h
  · refine ⟨x, -y, ?_⟩
    rw [h] at hxy
    grind
  · exact False.elim (hp (h ▸ divides p ⟨1, 0, by simp⟩))

structure Character (N : Int) (K : Type) [CommRing K] where
  sigma : CoefficientInvolution K
  value : Int → K
  one : value 1 = 1
  even : value (-1) = 1
  mul : ∀ a b, value (a*b) = value a * value b
  congr : ∀ {a b}, N ∣ a-b → value a = value b
  unit_norm : ∀ {a}, ResidueUnit N a → value a * sigma.apply (value a) = 1

noncomputable section
variable {N : Int} {K : Type} [CommRing K]

namespace Character

def weight (C : Character N K) (A : LevelMatrix N) : K := C.sigma.apply (C.value A.val.a22)

theorem weight_mul (C : Character N K) (A B : LevelMatrix N) :
    C.weight (A.mul B) = C.weight A * C.weight B := by
  rw [weight, C.congr (A.same_lower_right_mod B), C.mul, C.sigma.mul]
  rfl

theorem determinant_value (C : Character N K) (A : LevelMatrix N) :
    C.value A.val.det = C.value A.val.a22 * C.value A.tau.val.a22 := by
  rw [C.congr A.tau_lower_right_mod, C.mul]

theorem gamma_norm (C : Character N K) (A : LevelMatrix N) (h : A.IsGamma) :
    C.value A.val.a22 * C.weight A = 1 := by
  obtain ⟨k, hk⟩ := A.tau_lower_right_mod
  apply C.unit_norm
  refine ⟨A.tau.val.a22, -k, ?_⟩
  change A.val.det = 1 at h
  grind

theorem gamma_tau_value (C : Character N K) (A : LevelMatrix N) (h : A.IsGamma) :
    C.value A.tau.val.a22 = C.weight A := by
  have he := C.determinant_value A
  change A.val.det = 1 at h
  rw [h, C.one] at he
  have hn := C.gamma_norm A h
  grind

theorem complement_weight (C : Character N K) (A : LevelMatrix N) {p : Int}
    (hd : A.val.det = p) (hp : ResidueUnit N p) :
    C.sigma.apply (C.weight A) = C.value p * C.weight A.tau := by
  obtain ⟨u, l, hl⟩ := hp
  obtain ⟨k, hk⟩ := A.tau_lower_right_mod
  have hunit : ResidueUnit N A.tau.val.a22 := by
    refine ⟨A.val.a22 * u, l - k*u, ?_⟩
    rw [hd] at hk
    calc
      A.tau.val.a22 * (A.val.a22 * u) - 1 =
          (p*u - 1) - (p - A.val.a22 * A.tau.val.a22) * u := by grind
      _ = N * (l - k*u) := by rw [hl, hk]; grind
  have hn := C.unit_norm hunit
  have he := C.determinant_value A
  rw [hd] at he
  rw [weight, C.sigma.involution, he]
  change C.value A.val.a22 =
    (C.value A.val.a22 * C.value A.tau.val.a22) * C.sigma.apply (C.value A.tau.val.a22)
  rw [Semiring.mul_assoc, hn, Semiring.mul_one]

end Character

/-! Quotient by the smallest linear congruence containing the twisted
coinvariant relations. -/

inductive CoinvRelation (C : Character N K) : Steinberg K → Steinberg K → Prop
  | gamma (g : LevelMatrix N) (hg : g.IsGamma) (x : Steinberg K) :
      CoinvRelation C (Steinberg.matrixPush g.val x) (C.value g.val.a22 • x)
  | refl (x : Steinberg K) : CoinvRelation C x x
  | symm {x y : Steinberg K} : CoinvRelation C x y → CoinvRelation C y x
  | trans {x y z : Steinberg K} : CoinvRelation C x y → CoinvRelation C y z → CoinvRelation C x z
  | add {x y u v : Steinberg K} :
      CoinvRelation C x y → CoinvRelation C u v → CoinvRelation C (x+u) (y+v)
  | scale (a : K) {x y : Steinberg K} :
      CoinvRelation C x y → CoinvRelation C (a • x) (a • y)

abbrev Coinvariants (C : Character N K) := Quot (CoinvRelation C)

namespace Coinvariants

variable {C : Character N K}

def ofCycle (x : Steinberg K) : Coinvariants C := Quot.mk (CoinvRelation C) x

def zero : Coinvariants C := ofCycle 0

def add (x y : Coinvariants C) : Coinvariants C :=
  Quot.lift (fun u => Quot.lift (fun v => ofCycle (u+v))
    (fun _ _ h => Quot.sound (CoinvRelation.add (.refl u) h)) y)
    (by
      intro u v h
      induction y using Quot.inductionOn with
      | _ w => exact Quot.sound (CoinvRelation.add h (.refl w))) x

def scale (a : K) (v : Coinvariants C) : Coinvariants C :=
  Quot.lift (fun x => ofCycle (a • x)) (fun _ _ h => Quot.sound (CoinvRelation.scale a h)) v

instance : AddCommMonoid (Coinvariants C) where
  zero := zero
  add := add
  add_zero x := by
    induction x using Quot.inductionOn with
    | _ x => exact congrArg ofCycle (AddCommMonoid.add_zero x)
  add_comm x y := by
    induction x using Quot.inductionOn with
    | _ x =>
      induction y using Quot.inductionOn with
      | _ y => exact congrArg ofCycle (AddCommMonoid.add_comm x y)
  add_assoc x y z := by
    induction x using Quot.inductionOn with
    | _ x =>
      induction y using Quot.inductionOn with
      | _ y =>
        induction z using Quot.inductionOn with
        | _ z => exact congrArg ofCycle (AddCommMonoid.add_assoc x y z)

instance : SMul K (Coinvariants C) := ⟨scale⟩

theorem of_add (x y : Steinberg K) : ofCycle (C := C) (x+y) = ofCycle x + ofCycle y := rfl
theorem of_scale (a : K) (x : Steinberg K) : ofCycle (C := C) (a • x) = a • ofCycle x := rfl
theorem scale_zero (a : K) : a • (0 : Coinvariants C) = 0 :=
  congrArg ofCycle (Steinberg.scale_zero a)

theorem scale_mul (a b : K) (x : Coinvariants C) : (a*b) • x = a • (b • x) := by
  induction x using Quot.inductionOn with
  | _ z => exact congrArg ofCycle (Steinberg.scale_mul a b z)

theorem scale_one (x : Coinvariants C) : (1 : K) • x = x := by
  induction x using Quot.inductionOn with
  | _ z => exact congrArg ofCycle (Steinberg.scale_one z)

theorem scale_add (a : K) (x y : Coinvariants C) : a • (x+y) = a • x + a • y := by
  induction x using Quot.inductionOn with
  | _ x =>
    induction y using Quot.inductionOn with
    | _ y => exact congrArg ofCycle (Steinberg.scale_add a x y)

theorem gamma_eq (g : LevelMatrix N) (h : g.IsGamma) (x : Steinberg K) :
    ofCycle (C := C) (Steinberg.matrixPush g.val x) = C.value g.val.a22 • ofCycle x :=
  Quot.sound (CoinvRelation.gamma g h x)

private theorem tau_respects (hN : N ≠ 0) {u v : Steinberg K} (h : CoinvRelation C u v) :
    CoinvRelation C (Steinberg.tauCycle N hN C.sigma u) (Steinberg.tauCycle N hN C.sigma v) := by
  induction h with
  | gamma g hg x =>
    have hnz : g.val.det ≠ 0 := by change g.val.det = 1 at hg; rw [hg]; decide
    rw [Steinberg.tauCycle_act hN C.sigma g hnz, Steinberg.tauCycle_scale]
    change CoinvRelation C _ (C.weight g • _)
    rw [← C.gamma_tau_value g hg]
    exact CoinvRelation.gamma g.tau (g.gamma_tau hN hg) _
  | refl x => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | add _ _ ih ih' =>
    rw [Steinberg.tauCycle_add, Steinberg.tauCycle_add]
    exact .add ih ih'
  | scale a _ ih =>
    rw [Steinberg.tauCycle_scale, Steinberg.tauCycle_scale]
    exact .scale _ ih

def tau (hN : N ≠ 0) (v : Coinvariants C) : Coinvariants C :=
  Quot.lift (fun x => ofCycle (Steinberg.tauCycle N hN C.sigma x))
    (fun _ _ h => Quot.sound (tau_respects hN h)) v

theorem tau_zero (hN : N ≠ 0) : tau hN (0 : Coinvariants C) = 0 :=
  congrArg ofCycle (Steinberg.tauCycle_zero N hN C.sigma)

theorem tau_add (hN : N ≠ 0) (x y : Coinvariants C) : tau hN (x+y) = tau hN x + tau hN y := by
  induction x using Quot.inductionOn with
  | _ x =>
    induction y using Quot.inductionOn with
    | _ y => exact congrArg ofCycle (Steinberg.tauCycle_add N hN C.sigma x y)

theorem tau_scale (hN : N ≠ 0) (a : K) (x : Coinvariants C) :
    tau hN (a • x) = C.sigma.apply a • tau hN x := by
  induction x using Quot.inductionOn with
  | _ x => exact congrArg ofCycle (Steinberg.tauCycle_scale N hN C.sigma a x)

theorem tau_twice (hN : N ≠ 0) (x : Coinvariants C) : tau hN (tau hN x) = x := by
  induction x using Quot.inductionOn with
  | _ x => exact congrArg ofCycle (Steinberg.tauCycle_twice N hN C.sigma x)

theorem modularSymbol_gamma (g : LevelMatrix N) (h : g.IsGamma) (A : Mat3Z) :
    ofCycle (C := C) (modularSymbol (g.val.mul A)) =
      C.value g.val.a22 • ofCycle (modularSymbol A) := by
  rw [modularSymbol_mul, gamma_eq g h]

theorem tau_symbol (hN : N ≠ 0) (A : Mat3Z) (ha : A.det ≠ 0) (c : K) :
    tau hN (c • ofCycle (C := C) (modularSymbol A)) =
      C.sigma.apply c • ofCycle (modularSymbol ((levelDiagonal N).mul A.cof)) := by
  rw [tau_scale]
  exact congrArg (fun v => C.sigma.apply c • ofCycle v) (tau_modularSymbol N hN C.sigma A ha)

end Coinvariants

open Coinvariants
variable (C : Character N K)

private def summand (x : Steinberg K) (A : LevelMatrix N) : Coinvariants C :=
  C.weight A • ofCycle (Steinberg.matrixPush A.val x)

private theorem summand_left_eq (x : Steinberg K) {A B : LevelMatrix N} (h : LeftEquivalent A B) :
    summand C x A = summand C x B := by
  obtain ⟨g, hg, rfl⟩ := h
  unfold summand
  rw [LevelMatrix.mul_val, Steinberg.matrixPush_mul, gamma_eq g hg, C.weight_mul,
    ← scale_mul]
  have he : (C.weight g * C.weight A) * C.value g.val.a22 = C.weight A := by
    have hg' := C.gamma_norm g hg
    grind
  rw [he]

private def onLeftCoset (x : Steinberg K) : LeftCoset N → Coinvariants C :=
  Quotient.lift (summand C x) (fun _ _ h => summand_left_eq C x h)

private def heckeCycle {D : LevelMatrix N} (R : Representatives D) (x : Steinberg K) :
    Coinvariants C := sumOver (summand C x) R.entries

private theorem heckeCycle_congr {D : LevelMatrix N} (R S : Representatives D) (x : Steinberg K) :
    heckeCycle C R x = heckeCycle C S x := by
  have hp := sumOver_perm (R.perm_leftCosets S) (onLeftCoset C x)
  rw [sumOver_map, sumOver_map] at hp
  exact hp

private theorem heckeCycle_add {D : LevelMatrix N} (R : Representatives D) (x y : Steinberg K) :
    heckeCycle C R (x+y) = heckeCycle C R x + heckeCycle C R y := by
  unfold heckeCycle
  rw [← sumOver_add]
  apply sumOver_congr
  intro A _
  rw [summand, Steinberg.matrixPush_add, of_add, scale_add]
  rfl

private theorem heckeCycle_scale {D : LevelMatrix N} (R : Representatives D) (a : K) (x : Steinberg K) :
    heckeCycle C R (a • x) = a • heckeCycle C R x := by
  unfold heckeCycle
  rw [sumOver_hom (a • ·) (scale_zero a) (scale_add a)]
  apply sumOver_congr
  intro A _
  rw [summand, Steinberg.matrixPush_scale, of_scale, ← scale_mul, CommSemiring.mul_comm (C.weight A) a,
    scale_mul]
  rfl

private theorem heckeCycle_gamma {D : LevelMatrix N} (R : Representatives D) (g : LevelMatrix N)
    (hg : g.IsGamma) (x : Steinberg K) :
    heckeCycle C R (Steinberg.matrixPush g.val x) = C.value g.val.a22 • heckeCycle C R x := by
  have hterm (A : LevelMatrix N) :
      summand C (Steinberg.matrixPush g.val x) A =
        C.value g.val.a22 • summand C x (A.mul g) := by
    unfold summand
    rw [LevelMatrix.mul_val, Steinberg.matrixPush_mul, ← scale_mul, C.weight_mul]
    have hn := C.gamma_norm g hg
    have he : C.value g.val.a22 * (C.weight A * C.weight g) = C.weight A := by grind
    rw [he]
  calc
    _ = sumOver (fun A => C.value g.val.a22 • summand C x (A.mul g)) R.entries :=
      sumOver_congr R.entries (fun A _ => hterm A)
    _ = C.value g.val.a22 • heckeCycle C (R.rightTranslate g hg) x := by
      unfold heckeCycle
      rw [sumOver_hom (C.value g.val.a22 • ·) (scale_zero _) (scale_add _)]
      exact (sumOver_map R.entries (·.mul g) (fun A => C.value g.val.a22 • summand C x A)).symm
    _ = _ := congrArg (C.value g.val.a22 • ·) (heckeCycle_congr C _ _ x)

private theorem hecke_respects {D : LevelMatrix N} (R : Representatives D)
    {u v : Steinberg K} (h : CoinvRelation C u v) : heckeCycle C R u = heckeCycle C R v := by
  induction h with
  | gamma g hg x => rw [heckeCycle_gamma C R g hg, heckeCycle_scale]
  | refl x => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | add _ _ ih ih' => rw [heckeCycle_add, heckeCycle_add, ih, ih']
  | scale a _ ih => rw [heckeCycle_scale, heckeCycle_scale, ih]

/-- The Hecke operator attached to the double coset represented by D, using
any complete list of left coset representatives. -/
def hecke {D : LevelMatrix N} (R : Representatives D) (v : Coinvariants C) : Coinvariants C :=
  Quot.lift (heckeCycle C R) (fun _ _ h => hecke_respects C R h) v

theorem hecke_rep_independent {D : LevelMatrix N} (R S : Representatives D) (v : Coinvariants C) :
    hecke C R v = hecke C S v := by
  induction v using Quot.inductionOn with
  | _ x => exact heckeCycle_congr C R S x

theorem hecke_scale {D : LevelMatrix N} (R : Representatives D) (a : K) (v : Coinvariants C) :
    hecke C R (a • v) = a • hecke C R v := by
  induction v using Quot.inductionOn with
  | _ x => exact heckeCycle_scale C R a x

theorem hecke_add {D : LevelMatrix N} (R : Representatives D) (x y : Coinvariants C) :
    hecke C R (x+y) = hecke C R x + hecke C R y := by
  induction x using Quot.inductionOn with
  | _ u =>
    induction y using Quot.inductionOn with
    | _ v => exact heckeCycle_add C R u v

theorem hecke_symbol {D : LevelMatrix N} (R : Representatives D) (A : Mat3Z) (c : K) :
    hecke C R (c • ofCycle (modularSymbol A)) =
      sumOver (fun B => (C.weight B * c) • ofCycle (modularSymbol (B.val.mul A))) R.entries := by
  rw [hecke_scale]
  change c • sumOver (summand C (modularSymbol A)) R.entries = _
  rw [sumOver_hom (c • ·) (scale_zero _) (scale_add _)]
  apply sumOver_congr
  intro B _
  rw [summand, ← modularSymbol_mul, ← scale_mul, CommSemiring.mul_comm c]

/-- Theorem 3.1(4). The proof works for any nonzero p invertible modulo N,
and for any complete representatives of the two actual double cosets. -/
theorem hecke_intertwining (hN : N ≠ 0) {p : Int} (hp : p ≠ 0) (hgood : ResidueUnit N p)
    (R₁ : Representatives (first (N := N) p)) (R₂ : Representatives (second (N := N) p))
    (v : Coinvariants C) :
    tau hN (hecke C R₁ v) = C.value p • hecke C R₂ (tau hN v) := by
  induction v using Quot.inductionOn with
  | _ x =>
    change tau hN (heckeCycle C R₁ x) =
      C.value p • heckeCycle C R₂ (Steinberg.tauCycle N hN C.sigma x)
    let y := Steinberg.tauCycle N hN C.sigma x
    have hterm (A : LevelMatrix N) (hA : A ∈ R₁.entries) :
        tau hN (summand C x A) = C.value p • summand C y A.tau := by
      have hd := (double_det (R₁.inside A hA)).trans (first_det p)
      have hnz : A.val.det ≠ 0 := hd.symm ▸ hp
      unfold summand
      rw [tau_scale, C.complement_weight A hd hgood, scale_mul]
      have hx := congrArg (ofCycle (C := C)) (Steinberg.tauCycle_act hN C.sigma A hnz x)
      exact congrArg (fun z => C.value p • (C.weight A.tau • z)) hx
    calc
      _ = sumOver (fun A => tau hN (summand C x A)) R₁.entries :=
        sumOver_hom (tau hN) (tau_zero hN) (tau_add hN) _ _
      _ = sumOver (fun A => C.value p • summand C y A.tau) R₁.entries :=
        sumOver_congr R₁.entries hterm
      _ = C.value p • heckeCycle C (R₁.complement hN hp) y := by
        unfold heckeCycle
        rw [sumOver_hom (C.value p • ·) (scale_zero _) (scale_add _)]
        exact (sumOver_map R₁.entries LevelMatrix.tau (fun A => C.value p • summand C y A)).symm
      _ = _ := congrArg (C.value p • ·) (heckeCycle_congr C _ _ y)

#print axioms hecke_intertwining

end

structure GoodIndex (N : Int) where
  value : Int
  positive : 0 < value
  unit : ResidueUnit N value

theorem GoodIndex.nonzero {N : Int} (p : GoodIndex N) : p.value ≠ 0 := by
  have h := p.positive
  omega

def GoodIndex.ofPrimeLevel {N : Int} (hN : PrimeLevel N) (p : Int) (hp : 0 < p) (hg : ¬ N ∣ p) :
    GoodIndex N := ⟨p, hp, residueUnit_of_primeLevel hN hg⟩

noncomputable section
variable {N : Int} {K : Type} [CommRing K] (C : Character N K)

def firstRepresentatives (hN : 0 < N) (p : GoodIndex N) :
    Representatives (first (N := N) p.value) :=
  representatives _ hN (by rw [first_det]; exact p.positive)

def secondRepresentatives (hN : 0 < N) (p : GoodIndex N) :
    Representatives (second (N := N) p.value) :=
  representatives _ hN (by
    rw [second_det]
    exact Int.mul_pos p.positive p.positive)

def T1 (hN : 0 < N) (p : GoodIndex N) : Coinvariants C → Coinvariants C :=
  hecke C (firstRepresentatives hN p)

def T2 (hN : 0 < N) (p : GoodIndex N) : Coinvariants C → Coinvariants C :=
  hecke C (secondRepresentatives hN p)

/-- Theorem 3.1(4) with the complete representatives constructed in
FiniteHeckeCosets, quantified over every good index. -/
theorem global_semilinear_hecke_intertwining (hN : 0 < N) (p : GoodIndex N) (v : Coinvariants C) :
    Coinvariants.tau (by omega : N ≠ 0) (T1 C hN p v) =
      C.value p.value • T2 C hN p (Coinvariants.tau (by omega : N ≠ 0) v) :=
  hecke_intertwining C (by omega) p.nonzero p.unit
    (firstRepresentatives hN p) (secondRepresentatives hN p) v

#print axioms global_semilinear_hecke_intertwining

/-- The existing eigenspace argument specialized to the Hecke operators on
Steinberg coinvariants. The commutativity and eigenspace hypotheses are those
of Corollary 3.2. Intertwining is supplied by Theorem 3.1. -/
theorem eigenvalue_symmetry (hN : 0 < N) (p₀ : GoodIndex N) (a₀ b₀ : K) (v : Coinvariants C)
    (hc : ∀ r s : K, r • v = s • v → r = s)
    (ha : T1 C hN p₀ v = a₀ • v)
    (hb : T2 C hN p₀ v = b₀ • v)
    (hn : C.value p₀.value * b₀ = C.sigma.apply a₀)
    (h₁₁ : ∀ p, T1 C hN p₀ (T1 C hN p v) = T1 C hN p (T1 C hN p₀ v))
    (h₂₁ : ∀ p, T2 C hN p₀ (T1 C hN p v) = T1 C hN p (T2 C hN p₀ v))
    (h₁₂ : ∀ p, T1 C hN p₀ (T2 C hN p v) = T2 C hN p (T1 C hN p₀ v))
    (h₂₂ : ∀ p, T2 C hN p₀ (T2 C hN p v) = T2 C hN p (T2 C hN p₀ v))
    (hline : ∀ w, T1 C hN p₀ w = a₀ • w → T2 C hN p₀ w = b₀ • w →
      ∃ r : K, w = r • v) :
    (∃ r : K, Coinvariants.tau (by omega : N ≠ 0) v = r • v ∧ C.sigma.apply r * r = 1) ∧
    (∀ p, ∃ a b : K, T1 C hN p v = a • v ∧ T2 C hN p v = b • v ∧
      C.value p.value * b = C.sigma.apply a) :=
  let h₀ : N ≠ 0 := by omega
  global_unitarity_of_1d_eigenspace 1 (· * ·) (· • ·) C.sigma.apply
    Semiring.mul_assoc CommSemiring.mul_comm Semiring.one_mul Coinvariants.scale_one
    (fun r s w => (Coinvariants.scale_mul r s w).symm) C.sigma.involution C.sigma.mul
    (T1 C hN) (T2 C hN) (fun p => C.value p.value) (Coinvariants.tau h₀)
    (fun p => hecke_scale C (firstRepresentatives hN p))
    (fun p => hecke_scale C (secondRepresentatives hN p))
    (Coinvariants.tau_scale h₀) (Coinvariants.tau_twice h₀)
    (fun p => C.unit_norm p.unit)
    (global_semilinear_hecke_intertwining C hN)
    p₀ a₀ b₀ v hc ha hb hn h₁₁ h₂₁ h₁₂ h₂₂ hline

#print axioms eigenvalue_symmetry

end
end U3Galois.GlobalHecke
