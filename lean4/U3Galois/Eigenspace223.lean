import U3Galois.GeometricMatrices223

/-! The stored level-223 covector is a joint eigenvector for the actual
double cosets at 3. The inverse block controls the entire geometric dual. -/
namespace U3Galois.Bykovskii
open Lean.Grind GlobalHecke HeckeCosets UnitaryDescent HeckeAtThree
open scoped U3Galois.Bykovskii

def goodThree223 : GoodIndex 223 := ⟨3, by decide, ⟨149, by decide⟩⟩

private def T3 (i j : Fin 41) : Field64 := decode64 T3_N223[i.val]![j.val]!
private def B3 (i j : Fin 41) : Field64 := decode64 B3_N223[i.val]![j.val]!
private def phiRow (j : Fin 41) : Field64 := decode64 phi_u3_8_N223_c1[j.val]!

def firstEigenvalue223 : Field64 := decode64 33
def secondEigenvalue223 : Field64 := decode64 10

private theorem phi_last : phiRow (Fin.last 40) ≠ 0 := by decide +kernel

set_option maxHeartbeats 0 in
private theorem phi_first : ∀ j, rowAction T3 phiRow j = firstEigenvalue223 * phiRow j := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem phi_second : ∀ j, rowAction B3 phiRow j = secondEigenvalue223 * phiRow j := by
  decide +kernel

private def inverseBlock (i j : Fin 40) : Field64 :=
  decode64 Rinv_u3_8_N223_c1[i.val]![j.val]!

set_option maxHeartbeats 0 in
private theorem inverseBlock_checked : ∀ i j : Fin 40,
    rowAction inverseBlock (fun k => T3 i.castSucc k.castSucc -
      (if i = k then firstEigenvalue223 else 0)) j = if i = j then 1 else 0 := by
  decide +kernel

noncomputable section

private def fieldCoordinates (F : Dual character223) (j : Fin 41) : Field64 :=
  ⟨restrictCoordinates223 F j⟩

private theorem fieldCoordinates_injective (B : Presentation Field64) :
    Function.Injective fieldCoordinates := by
  intro F G he
  apply (geometric_coordinates223 B).1.injective
  funext j
  exact congrArg Encoded.code (congrFun he j)

private theorem fieldCoordinates_scale (B : Presentation Field64) (r : Field64) (F : Dual character223)
    (j : Fin 41) : fieldCoordinates (dualScale character223 r F) j = r * fieldCoordinates F j := by
  unfold fieldCoordinates
  rw [← coordinate_at_basis223 B, ← coordinate_at_basis223 B]
  rfl

private theorem fieldCoordinates_phi (B : Presentation Field64) (j : Fin 41) :
    fieldCoordinates (phi223 B) j = phiRow j := by
  unfold fieldCoordinates phi223
  rw [(geometric_coordinates223 B).2 phiCoordinates223]
  rfl

private theorem dualRep_eq (B : Presentation Field64) {D : LevelMatrix 223}
    (R S : Representatives D) (F : Dual character223) :
    dualHecke character223 R F = dualHecke character223 S F := by
  apply fieldCoordinates_injective B
  funext j
  unfold fieldCoordinates
  rw [← coordinate_at_basis223 B, ← coordinate_at_basis223 B]
  exact congrArg F.apply (hecke_rep_independent character223 R S (basisVector223 j))

private theorem first_action (B : Presentation Field64) (F : Dual character223) (j : Fin 41) :
    fieldCoordinates (dualT1 character223 (by decide) goodThree223 F) j =
      rowAction T3 (fieldCoordinates F) j := by
  have he : dualT1 character223 (by decide) goodThree223 F = dualHecke character223 firstAt3 F :=
    dualRep_eq B (firstRepresentatives (by decide) goodThree223) firstAt3 F
  rw [he]
  exact matrix_action_of_replay223 B firstAt3 _ first_at3_replay F j

private theorem second_action (B : Presentation Field64) (F : Dual character223) (j : Fin 41) :
    fieldCoordinates (dualT2 character223 (by decide) goodThree223 F) j =
      rowAction B3 (fieldCoordinates F) j := by
  have he : dualT2 character223 (by decide) goodThree223 F = dualHecke character223 secondAt3 F :=
    dualRep_eq B (secondRepresentatives (by decide) goodThree223) secondAt3 F
  rw [he]
  exact matrix_action_of_replay223 B secondAt3 _ second_at3_replay F j

theorem phi223_first_eigen (B : Presentation Field64) :
    dualT1 character223 (by decide) goodThree223 (phi223 B) =
      dualScale character223 firstEigenvalue223 (phi223 B) := by
  apply fieldCoordinates_injective B
  funext j
  have he : fieldCoordinates (phi223 B) = phiRow := funext (fieldCoordinates_phi B)
  rw [first_action B, fieldCoordinates_scale B, he]
  exact phi_first j

theorem phi223_second_eigen (B : Presentation Field64) :
    dualT2 character223 (by decide) goodThree223 (phi223 B) =
      dualScale character223 secondEigenvalue223 (phi223 B) := by
  apply fieldCoordinates_injective B
  funext j
  have he : fieldCoordinates (phi223 B) = phiRow := funext (fieldCoordinates_phi B)
  rw [second_action B, fieldCoordinates_scale B, he]
  exact phi_second j

/-- At level 223 the first operator alone cuts out the geometric eigenline. -/
theorem geometric_eigenline223 (B : Presentation Field64) (F : Dual character223)
    (h : dualT1 character223 (by decide) goodThree223 F =
      dualScale character223 firstEigenvalue223 F) :
    ∃ r : Field64, F = dualScale character223 r (phi223 B) := by
  have hrow (j : Fin 41) : rowAction T3 (fieldCoordinates F) j = firstEigenvalue223 * fieldCoordinates F j := by
    rw [← first_action B, h, fieldCoordinates_scale B]
  obtain ⟨r, hr⟩ := row_eigenline_of_inverse T3 inverseBlock firstEigenvalue223 phiRow phi_last
    phi_first inverseBlock_checked (fieldCoordinates F) hrow
  refine ⟨r, fieldCoordinates_injective B (funext fun j => ?_)⟩
  rw [fieldCoordinates_scale B, fieldCoordinates_phi B]
  exact hr j

theorem phi223_initial_symmetry :
    character223.value goodThree223.value * secondEigenvalue223 =
      character223.sigma.apply firstEigenvalue223 := by decide +kernel

private theorem tau_twice223 (B : Presentation Field64) (F : Dual character223) :
    dualTau character223 (by decide) (dualTau character223 (by decide) F) = F := by
  apply fieldCoordinates_injective B
  funext j
  unfold fieldCoordinates
  rw [← coordinate_at_basis223 B, ← coordinate_at_basis223 B]
  let t := Coinvariants.tau (C := character223) (by decide)
  change character223.sigma.apply (character223.sigma.apply (F.apply (t (t (basisVector223 j))))) = _
  rw [show t (t (basisVector223 j)) = basisVector223 j from Coinvariants.tau_twice _ _, character223.sigma.involution]

private theorem tau_scale223 (B : Presentation Field64) (r : Field64) (F : Dual character223) :
    dualTau character223 (by decide) (dualScale character223 r F) =
      dualScale character223 (character223.sigma.apply r) (dualTau character223 (by decide) F) := by
  apply fieldCoordinates_injective B
  funext j
  unfold fieldCoordinates
  rw [← coordinate_at_basis223 B, ← coordinate_at_basis223 B]
  exact character223.sigma.mul _ _

private theorem scale_mul223 (B : Presentation Field64) (a b : Field64) (F : Dual character223) :
    dualScale character223 a (dualScale character223 b F) = dualScale character223 (a*b) F := by
  apply fieldCoordinates_injective B
  funext j
  rw [fieldCoordinates_scale B, fieldCoordinates_scale B, fieldCoordinates_scale B, Semiring.mul_assoc]

/-- The involution conclusion of Corollary 3.2 at level 223 uses only the
initial eigenspace and the initial intertwining identity. -/
theorem phi223_tau_line (B : Presentation Field64) : ∃ r : Field64,
    dualTau character223 (by decide) (phi223 B) = dualScale character223 r (phi223 B) ∧
      character223.sigma.apply r * r = 1 := by
  let F := phi223 B
  let t := dualTau character223 (by decide)
  have he := dual_intertwining character223 (by decide) goodThree223 (t F)
  have ht : t (t F) = F := tau_twice223 B F
  change t (dualT1 character223 (by decide) goodThree223 (t F)) =
    dualScale character223 (character223.value goodThree223.value)
      (dualT2 character223 (by decide) goodThree223 (t (t F))) at he
  rw [ht, show dualT2 character223 (by decide) goodThree223 F = _ from phi223_second_eigen B,
    scale_mul223 B, phi223_initial_symmetry] at he
  have ha := congrArg t he
  change dualTau character223 (by decide) (dualTau character223 (by decide) _) =
    dualTau character223 (by decide) (dualScale character223 (character223.sigma.apply firstEigenvalue223) F) at ha
  rw [tau_twice223 B, tau_scale223 B, character223.sigma.involution] at ha
  obtain ⟨r, hr⟩ := geometric_eigenline223 B (t F) ha
  refine ⟨r, hr, ?_⟩
  have hn := congrArg t hr
  change t (t F) = dualTau character223 (by decide) (dualScale character223 r F) at hn
  rw [ht, tau_scale223 B, show dualTau character223 (by decide) F = _ from hr, scale_mul223 B] at hn
  have hc := congrArg (fun E : Dual character223 => fieldCoordinates E (Fin.last 40)) hn
  change fieldCoordinates (phi223 B) (Fin.last 40) = _ at hc
  rw [fieldCoordinates_scale B, fieldCoordinates_phi B] at hc
  have hne := phi_last
  grind

/-- The outstanding commutation at level 223. The single geometric
eigenline and the involution suffice for the second family of operators. -/
def CommutesAtThree223 (F : Dual character223) : Prop :=
  ∀ p : GoodIndex 223,
    dualT1 character223 (by decide) goodThree223 (dualT1 character223 (by decide) p F) =
      dualT1 character223 (by decide) p (dualT1 character223 (by decide) goodThree223 F)

private theorem dualHecke_scale223 (B : Presentation Field64) {D : LevelMatrix 223}
    (R : Representatives D) (r : Field64) (F : Dual character223) :
    dualHecke character223 R (dualScale character223 r F) =
      dualScale character223 r (dualHecke character223 R F) := by
  apply fieldCoordinates_injective B
  funext j
  unfold fieldCoordinates
  rw [← coordinate_at_basis223 B, ← coordinate_at_basis223 B]
  rfl

/-- All conclusions of Corollary 3.2 follow from first-family commutation
on the stored covector at level 223. -/
theorem corollary32_level223 (B : Presentation Field64)
    (commutes : CommutesAtThree223 (phi223 B)) :
    let F := phi223 B
    (∃ r : Field64, dualTau character223 (by decide) F = dualScale character223 r F ∧
      character223.sigma.apply r * r = 1) ∧
    (∀ p : GoodIndex 223, ∃ a b : Field64,
      dualT1 character223 (by decide) p F = dualScale character223 a F ∧
      dualT2 character223 (by decide) p F = dualScale character223 b F ∧
      character223.value p.value * b = character223.sigma.apply a) := by
  let F := phi223 B
  obtain ⟨r, hr, hrnorm⟩ := phi223_tau_line B
  refine ⟨⟨r,hr,hrnorm⟩, ?_⟩
  intro p
  have hc := commutes p
  have hs₁ (c : Field64) :
      dualT1 character223 (by decide) p (dualScale character223 c F) =
        dualScale character223 c (dualT1 character223 (by decide) p F) :=
    dualHecke_scale223 B (firstRepresentatives (by decide) p) c F
  have hs₂ (c : Field64) :
      dualT2 character223 (by decide) p (dualScale character223 c F) =
        dualScale character223 c (dualT2 character223 (by decide) p F) :=
    dualHecke_scale223 B (secondRepresentatives (by decide) p) c F
  change _ = _ at hc
  rw [phi223_first_eigen B, hs₁ _] at hc
  obtain ⟨a,ha⟩ := geometric_eigenline223 B (dualT1 character223 (by decide) p F) hc
  let c := character223.value p.value
  let b := character223.sigma.apply c * character223.sigma.apply a
  have hnorm : c * character223.sigma.apply c = 1 := character223.unit_norm p.unit
  have hb : c * b = character223.sigma.apply a := by
    change c * (character223.sigma.apply c * character223.sigma.apply a) = _
    rw [← Semiring.mul_assoc, hnorm, Semiring.one_mul]
  refine ⟨a,b,ha,?_,hb⟩
  have he := dual_intertwining character223 (by decide) p F
  rw [ha, tau_scale223 B, hr, hs₂ r, scale_mul223 B, scale_mul223 B] at he
  apply fieldCoordinates_injective B
  funext j
  have hv := congrArg (fun E : Dual character223 => fieldCoordinates E j) he
  rw [fieldCoordinates_scale B, fieldCoordinates_scale B] at hv
  rw [fieldCoordinates_scale B]
  change character223.sigma.apply a * r * fieldCoordinates F j =
    c * r * fieldCoordinates (dualT2 character223 (by decide) p F) j at hv
  have hmul : (c*r) * (b * fieldCoordinates F j) =
      character223.sigma.apply a * r * fieldCoordinates F j := by
    grind
  have hn : c * r ≠ 0 := by
    intro hz
    have hh : (c*r) * (character223.sigma.apply c * character223.sigma.apply r) = 1 := by grind
    rw [hz, Semiring.zero_mul] at hh
    exact Field.zero_ne_one hh
  have hh := hv.symm.trans hmul.symm
  grind

#print axioms phi223_first_eigen
#print axioms phi223_second_eigen
#print axioms geometric_eigenline223
#print axioms phi223_tau_line
#print axioms corollary32_level223

end
end U3Galois.Bykovskii
