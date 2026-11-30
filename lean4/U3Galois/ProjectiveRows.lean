import U3Galois.BykovskiiBridge

/-! The three normalized charts of the bottom row give a transversal at
prime level. The coefficient is the character of the scalar removed from
the row. -/
namespace U3Galois.Bykovskii
open Lean.Grind GlobalHecke HeckeCosets
noncomputable section

/-- (0,0,1), (0,1,c), and (1,b,c), with residues in their standard range. -/
inductive Point (n : Nat) where
  | last
  | middle (c : Fin n)
  | first (b c : Fin n)
  deriving DecidableEq

namespace Point

def lift {n : Nat} : Point n → Frame
  | .last => ⟨Mat3Z.id, by decide⟩
  | .middle c => ⟨⟨1,0,0,0,0,-1,0,1,c.val⟩, by simp [Mat3Z.det]⟩
  | .first b c => ⟨⟨0,1,0,0,0,1,1,b.val,c.val⟩, by simp [Mat3Z.det]⟩

def code {n : Nat} : Point n → Nat
  | .last => 0
  | .middle c => 1+c.val
  | .first b c => 1+n+b.val*n+c.val

theorem code_bound {n : Nat} (i : Point n) : i.code < n*n+n+1 := by
  cases i with
  | last => simp [code]
  | middle c => have := c.isLt; simp [code]; omega
  | first b c =>
    have hb := Nat.mul_le_mul_right n (Nat.succ_le_of_lt b.isLt)
    rw [Nat.succ_mul] at hb
    have := c.isLt
    simp [code]
    omega

def ofCode {n : Nat} (hp : 0 < n) (i : Fin (n*n+n+1)) : Point n :=
  if h₀ : i.val = 0 then .last
  else if h₁ : i.val ≤ n then .middle ⟨i.val-1, by omega⟩
  else
    let r := i.val-(n+1)
    .first ⟨r/n, (Nat.div_lt_iff_lt_mul hp).mpr (by have := i.isLt; dsimp [r]; omega)⟩
      ⟨r%n, Nat.mod_lt _ hp⟩

theorem ofCode_code {n : Nat} (hp : 0 < n) (i : Point n) : ofCode hp ⟨i.code,i.code_bound⟩ = i := by
  cases i with
  | last => rfl
  | middle c =>
    have h : 1+c.val ≤ n := by have := c.isLt; omega
    simp [ofCode, code, h]
  | first b c =>
    have hn : ¬ (1+n+b.val*n+c.val ≤ n) := by omega
    have he : 1+n+b.val*n+c.val-(n+1) = b.val*n+c.val := by omega
    have hd : (b.val*n+c.val)/n = b.val := by
      rw [Nat.mul_comm b.val, Nat.mul_add_div hp, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
    have hm := Nat.mul_add_mod_of_lt (a := b.val) c.isLt
    simp [ofCode, code, hn, he, hd, hm]

theorem code_ofCode {n : Nat} (hp : 0 < n) (i : Fin (n*n+n+1)) : (ofCode hp i).code = i.val := by
  unfold ofCode
  split
  · next hi => exact hi.symm
  · next hi =>
    split
    · simp [code]; omega
    · simp only [code]
      have h := Nat.mod_add_div (i.val-(n+1)) n
      rw [Nat.mul_comm ((i.val-(n+1))/n)]
      omega

end Point

def ScaledRow (n : Nat) (A B : Mat3Z) (r : Int) : Prop :=
  (n : Int) ∣ A.a20 - r*B.a20 ∧ (n : Int) ∣ A.a21 - r*B.a21 ∧
    (n : Int) ∣ A.a22 - r*B.a22

def GammaEquiv (n : Nat) (A B : Frame) : Prop :=
  ∃ (g : LevelMatrix n) (hg : g.IsGamma), B.act g hg = A

theorem GammaEquiv.symm {n : Nat} {A B : Frame} (h : GammaEquiv n A B) :
    GammaEquiv n B A := by
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨g.adj, g.gamma_adj hg, Subtype.ext ?_⟩
  change g.adj.val.mul (g.val.mul B.val) = B.val
  rw [← Mat3Z.mul_assoc, show g.adj.val.mul g.val = Mat3Z.id from congrArg Subtype.val (g.adj_mul hg),
    Mat3Z.id_mul]

private theorem gamma_scalar_unit {n : Nat} (g : LevelMatrix n) (hg : g.IsGamma) :
    ResidueUnit n g.val.a22 := by
  obtain ⟨k, hk⟩ := g.tau_lower_right_mod
  change g.val.det = 1 at hg
  exact ⟨g.tau.val.a22, -k, by rw [hg] at hk; grind⟩

theorem scaledRow_of_act {n : Nat} (g : LevelMatrix n) (hg : g.IsGamma) (B : Frame) :
    ScaledRow n (B.act g hg).val B.val g.val.a22 := by
  obtain ⟨k, hk⟩ := g.property.1
  obtain ⟨l, hl⟩ := g.property.2
  unfold ScaledRow
  change (n : Int) ∣ (g.val.mul B.val).a20 - _ ∧
    (n : Int) ∣ (g.val.mul B.val).a21 - _ ∧ (n : Int) ∣ (g.val.mul B.val).a22 - _
  exact ⟨⟨k*B.val.a00+l*B.val.a10, by simp only [Mat3Z.mul, hk, hl]; grind⟩,
    ⟨k*B.val.a01+l*B.val.a11, by simp only [Mat3Z.mul, hk, hl]; grind⟩,
    ⟨k*B.val.a02+l*B.val.a12, by simp only [Mat3Z.mul, hk, hl]; grind⟩⟩

theorem gamma_of_scaledRow {n : Nat} (A B : Frame) (r : Int) (h : ScaledRow n A.val B.val r) :
    ∃ (g : LevelMatrix n) (hg : g.IsGamma), B.act g hg = A ∧ (n : Int) ∣ g.val.a22-r := by
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩, ⟨m, hm⟩⟩ := h
  let D := B.val.cof.transpose
  have he : B.val.mul D = Mat3Z.id := by
    change B.val.mul B.val.cof.transpose = _
    rw [Mat3Z.mul_adj, B.property, Mat3Z.one_smul]
  have hf : D.mul B.val = Mat3Z.id := by
    change B.val.cof.transpose.mul B.val = _
    rw [Mat3Z.adj_mul, B.property, Mat3Z.one_smul]
  have linear (x y z : Int) :
      A.val.a20*x + A.val.a21*y + A.val.a22*z =
      r*(B.val.a20*x+B.val.a21*y+B.val.a22*z) + (n : Int)*(k*x+l*y+m*z) := by grind
  have e0 : (A.val.mul D).a20 = (n : Int)*(k*D.a00+l*D.a10+m*D.a20) := by
    have hb := congrArg Mat3Z.a20 he
    change B.val.a20*D.a00+B.val.a21*D.a10+B.val.a22*D.a20 = 0 at hb
    change A.val.a20*D.a00+A.val.a21*D.a10+A.val.a22*D.a20 = _
    rw [linear, hb, Int.mul_zero, Int.zero_add]
  have e1 : (A.val.mul D).a21 = (n : Int)*(k*D.a01+l*D.a11+m*D.a21) := by
    have hb := congrArg Mat3Z.a21 he
    change B.val.a20*D.a01+B.val.a21*D.a11+B.val.a22*D.a21 = 0 at hb
    change A.val.a20*D.a01+A.val.a21*D.a11+A.val.a22*D.a21 = _
    rw [linear, hb, Int.mul_zero, Int.zero_add]
  have e2 : (A.val.mul D).a22 = r+(n : Int)*(k*D.a02+l*D.a12+m*D.a22) := by
    have hb := congrArg Mat3Z.a22 he
    change B.val.a20*D.a02+B.val.a21*D.a12+B.val.a22*D.a22 = 1 at hb
    change A.val.a20*D.a02+A.val.a21*D.a12+A.val.a22*D.a22 = _
    rw [linear, hb, Int.mul_one]
  let g : LevelMatrix n := ⟨A.val.mul D, ⟨⟨_, e0⟩, ⟨_, e1⟩⟩⟩
  have hD : D.det = 1 := by
    have hh := congrArg Mat3Z.det he
    rwa [Mat3Z.det_mul, B.property, Int.one_mul] at hh
  have hg : g.IsGamma := by
    change (A.val.mul D).det = 1
    rw [Mat3Z.det_mul, A.property, hD]; decide
  refine ⟨g, hg, Subtype.ext ?_, ⟨k*D.a02+l*D.a12+m*D.a22, ?_⟩⟩
  · change (A.val.mul D).mul B.val = A.val
    rw [Mat3Z.mul_assoc, hf, Mat3Z.mul_id]
  · change (A.val.mul D).a22-r = _
    rw [e2]
    omega

private theorem not_dvd_one {n : Nat} (hn : PrimeLevel n) : ¬ (n : Int) ∣ 1 :=
  fun h => (Int.not_le.mpr (hn.large)) (Int.le_of_dvd (by decide) h)

private theorem unit_not_dvd {n : Nat} (hn : PrimeLevel n) {r : Int} (hu : ResidueUnit n r) :
    ¬ (n : Int) ∣ r := by
  rintro ⟨k, hk⟩
  obtain ⟨s, l, hl⟩ := hu
  exact not_dvd_one hn ⟨k*s-l, by grind⟩

private theorem change_weight {n : Nat} {a b r : Int}
    (hr : (n : Int) ∣ 1-r) (h : (n : Int) ∣ a-r*b) : (n : Int) ∣ a-b := by
  obtain ⟨k, hk⟩ := hr
  obtain ⟨l, hl⟩ := h
  exact ⟨l-k*b, by grind⟩

private theorem fin_eq_of_dvd {n : Nat} {a b : Fin n} (h : (n : Int) ∣ (a.val : Int)-b.val) : a = b := by
  have he := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp h)
  rw [Int.emod_eq_of_lt (by omega) (by have := a.isLt; omega),
    Int.emod_eq_of_lt (by omega) (by have := b.isLt; omega)] at he
  exact Fin.ext (by omega)

theorem point_unique {n : Nat} (hn : PrimeLevel n) (i j : Point n) (h : GammaEquiv n i.lift j.lift) : i = j := by
  obtain ⟨g, hg, he⟩ := h
  have hrow := scaledRow_of_act g hg j.lift
  rw [he] at hrow
  have hunit := unit_not_dvd hn (gamma_scalar_unit g hg)
  cases i <;> cases j
  · rfl
  · exact False.elim (hunit (by simpa [Point.lift, ScaledRow, Mat3Z.id] using hrow.2.1))
  · exact False.elim (hunit (by simpa [Point.lift, ScaledRow, Mat3Z.id] using hrow.1))
  · exact False.elim (not_dvd_one hn (by simpa [Point.lift, ScaledRow, Mat3Z.id] using hrow.2.1))
  · congr
    apply fin_eq_of_dvd
    apply change_weight (r := g.val.a22)
    · simpa [Point.lift, ScaledRow] using hrow.2.1
    · exact hrow.2.2
  · exact False.elim (hunit (by simpa [Point.lift, ScaledRow] using hrow.1))
  · exact False.elim (not_dvd_one hn (by simpa [Point.lift, ScaledRow, Mat3Z.id] using hrow.1))
  · exact False.elim (not_dvd_one hn (by simpa [Point.lift, ScaledRow] using hrow.1))
  · congr
    · apply fin_eq_of_dvd
      apply change_weight (r := g.val.a22)
      · simpa [Point.lift, ScaledRow] using hrow.1
      · exact hrow.2.1
    · apply fin_eq_of_dvd
      apply change_weight (r := g.val.a22)
      · simpa [Point.lift, ScaledRow] using hrow.1
      · exact hrow.2.2

def residue {n : Nat} (hn : 0 < n) (a : Int) : Fin n :=
  ⟨(a % (n : Int)).toNat, by have := Int.emod_lt_of_pos a (show (0 : Int) < n by omega); omega⟩

theorem residue_value {n : Nat} (hn : 0 < n) (a : Int) :
    ((residue hn a).val : Int) = a % (n : Int) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem scaled_residue {n : Nat} (hn : 0 < n) {r s : Int} (hu : (n : Int) ∣ r*s-1) (a : Int) :
    (n : Int) ∣ a-r*(residue hn (s*a)).val := by
  obtain ⟨k, hk⟩ := hu
  have he := Int.emod_add_mul_ediv (s*a) (n : Int)
  refine ⟨r*(s*a/(n : Int))-k*a, ?_⟩
  rw [residue_value]
  have hm : s*a % (n : Int) = s*a-(n : Int)*(s*a/(n : Int)) := by omega
  calc
    a-r*(s*a % (n : Int)) = a-r*(s*a-(n : Int)*(s*a/(n : Int))) := by rw [hm]
    _ = _ := by grind

theorem point_exists {n : Nat} (hn : PrimeLevel n) (A : Frame) :
    ∃ i : Point n, GammaEquiv n A i.lift := by
  have hp : 0 < n := by have := hn.large; omega
  have finish (i : Point n) (r : Int) (h : ScaledRow n A.val i.lift.val r) :
      ∃ j : Point n, GammaEquiv n A j.lift := by
    obtain ⟨g, hg, hA, _⟩ := gamma_of_scaledRow A i.lift r h
    exact ⟨i, g, hg, hA⟩
  by_cases ha : (n : Int) ∣ A.val.a20
  · by_cases hb : (n : Int) ∣ A.val.a21
    · exact finish .last A.val.a22 (by simpa [Point.lift, ScaledRow, Mat3Z.id] using And.intro ha hb)
    · obtain ⟨s, hs⟩ := residueUnit_of_primeLevel hn hb
      refine finish (.middle (residue hp (s*A.val.a22))) A.val.a21 ?_
      exact ⟨by simpa [Point.lift] using ha, by simp [Point.lift], scaled_residue hp hs _⟩
  · obtain ⟨s, hs⟩ := residueUnit_of_primeLevel hn ha
    refine finish (.first (residue hp (s*A.val.a21)) (residue hp (s*A.val.a22))) A.val.a20 ?_
    exact ⟨by simp [Point.lift], scaled_residue hp hs _, scaled_residue hp hs _⟩

private theorem point_eq {n : Nat} (hn : PrimeLevel n) (A : Frame) (i j : Point n)
    (hi : GammaEquiv n A i.lift) (hj : GammaEquiv n A j.lift) : i = j := by
  obtain ⟨g, hg, he⟩ := GammaEquiv.symm hi
  obtain ⟨k, hk, hf⟩ := hj
  apply point_unique hn i j
  refine ⟨g.mul k, LevelMatrix.gamma_mul hg hk, ?_⟩
  rw [← he, ← hf]
  exact Subtype.ext (Mat3Z.mul_assoc _ _ _)

def transversal (n : Nat) (hn : PrimeLevel n) : Transversal n (Point n) where
  lift := Point.lift
  index A := Classical.choose (point_exists hn A)
  gamma A := Classical.choose (Classical.choose_spec (point_exists hn A))
  gamma_mem A := (Classical.choose_spec (Classical.choose_spec (point_exists hn A))).1
  factor A := congrArg Subtype.val (Classical.choose_spec (Classical.choose_spec (point_exists hn A))).2
  index_lift i := point_eq hn i.lift _ i (Classical.choose_spec (point_exists hn i.lift))
    ⟨LevelMatrix.ident, by change Mat3Z.id.det = 1; decide, Subtype.ext (Mat3Z.id_mul i.lift.val)⟩
  index_act g hg A := by
    let j := Classical.choose (point_exists hn A)
    obtain ⟨k, hk, he⟩ := Classical.choose_spec (point_exists hn A)
    apply point_eq hn (A.act g hg) _ j (Classical.choose_spec (point_exists hn (A.act g hg)))
    refine ⟨g.mul k, LevelMatrix.gamma_mul hg hk, ?_⟩
    rw [← he]
    exact Subtype.ext (Mat3Z.mul_assoc _ _ _)

theorem transversal_index_of_scaledRow {n : Nat} (hn : PrimeLevel n) (A : Frame) (i : Point n)
    (r : Int) (h : ScaledRow n A.val i.lift.val r) :
    (transversal n hn).index A = i ∧ (n : Int) ∣ ((transversal n hn).gamma A).val.a22-r := by
  let S := transversal n hn
  obtain ⟨g, hg, hh, hw⟩ := gamma_of_scaledRow A i.lift r h
  have he : S.index A = i := point_eq hn A (S.index A) i
    ⟨S.gamma A, S.gamma_mem A, Subtype.ext (S.factor A)⟩ ⟨g, hg, hh⟩
  refine ⟨he, ?_⟩
  have hc := S.factor A
  rw [he] at hc
  rw [← congrArg Subtype.val hh] at hc
  change (S.gamma A).val.mul i.lift.val = g.val.mul i.lift.val at hc
  have hb : i.lift.val.det = 1 := i.lift.property
  have hz := congrArg (fun M => M.mul i.lift.val.cof.transpose) hc
  simp only [Mat3Z.mul_assoc, Mat3Z.mul_adj, hb, Mat3Z.one_smul, Mat3Z.mul_id] at hz
  change (n : Int) ∣ (S.gamma A).val.a22-r
  rwa [hz]

#print axioms transversal_index_of_scaledRow

end
end U3Galois.Bykovskii
