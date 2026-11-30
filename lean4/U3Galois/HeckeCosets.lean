import U3Galois.TauInvolution

/-! Integral level matrices and the two double cosets in Theorem 3.1. -/

namespace U3Galois

theorem Mat3Z.mul_assoc (A B C : Mat3Z) : (A.mul B).mul C = A.mul (B.mul C) := by
  cases A; cases B; cases C
  simp only [Mat3Z.mul]
  congr 1 <;> grind

@[simp] theorem Mat3Z.id_mul (A : Mat3Z) : Mat3Z.id.mul A = A := by
  cases A; simp [Mat3Z.mul, Mat3Z.id]

@[simp] theorem Mat3Z.mul_id (A : Mat3Z) : A.mul Mat3Z.id = A := by
  cases A; simp [Mat3Z.mul, Mat3Z.id]

@[simp] theorem Mat3Z.one_smul (A : Mat3Z) : Mat3Z.smul 1 A = A := by
  cases A; simp [Mat3Z.smul]

theorem Mat3Z.det_mul (A B : Mat3Z) : (A.mul B).det = A.det * B.det := by
  cases A; cases B
  simp only [Mat3Z.mul, Mat3Z.det]
  grind

@[simp] theorem Mat3Z.det_transpose (A : Mat3Z) : A.transpose.det = A.det := by
  cases A; simp only [Mat3Z.transpose, Mat3Z.det]; grind

theorem Mat3Z.adj_mul (A : Mat3Z) : A.cof.transpose.mul A = Mat3Z.smul A.det Mat3Z.id := by
  cases A
  simp only [Mat3Z.cof, Mat3Z.transpose, Mat3Z.mul, Mat3Z.det, Mat3Z.smul, Mat3Z.id]
  congr 1 <;> grind

theorem Mat3Z.mul_adj (A : Mat3Z) : A.mul A.cof.transpose = Mat3Z.smul A.det Mat3Z.id := by
  cases A
  simp only [Mat3Z.cof, Mat3Z.transpose, Mat3Z.mul, Mat3Z.det, Mat3Z.smul, Mat3Z.id]
  congr 1 <;> grind

theorem Mat3Z.mul_smul (A B : Mat3Z) (c : Int) :
    A.mul (Mat3Z.smul c B) = Mat3Z.smul c (A.mul B) := by
  cases A; cases B; simp only [Mat3Z.mul, Mat3Z.smul]; congr 1 <;> grind

theorem Mat3Z.smul_mul (A B : Mat3Z) (c : Int) :
    (Mat3Z.smul c A).mul B = Mat3Z.smul c (A.mul B) := by
  cases A; cases B; simp only [Mat3Z.mul, Mat3Z.smul]; congr 1 <;> grind

theorem Mat3Z.smul_smul (a b : Int) (A : Mat3Z) :
    Mat3Z.smul a (Mat3Z.smul b A) = Mat3Z.smul (a*b) A := by
  simp only [Mat3Z.smul, Int.mul_assoc]

theorem Mat3Z.smul_injective {c : Int} (hc : c ≠ 0) :
    Function.Injective (Mat3Z.smul c) := by
  intro A B h
  cases A; cases B
  simp only [Mat3Z.smul, Mat3Z.mk.injEq] at h ⊢
  grind [Int.eq_of_mul_eq_mul_left]

def Mat3Z.diag (a b c : Int) : Mat3Z where
  a00 := a
  a01 := 0
  a02 := 0
  a10 := 0
  a11 := b
  a12 := 0
  a20 := 0
  a21 := 0
  a22 := c

@[simp] theorem Mat3Z.det_diag (a b c : Int) : (Mat3Z.diag a b c).det = a * b * c := by
  simp [Mat3Z.diag, Mat3Z.det]; grind

@[simp] theorem Mat3Z.cof_diag (a b c : Int) :
    (Mat3Z.diag a b c).cof = Mat3Z.diag (b * c) (a * c) (a * b) := by
  simp [Mat3Z.diag, Mat3Z.cof]

namespace HeckeCosets

abbrev LevelMatrix (N : Int) := {A : Mat3Z // N ∣ A.a20 ∧ N ∣ A.a21}

namespace LevelMatrix

variable {N : Int}

def ident : LevelMatrix N := ⟨Mat3Z.id, by simp [Mat3Z.id]⟩

def diag (a b c : Int) : LevelMatrix N := ⟨Mat3Z.diag a b c, by simp [Mat3Z.diag]⟩

def mul (A B : LevelMatrix N) : LevelMatrix N := ⟨A.val.mul B.val, by
  obtain ⟨g, hg⟩ := A.property.1
  obtain ⟨h, hh⟩ := A.property.2
  obtain ⟨i, hi⟩ := B.property.1
  obtain ⟨j, hj⟩ := B.property.2
  refine ⟨⟨g * B.val.a00 + h * B.val.a10 + A.val.a22 * i, ?_⟩,
    ⟨g * B.val.a01 + h * B.val.a11 + A.val.a22 * j, ?_⟩⟩
  · simp only [Mat3Z.mul, hg, hh, hi]; grind
  · simp only [Mat3Z.mul, hg, hh, hj]; grind⟩

@[simp] theorem mul_val (A B : LevelMatrix N) : (A.mul B).val = A.val.mul B.val := rfl

theorem mul_assoc (A B C : LevelMatrix N) : (A.mul B).mul C = A.mul (B.mul C) :=
  Subtype.ext (Mat3Z.mul_assoc A.val B.val C.val)

@[simp] theorem ident_mul (A : LevelMatrix N) : (ident : LevelMatrix N).mul A = A :=
  Subtype.ext (Mat3Z.id_mul A.val)

@[simp] theorem mul_ident (A : LevelMatrix N) : A.mul ident = A :=
  Subtype.ext (Mat3Z.mul_id A.val)

def smul (c : Int) (A : LevelMatrix N) : LevelMatrix N := ⟨Mat3Z.smul c A.val, by
  obtain ⟨g, hg⟩ := A.property.1
  obtain ⟨h, hh⟩ := A.property.2
  refine ⟨⟨c * g, ?_⟩, ⟨c * h, ?_⟩⟩
  · simp only [Mat3Z.smul, hg]; grind
  · simp only [Mat3Z.smul, hh]; grind⟩

@[simp] theorem smul_val (c : Int) (A : LevelMatrix N) : (smul c A).val = Mat3Z.smul c A.val := rfl

def adj (A : LevelMatrix N) : LevelMatrix N :=
  ⟨A.val.cof.transpose, cof_col3_divisible N A.val A.property.1 A.property.2⟩

def IsGamma (A : LevelMatrix N) : Prop := A.val.det = 1

theorem gamma_mul {A B : LevelMatrix N} (ha : A.IsGamma) (hb : B.IsGamma) :
    (A.mul B).IsGamma := by
  unfold IsGamma at *
  simp [Mat3Z.det_mul, ha, hb]

theorem gamma_adj {A : LevelMatrix N} (ha : A.IsGamma) : A.adj.IsGamma := by
  change A.val.cof.transpose.det = 1
  unfold IsGamma at ha
  simp [Mat3Z.det_cof, ha]

theorem adj_mul {A : LevelMatrix N} (ha : A.IsGamma) : A.adj.mul A = ident := by
  apply Subtype.ext
  change A.val.cof.transpose.mul A.val = Mat3Z.id
  rw [Mat3Z.adj_mul, ha, Mat3Z.one_smul]

theorem mul_adj {A : LevelMatrix N} (ha : A.IsGamma) : A.mul A.adj = ident := by
  apply Subtype.ext
  change A.val.mul A.val.cof.transpose = Mat3Z.id
  rw [Mat3Z.mul_adj, ha, Mat3Z.one_smul]

def tau (A : LevelMatrix N) : LevelMatrix N :=
  ⟨tauN N (A.val.a20 / N) (A.val.a21 / N) A.val,
    ⟨⟨A.val.cof.a20, rfl⟩, ⟨A.val.cof.a21, rfl⟩⟩⟩

theorem tau_eq (A : LevelMatrix N) (hN : N ≠ 0) {g h : Int}
    (hg : A.val.a20 = N * g) (hh : A.val.a21 = N * h) :
    (A.tau).val = tauN N g h A.val := by
  change tauN N (A.val.a20 / N) (A.val.a21 / N) A.val = _
  rw [hg, hh, Int.mul_comm N g, Int.mul_comm N h, Int.mul_ediv_cancel _ hN,
    Int.mul_ediv_cancel _ hN]

theorem tau_det (A : LevelMatrix N) (hN : N ≠ 0) : A.tau.val.det = A.val.det * A.val.det := by
  obtain ⟨g, hg⟩ := A.property.1
  obtain ⟨h, hh⟩ := A.property.2
  rw [tau_eq A hN hg hh, tauN_det N g h A.val hg hh]

theorem gamma_tau {A : LevelMatrix N} (hN : N ≠ 0) (ha : A.IsGamma) : A.tau.IsGamma := by
  unfold IsGamma at *
  simp [tau_det A hN, ha]

theorem tau_tau (A : LevelMatrix N) (hN : N ≠ 0) : A.tau.tau = smul A.val.det A := by
  obtain ⟨g, hg⟩ := A.property.1
  obtain ⟨h, hh⟩ := A.property.2
  apply Subtype.ext
  rw [tau_eq A.tau hN (g := A.val.cof.a20) (h := A.val.cof.a21) rfl rfl,
    tau_eq A hN hg hh, smul_val, tauN_tauN_eq_det_smul N g h A.val hg hh]

theorem gamma_tau_twice (A : LevelMatrix N) (hN : N ≠ 0) (ha : A.IsGamma) :
    A.tau.tau = A := by
  rw [tau_tau A hN, ha]
  exact Subtype.ext (Mat3Z.one_smul A.val)

theorem gamma_tau_surjective (A : LevelMatrix N) (hN : N ≠ 0) (ha : A.IsGamma) :
    ∃ B : LevelMatrix N, B.IsGamma ∧ B.tau = A :=
  ⟨A.tau, gamma_tau hN ha, gamma_tau_twice A hN ha⟩

theorem tau_mul (A B : LevelMatrix N) (hN : N ≠ 0) : (A.mul B).tau = A.tau.mul B.tau := by
  obtain ⟨a, ha⟩ := A.property.1
  obtain ⟨b, hb⟩ := A.property.2
  obtain ⟨c, hc⟩ := B.property.1
  obtain ⟨d, hd⟩ := B.property.2
  have h20 : (A.mul B).val.a20 = N * (a * B.val.a00 + b * B.val.a10 + A.val.a22 * c) := by
    simp only [mul_val, Mat3Z.mul, ha, hb, hc]; grind
  have h21 : (A.mul B).val.a21 = N * (a * B.val.a01 + b * B.val.a11 + A.val.a22 * d) := by
    simp only [mul_val, Mat3Z.mul, ha, hb, hd]; grind
  apply Subtype.ext
  rw [tau_eq _ hN h20 h21, mul_val, mul_val, tau_eq A hN ha hb, tau_eq B hN hc hd]
  exact tauN_mul N a b c d A.val B.val ha hb hc hd

theorem tau_diag (hN : N ≠ 0) (a b c : Int) :
    (diag a b c : LevelMatrix N).tau = diag (b * c) (a * c) (a * b) := by
  apply Subtype.ext
  rw [tau_eq _ hN (g := 0) (h := 0)
    (by simp [diag, Mat3Z.diag]) (by simp [diag, Mat3Z.diag])]
  simp [diag, tauN, Mat3Z.diag, Mat3Z.cof]

theorem same_lower_right_mod (A B : LevelMatrix N) :
    N ∣ (A.mul B).val.a22 - A.val.a22 * B.val.a22 := by
  obtain ⟨g, hg⟩ := A.property.1
  obtain ⟨h, hh⟩ := A.property.2
  refine ⟨g * B.val.a02 + h * B.val.a12, ?_⟩
  simp only [mul_val, Mat3Z.mul, hg, hh]
  grind

theorem tau_lower_right_mod (A : LevelMatrix N) :
    N ∣ A.val.det - A.val.a22 * A.tau.val.a22 :=
  det_congr_entry33_mul_cof33 N A.val A.property.1 A.property.2

end LevelMatrix

open LevelMatrix
variable {N : Int}

def LeftEquivalent (A B : LevelMatrix N) : Prop :=
  ∃ g : LevelMatrix N, g.IsGamma ∧ g.mul A = B

theorem left_refl (A : LevelMatrix N) : LeftEquivalent A A :=
  ⟨ident, rfl, ident_mul A⟩

theorem left_symm {A B : LevelMatrix N} (h : LeftEquivalent A B) : LeftEquivalent B A := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g.adj, gamma_adj hg, by rw [← mul_assoc, adj_mul hg, ident_mul]⟩

theorem left_trans {A B C : LevelMatrix N} (h : LeftEquivalent A B) (k : LeftEquivalent B C) :
    LeftEquivalent A C := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨f, hf, rfl⟩ := k
  exact ⟨f.mul g, gamma_mul hf hg, mul_assoc f g A⟩

def leftSetoid (N : Int) : Setoid (LevelMatrix N) :=
  ⟨LeftEquivalent, left_refl, left_symm, left_trans⟩

abbrev LeftCoset (N : Int) := Quotient (leftSetoid N)

def leftCoset (A : LevelMatrix N) : LeftCoset N := Quotient.mk _ A

theorem leftCoset_eq {A B : LevelMatrix N} : leftCoset A = leftCoset B ↔ LeftEquivalent A B :=
  ⟨Quotient.exact, fun h => @Quotient.sound _ (leftSetoid N) A B h⟩

def InDoubleCoset (D A : LevelMatrix N) : Prop :=
  ∃ g h : LevelMatrix N, g.IsGamma ∧ h.IsGamma ∧ A = g.mul (D.mul h)

theorem double_det {D A : LevelMatrix N} (ha : InDoubleCoset D A) : A.val.det = D.val.det := by
  obtain ⟨g, h, hg, hh, rfl⟩ := ha
  simp [Mat3Z.det_mul, IsGamma] at *
  simp [hg, hh]

theorem double_mul_gamma {D A g : LevelMatrix N} (ha : InDoubleCoset D A) (hg : g.IsGamma) :
    InDoubleCoset D (A.mul g) := by
  obtain ⟨u, v, hu, hv, rfl⟩ := ha
  exact ⟨u, v.mul g, hu, gamma_mul hv hg, by rw [mul_assoc, mul_assoc]⟩

theorem tau_double {D A : LevelMatrix N} (hN : N ≠ 0) (ha : InDoubleCoset D A) :
    InDoubleCoset D.tau A.tau := by
  obtain ⟨g, h, hg, hh, rfl⟩ := ha
  exact ⟨g.tau, h.tau, gamma_tau hN hg, gamma_tau hN hh, by rw [tau_mul _ _ hN, tau_mul _ _ hN]⟩

theorem tau_respects_left {A B : LevelMatrix N} (hN : N ≠ 0) (h : LeftEquivalent A B) :
    LeftEquivalent A.tau B.tau := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g.tau, gamma_tau hN hg, (tau_mul g A hN).symm⟩

theorem tau_reflects_left {A B : LevelMatrix N} (hN : N ≠ 0)
    (hd : A.val.det = B.val.det) (hnz : A.val.det ≠ 0) (h : LeftEquivalent A.tau B.tau) :
    LeftEquivalent A B := by
  have ht := tau_respects_left hN h
  rw [tau_tau A hN, tau_tau B hN, ← hd] at ht
  obtain ⟨g, hg, he⟩ := ht
  refine ⟨g, hg, Subtype.ext ?_⟩
  apply Mat3Z.smul_injective hnz
  simpa only [mul_val, smul_val, Mat3Z.mul_smul] using congrArg Subtype.val he

/-- A complete list of representatives, with one occurrence per left coset. -/
structure Representatives (D : LevelMatrix N) where
  entries : List (LevelMatrix N)
  inside : ∀ A ∈ entries, InDoubleCoset D A
  covers : ∀ A, InDoubleCoset D A → ∃ B ∈ entries, LeftEquivalent B A
  distinct : (entries.map leftCoset).Nodup

def first (p : Int) : LevelMatrix N := diag 1 1 p
def second (p : Int) : LevelMatrix N := diag p p 1

@[simp] theorem first_det (p : Int) : (first (N := N) p).val.det = p := by
  simp [first, diag]

@[simp] theorem second_det (p : Int) : (second (N := N) p).val.det = p * p := by
  simp [second, diag]

theorem tau_first (hN : N ≠ 0) (p : Int) : (first (N := N) p).tau = second p := by
  simp [first, second, tau_diag hN]

theorem tau_surj_second (hN : N ≠ 0) {p : Int} {B : LevelMatrix N}
    (hb : InDoubleCoset (second p) B) :
    ∃ A, InDoubleCoset (first p) A ∧ A.tau = B := by
  obtain ⟨g, h, hg, hh, rfl⟩ := hb
  refine ⟨g.tau.mul ((first p).mul h.tau), ⟨g.tau, h.tau, gamma_tau hN hg, gamma_tau hN hh, rfl⟩, ?_⟩
  rw [tau_mul _ _ hN, tau_mul _ _ hN, gamma_tau_twice g hN hg, gamma_tau_twice h hN hh, tau_first hN]

def Representatives.complement {p : Int} (R : Representatives (first (N := N) p))
    (hN : N ≠ 0) (hp : p ≠ 0) : Representatives (second (N := N) p) where
  entries := R.entries.map LevelMatrix.tau
  inside := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    rw [← tau_first hN]
    exact tau_double hN (R.inside A hA)
  covers := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := tau_surj_second hN hB
    obtain ⟨C, hC, he⟩ := R.covers A hA
    exact ⟨C.tau, List.mem_map.mpr ⟨C, hC, rfl⟩, tau_respects_left hN he⟩
  distinct := by
    rw [List.map_map, List.Nodup, List.pairwise_map]
    have hpair := List.pairwise_map.mp R.distinct
    apply hpair.imp_of_mem
    intro A B hA hB hne he
    have hdA : A.val.det = p := (double_det (R.inside A hA)).trans (first_det p)
    have hdB : B.val.det = p := (double_det (R.inside B hB)).trans (first_det p)
    exact hne (leftCoset_eq.mpr (tau_reflects_left hN (hdA.trans hdB.symm)
      (hdA.symm ▸ hp) (leftCoset_eq.mp he)))

theorem left_mul_right {A B : LevelMatrix N} (g : LevelMatrix N) (h : LeftEquivalent A B) :
    LeftEquivalent (A.mul g) (B.mul g) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨u, hu, (mul_assoc u A g).symm⟩

theorem left_cancel_right {A B g : LevelMatrix N} (hg : g.IsGamma)
    (h : LeftEquivalent (A.mul g) (B.mul g)) : LeftEquivalent A B := by
  simpa only [mul_assoc, mul_adj hg, mul_ident] using left_mul_right g.adj h

def Representatives.rightTranslate {D : LevelMatrix N} (R : Representatives D)
    (g : LevelMatrix N) (hg : g.IsGamma) : Representatives D where
  entries := R.entries.map (·.mul g)
  inside := by
    intro A hA
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
    exact double_mul_gamma (R.inside B hB) hg
  covers := by
    intro A hA
    obtain ⟨B, hB, he⟩ := R.covers (A.mul g.adj) (double_mul_gamma hA (gamma_adj hg))
    have he' := left_mul_right g he
    rw [mul_assoc A g.adj g, adj_mul hg, mul_ident] at he'
    exact ⟨B.mul g, List.mem_map.mpr ⟨B, hB, rfl⟩, he'⟩
  distinct := by
    rw [List.map_map, List.Nodup, List.pairwise_map]
    apply (List.pairwise_map.mp R.distinct).imp
    intro A B hne he
    exact hne (leftCoset_eq.mpr (left_cancel_right hg (leftCoset_eq.mp he)))

theorem Representatives.perm_leftCosets {D : LevelMatrix N} (R S : Representatives D) :
    (R.entries.map leftCoset).Perm (S.entries.map leftCoset) := by
  apply (List.perm_ext_iff_of_nodup R.distinct S.distinct).mpr
  have sub (Q P : Representatives D) : ∀ x,
      x ∈ Q.entries.map leftCoset → x ∈ P.entries.map leftCoset := by
    intro x hx
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx
    obtain ⟨B, hB, he⟩ := P.covers A (Q.inside A hA)
    exact List.mem_map.mpr ⟨B, hB, leftCoset_eq.mpr he⟩
  intro x
  exact ⟨sub R S x, sub S R x⟩

end HeckeCosets
end U3Galois
