import U3Galois.HeckeCosets

/-! Finiteness of the Hecke double cosets. Reducing the right-hand level
matrix modulo N times the determinant gives a finite list of candidates.
We use a classical choice of representatives in this finite list. -/

namespace U3Galois.HeckeCosets
open LevelMatrix

private def zipEntries (f : Int → Int → Int) (A B : Mat3Z) : Mat3Z :=
  ⟨f A.a00 B.a00, f A.a01 B.a01, f A.a02 B.a02,
   f A.a10 B.a10, f A.a11 B.a11, f A.a12 B.a12,
   f A.a20 B.a20, f A.a21 B.a21, f A.a22 B.a22⟩

private def addMatrix (A B : Mat3Z) : Mat3Z := zipEntries (·+·) A B
private def residue (m : Int) (A : Mat3Z) : Mat3Z := zipEntries (fun a _ => a % m) A A

private theorem add_mul (A B C : Mat3Z) :
    (addMatrix A B).mul C = addMatrix (A.mul C) (B.mul C) := by
  simp only [addMatrix, zipEntries, Mat3Z.mul]
  congr 1 <;> grind

private theorem mul_add (A B C : Mat3Z) :
    A.mul (addMatrix B C) = addMatrix (A.mul B) (A.mul C) := by
  simp only [addMatrix, zipEntries, Mat3Z.mul]
  congr 1 <;> grind

private theorem residue_eq_lift (m : Int) (A B : Mat3Z) (h : residue m A = residue m B) :
    ∃ Q, A = addMatrix B (Mat3Z.smul m Q) := by
  refine ⟨zipEntries (fun a b => a/m - b/m) A B, ?_⟩
  cases A; cases B
  simp only [residue, addMatrix, zipEntries, Mat3Z.smul, Mat3Z.mk.injEq] at h ⊢
  have entry (a b : Int) (he : a % m = b % m) : a = b + m * (a/m - b/m) := by
    have ha := Int.emod_add_mul_ediv a m
    have hb := Int.emod_add_mul_ediv b m
    grind
  grind

private theorem residue_left_equivalent {N : Int} (D A B : LevelMatrix N)
    (hD : D.val.det ≠ 0) (hA : A.IsGamma) (hB : B.IsGamma)
    (h : residue (N * D.val.det) B.val = residue (N * D.val.det) A.val) :
    LeftEquivalent (D.mul A) (D.mul B) := by
  obtain ⟨Q, hQ⟩ := residue_eq_lift _ _ _ h
  let X := Q.mul A.adj.val
  let F := B.mul A.adj
  let V := (D.val.mul X).mul D.val.cof.transpose
  have hF : F.val = addMatrix Mat3Z.id (Mat3Z.smul (N*D.val.det) X) := by
    change B.val.mul A.val.cof.transpose = _
    rw [hQ, add_mul, Mat3Z.smul_mul, Mat3Z.mul_adj, hA, Mat3Z.one_smul]
    rfl
  let G : LevelMatrix N := ⟨addMatrix Mat3Z.id (Mat3Z.smul N V),
    ⟨⟨V.a20, by simp [addMatrix, zipEntries, Mat3Z.id, Mat3Z.smul]⟩,
     ⟨V.a21, by simp [addMatrix, zipEntries, Mat3Z.id, Mat3Z.smul]⟩⟩⟩
  have hGD : G.mul D = D.mul F := by
    apply Subtype.ext
    change (addMatrix Mat3Z.id (Mat3Z.smul N V)).mul D.val = D.val.mul F.val
    rw [add_mul, Mat3Z.id_mul, Mat3Z.smul_mul, hF, mul_add, Mat3Z.mul_id, Mat3Z.mul_smul]
    dsimp only [V]
    rw [Mat3Z.mul_assoc (D.val.mul X), Mat3Z.adj_mul, Mat3Z.mul_smul, Mat3Z.mul_id, Mat3Z.smul_smul]
  have hG : G.IsGamma := by
    have hdet := congrArg (fun A : LevelMatrix N => A.val.det) hGD
    have hf : F.val.det = 1 := gamma_mul hB (gamma_adj hA)
    change (G.val.mul D.val).det = (D.val.mul F.val).det at hdet
    rw [Mat3Z.det_mul, Mat3Z.det_mul, hf, Int.mul_one] at hdet
    exact Int.eq_of_mul_eq_mul_right hD (hdet.trans (Int.one_mul _).symm)
  refine ⟨G, hG, ?_⟩
  rw [← LevelMatrix.mul_assoc, hGD, LevelMatrix.mul_assoc]
  have he : F.mul A = B := by
    change (B.mul A.adj).mul A = B
    rw [LevelMatrix.mul_assoc, adj_mul hA, mul_ident]
  rw [he]

private def coordinateBox (m : Int) : List Int := (List.range m.toNat).map Int.ofNat

private theorem coordinate_mem {m : Int} (hm : 0 < m) (a : Int) :
    a % m ∈ coordinateBox m := by
  have h₁ := Int.emod_nonneg a (by omega : m ≠ 0)
  have h₂ := Int.emod_lt_of_pos a hm
  exact List.mem_map.mpr ⟨(a % m).toNat, List.mem_range.mpr (by omega), Int.toNat_of_nonneg h₁⟩

private def rowBox (m : Int) : List (Int × Int × Int) :=
  (coordinateBox m).flatMap fun a => (coordinateBox m).flatMap fun b =>
    (coordinateBox m).map fun c => (a,b,c)

private theorem row_mem {m : Int} (hm : 0 < m) (a b c : Int) :
    (a % m, b % m, c % m) ∈ rowBox m :=
  List.mem_flatMap.mpr ⟨_, coordinate_mem hm a,
    List.mem_flatMap.mpr ⟨_, coordinate_mem hm b,
      List.mem_map.mpr ⟨_, coordinate_mem hm c, rfl⟩⟩⟩

private def box (m : Int) : List Mat3Z :=
  (rowBox m).flatMap fun (a,b,c) =>
    (rowBox m).flatMap fun (d,e,f) =>
      (rowBox m).map fun (g,h,i) => ⟨a,b,c,d,e,f,g,h,i⟩

private theorem residue_mem {m : Int} (hm : 0 < m) (A : Mat3Z) : residue m A ∈ box m := by
  exact List.mem_flatMap.mpr ⟨_, row_mem hm A.a00 A.a01 A.a02,
    List.mem_flatMap.mpr ⟨_, row_mem hm A.a10 A.a11 A.a12,
      List.mem_map.mpr ⟨_, row_mem hm A.a20 A.a21 A.a22, rfl⟩⟩⟩

noncomputable section
open Classical
variable {N : Int}

private def Candidate (m : Int) (key : Mat3Z) : Prop :=
  ∃ A : LevelMatrix N, A.IsGamma ∧ residue m A.val = key

private def chooseCandidate (D : LevelMatrix N) (key : Mat3Z) : Option (LevelMatrix N) :=
  if h : Candidate (N := N) (N * D.val.det) key then some (D.mul (choose h)) else none

private def candidates (D : LevelMatrix N) : List (LevelMatrix N) :=
  (box (N * D.val.det)).filterMap (chooseCandidate D)

private theorem candidates_inside (D : LevelMatrix N) :
    ∀ A ∈ candidates D, InDoubleCoset D A := by
  intro A hA
  obtain ⟨key, _, he⟩ := List.mem_filterMap.mp hA
  unfold chooseCandidate at he
  split at he
  · rename_i h
    have ea : D.mul (choose h) = A := Option.some.inj he
    exact ⟨ident, choose h, rfl, (choose_spec h).1, by rw [← ea, ident_mul]⟩
  · contradiction

private theorem candidates_cover (D : LevelMatrix N) (hN : 0 < N) (hD : 0 < D.val.det) :
    ∀ A, InDoubleCoset D A → ∃ B ∈ candidates D, LeftEquivalent B A := by
  intro A hA
  obtain ⟨g, h, hg, hh, rfl⟩ := hA
  let key := residue (N * D.val.det) h.val
  have hkey : Candidate (N := N) (N * D.val.det) key := ⟨h, hh, rfl⟩
  let u := choose hkey
  have hu := choose_spec hkey
  refine ⟨D.mul u, ?_, ?_⟩
  · apply List.mem_filterMap.mpr
    refine ⟨key, residue_mem (Int.mul_pos hN hD) h.val, ?_⟩
    simp [chooseCandidate, hkey, u]
  · exact left_trans (residue_left_equivalent D u h (by omega) hu.1 hh hu.2.symm)
      ⟨g, hg, rfl⟩

private def distinctCosets : List (LevelMatrix N) → List (LevelMatrix N)
  | [] => []
  | A :: l =>
    let t := distinctCosets l
    if leftCoset A ∈ t.map leftCoset then t else A :: t

private theorem distinct_subset (l : List (LevelMatrix N)) :
    ∀ A ∈ distinctCosets l, A ∈ l := by
  induction l with
  | nil => simp [distinctCosets]
  | cons B l ih =>
    intro A h
    simp only [distinctCosets] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih A h)
    · rcases List.mem_cons.mp h with h | h
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons_of_mem _ (ih A h)

private theorem distinct_coverage (l : List (LevelMatrix N)) (key : LeftCoset N) :
    key ∈ (distinctCosets l).map leftCoset ↔ key ∈ l.map leftCoset := by
  induction l with
  | nil => rfl
  | cons A l ih =>
    by_cases h : leftCoset A ∈ (distinctCosets l).map leftCoset
    · simp only [distinctCosets, ite_eq_left h, List.map_cons, List.mem_cons, ← ih]
      constructor
      · exact Or.inr
      · rintro (rfl | hl)
        · exact h
        · exact hl
    · simp only [distinctCosets, ite_eq_right h, List.map_cons, List.mem_cons, ih]

private theorem distinct_nodup (l : List (LevelMatrix N)) : ((distinctCosets l).map leftCoset).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons A l ih =>
    by_cases h : leftCoset A ∈ (distinctCosets l).map leftCoset
    · simpa only [distinctCosets, ite_eq_left h] using ih
    · simpa only [distinctCosets, ite_eq_right h, List.map_cons, List.nodup_cons] using And.intro h ih

/-- Existence of a complete list without an assumption about coset enumeration. -/
def representatives (D : LevelMatrix N) (hN : 0 < N) (hD : 0 < D.val.det) : Representatives D where
  entries := distinctCosets (candidates D)
  inside A ha := candidates_inside D A (distinct_subset _ A ha)
  covers A ha := by
    obtain ⟨B, hb, he⟩ := candidates_cover D hN hD A ha
    have hm : leftCoset A ∈ (candidates D).map leftCoset :=
      List.mem_map.mpr ⟨B, hb, leftCoset_eq.mpr he⟩
    obtain ⟨U, hu, he'⟩ := List.mem_map.mp ((distinct_coverage _ _).mpr hm)
    exact ⟨U, hu, leftCoset_eq.mp he'⟩
  distinct := distinct_nodup _

end
end U3Galois.HeckeCosets
