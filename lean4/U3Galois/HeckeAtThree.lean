import U3Galois.BykovskiiCerts
import U3Galois.HeckeCosets

/-! Exact double-coset certificates for the two triangular lists at level 223
and prime 3. Coverage reduces to the top two rows modulo 3 for the first
list and uses the cofactor correspondence for the second. -/
namespace U3Galois.HeckeAtThree
open HeckeCosets LevelMatrix

private def adjugate (A : Mat3Z) := A.cof.transpose

private def DividesMatrix (d : Int) (A : Mat3Z) : Prop :=
  d ∣ A.a00 ∧ d ∣ A.a01 ∧ d ∣ A.a02 ∧
  d ∣ A.a10 ∧ d ∣ A.a11 ∧ d ∣ A.a12 ∧
  d ∣ A.a20 ∧ d ∣ A.a21 ∧ d ∣ A.a22

private instance (d : Int) (A : Mat3Z) : Decidable (DividesMatrix d A) := by
  unfold DividesMatrix
  infer_instance

private def divide (d : Int) (A : Mat3Z) : Mat3Z :=
  ⟨A.a00/d,A.a01/d,A.a02/d,A.a10/d,A.a11/d,A.a12/d,A.a20/d,A.a21/d,A.a22/d⟩

private theorem scale_divide {d : Int} {A : Mat3Z} (h : DividesMatrix d A) :
    Mat3Z.smul d (divide d A) = A := by
  cases A
  simp only [divide, Mat3Z.smul, Mat3Z.mk.injEq]
  exact ⟨Int.mul_ediv_cancel' h.1, Int.mul_ediv_cancel' h.2.1, Int.mul_ediv_cancel' h.2.2.1,
    Int.mul_ediv_cancel' h.2.2.2.1, Int.mul_ediv_cancel' h.2.2.2.2.1,
    Int.mul_ediv_cancel' h.2.2.2.2.2.1, Int.mul_ediv_cancel' h.2.2.2.2.2.2.1,
    Int.mul_ediv_cancel' h.2.2.2.2.2.2.2.1, Int.mul_ediv_cancel' h.2.2.2.2.2.2.2.2⟩

private theorem left_of_divides {N : Int} (A B : LevelMatrix N) (d : Int)
    (ha : A.val.det = d) (hb : B.val.det = d) (hd : d ≠ 0)
    (coprime : ∃ u v : Int, u*d+v*N = 1)
    (h : DividesMatrix d (B.val.mul (adjugate A.val))) : LeftEquivalent A B := by
  let X := B.mul A.adj
  let M := divide d X.val
  have hm : Mat3Z.smul d M = X.val := scale_divide h
  have pull (a x : Int) (hh : d*a = x) (hx : N ∣ x) : N ∣ a := by
    obtain ⟨u,v,huv⟩ := coprime
    obtain ⟨k,hk⟩ := hx
    refine ⟨u*k+v*a, ?_⟩
    calc
      a = (u*d+v*N)*a := by rw [huv, Int.one_mul]
      _ = N*(u*k+v*a) := by grind
  let G : LevelMatrix N := ⟨M, pull M.a20 _ (congrArg Mat3Z.a20 hm) X.property.1,
    pull M.a21 _ (congrArg Mat3Z.a21 hm) X.property.2⟩
  have hGA : G.mul A = B := by
    apply Subtype.ext
    change M.mul A.val = B.val
    apply Mat3Z.smul_injective hd
    rw [← Mat3Z.smul_mul, hm]
    change (B.val.mul A.val.cof.transpose).mul A.val = _
    rw [Mat3Z.mul_assoc, Mat3Z.adj_mul, ha, Mat3Z.mul_smul, Mat3Z.mul_id]
  have hg := congrArg (fun Z : LevelMatrix N => Z.val.det) hGA
  change (M.mul A.val).det = B.val.det at hg
  rw [Mat3Z.det_mul, ha, hb] at hg
  exact ⟨G, Int.eq_of_mul_eq_mul_right hd (hg.trans (Int.one_mul d).symm), hGA⟩

private theorem divides_of_left {N : Int} {A B : LevelMatrix N} (h : LeftEquivalent A B) :
    DividesMatrix A.val.det (B.val.mul (adjugate A.val)) := by
  obtain ⟨g,_,rfl⟩ := h
  change DividesMatrix A.val.det ((g.val.mul A.val).mul A.val.cof.transpose)
  rw [Mat3Z.mul_assoc, Mat3Z.mul_adj, Mat3Z.mul_smul, Mat3Z.mul_id]
  simp [DividesMatrix, Mat3Z.smul, Int.dvd_mul_right]

private abbrev LevelOK (A : Mat3Z) : Prop := (223 : Int) ∣ A.a20 ∧ (223 : Int) ∣ A.a21

private def rawFirst := (heckeRepsTp1 3).toList
private def rawSecond := (heckeRepsTpp 3).toList

private theorem all_first : rawFirst.all (fun A => decide (LevelOK A ∧ A.det = 3)) = true := by
  decide +kernel

private theorem all_second : rawSecond.all (fun A => decide (LevelOK A ∧ A.det = 9)) = true := by
  decide +kernel

private theorem first_ok {A : Mat3Z} (h : A ∈ rawFirst) : LevelOK A ∧ A.det = 3 :=
  of_decide_eq_true (List.all_eq_true.mp all_first A h)

private theorem second_ok {A : Mat3Z} (h : A ∈ rawSecond) : LevelOK A ∧ A.det = 9 :=
  of_decide_eq_true (List.all_eq_true.mp all_second A h)

private def levelEntries (L : List Mat3Z) (h : ∀ A ∈ L, LevelOK A) : List (LevelMatrix 223) :=
  L.attach.map (fun A => ⟨A.val, h A.val A.property⟩)

private theorem mem_levelEntries {L : List Mat3Z} {h : ∀ A ∈ L, LevelOK A} {A : LevelMatrix 223} :
    A ∈ levelEntries L h ↔ A.val ∈ L := by
  unfold levelEntries
  rw [List.mem_map]
  constructor
  · rintro ⟨V,_,he⟩
    exact (congrArg Subtype.val he) ▸ V.property
  · intro hm
    exact ⟨⟨A.val,hm⟩, List.mem_attach _ _, Subtype.ext rfl⟩

private theorem raw_levelEntries (L : List Mat3Z) (h : ∀ A ∈ L, LevelOK A) :
    (levelEntries L h).map Subtype.val = L := by
  simp [levelEntries, List.map_map, Function.comp_def]

private def firstEntries := levelEntries rawFirst (fun _ h => (first_ok h).1)
private def secondEntries := levelEntries rawSecond (fun _ h => (second_ok h).1)
private def D1 := first (N := 223) 3
private def D2 := second (N := 223) 3

private theorem coprime3 : ∃ u v : Int, u*3+v*223 = 1 := ⟨-74,1,by decide⟩
private theorem coprime9 : ∃ u v : Int, u*9+v*223 = 1 := ⟨-99,4,by decide⟩

private def top (a b c d e f : Int) : Mat3Z :=
  ⟨a,b,c,d,e,f,0,0,0⟩

private def hasMinor (a b c d e f : Int) : Prop :=
  (a*e-b*d)%3 ≠ 0 ∨ (b*f-c*e)%3 ≠ 0 ∨ (c*d-a*f)%3 ≠ 0

private instance (a b c d e f : Int) : Decidable (hasMinor a b c d e f) := by unfold hasMinor; infer_instance

private theorem minor_of_gamma (H : LevelMatrix 223) (hH : H.IsGamma) :
    hasMinor H.val.a00 H.val.a01 H.val.a02 H.val.a10 H.val.a11 H.val.a12 := by
  unfold hasMinor
  apply Classical.byContradiction
  intro h
  have a := Classical.not_not.mp (fun h₀ => h (.inl h₀))
  have b := Classical.not_not.mp (fun h₀ => h (.inr (.inl h₀)))
  have c := Classical.not_not.mp (fun h₀ => h (.inr (.inr h₀)))
  have hdet : H.val.det = (H.val.a00*H.val.a11-H.val.a01*H.val.a10)*H.val.a22 +
    (H.val.a01*H.val.a12-H.val.a02*H.val.a11)*H.val.a20 +
    (H.val.a02*H.val.a10-H.val.a00*H.val.a12)*H.val.a21 := by unfold Mat3Z.det; grind
  change H.val.det = 1 at hH
  have hzero : H.val.det % 3 = 0 := by
    obtain ⟨x,hx⟩ := Int.dvd_iff_emod_eq_zero.mpr a
    obtain ⟨y,hy⟩ := Int.dvd_iff_emod_eq_zero.mpr b
    obtain ⟨z,hz⟩ := Int.dvd_iff_emod_eq_zero.mpr c
    apply Int.dvd_iff_emod_eq_zero.mp
    refine ⟨x*H.val.a22+y*H.val.a20+z*H.val.a21, ?_⟩
    rw [hdet, hx, hy, hz]
    grind
  omega

private def mod3 (a : Int) : Fin 3 := ⟨(a%3).toNat, by have := Int.emod_lt_of_pos a (by decide : (0:Int)<3); omega⟩
private theorem mod3_val (a : Int) : ((mod3 a).val : Int) = a%3 :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

private theorem first_table_covers : ∀ (a b c d e f : Fin 3),
    hasMinor a.val b.val c.val d.val e.val f.val →
    rawFirst.any (fun R => decide (DividesMatrix 3 ((top a.val b.val c.val d.val e.val f.val).mul (adjugate R)))) = true := by
  decide +kernel

private theorem first_division (H : LevelMatrix 223) (hH : H.IsGamma) :
    ∃ B ∈ firstEntries, DividesMatrix 3 ((D1.mul H).val.mul (adjugate B.val)) := by
  let A := H.val
  have hminor : hasMinor ((mod3 A.a00).val : Int) (mod3 A.a01).val (mod3 A.a02).val
      (mod3 A.a10).val (mod3 A.a11).val (mod3 A.a12).val := by
    have h := minor_of_gamma H hH
    simp only [mod3_val, hasMinor] at h ⊢
    simpa only [Int.sub_emod, Int.mul_emod, Int.emod_emod] using h
  have hh := first_table_covers (mod3 A.a00) (mod3 A.a01) (mod3 A.a02)
    (mod3 A.a10) (mod3 A.a11) (mod3 A.a12) hminor
  obtain ⟨B,hB,hdiv⟩ := List.any_eq_true.mp hh
  have hd := of_decide_eq_true hdiv
  refine ⟨⟨B,(first_ok hB).1⟩,mem_levelEntries.mpr hB,?_⟩
  let J := adjugate B
  change DividesMatrix 3 ((D1.val.mul A).mul J)
  change DividesMatrix 3 ((top _ _ _ _ _ _).mul J) at hd
  simp only [DividesMatrix, Int.dvd_iff_emod_eq_zero, D1, first, diag, Mat3Z.diag,
    Mat3Z.mul, top, Int.one_mul, Int.zero_mul, Int.zero_add, Int.add_zero, mod3_val] at hd ⊢
  simp only [Int.add_emod, Int.mul_emod, Int.emod_emod] at hd ⊢
  simp at hd ⊢
  exact hd

private def distinctRaw (L : List Mat3Z) : Bool :=
  match L with
  | [] => true
  | a::xs => xs.all (fun b => decide (¬ DividesMatrix a.det (b.mul (adjugate a)))) && distinctRaw xs

private theorem distinctRaw_sound {L : List Mat3Z} (h : distinctRaw L = true) :
    L.Pairwise (fun a b => ¬ DividesMatrix a.det (b.mul (adjugate a))) := by
  induction L with
  | nil => exact .nil
  | cons a xs ih =>
    obtain ⟨hall, hrest⟩ := Bool.and_eq_true_iff.mp h
    exact .cons (fun b hb => of_decide_eq_true (List.all_eq_true.mp hall b hb)) (ih hrest)

private theorem distinct_level {L : List Mat3Z} (hf : ∀ A ∈ L, LevelOK A) (h : distinctRaw L = true) :
    ((levelEntries L hf).map leftCoset).Nodup := by
  have hp := distinctRaw_sound h
  rw [← raw_levelEntries L hf] at hp
  change (((levelEntries L hf).map leftCoset).Pairwise (· ≠ ·))
  rw [List.pairwise_map] at hp ⊢
  exact hp.imp (fun hn he => hn (divides_of_left (leftCoset_eq.mp he)))

private theorem first_distinct : distinctRaw rawFirst = true := by decide +kernel
private theorem second_distinct : distinctRaw rawSecond = true := by decide +kernel

-- Right factors in Γ₀(223), checked against the exact triangular list.
private def gammaWitnesses : List Mat3Z :=
  [⟨1,0,1,-1,1,0,0,0,1⟩,
  ⟨-222,0,1,0,1,0,-223,0,1⟩,
  ⟨1,0,-1,0,1,0,0,0,1⟩,
  ⟨1,0,0,0,1,1,0,0,1⟩,
  ⟨1,0,1,0,1,0,0,0,1⟩,
  ⟨1,0,1,1,1,0,0,0,1⟩,
  ⟨1,0,-1,-1,1,0,0,0,1⟩,
  ⟨1,0,0,0,-222,1,0,-223,1⟩,
  ⟨-222,0,1,-1,1,0,-223,0,1⟩,
  ⟨1,0,0,0,1,0,0,0,1⟩,
  ⟨1,0,0,0,1,-1,0,0,1⟩,
  ⟨1,0,-1,1,1,0,0,0,1⟩,
  ⟨-222,0,1,1,1,0,-223,0,1⟩]

private theorem certified_right_factors : rawFirst.all (fun A => gammaWitnesses.any (fun H =>
    decide (LevelOK H ∧ H.det = 1 ∧ DividesMatrix 3 ((D1.val.mul H).mul (adjugate A))))) = true := by
  decide +kernel

private theorem first_inside (A : LevelMatrix 223) (hA : A ∈ firstEntries) : InDoubleCoset D1 A := by
  have ha := mem_levelEntries.mp hA
  obtain ⟨H,_,hh⟩ := List.any_eq_true.mp (List.all_eq_true.mp certified_right_factors A.val ha)
  obtain ⟨hlevel,hdet,hd⟩ := of_decide_eq_true hh
  let G : LevelMatrix 223 := ⟨H,hlevel⟩
  have hD : (D1.mul G).val.det = 3 := by
    change (D1.val.mul H).det = 3
    rw [Mat3Z.det_mul, hdet, Int.mul_one]
    rfl
  have eq := left_of_divides A (D1.mul G) 3 (first_ok ha).2 hD (by decide) coprime3 hd
  obtain ⟨U,hu,h⟩ := left_symm eq
  exact ⟨U,G,hu,hdet,h.symm⟩

/-- The actual representatives used in the level-223 certificate for T(3,1). -/
def firstAt3 : Representatives (first (N := 223) 3) where
  entries := firstEntries
  inside := first_inside
  covers A h := by
    obtain ⟨U,G,hu,hg,rfl⟩ := h
    obtain ⟨B,hB,hdiv⟩ := first_division G hg
    have hD : (D1.mul G).val.det = 3 := by
      change (D1.val.mul G.val).det = 3
      rw [Mat3Z.det_mul, show G.val.det = 1 from hg, Int.mul_one]
      rfl
    exact ⟨B,hB,left_trans
      (left_of_divides B (D1.mul G) 3 (first_ok (mem_levelEntries.mp hB)).2 hD (by decide) coprime3 hdiv)
      ⟨U,hu,rfl⟩⟩
  distinct := distinct_level _ first_distinct

theorem firstAt3_raw : firstAt3.entries.map Subtype.val = (heckeRepsTp1 3).toList :=
  raw_levelEntries rawFirst (fun _ h => (first_ok h).1)

private def complement : Representatives D2 := firstAt3.complement (by decide) (by decide)
private def rawComplement := complement.entries.map Subtype.val

private def secondCheck (A B : Mat3Z) : Bool := decide (DividesMatrix 9 (B.mul (adjugate A)))

private theorem second_inside_check :
    rawSecond.all (fun A => rawComplement.any (secondCheck A)) = true := by decide +kernel

private theorem second_covers_check :
    rawComplement.all (fun B => rawSecond.any (fun A => secondCheck A B)) = true := by decide +kernel

private theorem second_left {A B : LevelMatrix 223} (ha : A ∈ secondEntries)
    (hb : B ∈ complement.entries) (h : secondCheck A.val B.val = true) : LeftEquivalent A B := by
  apply left_of_divides A B 9 (second_ok (mem_levelEntries.mp ha)).2
    ((double_det (complement.inside B hb)).trans (by decide)) (by decide) coprime9
  exact of_decide_eq_true h

/-- The actual representatives used in the level-223 certificate for T(3,3). -/
def secondAt3 : Representatives (second (N := 223) 3) where
  entries := secondEntries
  inside A hA := by
    obtain ⟨X,hX,hcheck⟩ := List.any_eq_true.mp (List.all_eq_true.mp second_inside_check _ (mem_levelEntries.mp hA))
    obtain ⟨B,hB,he⟩ := List.mem_map.mp hX
    rw [← he] at hcheck
    obtain ⟨g,h,hg,hh,eq⟩ := complement.inside B hB
    obtain ⟨u,hu,eu⟩ := left_symm (second_left hA hB hcheck)
    refine ⟨u.mul g,h,gamma_mul hu hg,hh,?_⟩
    rw [← eu, eq, LevelMatrix.mul_assoc]
    rfl
  covers B hB := by
    obtain ⟨A,hA,hAB⟩ := complement.covers B hB
    have ha : A.val ∈ rawComplement := List.mem_map.mpr ⟨A,hA,rfl⟩
    obtain ⟨X,hX,hcheck⟩ := List.any_eq_true.mp (List.all_eq_true.mp second_covers_check _ ha)
    let Y : LevelMatrix 223 := ⟨X,(second_ok hX).1⟩
    have hy : Y ∈ secondEntries := mem_levelEntries.mpr hX
    exact ⟨Y,hy,left_trans (second_left hy hA hcheck) hAB⟩
  distinct := distinct_level _ second_distinct

theorem secondAt3_raw : secondAt3.entries.map Subtype.val = (heckeRepsTpp 3).toList :=
  raw_levelEntries rawSecond (fun _ h => (second_ok h).1)

#print axioms firstAt3
#print axioms secondAt3

end U3Galois.HeckeAtThree
