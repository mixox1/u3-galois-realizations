import U3Galois.ProjectiveRows
import U3Galois.BykovskiiCerts

/-! Compare the finite presentation's charts with the existing certificate
format. The inverse table is required to supply the actual inverses. -/
namespace U3Galois.Bykovskii
open Lean.Grind GlobalHecke
noncomputable section

theorem lift_matches_certificate {n : Nat} (i : Point n) :
    i.lift.val =
      match i with
      | .last => liftCoset 0 0 1
      | .middle c => liftCoset 0 1 c.val
      | .first b c => liftCoset 1 b.val c.val := by
  cases i <;> rfl

def InverseTable (n : Nat) (inv : Array Nat) : Prop :=
  ∀ (u : Fin n), u.val ≠ 0 → (u.val*inv[u.val]!) % n = 1

private def codeCalc (n : Nat) (inv chi : Array Nat) (a b c : Nat) : Nat × Nat :=
  if a != 0 then (1+n+((b*inv[a]!)%n)*n+((c*inv[a]!)%n), chi[a]!)
  else if b != 0 then (1+(c*inv[b]!)%n, chi[b]!)
  else (0, chi[c]!)

private theorem cosetCalc (n : Nat) (hp : 0 < n) (inv chi : Array Nat) (A : Mat3Z) :
    cosetAndChi n inv chi A =
      codeCalc n inv chi (residue hp A.a20).val (residue hp A.a21).val (residue hp A.a22).val := by
  have h (a : Int) : (((a % (n : Int)) + (n : Int)) % (n : Int)).toNat = (residue hp a).val := by
    change _ = (a%(n : Int)).toNat
    simp
  change codeCalc n inv chi (((A.a20 % (n : Int))+(n : Int))%(n : Int)).toNat
      (((A.a21 % (n : Int))+(n : Int))%(n : Int)).toNat
      (((A.a22 % (n : Int))+(n : Int))%(n : Int)).toNat = _
  simp only [h]

private theorem dvd_residue {n : Nat} (hp : 0 < n) (a : Int) :
    (n : Int) ∣ a-(residue hp a).val := by
  rw [residue_value]
  exact ⟨a/(n : Int), by have := Int.emod_add_mul_ediv a (n : Int); omega⟩

private theorem dvd_of_residue_zero {n : Nat} (hp : 0 < n) (a : Int)
    (h : (residue hp a).val = 0) : (n : Int) ∣ a := by
  simpa [h] using dvd_residue hp a

private theorem inverse_dvd {n : Nat} (hn : PrimeLevel n) {inv : Array Nat} (hi : InverseTable n inv)
    (r : Fin n) (hr : r.val ≠ 0) : (n : Int) ∣ ((r.val : Int) * (inv[r.val]! : Int)) - 1 := by
  apply Int.dvd_iff_emod_eq_zero.mpr
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
  have he := congrArg Int.ofNat (hi r hr)
  change (((r.val*inv[r.val]!) % n : Nat) : Int) = 1 at he
  rw [Int.natCast_emod, Int.natCast_mul] at he
  rw [Int.emod_eq_of_lt (by decide : (0 : Int) ≤ 1) hn.large]
  exact he

private theorem scaled_coordinate {n : Nat} (hp : 0 < n) (r : Fin n) (s : Nat)
    (h : (n : Int) ∣ ((r.val : Int) * (s : Int)) - 1) (a : Int) :
    (n : Int) ∣ a-(r.val : Int) * ((residue hp a).val*s % n : Nat) := by
  have hc : (((residue hp a).val*s % n : Nat) : Int) = (a * (s : Int)) % (n : Int) := by
    rw [Int.natCast_emod, Int.natCast_mul, residue_value]
    rw [Int.mul_emod (a % (n : Int)) (s : Int), Int.emod_emod, ← Int.mul_emod a]
  rw [hc, Int.mul_comm a]
  simpa only [residue_value] using scaled_residue hp h a

/-- Exact agreement of the program's index and character code with geometric
coinvariant normalization for every determinant-one integral frame. -/
theorem cosetAndChi_eq_normalization {n : Nat} (hn : PrimeLevel n) {K : Type} [CommRing K]
    (C : Character n K) (inv chi : Array Nat) (hi : InverseTable n inv)
    (encode : K → Nat) (hchi : ∀ r : Fin n, chi[r.val]! = encode (C.value r.val)) (A : Frame) :
    cosetAndChi n inv chi A.val =
      ((transversal n hn).index A |>.code, encode (weight C (transversal n hn) A)) := by
  have hp : 0 < n := by have h := hn.large; omega
  let a := residue hp A.val.a20
  let b := residue hp A.val.a21
  let c := residue hp A.val.a22
  rw [cosetCalc n hp]
  change codeCalc n inv chi a.val b.val c.val = _
  have finish (i : Point n) (r : Fin n) (h : ScaledRow n A.val i.lift.val r.val)
      (he : codeCalc n inv chi a.val b.val c.val = (i.code, chi[r.val]!)) :
      codeCalc n inv chi a.val b.val c.val =
        ((transversal n hn).index A |>.code, encode (weight C (transversal n hn) A)) := by
    obtain ⟨hidx, hd⟩ := transversal_index_of_scaledRow hn A i r.val h
    rw [he, hidx, hchi r, weight, C.congr hd]
  by_cases ha : a.val = 0
  · by_cases hb : b.val = 0
    · apply finish .last c
      · exact ⟨by simpa [Point.lift, Mat3Z.id] using dvd_of_residue_zero hp A.val.a20 ha,
          by simpa [Point.lift, Mat3Z.id] using dvd_of_residue_zero hp A.val.a21 hb,
          by simpa [Point.lift, Mat3Z.id, c] using dvd_residue hp A.val.a22⟩
      · simp [codeCalc, ha, hb, Point.code]
    · let q : Fin n := ⟨(c.val*inv[b.val]!) % n, Nat.mod_lt _ hp⟩
      apply finish (.middle q) b
      · exact ⟨by simpa [Point.lift] using dvd_of_residue_zero hp A.val.a20 ha,
          by simpa [Point.lift] using dvd_residue hp A.val.a21,
          scaled_coordinate hp b _ (inverse_dvd hn hi b hb) A.val.a22⟩
      · simp [codeCalc, ha, hb, Point.code, q]
  · let q : Fin n := ⟨(b.val*inv[a.val]!) % n, Nat.mod_lt _ hp⟩
    let t : Fin n := ⟨(c.val*inv[a.val]!) % n, Nat.mod_lt _ hp⟩
    apply finish (.first q t) a
    · exact ⟨by simpa [Point.lift] using dvd_residue hp A.val.a20,
        scaled_coordinate hp a _ (inverse_dvd hn hi a ha) A.val.a21,
        scaled_coordinate hp a _ (inverse_dvd hn hi a ha) A.val.a22⟩
    · simp [codeCalc, ha, Point.code, q, t]

#print axioms cosetAndChi_eq_normalization

end
end U3Galois.Bykovskii
