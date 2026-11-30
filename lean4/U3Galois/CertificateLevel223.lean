import U3Galois.CertifiedEvaluation
import U3Galois.DescentFiniteFields

/-! The residue and character data at level 223, interpreted over the
coefficient field rather than as untyped natural codes. -/
namespace U3Galois.Bykovskii
open Lean.Grind GlobalHecke UnitaryDescent

private theorem prime_of_checked {n : Nat} (hn : 1 < n)
    (h : ∀ i : Fin n, 1 < i.val → ¬ i.val ∣ n) : PrimeLevel n where
  large := Int.ofNat_lt.mpr hn
  divisors d hd hdvd := by
    have hn' : (0 : Int) < n := by omega
    have hb := Int.le_of_dvd hn' hdvd
    by_cases he : d = 1
    · exact Or.inl he
    by_cases ht : d = n
    · exact Or.inr ht
    let i : Fin n := ⟨d.toNat, by omega⟩
    have hd' : d = (i.val : Int) := (Int.toNat_of_nonneg (by omega)).symm
    have hv : 1 < i.val := by omega
    apply False.elim (h i hv _)
    rw [hd'] at hdvd
    exact Int.ofNat_dvd.mp hdvd

theorem prime223 : PrimeLevel 223 :=
  prime_of_checked (n := 223) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem inverse223 : InverseTable 223 (buildInvN 223) := by
  unfold InverseTable
  decide +kernel

def decode64 (a : Nat) : Field64 := ⟨⟨a%64, Nat.mod_lt _ (by decide)⟩⟩
def encode64 (a : Field64) : Nat := a.code.val

theorem decode_encode64 (a : Field64) : decode64 (encode64 a) = a :=
  congrArg Encoded.mk (Fin.ext (Nat.mod_eq_of_lt a.code.isLt))

-- Six bits per entry of the existing character table. The decoding
-- equality below is checked on the full residue field.
private def packedCharacter223 : Nat :=
  0x107a07be8107befbe81041041efaefaefaeba04107b07a04107befbebaec1ebaefaebbe81eba07b07a07bec107aebb07b07a07befaefbefbebbebbefa07bebbe81efae81ebbec1ebb07aebae81041efb07be8107aec1efb04107aebae81efa07befa07aebb07aefaec1ebbefaefaefbefbebbec1e81ec1efae8107bec1e81ec1eba07aefaebbeba07bebaefbec1041e81ec1041ebaebbebbebb04104107aefbec107aec1e81040

private def lookup223 (a : Fin 223) : Field64 :=
  decode64 ((packedCharacter223 >>> (6*a.val)) &&& 63)

private def value223 (a : Int) : Field64 := lookup223 (residue (by decide) a)

private theorem residue_mul223 (a b : Int) :
    residue (n := 223) (by decide) (a*b) =
      residue (by decide) a * residue (by decide) b := by
  apply Fin.ext
  apply Int.ofNat.inj
  change ((residue (n := 223) (by decide) (a*b)).val : Int) = _
  rw [residue_value]
  change (a*b)%223 = ((((residue (by decide : 0 < 223) a).val *
    (residue (by decide : 0 < 223) b).val) % 223 : Nat) : Int)
  rw [Int.natCast_emod, Int.natCast_mul, residue_value, residue_value, Int.mul_emod a b]
  rfl

-- Exponents with respect to 3, one byte per residue. The fact that
-- the table gives a power of 3 at every nonzero residue is checked below.
private def exponent223 (a : Fin 223) : Nat :=
  (0x6f45701bc84663cf719eda1c2439c9a521473d7464b034d043d8720f119fc17bdbd5bc1d2913254a5d3a0786ca0aa1a6571922aebf4855c33ec57875b89765517db140ab35922ed189dd44c7ced938207333d7107abb125c85a018bec277967caa2ddccd1fd6ba84bd952c1e832b2a999a148d9b264e154b678e5e6d9c3b0d2708534f873116cb814c0b7f68a2048fa76a5f58b36e1a629d23a43caf420ec0d42849060956ad54c4b7503f9188c63732795b1776a9ccb99482988c4d666c0c5230807e0369b261a341d305acb690365aa8938b6b2f0260d2b5598a01b40000 >>> (8*a.val)) &&& 255

private def power223 : Nat → Fin 223
  | 0 => 1
  | k+1 => 3 * power223 k

set_option maxHeartbeats 0 in
private theorem exhaustive223 : ∀ a : Fin 223, a = 0 ∨ power223 (exponent223 a) = a := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem lookup_mul_three223 : ∀ a : Fin 223, lookup223 (3*a) = lookup223 3 * lookup223 a := by
  decide +kernel

private theorem lookup_mul223 (a b : Fin 223) : lookup223 (a*b) = lookup223 a * lookup223 b := by
  have hm (x y z : Fin 223) : (x*y)*z = x*(y*z) := by
    apply Fin.ext
    change (x.val*y.val%223*z.val)%223 = (x.val*(y.val*z.val%223))%223
    simp only [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  have hp (k : Nat) : ∀ t : Fin 223,
      lookup223 (power223 k*t) = lookup223 (power223 k) * lookup223 t := by
    induction k with
    | zero =>
      intro t
      have h : (1 : Fin 223)*t = t := Fin.ext (by
        change 1*t.val%223 = t.val
        rw [Nat.one_mul, Nat.mod_eq_of_lt t.isLt])
      rw [power223, h, show lookup223 1 = 1 from by decide +kernel, Semiring.one_mul]
    | succ k ih =>
      intro t
      rw [power223, hm, lookup_mul_three223, ih, lookup_mul_three223, Semiring.mul_assoc]
  rcases exhaustive223 a with he | he
  · subst a
    have h : (0 : Fin 223)*b = 0 := Fin.ext (by change 0*b.val%223 = 0; simp)
    rw [h, show lookup223 0 = 0 from by decide +kernel, Semiring.zero_mul]
  · rw [← he]
    exact hp _ b

set_option maxHeartbeats 0 in
private theorem lookup_norm223 : ∀ a : Fin 223, a.val ≠ 0 →
    lookup223 a * sigma64.apply (lookup223 a) = 1 := by decide +kernel

def character223 : Character 223 Field64 where
  sigma := sigma64
  value := value223
  one := by decide +kernel
  even := by decide +kernel
  mul a b := by
    unfold value223
    rw [residue_mul223]
    apply lookup_mul223
  congr {a b} h := by
    have he := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp h)
    unfold value223
    congr 1
    apply Fin.ext
    change (a%223).toNat = (b%223).toNat
    rw [he]
  unit_norm {a} hu := by
    apply lookup_norm223
    intro h
    have h' : a%223 = 0 := by
      have hh := residue_value (n := 223) (by decide) a
      rw [h] at hh
      exact hh.symm
    obtain ⟨x,hx⟩ := Int.dvd_iff_emod_eq_zero.mpr h'
    obtain ⟨b,y,hy⟩ := hu
    change a = 223*x at hx
    change a*b-1 = 223*y at hy
    rw [hx, Int.mul_assoc] at hy
    have hn : (223 : Int) ∣ 1 := ⟨x*b-y, by rw [Int.mul_sub]; omega⟩
    exact (by decide : ¬ (223 : Int) ∣ 1) hn

set_option maxHeartbeats 0 in
theorem character223_codes : ∀ a : Fin 223, chi_N223[a.val]! = encode64 (character223.value a.val) := by
  decide +kernel

theorem cosetAndChi223 (A : Frame) :
    cosetAndChi 223 (buildInvN 223) chi_N223 A.val =
      ((transversal 223 prime223).index A |>.code, encode64 (weight character223 (transversal 223 prime223) A)) :=
  cosetAndChi_eq_normalization prime223 character223 _ _ inverse223 encode64 character223_codes A

#print axioms cosetAndChi223

end U3Galois.Bykovskii
