import U3Galois.FiniteFields

/-!
# Verified Companion-Matrix Orders and Hermitian Forms (Auto-generated from JSON certificates)

For each of the 4 realized eigenclasses (`U_3(9)` at `N=181 #1, #2`, `N=281 #1`, and `U_3(8)` at `N=223`),
we embed the exact twisted Frobenius polynomials `P_p(X) = X^3 - t1*X^2 + t2*X - d`, their `3×3`
companion matrices `C_p`, and explicit non-degenerate Hermitian forms `H_p` (`H_p^T = H_p^(q)`, `C_p^T H_p C_p^(q) = H_p`),
and verify by `native_decide` (ZERO custom axioms, ZERO `sorry`):
  * exact root count in `F_{q^2}` & projective order of `C_p`,
  * exact Hermitian invariance `C_p^T H_p C_p^(q) = H_p` and `det(H_p) ≠ 0`.
-/

namespace U3Galois

abbrev Mat3 (K : Type) := Array (Array K)

def mat3Mul {K : Type} [Inhabited K] (_z : K) (add mul : K → K → K) (A B : Array (Array K)) : Array (Array K) :=
  Array.ofFn fun (i : Fin 3) =>
    Array.ofFn fun (j : Fin 3) =>
      add (add (mul A[i.val]![0]! B[0]![j.val]!)
               (mul A[i.val]![1]! B[1]![j.val]!))
          (mul A[i.val]![2]! B[2]![j.val]!)

def mat3Id (one z : Nat) : Array (Array Nat) :=
  #[#[one, z, z], #[z, one, z], #[z, z, one]]

def mat3Trans (A : Array (Array Nat)) : Array (Array Nat) :=
  Array.ofFn fun (i : Fin 3) => Array.ofFn fun (j : Fin 3) => A[j.val]![i.val]!

def mat3Conj (conj : Nat → Nat) (A : Array (Array Nat)) : Array (Array Nat) :=
  A.map fun row => row.map conj

def mat3IsScalar (A : Array (Array Nat)) : Bool :=
  A[0]![1]! == 0 && A[0]![2]! == 0 &&
  A[1]![0]! == 0 && A[1]![2]! == 0 &&
  A[2]![0]! == 0 && A[2]![1]! == 0 &&
  A[0]![0]! == A[1]![1]! && A[1]![1]! == A[2]![2]! &&
  A[0]![0]! != 0

def mat3ProjOrder (add mul : Nat → Nat → Nat) (C : Array (Array Nat)) (bound : Nat) : Nat := Id.run do
  let mut cur := mat3Id 1 0
  for m in [1:bound+1] do
    cur := mat3Mul 0 add mul cur C
    if mat3IsScalar cur then
      return m
  return 0

def mat3Det (add sub mul : Nat → Nat → Nat) (H : Array (Array Nat)) : Nat :=
  let m0 := sub (mul H[1]![1]! H[2]![2]!) (mul H[1]![2]! H[2]![1]!)
  let m1 := sub (mul H[1]![0]! H[2]![2]!) (mul H[1]![2]! H[2]![0]!)
  let m2 := sub (mul H[1]![0]! H[2]![1]!) (mul H[1]![1]! H[2]![0]!)
  add (sub (mul H[0]![0]! m0) (mul H[0]![1]! m1)) (mul H[0]![2]! m2)

def cubicRootCount (size : Nat) (add sub mul : Nat → Nat → Nat) (t1 t2 d : Nat) : Nat := Id.run do
  let mut cnt := 0
  for x in [:size] do
    let x2 := mul x x
    let x3 := mul x2 x
    let v := sub (add (sub x3 (mul t1 x2)) (mul t2 x)) d
    if v == 0 then cnt := cnt + 1
  return cnt

-- Fast Nat wrappers for F81 and F64
def n81Add (a b : Nat) : Nat := (f81Add ⟨a % 81, Nat.mod_lt _ (by decide)⟩ ⟨b % 81, Nat.mod_lt _ (by decide)⟩).val
def n81Sub (a b : Nat) : Nat := (f81Sub ⟨a % 81, Nat.mod_lt _ (by decide)⟩ ⟨b % 81, Nat.mod_lt _ (by decide)⟩).val
def n81Neg (a : Nat) : Nat := (f81Neg ⟨a % 81, Nat.mod_lt _ (by decide)⟩).val
def n81Mul (a b : Nat) : Nat := (f81Mul ⟨a % 81, Nat.mod_lt _ (by decide)⟩ ⟨b % 81, Nat.mod_lt _ (by decide)⟩).val
def n81Inv (a : Nat) : Nat := (f81Inv ⟨a % 81, Nat.mod_lt _ (by decide)⟩).val
def n81Conj (a : Nat) : Nat := (f81Conj ⟨a % 81, Nat.mod_lt _ (by decide)⟩).val

def n64Add (a b : Nat) : Nat := (f64Add ⟨a % 64, Nat.mod_lt _ (by decide)⟩ ⟨b % 64, Nat.mod_lt _ (by decide)⟩).val
def n64Mul (a b : Nat) : Nat := (f64Mul ⟨a % 64, Nat.mod_lt _ (by decide)⟩ ⟨b % 64, Nat.mod_lt _ (by decide)⟩).val
def n64Inv (a : Nat) : Nat := (f64Inv ⟨a % 64, Nat.mod_lt _ (by decide)⟩).val
def n64Conj (a : Nat) : Nat := (f64Conj ⟨a % 64, Nat.mod_lt _ (by decide)⟩).val

def checkCompanion81 (t1 t2 d expOrd expRoots : Nat) (C H : Array (Array Nat)) : Bool :=
  let isComp := C == #[#[0, 0, d], #[1, 0, n81Neg t2], #[0, 1, t1]]
  let nr := cubicRootCount 81 n81Add n81Sub n81Mul t1 t2 d
  let po := mat3ProjOrder n81Add n81Mul C 735
  let herm := mat3Trans H == mat3Conj n81Conj H
  let nondeg := mat3Det n81Add n81Sub n81Mul H != 0
  let invar := mat3Mul 0 n81Add n81Mul (mat3Mul 0 n81Add n81Mul (mat3Trans C) H) (mat3Conj n81Conj C) == H
  isComp && nr == expRoots && po == expOrd && herm && nondeg && invar

def checkCompanion64 (t1 t2 d expOrd expRoots : Nat) (C H : Array (Array Nat)) : Bool :=
  let isComp := C == #[#[0, 0, d], #[1, 0, t2], #[0, 1, t1]]
  let nr := cubicRootCount 64 n64Add n64Add n64Mul t1 t2 d
  let po := mat3ProjOrder n64Add n64Mul C 520
  let herm := mat3Trans H == mat3Conj n64Conj H
  let nondeg := mat3Det n64Add n64Add n64Mul H != 0
  let invar := mat3Mul 0 n64Add n64Mul (mat3Mul 0 n64Add n64Mul (mat3Trans C) H) (mat3Conj n64Conj C) == H
  isComp && nr == expRoots && po == expOrd && herm && nondeg && invar


def C_u3_9_N181_c1_p2 : Array (Array Nat) := #[
    #[0, 0, 73],
    #[1, 0, 47],
    #[0, 1, 47]
  ]
def H_u3_9_N181_c1_p2 : Array (Array Nat) := #[
    #[0, 9, 48],
    #[73, 0, 9],
    #[24, 73, 0]
  ]

theorem cert_u3_9_N181_c1_p2_ok :
    checkCompanion81 47 7 73 73 0 C_u3_9_N181_c1_p2 H_u3_9_N181_c1_p2 = true := by
  native_decide


def C_u3_9_N181_c1_p11 : Array (Array Nat) := #[
    #[0, 0, 65],
    #[1, 0, 13],
    #[0, 1, 53]
  ]
def H_u3_9_N181_c1_p11 : Array (Array Nat) := #[
    #[0, 17, 72],
    #[65, 0, 17],
    #[80, 65, 0]
  ]

theorem cert_u3_9_N181_c1_p11_ok :
    checkCompanion81 53 53 65 80 3 C_u3_9_N181_c1_p11 H_u3_9_N181_c1_p11 = true := by
  native_decide


def C_u3_9_N181_c1_p13 : Array (Array Nat) := #[
    #[0, 0, 49],
    #[1, 0, 12],
    #[0, 1, 28]
  ]
def H_u3_9_N181_c1_p13 : Array (Array Nat) := #[
    #[0, 33, 55],
    #[49, 0, 33],
    #[7, 49, 0]
  ]

theorem cert_u3_9_N181_c1_p13_ok :
    checkCompanion81 28 52 49 73 0 C_u3_9_N181_c1_p13 H_u3_9_N181_c1_p13 = true := by
  native_decide


def C_u3_9_N181_c1_p23 : Array (Array Nat) := #[
    #[0, 0, 57],
    #[1, 0, 45],
    #[0, 1, 13]
  ]
def H_u3_9_N181_c1_p23 : Array (Array Nat) := #[
    #[0, 25, 50],
    #[57, 0, 25],
    #[42, 57, 0]
  ]

theorem cert_u3_9_N181_c1_p23_ok :
    checkCompanion81 13 5 57 10 3 C_u3_9_N181_c1_p23 H_u3_9_N181_c1_p23 = true := by
  native_decide


def C_u3_9_N181_c2_p2 : Array (Array Nat) := #[
    #[0, 0, 73],
    #[1, 0, 35],
    #[0, 1, 19]
  ]
def H_u3_9_N181_c2_p2 : Array (Array Nat) := #[
    #[0, 9, 21],
    #[73, 0, 9],
    #[21, 73, 0]
  ]

theorem cert_u3_9_N181_c2_p2_ok :
    checkCompanion81 19 75 73 73 0 C_u3_9_N181_c2_p2 H_u3_9_N181_c2_p2 = true := by
  native_decide


def C_u3_9_N181_c2_p11 : Array (Array Nat) := #[
    #[0, 0, 65],
    #[1, 0, 44],
    #[0, 1, 12]
  ]
def H_u3_9_N181_c2_p11 : Array (Array Nat) := #[
    #[0, 17, 55],
    #[65, 0, 17],
    #[7, 65, 0]
  ]

theorem cert_u3_9_N181_c2_p11_ok :
    checkCompanion81 12 4 65 73 0 C_u3_9_N181_c2_p11 H_u3_9_N181_c2_p11 = true := by
  native_decide


def C_u3_9_N181_c2_p13 : Array (Array Nat) := #[
    #[0, 0, 49],
    #[1, 0, 25],
    #[0, 1, 65]
  ]
def H_u3_9_N181_c2_p13 : Array (Array Nat) := #[
    #[0, 33, 35],
    #[49, 0, 33],
    #[67, 49, 0]
  ]

theorem cert_u3_9_N181_c2_p13_ok :
    checkCompanion81 65 65 49 20 3 C_u3_9_N181_c2_p13 H_u3_9_N181_c2_p13 = true := by
  native_decide


def C_u3_9_N181_c2_p23 : Array (Array Nat) := #[
    #[0, 0, 57],
    #[1, 0, 61],
    #[0, 1, 77]
  ]
def H_u3_9_N181_c2_p23 : Array (Array Nat) := #[
    #[0, 25, 42],
    #[57, 0, 25],
    #[50, 57, 0]
  ]

theorem cert_u3_9_N181_c2_p23_ok :
    checkCompanion81 77 21 57 80 3 C_u3_9_N181_c2_p23 H_u3_9_N181_c2_p23 = true := by
  native_decide


def C_u3_9_N281_c1_p2 : Array (Array Nat) := #[
    #[0, 0, 49],
    #[1, 0, 51],
    #[0, 1, 59]
  ]
def H_u3_9_N281_c1_p2 : Array (Array Nat) := #[
    #[0, 33, 9],
    #[49, 0, 33],
    #[73, 49, 0]
  ]

theorem cert_u3_9_N281_c1_p2_ok :
    checkCompanion81 59 11 49 16 3 C_u3_9_N281_c1_p2 H_u3_9_N281_c1_p2 = true := by
  native_decide


def C_u3_9_N281_c1_p7 : Array (Array Nat) := #[
    #[0, 0, 65],
    #[1, 0, 21],
    #[0, 1, 45]
  ]
def H_u3_9_N281_c1_p7 : Array (Array Nat) := #[
    #[0, 17, 54],
    #[65, 0, 17],
    #[78, 65, 0]
  ]

theorem cert_u3_9_N281_c1_p7_ok :
    checkCompanion81 45 61 65 73 0 C_u3_9_N281_c1_p7 H_u3_9_N281_c1_p7 = true := by
  native_decide


def C_u3_9_N281_c1_p11 : Array (Array Nat) := #[
    #[0, 0, 57],
    #[1, 0, 65],
    #[0, 1, 33]
  ]
def H_u3_9_N281_c1_p11 : Array (Array Nat) := #[
    #[0, 25, 22],
    #[57, 0, 25],
    #[30, 57, 0]
  ]

theorem cert_u3_9_N281_c1_p11_ok :
    checkCompanion81 33 25 57 6 2 C_u3_9_N281_c1_p11 H_u3_9_N281_c1_p11 = true := by
  native_decide


def C_u3_9_N281_c1_p13 : Array (Array Nat) := #[
    #[0, 0, 9],
    #[1, 0, 26],
    #[0, 1, 34]
  ]
def H_u3_9_N281_c1_p13 : Array (Array Nat) := #[
    #[0, 73, 14],
    #[9, 0, 73],
    #[38, 9, 0]
  ]

theorem cert_u3_9_N281_c1_p13_ok :
    checkCompanion81 34 66 9 73 0 C_u3_9_N281_c1_p13 H_u3_9_N281_c1_p13 = true := by
  native_decide


def C_u3_9_N281_c1_p37 : Array (Array Nat) := #[
    #[0, 0, 41],
    #[1, 0, 24],
    #[0, 1, 48]
  ]
def H_u3_9_N281_c1_p37 : Array (Array Nat) := #[
    #[0, 41, 79],
    #[41, 0, 41],
    #[63, 41, 0]
  ]

theorem cert_u3_9_N281_c1_p37_ok :
    checkCompanion81 48 64 41 80 3 C_u3_9_N281_c1_p37 H_u3_9_N281_c1_p37 = true := by
  native_decide


def C_u3_8_N223_c1_p3 : Array (Array Nat) := #[
    #[0, 0, 59],
    #[1, 0, 10],
    #[0, 1, 33]
  ]
def H_u3_8_N223_c1_p3 : Array (Array Nat) := #[
    #[0, 58, 37],
    #[59, 0, 58],
    #[61, 59, 0]
  ]

theorem cert_u3_8_N223_c1_p3_ok :
    checkCompanion64 33 10 59 19 0 C_u3_8_N223_c1_p3 H_u3_8_N223_c1_p3 = true := by
  native_decide


def C_u3_8_N223_c1_p5 : Array (Array Nat) := #[
    #[0, 0, 58],
    #[1, 0, 51],
    #[0, 1, 51]
  ]
def H_u3_8_N223_c1_p5 : Array (Array Nat) := #[
    #[0, 59, 25],
    #[58, 0, 59],
    #[25, 58, 0]
  ]

theorem cert_u3_8_N223_c1_p5_ok :
    checkCompanion64 51 51 58 21 3 C_u3_8_N223_c1_p5 H_u3_8_N223_c1_p5 = true := by
  native_decide


def C_u3_8_N223_c1_p13 : Array (Array Nat) := #[
    #[0, 0, 1],
    #[1, 0, 62],
    #[0, 1, 40]
  ]
def H_u3_8_N223_c1_p13 : Array (Array Nat) := #[
    #[0, 1, 63],
    #[1, 0, 1],
    #[41, 1, 0]
  ]

theorem cert_u3_8_N223_c1_p13_ok :
    checkCompanion64 40 62 1 9 3 C_u3_8_N223_c1_p13 H_u3_8_N223_c1_p13 = true := by
  native_decide

end U3Galois
