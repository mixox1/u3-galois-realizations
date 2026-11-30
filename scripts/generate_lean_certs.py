#!/usr/bin/env python3
"""
Generate CompanionCerts.lean, DualCertificates.lean, BykovskiiCerts.lean,
and VerifiedCertificates.lean directly from the verified JSON certificates
in ../certificates/ — with ZERO custom axioms, ZERO `opaque`, ZERO `sorry`!

Every matrix entry, dual covector, rank-witness inverse R_inv, companion matrix,
and Hermitian form is emitted verbatim from the verified JSON files so there is
ZERO risk of manual transcription error.
"""
import json
import os
from export_certificates import FieldF64, reconstruct_space

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CERT_DIR = os.path.join(ROOT, "certificates")
LEAN_DIR = os.path.join(ROOT, "lean4", "U3Galois")

def load(fn):
    with open(os.path.join(CERT_DIR, fn)) as f:
        return json.load(f)

c181_1 = load("u3_9_N181_class1.json")
c181_2 = load("u3_9_N181_class2.json")
c281_1 = load("u3_9_N281_class1.json")
c223_1 = load("u3_8_N223_class1.json")


def arr1d(vals):
    return "#[" + ", ".join(str(x) for x in vals) + "]"

def arr2d(mat):
    return "#[\n    " + ",\n    ".join(arr1d(row) for row in mat) + "\n  ]"

def arr_triples(triples):
    return "#[" + ", ".join(f"({a}, {b}, {c})" for a, b, c in triples) + "]"


# ==============================================================================
# 1. CompanionCerts.lean
# ==============================================================================
comp_lines = ["""import U3Galois.FiniteFields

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
"""]

comp_theorems = []
for prefix, cert, ftag in [
    ("u3_9_N181_c1", c181_1, "81"),
    ("u3_9_N181_c2", c181_2, "81"),
    ("u3_9_N281_c1", c281_1, "81"),
    ("u3_8_N223_c1", c223_1, "64"),
]:
    for ps, hd in cert["eigenclass"]["hecke"].items():
        p = hd["p"]
        nr = len(hd["roots_in_F"])
        tname = f"cert_{prefix}_p{p}_ok"
        comp_theorems.append(tname)
        comp_lines.append(f"""
def C_{prefix}_p{p} : Array (Array Nat) := {arr2d(hd['companion_matrix'])}
def H_{prefix}_p{p} : Array (Array Nat) := {arr2d(hd['hermitian_form'])}

theorem {tname} :
    checkCompanion{ftag} {hd['twisted_t1']} {hd['twisted_t2']} {hd['twisted_det']} {hd['proj_order']} {nr} C_{prefix}_p{p} H_{prefix}_p{p} = true := by
  native_decide
""")

comp_lines.append("end U3Galois\n")
with open(os.path.join(LEAN_DIR, "CompanionCerts.lean"), "w") as f:
    f.write("\n".join(comp_lines))
print(f"Wrote CompanionCerts.lean ({len(comp_theorems)} theorems)")


# ==============================================================================
# 2. DualCertificates.lean (Exact d x d matrices + A*A^(q)=I + intertwining + R*R_inv=I_{d-1}!)
# ==============================================================================
dual_lines = ["""import U3Galois.FiniteFields
import U3Galois.CompanionCerts

/-!
# Verified `d × d` Hecke, Involution, and Exact-Rank-`(d-1)` Certificates
(Auto-generated directly from the JSON certificates in `../certificates/`, ZERO custom axioms!)

For each of the 4 realized eigenclasses, this file verifies directly (with ZERO linear solving!):
1. `A · A^(q) = I_d` (exact semilinear involution `τ̃_N` on `H_0`),
2. `A · T(p,1)^(q) = χ(p) · T(p,p) · A` and `T(p,1) T(p,p) = T(p,p) T(p,1)` for the certificate primes,
3. `T(p,1) v = a_p v`, `T(p,p) v = b_p v`, `A v^(q) = λ v`, `φ_b · v = 1`, `φ_b T(p,1) = a_p φ_b`, `φ_b T(p,p) = b_p φ_b`,
4. `R · R⁻¹ = I_{d-1}` where `R` is the explicit `(d-1)×(d-1)` submatrix extracted from
   `[T(p_0,1) - a_{p_0} I; T(p_0,p_0) - b_{p_0} I]`, certifying `dim ker = 1` unconditionally!
-/

namespace U3Galois

def matMul (add mul : Nat → Nat → Nat) (A B : Array (Array Nat)) : Array (Array Nat) := Id.run do
  let m := A.size
  let k := A[0]!.size
  let n := B[0]!.size
  let mut out : Array (Array Nat) := Array.mkEmpty m
  for i in [:m] do
    let mut row : Array Nat := Array.replicate n 0
    for t in [:k] do
      let a := A[i]![t]!
      if a != 0 then
        for j in [:n] do
          let b := B[t]![j]!
          if b != 0 then
            row := row.set! j (add row[j]! (mul a b))
    out := out.push row
  return out

def matId (d : Nat) : Array (Array Nat) :=
  Array.ofFn fun (i : Fin d) => Array.ofFn fun (j : Fin d) => if i.val == j.val then 1 else 0

def matConj (conj : Nat → Nat) (A : Array (Array Nat)) : Array (Array Nat) :=
  A.map fun row => row.map conj

def matScale (mul : Nat → Nat → Nat) (c : Nat) (A : Array (Array Nat)) : Array (Array Nat) :=
  A.map fun row => row.map (mul c)

def matVec (add mul : Nat → Nat → Nat) (A : Array (Array Nat)) (v : Array Nat) : Array Nat := Id.run do
  let m := A.size
  let n := v.size
  let mut out : Array Nat := Array.mkEmpty m
  for i in [:m] do
    let mut s := 0
    for j in [:n] do
      let a := A[i]![j]!
      let x := v[j]!
      if a != 0 && x != 0 then s := add s (mul a x)
    out := out.push s
  return out

def vecMat (add mul : Nat → Nat → Nat) (u : Array Nat) (A : Array (Array Nat)) : Array Nat := Id.run do
  let m := A.size
  let n := A[0]!.size
  let mut out : Array Nat := Array.replicate n 0
  for i in [:m] do
    let ui := u[i]!
    if ui != 0 then
      for j in [:n] do
        let a := A[i]![j]!
        if a != 0 then out := out.set! j (add out[j]! (mul ui a))
  return out

def vecDot (add mul : Nat → Nat → Nat) (u v : Array Nat) : Nat := Id.run do
  let mut s := 0
  for i in [:u.size] do
    s := add s (mul u[i]! v[i]!)
  return s

def checkSubmatrixWitness (sub add mul : Nat → Nat → Nat)
    (T B : Array (Array Nat)) (a b : Nat)
    (rows cols : Array Nat) (Rinv : Array (Array Nat)) : Bool := Id.run do
  let d := T.size
  let k := rows.size
  if k != d - 1 || cols.size != k then return false
  let mut R : Array (Array Nat) := Array.mkEmpty k
  for ri in rows do
    let mut row : Array Nat := Array.mkEmpty k
    for cj in cols do
      let entry :=
        if ri < d then sub T[ri]![cj]! (if ri == cj then a else 0)
        else sub B[ri - d]![cj]! (if (ri - d) == cj then b else 0)
      row := row.push entry
    R := R.push row
  let Id_k := matId k
  return matMul add mul R Rinv == Id_k && matMul add mul Rinv R == Id_k

def checkEigenclassCert (add sub mul : Nat → Nat → Nat) (conjFn : Nat → Nat)
    (A T0 B0 T1 B1 : Array (Array Nat))
    (chi0 chi0inv a0 b0 chi1 chi1inv a1 b1 lamP : Nat)
    (v phiB : Array Nat)
    (wRows wCols : Array Nat) (Rinv : Array (Array Nat)) : Bool :=
  let d := A.size
  let Id_d := matId d
  let tauInv := matMul add mul A (matConj conjFn A) == Id_d
  let normLam := mul lamP (conjFn lamP) == 1
  let dot1 := vecDot add mul phiB v == 1
  let tauV := matVec add mul A (v.map conjFn) == v.map (mul lamP)
  let unit0 := b0 == mul chi0inv (conjFn a0)
  let unit1 := b1 == mul chi1inv (conjFn a1)
  let comm0 := matMul add mul T0 B0 == matMul add mul B0 T0
  let comm1 := matMul add mul T1 B1 == matMul add mul B1 T1
  let comm01 := matMul add mul T0 T1 == matMul add mul T1 T0
  let int0 := matMul add mul A (matConj conjFn T0) == matScale mul chi0 (matMul add mul B0 A)
  let int1 := matMul add mul A (matConj conjFn T1) == matScale mul chi1 (matMul add mul B1 A)
  let ev0 := matVec add mul T0 v == v.map (mul a0) && matVec add mul B0 v == v.map (mul b0)
  let ev1 := matVec add mul T1 v == v.map (mul a1) && matVec add mul B1 v == v.map (mul b1)
  let dev0 := vecMat add mul phiB T0 == phiB.map (mul a0) && vecMat add mul phiB B0 == phiB.map (mul b0)
  let dev1 := vecMat add mul phiB T1 == phiB.map (mul a1) && vecMat add mul phiB B1 == phiB.map (mul b1)
  let rkOk := checkSubmatrixWitness sub add mul T0 B0 a0 b0 wRows wCols Rinv
  tauInv && normLam && dot1 && tauV && unit0 && unit1 && comm0 && comm1 && comm01 && int0 && int1 && ev0 && ev1 && dev0 && dev1 && rkOk

/-- Certifies an additional prime `p` on an eigenclass: Hecke commutativity, `τ̃_N`-intertwining,
    primal & dual eigenvector equations `(a_p, b_p)`, AND direct link from `(a_p, b_p)` to the
    companion matrix `C` and Hermitian form `H`! -/
def checkExtraPrime81 (p expOrd expRoots : Nat)
    (A Tp Bp : Array (Array Nat))
    (chiP chiPInv aP bP : Nat)
    (v phiB : Array Nat)
    (C H : Array (Array Nat)) : Bool :=
  let unit := bP == n81Mul chiPInv (n81Conj aP)
  let comm := matMul n81Add n81Mul Tp Bp == matMul n81Add n81Mul Bp Tp
  let inter := matMul n81Add n81Mul A (matConj n81Conj Tp) == matScale n81Mul chiP (matMul n81Add n81Mul Bp A)
  let ev := matVec n81Add n81Mul Tp v == v.map (n81Mul aP) && matVec n81Add n81Mul Bp v == v.map (n81Mul bP)
  let dev := vecMat n81Add n81Mul phiB Tp == phiB.map (n81Mul aP) && vecMat n81Add n81Mul phiB Bp == phiB.map (n81Mul bP)
  let t1 := if p % 3 == 1 then aP else n81Neg aP
  let t2 := if p % 3 == 1 then bP else n81Neg bP
  let comp := checkCompanion81 t1 t2 chiPInv expOrd expRoots C H
  unit && comm && inter && ev && dev && comp
"""]

dual_lines.append(f"\ndef A_tau_N181 : Array (Array Nat) := {arr2d(c181_1['A_tau_matrix'])}")
dual_lines.append(f"def A_tau_N281 : Array (Array Nat) := {arr2d(c281_1['A_tau_matrix'])}")
dual_lines.append(f"def A_tau_N223 : Array (Array Nat) := {arr2d(c223_1['A_tau_matrix'])}")

dual_lines.append(f"def T2_N181 : Array (Array Nat) := {arr2d(c181_1['eigenclass']['hecke']['2']['Tp1_matrix'])}")
dual_lines.append(f"def B2_N181 : Array (Array Nat) := {arr2d(c181_1['eigenclass']['hecke']['2']['Tpp_matrix'])}")
dual_lines.append(f"def T11_N181 : Array (Array Nat) := {arr2d(c181_1['eigenclass']['hecke']['11']['Tp1_matrix'])}")
dual_lines.append(f"def B11_N181 : Array (Array Nat) := {arr2d(c181_1['eigenclass']['hecke']['11']['Tpp_matrix'])}")
dual_lines.append(f"def T13_N181 : Array (Array Nat) := {arr2d(c181_1['eigenclass']['hecke']['13']['Tp1_matrix'])}")
dual_lines.append(f"def B13_N181 : Array (Array Nat) := {arr2d(c181_1['eigenclass']['hecke']['13']['Tpp_matrix'])}")
dual_lines.append(f"def T23_N181 : Array (Array Nat) := {arr2d(c181_2['eigenclass']['hecke']['23']['Tp1_matrix'])}")
dual_lines.append(f"def B23_N181 : Array (Array Nat) := {arr2d(c181_2['eigenclass']['hecke']['23']['Tpp_matrix'])}")

dual_lines.append(f"def T2_N281 : Array (Array Nat) := {arr2d(c281_1['eigenclass']['hecke']['2']['Tp1_matrix'])}")
dual_lines.append(f"def B2_N281 : Array (Array Nat) := {arr2d(c281_1['eigenclass']['hecke']['2']['Tpp_matrix'])}")
dual_lines.append(f"def T7_N281 : Array (Array Nat) := {arr2d(c281_1['eigenclass']['hecke']['7']['Tp1_matrix'])}")
dual_lines.append(f"def B7_N281 : Array (Array Nat) := {arr2d(c281_1['eigenclass']['hecke']['7']['Tpp_matrix'])}")
dual_lines.append(f"def T13_N281 : Array (Array Nat) := {arr2d(c281_1['eigenclass']['hecke']['13']['Tp1_matrix'])}")
dual_lines.append(f"def B13_N281 : Array (Array Nat) := {arr2d(c281_1['eigenclass']['hecke']['13']['Tpp_matrix'])}")
dual_lines.append(f"def T37_N281 : Array (Array Nat) := {arr2d(c281_1['eigenclass']['hecke']['37']['Tp1_matrix'])}")
dual_lines.append(f"def B37_N281 : Array (Array Nat) := {arr2d(c281_1['eigenclass']['hecke']['37']['Tpp_matrix'])}")

dual_lines.append(f"def T3_N223 : Array (Array Nat) := {arr2d(c223_1['eigenclass']['hecke']['3']['Tp1_matrix'])}")
dual_lines.append(f"def B3_N223 : Array (Array Nat) := {arr2d(c223_1['eigenclass']['hecke']['3']['Tpp_matrix'])}")
dual_lines.append(f"def T5_N223 : Array (Array Nat) := {arr2d(c223_1['eigenclass']['hecke']['5']['Tp1_matrix'])}")
dual_lines.append(f"def B5_N223 : Array (Array Nat) := {arr2d(c223_1['eigenclass']['hecke']['5']['Tpp_matrix'])}")

for name, cert, A_ref, T0_ref, B0_ref, p0, T1_ref, B1_ref, p1, fops in [
    ("u3_9_N181_c1", c181_1, "A_tau_N181", "T2_N181", "B2_N181", 2, "T11_N181", "B11_N181", 11, "n81Add n81Sub n81Mul n81Conj"),
    ("u3_9_N181_c2", c181_2, "A_tau_N181", "T2_N181", "B2_N181", 2, "T23_N181", "B23_N181", 23, "n81Add n81Sub n81Mul n81Conj"),
    ("u3_9_N281_c1", c281_1, "A_tau_N281", "T7_N281", "B7_N281", 7, "T37_N281", "B37_N281", 37, "n81Add n81Sub n81Mul n81Conj"),
    ("u3_8_N223_c1", c223_1, "A_tau_N223", "T3_N223", "B3_N223", 3, "T5_N223",  "B5_N223",  5,  "n64Add n64Add n64Mul n64Conj"),
]:
    ec = cert["eigenclass"]
    h0 = ec["hecke"][str(p0)]
    h1 = ec["hecke"][str(p1)]
    rw = ec["rank_witness"]
    dual_lines.append(f"""
def v_{name} : Array Nat := {arr1d(ec['primal_eigenvector'])}
def phi_{name} : Array Nat := {arr1d(ec['dual_covector_basis'])}
def wRows_{name} : Array Nat := {arr1d(rw['row_indices'])}
def wCols_{name} : Array Nat := {arr1d(rw['col_indices'])}
def Rinv_{name} : Array (Array Nat) := {arr2d(rw['R_inv'])}

theorem dual_primal_cert_{name}_ok :
    checkEigenclassCert {fops}
      {A_ref} {T0_ref} {B0_ref} {T1_ref} {B1_ref}
      {h0['chi_p']} {h0['chi_p_inv']} {h0['a_p']} {h0['b_p']}
      {h1['chi_p']} {h1['chi_p_inv']} {h1['a_p']} {h1['b_p']}
      {ec['primal_tau_lambda']} v_{name} phi_{name} wRows_{name} wCols_{name} Rinv_{name} = true := by
  native_decide
""")

# Also certify the exact signature primes (p=2, p=13) for ALL THREE U_3(9) classes directly from matrices -> C_p!
for name, cert, A_ref, p, Tp_ref, Bp_ref in [
    ("u3_9_N181_c1", c181_1, "A_tau_N181", 2,  "T2_N181",  "B2_N181"),
    ("u3_9_N181_c1", c181_1, "A_tau_N181", 13, "T13_N181", "B13_N181"),
    ("u3_9_N181_c2", c181_2, "A_tau_N181", 2,  "T2_N181",  "B2_N181"),
    ("u3_9_N181_c2", c181_2, "A_tau_N181", 13, "T13_N181", "B13_N181"),
    ("u3_9_N281_c1", c281_1, "A_tau_N281", 2,  "T2_N281",  "B2_N281"),
    ("u3_9_N281_c1", c281_1, "A_tau_N281", 13, "T13_N281", "B13_N281"),
]:
    hd = cert["eigenclass"]["hecke"][str(p)]
    nr = len(hd["roots_in_F"])
    dual_lines.append(f"""
theorem sig_matrix_cert_{name}_p{p}_ok :
    checkExtraPrime81 {p} {hd['proj_order']} {nr}
      {A_ref} {Tp_ref} {Bp_ref}
      {hd['chi_p']} {hd['chi_p_inv']} {hd['a_p']} {hd['b_p']}
      v_{name} phi_{name} C_{name}_p{p} H_{name}_p{p} = true := by
  native_decide
""")

dual_lines.append("end U3Galois\n")
with open(os.path.join(LEAN_DIR, "DualCertificates.lean"), "w") as f:
    f.write("\n".join(dual_lines))
sz_dual = os.path.getsize(os.path.join(LEAN_DIR, "DualCertificates.lean")) / 1024
print(f"Wrote DualCertificates.lean ({sz_dual:.1f} KB)")


# ==============================================================================
# 3. BykovskiiCerts.lean (Direct Bykovskii 3-term + W_48 + Ash-Rudolph in Lean 4!)
# ==============================================================================
byk_lines = ["""import U3Galois.FiniteFields
import U3Galois.TauInvolution
import U3Galois.CompanionCerts
import U3Galois.DualCertificates

/-!
# Direct Bykovskii Presentation & Ash–Rudolph Verification in Lean 4
(Auto-generated from `../certificates/`, ZERO custom axioms, ZERO `partial`, ZERO `sorry`!)

For each of the 4 realized eigenclasses, this module directly constructs the full coset space
`ℙ²(𝔽_N) ≅ Γ_0(N) \\ SL_3(ℤ)` (`32,943` / `79,243` / `49,953` cosets) inside Lean 4 and verifies:
1. The Dirichlet character `χ` is even (`χ(-1)=1`), multiplicative on `(ℤ/Nℤ)^×`, of exact order,
   and satisfies `χ(u)^q = χ(u)⁻¹` for every `u ∈ (ℤ/Nℤ)^×`.
2. The dual covector `φ` is **nonzero** and annihilates **ALL** `N² + N + 1` Bykovskii 3-term
   relations `φ([M]) + φ([M U]) + φ([M U²]) = 0` and **ALL 48** `W_3`-symmetries!
3. On every basis coset `M_i`, `φ([M_i])` equals `phi_basis[i]` from `DualCertificates.lean`
   (linking the `d × d` matrices directly to the Bykovskii quotient `H_0(Γ_0(N), St_3 ⊗ F_{q²}(χ))`).
4. By **direct total Ash–Rudolph unimodular reduction** (bounded fuel with exact-divisibility checks;
   returns `none` on any failure), on all `d` basis frames:
   - `tilde{τ}_N^*(φ)([M_i]) = λ_dual · φ([M_i])`,
   - `T(p_0, 1)^*(φ)([M_i]) = a_{p_0} · φ([M_i])`,
   - `T(p_0, p_0)^*(φ)([M_i]) = b_{p_0} · φ([M_i])`.
-/

namespace U3Galois

structure FieldOps where
  size : Nat
  m1   : Nat
  addT : Array (Array Nat)
  negT : Array Nat
  mulT : Array (Array Nat)
  invT : Array Nat
  conjT : Array Nat

def mkFieldOps (size m1 : Nat)
    (add mul : Nat → Nat → Nat) (neg inv conj : Nat → Nat) : FieldOps :=
  { size := size
    m1 := m1
    addT := Array.ofFn fun (i : Fin size) => Array.ofFn fun (j : Fin size) => add i.val j.val
    negT := Array.ofFn fun (i : Fin size) => neg i.val
    mulT := Array.ofFn fun (i : Fin size) => Array.ofFn fun (j : Fin size) => mul i.val j.val
    invT := Array.ofFn fun (i : Fin size) => inv i.val
    conjT := Array.ofFn fun (i : Fin size) => conj i.val }

def ops81 : FieldOps := mkFieldOps 81 41 n81Add n81Mul n81Neg n81Inv n81Conj
def ops64 : FieldOps := mkFieldOps 64 1 n64Add n64Mul id n64Inv n64Conj

private def powModNat (base exp m : Nat) : Nat := Id.run do
  let mut res := 1 % m
  let mut b := base % m
  let mut e := exp
  for _ in [:64] do
    if e == 0 then break
    if e % 2 == 1 then res := (res * b) % m
    b := (b * b) % m
    e := e / 2
  return res

def buildInvN (N : Nat) : Array Nat := Id.run do
  let mut inv : Array Nat := Array.replicate N 0
  for u in [1:N] do
    inv := inv.set! u (powModNat u (N - 2) N)
  return inv

private def modN (x : Int) (N : Nat) : Nat :=
  let nI : Int := Int.ofNat N
  (((x % nI) + nI) % nI).toNat

def liftCoset (a b c : Nat) : Mat3Z :=
  if a == 1 then
    { a00 := 0, a01 := 1, a02 := 0
      a10 := 0, a11 := 0, a12 := 1
      a20 := 1, a21 := Int.ofNat b, a22 := Int.ofNat c }
  else if b == 1 then
    { a00 := 1, a01 := 0, a02 := 0
      a10 := 0, a11 := 0, a12 := -1
      a20 := 0, a21 := 1, a22 := Int.ofNat c }
  else
    Mat3Z.id

def cosetAndChi (N : Nat) (invN chi : Array Nat) (M : Mat3Z) : Nat × Nat :=
  let r0 := modN M.a20 N
  let r1 := modN M.a21 N
  let r2 := modN M.a22 N
  if r0 != 0 then
    let inv0 := invN[r0]!
    let b := (r1 * inv0) % N
    let c := (r2 * inv0) % N
    (1 + N + b * N + c, chi[r0]!)
  else if r1 != 0 then
    let inv1 := invN[r1]!
    let c := (r2 * inv1) % N
    (1 + c, chi[r1]!)
  else
    (0, chi[r2]!)

def buildW48 : Array (Mat3Z × Int) := Id.run do
  let perms : Array (Nat × Nat × Nat × Int) := #[
    (0, 1, 2,  1), (0, 2, 1, -1), (1, 0, 2, -1),
    (1, 2, 0,  1), (2, 0, 1,  1), (2, 1, 0, -1)
  ]
  let signs : Array Int := #[1, -1]
  let mut out : Array (Mat3Z × Int) := Array.mkEmpty 48
  for (p0, p1, p2, psgn) in perms do
    for s0 in signs do
      for s1 in signs do
        for s2 in signs do
          let mut e : Array Int := Array.replicate 9 0
          e := e.set! (p0 * 3 + 0) s0
          e := e.set! (p1 * 3 + 1) s1
          e := e.set! (p2 * 3 + 2) s2
          let m : Mat3Z := {
            a00 := e[0]!, a01 := e[1]!, a02 := e[2]!,
            a10 := e[3]!, a11 := e[4]!, a12 := e[5]!,
            a20 := e[6]!, a21 := e[7]!, a22 := e[8]! }
          out := out.push (m, psgn)
  return out

private def gcd3 (a b c : Int) : Nat :=
  Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs

private def centerMod (x d : Int) : Int :=
  let r := ((x % d) + d) % d
  if 2 * r > d then r - d else r

private def absInt (x : Int) : Int := if x < 0 then -x else x

/-- Total bounded-fuel Ash–Rudolph unimodular evaluation of `φ` on any `M ∈ M_3(ℤ)`.
    Returns `none` if fuel is exhausted or any exact divisibility assertion fails. -/
def ashRudolphEval (F : FieldOps) (N : Nat) (invN chi phiCosets : Array Nat) (M0 : Mat3Z) : Option Nat := Id.run do
  let mut stack : Array (Mat3Z × Int) := #[(M0, 1)]
  let mut tot : Nat := 0
  for _ in [:25000] do
    if stack.isEmpty then
      return some tot
    let (cur0, sgn0) := stack.back!
    stack := stack.pop
    let det0 := cur0.det
    if det0 == 0 then
      continue
    let (cur, sgn, det) :=
      if det0 < 0 then
        ({ a00 := cur0.a01, a01 := cur0.a00, a02 := cur0.a02,
           a10 := cur0.a11, a11 := cur0.a10, a12 := cur0.a12,
           a20 := cur0.a21, a21 := cur0.a20, a22 := cur0.a22 }, -sgn0, -det0)
      else
        (cur0, sgn0, det0)
    if det == 1 then
      let (cid, ch) := cosetAndChi N invN chi cur
      let v0 := F.mulT[ch]![phiCosets[cid]!]!
      let v := if sgn == -1 then F.negT[v0]! else v0
      tot := F.addT[tot]![v]!
      continue
    let g0 := gcd3 cur.a00 cur.a10 cur.a20
    let g1 := gcd3 cur.a01 cur.a11 cur.a21
    let g2 := gcd3 cur.a02 cur.a12 cur.a22
    if g0 > 1 || g1 > 1 || g2 > 1 then
      let i0 : Int := Int.ofNat g0
      let i1 : Int := Int.ofNat g1
      let i2 : Int := Int.ofNat g2
      let m' : Mat3Z := {
        a00 := cur.a00 / i0, a01 := cur.a01 / i1, a02 := cur.a02 / i2,
        a10 := cur.a10 / i0, a11 := cur.a11 / i1, a12 := cur.a12 / i2,
        a20 := cur.a20 / i0, a21 := cur.a21 / i1, a22 := cur.a22 / i2 }
      stack := stack.push (m', sgn)
      continue
    let cf := cur.cof
    let rows : Array (Int × Int × Int) := #[
      (cf.a00, cf.a01, cf.a02),
      (cf.a10, cf.a11, cf.a12),
      (cf.a20, cf.a21, cf.a22)
    ]
    let detNat := det.toNat
    let mut found := false
    let mut bestMx : Int := det
    let mut bc0 : Int := 0
    let mut bc1 : Int := 0
    let mut bc2 : Int := 0
    for (u0, u1, u2) in rows do
      if found && bestMx <= 1 then break
      for mult in [1:detNat] do
        let mI : Int := Int.ofNat mult
        let c0 := centerMod (u0 * mI) det
        let c1 := centerMod (u1 * mI) det
        let c2 := centerMod (u2 * mI) det
        if c0 == 0 && c1 == 0 && c2 == 0 then continue
        let mx := max (max (absInt c0) (absInt c1)) (absInt c2)
        if mx < det && (!found || mx < bestMx) then
          found := true
          bestMx := mx
          bc0 := c0; bc1 := c1; bc2 := c2
          if mx <= 1 then break
    if !found then
      return none
    let num0 := bc0 * cur.a00 + bc1 * cur.a01 + bc2 * cur.a02
    let num1 := bc0 * cur.a10 + bc1 * cur.a11 + bc2 * cur.a12
    let num2 := bc0 * cur.a20 + bc1 * cur.a21 + bc2 * cur.a22
    if num0 % det != 0 || num1 % det != 0 || num2 % det != 0 then
      return none
    let mut w0 := num0 / det
    let mut w1 := num1 / det
    let mut w2 := num2 / det
    let gw := gcd3 w0 w1 w2
    if gw > 1 then
      let ig : Int := Int.ofNat gw
      w0 := w0 / ig; w1 := w1 / ig; w2 := w2 / ig
    if bc0 != 0 then
      stack := stack.push ({ a00 := w0, a01 := cur.a01, a02 := cur.a02,
                             a10 := w1, a11 := cur.a11, a12 := cur.a12,
                             a20 := w2, a21 := cur.a21, a22 := cur.a22 }, sgn)
    if bc1 != 0 then
      stack := stack.push ({ a00 := cur.a00, a01 := w0, a02 := cur.a02,
                             a10 := cur.a10, a11 := w1, a12 := cur.a12,
                             a20 := cur.a20, a21 := w2, a22 := cur.a22 }, sgn)
    if bc2 != 0 then
      stack := stack.push ({ a00 := cur.a00, a01 := cur.a01, a02 := w0,
                             a10 := cur.a10, a11 := cur.a11, a12 := w1,
                             a20 := cur.a20, a21 := cur.a21, a22 := w2 }, sgn)
  return none

def heckeRepsTp1 (p : Nat) : Array Mat3Z := Id.run do
  let pI : Int := Int.ofNat p
  let mut reps : Array Mat3Z := Array.mkEmpty (p * p + p + 1)
  for a in [:p] do
    for b in [:p] do
      reps := reps.push { a00 := 1, a01 := 0, a02 := Int.ofNat a,
                          a10 := 0, a11 := 1, a12 := Int.ofNat b,
                          a20 := 0, a21 := 0, a22 := pI }
  for a in [:p] do
    reps := reps.push { a00 := 1, a01 := Int.ofNat a, a02 := 0,
                        a10 := 0, a11 := pI, a12 := 0,
                        a20 := 0, a21 := 0, a22 := 1 }
  reps := reps.push { a00 := pI, a01 := 0, a02 := 0,
                      a10 := 0, a11 := 1, a12 := 0,
                      a20 := 0, a21 := 0, a22 := 1 }
  return reps

def heckeRepsTpp (p : Nat) : Array Mat3Z := Id.run do
  let pI : Int := Int.ofNat p
  let mut reps : Array Mat3Z := Array.mkEmpty (p * p + p + 1)
  for a in [:p] do
    for b in [:p] do
      reps := reps.push { a00 := 1, a01 := Int.ofNat a, a02 := Int.ofNat b,
                          a10 := 0, a11 := pI, a12 := 0,
                          a20 := 0, a21 := 0, a22 := pI }
  for b in [:p] do
    reps := reps.push { a00 := pI, a01 := 0, a02 := 0,
                        a10 := 0, a11 := 1, a12 := Int.ofNat b,
                        a20 := 0, a21 := 0, a22 := pI }
  reps := reps.push { a00 := pI, a01 := 0, a02 := 0,
                      a10 := 0, a11 := pI, a12 := 0,
                      a20 := 0, a21 := 0, a22 := 1 }
  return reps

def checkBykovskiiCert (F : FieldOps)
    (N charOrd gN p0 a0 b0 lamDual : Nat)
    (chi : Array Nat)
    (basisCosets : Array (Nat × Nat × Nat))
    (phiBasis phiGens : Array Nat) : Bool := Id.run do
  -- 1. Verify modular inverses mod N and Dirichlet character chi!
  let invN := buildInvN N
  for u in [1:N] do
    if (u * invN[u]!) % N != 1 then return false
  if chi.size != N || chi[0]! != 0 || chi[1]! != 1 || chi[N - 1]! != 1 then return false
  for u in [1:N] do
    let cu := chi[u]!
    if cu == 0 then return false
    if F.conjT[cu]! != F.invT[cu]! then return false
    if chi[(u * gN) % N]! != F.mulT[cu]![chi[gN]!]! then return false
  let zg := chi[gN]!
  let mut powZ := 1
  for k in [1:charOrd + 1] do
    powZ := F.mulT[powZ]![zg]!
    if k < charOrd && powZ == 1 then return false
    if k == charOrd && powZ != 1 then return false
  if F.mulT[lamDual]![F.conjT[lamDual]!]! != 1 then return false

  -- 2. Build all N^2 + N + 1 lifts and W_24 orbits!
  let nc := N * N + N + 1
  let mut lifts : Array Mat3Z := Array.mkEmpty nc
  lifts := lifts.push (liftCoset 0 0 1)
  for c in [:N] do
    lifts := lifts.push (liftCoset 0 1 c)
  for b in [:N] do
    for c in [:N] do
      lifts := lifts.push (liftCoset 1 b c)

  let W48 := buildW48
  let W24 := W48.filter fun (m, _) => m.det == 1
  if W24.size != 24 then return false

  let mut visited : Array Bool := Array.replicate nc false
  let mut cosetGen : Array Int := Array.replicate nc (-1)
  let mut cosetSgn : Array Nat := Array.replicate nc 0
  let mut genReps : Array Nat := #[]
  let mut orbVal : Array Nat := Array.replicate nc 0
  let mut orbSeen : Array Nat := Array.replicate nc 0
  let mut stamp : Nat := 0

  for c in [:nc] do
    if visited[c]! then continue
    stamp := stamp + 1
    let M0 := lifts[c]!
    let mut touched : Array Nat := Array.mkEmpty 24
    let mut killed := false
    for (wm, eps) in W24 do
      let (c2, ch) := cosetAndChi N invN chi (M0.mul wm)
      let eVal := if eps == 1 then 1 else F.m1
      let s := F.mulT[F.invT[ch]!]![eVal]!
      if orbSeen[c2]! == stamp then
        if orbVal[c2]! != s then killed := true
      else
        orbSeen := orbSeen.set! c2 stamp
        orbVal := orbVal.set! c2 s
        touched := touched.push c2
    for c2 in touched do
      visited := visited.set! c2 true
    if !killed then
      let gid : Int := Int.ofNat genReps.size
      genReps := genReps.push c
      for c2 in touched do
        cosetGen := cosetGen.set! c2 gid
        cosetSgn := cosetSgn.set! c2 orbVal[c2]!

  if genReps.size != phiGens.size then return false

  -- Expand phi to ALL N^2 + N + 1 cosets and verify nonzero!
  let mut phiCosets : Array Nat := Array.replicate nc 0
  let mut anyNz := false
  for c in [:nc] do
    let g := cosetGen[c]!
    if g >= 0 then
      let v := F.mulT[cosetSgn[c]!]![phiGens[g.toNat]!]!
      phiCosets := phiCosets.set! c v
      if v != 0 then anyNz := true
  if !anyNz then return false

  let evalPhi (M : Mat3Z) : Nat :=
    let (cid, ch) := cosetAndChi N invN chi M
    F.mulT[ch]![phiCosets[cid]!]!

  -- 3. Check ALL N^2 + N + 1 Bykovskii 3-term relations (ZERO skipped!)
  let U : Mat3Z := { a00 := 0, a01 := -1, a02 := 0,
                     a10 := 1, a11 := -1, a12 := 0,
                     a20 := 0, a21 := 0,  a22 := 1 }
  let U2 := U.mul U
  for c in [:nc] do
    let M0 := lifts[c]!
    let v0 := phiCosets[c]!
    let v1 := evalPhi (M0.mul U)
    let v2 := evalPhi (M0.mul U2)
    if F.addT[F.addT[v0]![v1]!]![v2]! != 0 then return false

  -- 4. Check ALL 48 W_3 symmetries on EVERY generator!
  for c in genReps do
    let M0 := lifts[c]!
    let v0 := phiCosets[c]!
    let v0neg := F.negT[v0]!
    for (wm, eps) in W48 do
      let exp := if eps == 1 then v0 else v0neg
      if evalPhi (M0.mul wm) != exp then return false

  -- 5. Verify exact basis link to DualCertificates.lean: evalPhi(basis[i]) == phiBasis[i]!
  if basisCosets.size != phiBasis.size then return false
  let mut basisMats : Array Mat3Z := Array.mkEmpty basisCosets.size
  for i in [:basisCosets.size] do
    let (a, b, c) := basisCosets[i]!
    let M := liftCoset a b c
    if evalPhi M != phiBasis[i]! then return false
    basisMats := basisMats.push M

  -- 6. Direct Ash-Rudolph verification of tilde{tau}_N^*(phi) = lamDual * phi
  --    AND T(p0, 1)^*(phi) = a0 * phi, T(p0, p0)^*(phi) = b0 * phi on ALL d basis frames!
  let nI : Int := Int.ofNat N
  let reps1 := heckeRepsTp1 p0
  let reps2 := heckeRepsTpp p0
  for M in basisMats do
    let pm := evalPhi M
    let cf := M.cof
    let dncof : Mat3Z := {
      a00 := cf.a00, a01 := cf.a01, a02 := cf.a02,
      a10 := cf.a10, a11 := cf.a11, a12 := cf.a12,
      a20 := nI * cf.a20, a21 := nI * cf.a21, a22 := nI * cf.a22 }
    match ashRudolphEval F N invN chi phiCosets dncof with
    | none => return false
    | some vTau =>
      if F.conjT[vTau]! != F.mulT[lamDual]![pm]! then return false
    let mut s1 := 0
    for al in reps1 do
      match ashRudolphEval F N invN chi phiCosets (al.mul M) with
      | none => return false
      | some ev =>
        let chInv := F.invT[chi[modN al.a22 N]!]!
        s1 := F.addT[s1]![F.mulT[chInv]![ev]!]!
    if s1 != F.mulT[a0]![pm]! then return false
    let mut s2 := 0
    for be in reps2 do
      match ashRudolphEval F N invN chi phiCosets (be.mul M) with
      | none => return false
      | some ev =>
        let chInv := F.invT[chi[modN be.a22 N]!]!
        s2 := F.addT[s2]![F.mulT[chInv]![ev]!]!
    if s2 != F.mulT[b0]![pm]! then return false

  return true
"""]

# Shared chi_table and basis_cosets per level to keep file compact
byk_lines.append(f"\ndef chi_N181 : Array Nat := {arr1d(c181_1['chi_table'])}")
byk_lines.append(f"def basis_N181 : Array (Nat × Nat × Nat) := {arr_triples(c181_1['space']['basis_cosets'])}")
byk_lines.append(f"def chi_N281 : Array Nat := {arr1d(c281_1['chi_table'])}")
byk_lines.append(f"def basis_N281 : Array (Nat × Nat × Nat) := {arr_triples(c281_1['space']['basis_cosets'])}")
byk_lines.append(f"def chi_N223 : Array Nat := {arr1d(c223_1['chi_table'])}")
byk_lines.append(f"def basis_N223 : Array (Nat × Nat × Nat) := {arr_triples(c223_1['space']['basis_cosets'])}")
sources = reconstruct_space(223, 3, FieldF64(), [], c223_1["chi_table"]).pivot_sources
source_text = ",".join(map(str, sources))
byk_lines.append(
    "/-- Three-term rows selected for sparse elimination. Lean checks the full presentation. -/\n"
    "def pivotSources_N223 : Array Nat :=\n"
    f'  (("{source_text}".splitOn ",").filterMap String.toNat?).toArray'
)

for name, cert, ops_ref, chi_ref, basis_ref in [
    ("u3_9_N181_c1", c181_1, "ops81", "chi_N181", "basis_N181"),
    ("u3_9_N181_c2", c181_2, "ops81", "chi_N181", "basis_N181"),
    ("u3_9_N281_c1", c281_1, "ops81", "chi_N281", "basis_N281"),
    ("u3_8_N223_c1", c223_1, "ops64", "chi_N223", "basis_N223"),
]:
    ec = cert["eigenclass"]
    p0 = ec["singer_prime"]
    h0 = ec["hecke"][str(p0)]
    byk_lines.append(f"""
def phiGens_{name} : Array Nat := {arr1d(ec['dual_covector_gens'])}

theorem bykovskii_cert_{name}_ok :
    checkBykovskiiCert {ops_ref}
      {cert['level_N']} {cert['char_order']} {cert['primitive_root_N']}
      {p0} {h0['a_p']} {h0['b_p']} {ec['dual_tau_lambda']}
      {chi_ref} {basis_ref} phi_{name} phiGens_{name} = true := by
  native_decide
""")

byk_lines.append("end U3Galois\n")
with open(os.path.join(LEAN_DIR, "BykovskiiCerts.lean"), "w") as f:
    f.write("\n".join(byk_lines))
sz_byk = os.path.getsize(os.path.join(LEAN_DIR, "BykovskiiCerts.lean")) / 1024
print(f"Wrote BykovskiiCerts.lean ({sz_byk:.1f} KB)")


# ==============================================================================
# 4. VerifiedCertificates.lean (ZERO custom axioms, ZERO opaque, ZERO sorry!)
# ==============================================================================
# Extract exact twisted coefficients for (p=2, p=13) directly from JSON (zero manual transcription!)
def tw_args(cert, p):
    hd = cert["eigenclass"]["hecke"][str(p)]
    return f"{hd['twisted_t1']} {hd['twisted_t2']} {hd['twisted_det']}", len(hd["roots_in_F"])

k1_p2, k1_p2_r = tw_args(c181_1, 2)
k1_p13, k1_p13_r = tw_args(c181_1, 13)
k2_p2, k2_p2_r = tw_args(c181_2, 2)
k2_p13, k2_p13_r = tw_args(c181_2, 13)
k3_p2, k3_p2_r = tw_args(c281_1, 2)
k3_p13, k3_p13_r = tw_args(c281_1, 13)

ver_lean = f"""import U3Galois.FiniteFields
import U3Galois.TauInvolution
import U3Galois.GroupTheory
import U3Galois.CompanionCerts
import U3Galois.DualCertificates
import U3Galois.BykovskiiCerts

/-!
# Master Verified Certificate Bundle (ZERO Custom Axioms, ZERO `opaque`, ZERO `sorry`)

This package contains **NO user-declared `axiom`s and NO `opaque` predicates**.
Every theorem in this repository is genuinely proved inside Lean 4 from standard Lean core
(`propext`, `Classical.choice`, `Quot.sound`) plus `native_decide` for the finite-field,
Bykovskii-presentation, Ash–Rudolph, matrix, and companion-polynomial computations.

External number-theoretic theorems (Borel–Serre 1973, Bykovskii 2003 / Church–Putman 2017,
Scholze 2015 / Arthur 2013, Chenevier 2014, Brauer–Nesbitt, Kronecker–Weber, Mitchell 1911 /
Hartley 1925 / BHRD 2013, Goursat's Lemma) are proved and cited classically in the accompanying
LaTeX manuscript `../paper/u3_galois.tex` (§§2–4) rather than approximated by weak `opaque` axioms.
-/

namespace U3Galois

/-! ## Live Companion-Matrix Signatures for `U_3(9)^3` (Directly Computed — NOT Hardcoded!) -/

/-- Projective orders at `(p = 2, p = 13)` computed directly from the companion matrices `C_*_p2, C_*_p13`. -/
def liveSig_K1 : Nat × Nat :=
  (mat3ProjOrder n81Add n81Mul C_u3_9_N181_c1_p2 735,
   mat3ProjOrder n81Add n81Mul C_u3_9_N181_c1_p13 735)

def liveSig_K2 : Nat × Nat :=
  (mat3ProjOrder n81Add n81Mul C_u3_9_N181_c2_p2 735,
   mat3ProjOrder n81Add n81Mul C_u3_9_N181_c2_p13 735)

def liveSig_K3 : Nat × Nat :=
  (mat3ProjOrder n81Add n81Mul C_u3_9_N281_c1_p2 735,
   mat3ProjOrder n81Add n81Mul C_u3_9_N281_c1_p13 735)

theorem liveSig_values_exact :
    liveSig_K1 = (73, 73) ∧ liveSig_K2 = (73, 20) ∧ liveSig_K3 = (16, 73) := by
  native_decide

theorem liveSig_pairwise_distinct :
    liveSig_K1 ≠ liveSig_K2 ∧ liveSig_K1 ≠ liveSig_K3 ∧ liveSig_K2 ≠ liveSig_K3 := by
  native_decide

/-- All 6 Frobenius polynomials at `(p = 2, p = 13)` for `K_1, K_2, K_3` are separable
    (0 or 3 distinct roots in `F_81`), eliminating any Jordan-block ambiguity in `liveSig_*`. -/
theorem liveSig_all_six_separable :
    (cubicRootCount 81 n81Add n81Sub n81Mul {k1_p2} = {k1_p2_r}) ∧
    (cubicRootCount 81 n81Add n81Sub n81Mul {k1_p13} = {k1_p13_r}) ∧
    (cubicRootCount 81 n81Add n81Sub n81Mul {k2_p2} = {k2_p2_r}) ∧
    (cubicRootCount 81 n81Add n81Sub n81Mul {k2_p13} = {k2_p13_r}) ∧
    (cubicRootCount 81 n81Add n81Sub n81Mul {k3_p2} = {k3_p2_r}) ∧
    (cubicRootCount 81 n81Add n81Sub n81Mul {k3_p13} = {k3_p13_r}) := by
  native_decide

/-! ## Master Verification Summary Theorems -/

theorem all_U3_9_certificates_verified :
    -- 1. Direct Bykovskii 3-term + W_48 + basis-link + Ash-Rudolph verification for K1, K2, K3:
    (checkBykovskiiCert ops81 181 10 2 2 7 47 65 chi_N181 basis_N181 phi_u3_9_N181_c1 phiGens_u3_9_N181_c1 = true) ∧
    (checkBykovskiiCert ops81 181 10 2 2 59 35 41 chi_N181 basis_N181 phi_u3_9_N181_c2 phiGens_u3_9_N181_c2 = true) ∧
    (checkBykovskiiCert ops81 281 10 3 7 45 61 33 chi_N281 basis_N281 phi_u3_9_N281_c1 phiGens_u3_9_N281_c1 = true) ∧
    -- 2. All three d x d matrix + exact-rank-(d-1) certificates (A*A^(9)=I, intertwining, R*R^-1=I_{{d-1}}):
    (checkEigenclassCert n81Add n81Sub n81Mul n81Conj
      A_tau_N181 T2_N181 B2_N181 T11_N181 B11_N181
      9 73 7 47 17 65 13 13 17 v_u3_9_N181_c1 phi_u3_9_N181_c1
      wRows_u3_9_N181_c1 wCols_u3_9_N181_c1 Rinv_u3_9_N181_c1 = true) ∧
    (checkEigenclassCert n81Add n81Sub n81Mul n81Conj
      A_tau_N181 T2_N181 B2_N181 T23_N181 B23_N181
      9 73 59 35 25 57 37 61 41 v_u3_9_N181_c2 phi_u3_9_N181_c2
      wRows_u3_9_N181_c2 wCols_u3_9_N181_c2 Rinv_u3_9_N181_c2 = true) ∧
    (checkEigenclassCert n81Add n81Sub n81Mul n81Conj
      A_tau_N281 T7_N281 B7_N281 T37_N281 B37_N281
      17 65 45 61 41 41 48 64 49 v_u3_9_N281_c1 phi_u3_9_N281_c1
      wRows_u3_9_N281_c1 wCols_u3_9_N281_c1 Rinv_u3_9_N281_c1 = true) ∧
    -- 3. Live companion orders (73,73), (73,20), (16,73) pairwise distinct & all 6 separable:
    (liveSig_K1 = (73, 73) ∧ liveSig_K2 = (73, 20) ∧ liveSig_K3 = (16, 73)) ∧
    (liveSig_K1 ≠ liveSig_K2 ∧ liveSig_K1 ≠ liveSig_K3 ∧ liveSig_K2 ≠ liveSig_K3) ∧
    ((cubicRootCount 81 n81Add n81Sub n81Mul {k1_p2} = {k1_p2_r}) ∧
     (cubicRootCount 81 n81Add n81Sub n81Mul {k1_p13} = {k1_p13_r}) ∧
     (cubicRootCount 81 n81Add n81Sub n81Mul {k2_p2} = {k2_p2_r}) ∧
     (cubicRootCount 81 n81Add n81Sub n81Mul {k2_p13} = {k2_p13_r}) ∧
     (cubicRootCount 81 n81Add n81Sub n81Mul {k3_p2} = {k3_p2_r}) ∧
     (cubicRootCount 81 n81Add n81Sub n81Mul {k3_p13} = {k3_p13_r})) ∧
    -- 4. Exact origin of all 6 signature companion matrices at p = 2, 13 from T(p,1), T(p,p):
    (checkExtraPrime81 2  73 0 A_tau_N181 T2_N181  B2_N181  {c181_1['eigenclass']['hecke']['2']['chi_p']} {c181_1['eigenclass']['hecke']['2']['chi_p_inv']} {c181_1['eigenclass']['hecke']['2']['a_p']} {c181_1['eigenclass']['hecke']['2']['b_p']} v_u3_9_N181_c1 phi_u3_9_N181_c1 C_u3_9_N181_c1_p2  H_u3_9_N181_c1_p2  = true) ∧
    (checkExtraPrime81 13 73 0 A_tau_N181 T13_N181 B13_N181 {c181_1['eigenclass']['hecke']['13']['chi_p']} {c181_1['eigenclass']['hecke']['13']['chi_p_inv']} {c181_1['eigenclass']['hecke']['13']['a_p']} {c181_1['eigenclass']['hecke']['13']['b_p']} v_u3_9_N181_c1 phi_u3_9_N181_c1 C_u3_9_N181_c1_p13 H_u3_9_N181_c1_p13 = true) ∧
    (checkExtraPrime81 2  73 0 A_tau_N181 T2_N181  B2_N181  {c181_2['eigenclass']['hecke']['2']['chi_p']} {c181_2['eigenclass']['hecke']['2']['chi_p_inv']} {c181_2['eigenclass']['hecke']['2']['a_p']} {c181_2['eigenclass']['hecke']['2']['b_p']} v_u3_9_N181_c2 phi_u3_9_N181_c2 C_u3_9_N181_c2_p2  H_u3_9_N181_c2_p2  = true) ∧
    (checkExtraPrime81 13 20 3 A_tau_N181 T13_N181 B13_N181 {c181_2['eigenclass']['hecke']['13']['chi_p']} {c181_2['eigenclass']['hecke']['13']['chi_p_inv']} {c181_2['eigenclass']['hecke']['13']['a_p']} {c181_2['eigenclass']['hecke']['13']['b_p']} v_u3_9_N181_c2 phi_u3_9_N181_c2 C_u3_9_N181_c2_p13 H_u3_9_N181_c2_p13 = true) ∧
    (checkExtraPrime81 2  16 3 A_tau_N281 T2_N281  B2_N281  {c281_1['eigenclass']['hecke']['2']['chi_p']} {c281_1['eigenclass']['hecke']['2']['chi_p_inv']} {c281_1['eigenclass']['hecke']['2']['a_p']} {c281_1['eigenclass']['hecke']['2']['b_p']} v_u3_9_N281_c1 phi_u3_9_N281_c1 C_u3_9_N281_c1_p2  H_u3_9_N281_c1_p2  = true) ∧
    (checkExtraPrime81 13 73 0 A_tau_N281 T13_N281 B13_N281 {c281_1['eigenclass']['hecke']['13']['chi_p']} {c281_1['eigenclass']['hecke']['13']['chi_p_inv']} {c281_1['eigenclass']['hecke']['13']['a_p']} {c281_1['eigenclass']['hecke']['13']['b_p']} v_u3_9_N281_c1 phi_u3_9_N281_c1 C_u3_9_N281_c1_p13 H_u3_9_N281_c1_p13 = true) ∧
    -- 5. Surjectivity companion orders 73 (Singer) and 80 (3 distinct roots) for all 3 classes:
    (mat3ProjOrder n81Add n81Mul C_u3_9_N181_c1_p11 735 = 80) ∧
    (mat3ProjOrder n81Add n81Mul C_u3_9_N181_c2_p23 735 = 80) ∧
    (mat3ProjOrder n81Add n81Mul C_u3_9_N281_c1_p7  735 = 73) ∧
    (mat3ProjOrder n81Add n81Mul C_u3_9_N281_c1_p37 735 = 80) ∧
    -- 6. Kronecker-Weber exclusions & BHRD maximal-subgroup arithmetic:
    (¬ (73 ∣ 2 * 181 * 180)) ∧
    (¬ (73 ∣ 2 * 281 * 280)) ∧
    (∀ m ∈ maxSubgroupOrdersU3_9, ¬ (73 ∣ m ∧ 80 ∣ m)) :=
  ⟨bykovskii_cert_u3_9_N181_c1_ok,
   bykovskii_cert_u3_9_N181_c2_ok,
   bykovskii_cert_u3_9_N281_c1_ok,
   dual_primal_cert_u3_9_N181_c1_ok,
   dual_primal_cert_u3_9_N181_c2_ok,
   dual_primal_cert_u3_9_N281_c1_ok,
   liveSig_values_exact,
   liveSig_pairwise_distinct,
   liveSig_all_six_separable,
   sig_matrix_cert_u3_9_N181_c1_p2_ok,
   sig_matrix_cert_u3_9_N181_c1_p13_ok,
   sig_matrix_cert_u3_9_N181_c2_p2_ok,
   sig_matrix_cert_u3_9_N181_c2_p13_ok,
   sig_matrix_cert_u3_9_N281_c1_p2_ok,
   sig_matrix_cert_u3_9_N281_c1_p13_ok,
   by native_decide,
   by native_decide,
   by native_decide,
   by native_decide,
   kw_exclusion_U3_9_N181,
   kw_exclusion_U3_9_N281,
   u3_9_no_maximal_contains_73_and_80⟩

theorem all_U3_8_certificates_verified :
    -- 1. Direct Bykovskii 3-term + W_48 + basis-link + Ash-Rudolph verification for N=223:
    (checkBykovskiiCert ops64 223 3 3 3 33 10 31 chi_N223 basis_N223 phi_u3_8_N223_c1 phiGens_u3_8_N223_c1 = true) ∧
    -- 2. Full 41x41 matrix + exact-rank-40 certificate (A*A^(8)=I, intertwining, R*R^-1=I_40):
    (checkEigenclassCert n64Add n64Add n64Mul n64Conj
      A_tau_N223 T3_N223 B3_N223 T5_N223 B5_N223
      58 59 33 10 59 58 {c223_1['eigenclass']['hecke']['5']['a_p']} {c223_1['eigenclass']['hecke']['5']['b_p']} {c223_1['eigenclass']['primal_tau_lambda']} v_u3_8_N223_c1 phi_u3_8_N223_c1
      wRows_u3_8_N223_c1 wCols_u3_8_N223_c1 Rinv_u3_8_N223_c1 = true) ∧
    -- 3. Companion orders 19 (irred), 21 (3 distinct roots), 9 (3 distinct roots):
    (mat3ProjOrder n64Add n64Mul C_u3_8_N223_c1_p3  520 = 19) ∧
    (mat3ProjOrder n64Add n64Mul C_u3_8_N223_c1_p5  520 = 21) ∧
    (mat3ProjOrder n64Add n64Mul C_u3_8_N223_c1_p13 520 = 9) ∧
    -- 4. Kronecker-Weber exclusion & BHRD maximal-subgroup arithmetic:
    (¬ (19 ∣ 223 * 222)) ∧
    (∀ m ∈ maxSubgroupOrdersU3_8, ¬ (19 ∣ m ∧ 21 ∣ m)) ∧
    (∀ m ∈ maxSubgroupOrdersU3_8, ¬ (19 ∣ m ∧ 9 ∣ m)) :=
  ⟨bykovskii_cert_u3_8_N223_c1_ok,
   dual_primal_cert_u3_8_N223_c1_ok,
   by native_decide,
   by native_decide,
   by native_decide,
   kw_exclusion_U3_8_N223,
   u3_8_no_maximal_contains_19_and_21,
   u3_8_no_maximal_contains_19_and_9⟩

/-! ## Complete Axiom Audit (`#print axioms`) — ZERO Custom Axioms, ZERO `sorryAx`! -/

-- Pure kernel proofs (ZERO native_decide, ZERO custom axioms):
#print axioms Mat3Z.cof_mul_transpose
#print axioms Mat3Z.cof_cof
#print axioms tauN_preserves_Gamma0
#print axioms tauN_invol_Gamma0
#print axioms tauN_mul
#print axioms det_congr_entry33_mul_cof33
#print axioms semilinear_intertwining_eigenvalue
#print axioms global_unitarity_of_1d_eigenspace
#print axioms kw_exclusion_U3_9_N181
#print axioms u3_9_no_maximal_contains_73_and_80
#print axioms u3_8_no_maximal_contains_19_and_21

-- Finite-field, Bykovskii, matrix, and companion certificates (core + native_decide ONLY):
#print axioms f81_hilbert90
#print axioms f64_trace_nonvanishing
#print axioms f64_mu3_is_cube_in_mu9
#print axioms bykovskii_cert_u3_9_N181_c1_ok
#print axioms bykovskii_cert_u3_9_N181_c2_ok
#print axioms bykovskii_cert_u3_9_N281_c1_ok
#print axioms bykovskii_cert_u3_8_N223_c1_ok
#print axioms liveSig_values_exact
#print axioms liveSig_pairwise_distinct
#print axioms liveSig_all_six_separable
#print axioms all_U3_9_certificates_verified
#print axioms all_U3_8_certificates_verified

end U3Galois
"""

with open(os.path.join(LEAN_DIR, "VerifiedCertificates.lean"), "w") as f:
    f.write(ver_lean)
print("Wrote VerifiedCertificates.lean (ZERO custom axioms!)")
