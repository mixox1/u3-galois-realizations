import U3Galois.SteinbergCycles
import Init.Grind.Ring.Field

/-! The rank-three matrix operations used in the unitary descent. -/

namespace U3Galois.UnitaryDescent
open Lean.Grind

structure Vec3 (K : Type) where
  x : K
  y : K
  z : K

structure Mat3 (K : Type) where
  a00 : K
  a01 : K
  a02 : K
  a10 : K
  a11 : K
  a12 : K
  a20 : K
  a21 : K
  a22 : K

variable {K : Type} [Field K]

namespace Vec3

def zero : Vec3 K := ⟨0,0,0⟩
def e0 : Vec3 K := ⟨1,0,0⟩
def e1 : Vec3 K := ⟨0,1,0⟩
def e2 : Vec3 K := ⟨0,0,1⟩
def add (u v : Vec3 K) : Vec3 K := ⟨u.x+v.x,u.y+v.y,u.z+v.z⟩
def sub (u v : Vec3 K) : Vec3 K := ⟨u.x-v.x,u.y-v.y,u.z-v.z⟩
def scale (a : K) (v : Vec3 K) : Vec3 K := ⟨a*v.x,a*v.y,a*v.z⟩
def conj (σ : CoefficientInvolution K) (v : Vec3 K) : Vec3 K :=
  ⟨σ.apply v.x, σ.apply v.y, σ.apply v.z⟩
def dot (u v : Vec3 K) : K := u.x*v.x+u.y*v.y+u.z*v.z

theorem dot_conj (σ : CoefficientInvolution K) (u v : Vec3 K) :
    σ.apply (dot u v) = dot (conj σ u) (conj σ v) := by
  simp [dot, conj, σ.add, σ.mul]

@[simp] theorem conj_twice (σ : CoefficientInvolution K) (u : Vec3 K) :
    conj σ (conj σ u) = u := by cases u; simp [conj, σ.involution]

end Vec3

namespace Mat3

def ofColumns (u v w : Vec3 K) : Mat3 K :=
  ⟨u.x,v.x,w.x,u.y,v.y,w.y,u.z,v.z,w.z⟩
def col0 (A : Mat3 K) : Vec3 K := ⟨A.a00,A.a10,A.a20⟩
def col1 (A : Mat3 K) : Vec3 K := ⟨A.a01,A.a11,A.a21⟩
def col2 (A : Mat3 K) : Vec3 K := ⟨A.a02,A.a12,A.a22⟩
def one : Mat3 K := ⟨1,0,0,0,1,0,0,0,1⟩
def zero : Mat3 K := ⟨0,0,0,0,0,0,0,0,0⟩
def add (A B : Mat3 K) : Mat3 K :=
  ⟨A.a00+B.a00,A.a01+B.a01,A.a02+B.a02,A.a10+B.a10,A.a11+B.a11,A.a12+B.a12,
    A.a20+B.a20,A.a21+B.a21,A.a22+B.a22⟩
def sub (A B : Mat3 K) : Mat3 K :=
  ⟨A.a00-B.a00,A.a01-B.a01,A.a02-B.a02,A.a10-B.a10,A.a11-B.a11,A.a12-B.a12,
    A.a20-B.a20,A.a21-B.a21,A.a22-B.a22⟩
def scale (a : K) (A : Mat3 K) : Mat3 K :=
  ⟨a*A.a00,a*A.a01,a*A.a02,a*A.a10,a*A.a11,a*A.a12,a*A.a20,a*A.a21,a*A.a22⟩
def transpose (A : Mat3 K) : Mat3 K := ⟨A.a00,A.a10,A.a20,A.a01,A.a11,A.a21,A.a02,A.a12,A.a22⟩
def conj (σ : CoefficientInvolution K) (A : Mat3 K) : Mat3 K :=
  ⟨σ.apply A.a00,σ.apply A.a01,σ.apply A.a02,σ.apply A.a10,σ.apply A.a11,σ.apply A.a12,
    σ.apply A.a20,σ.apply A.a21,σ.apply A.a22⟩
def star (σ : CoefficientInvolution K) (A : Mat3 K) : Mat3 K := (conj σ A).transpose
def mul (A B : Mat3 K) : Mat3 K :=
  ⟨A.a00*B.a00+A.a01*B.a10+A.a02*B.a20, A.a00*B.a01+A.a01*B.a11+A.a02*B.a21,
    A.a00*B.a02+A.a01*B.a12+A.a02*B.a22, A.a10*B.a00+A.a11*B.a10+A.a12*B.a20,
    A.a10*B.a01+A.a11*B.a11+A.a12*B.a21, A.a10*B.a02+A.a11*B.a12+A.a12*B.a22,
    A.a20*B.a00+A.a21*B.a10+A.a22*B.a20, A.a20*B.a01+A.a21*B.a11+A.a22*B.a21,
    A.a20*B.a02+A.a21*B.a12+A.a22*B.a22⟩
def apply (A : Mat3 K) (v : Vec3 K) : Vec3 K :=
  ⟨A.a00*v.x+A.a01*v.y+A.a02*v.z,A.a10*v.x+A.a11*v.y+A.a12*v.z,A.a20*v.x+A.a21*v.y+A.a22*v.z⟩
def det (A : Mat3 K) : K :=
  A.a00*(A.a11*A.a22-A.a12*A.a21) - A.a01*(A.a10*A.a22-A.a12*A.a20) +
    A.a02*(A.a10*A.a21-A.a11*A.a20)
def cof (A : Mat3 K) : Mat3 K :=
  ⟨A.a11*A.a22-A.a12*A.a21, -(A.a10*A.a22-A.a12*A.a20), A.a10*A.a21-A.a11*A.a20,
    -(A.a01*A.a22-A.a02*A.a21), A.a00*A.a22-A.a02*A.a20, -(A.a00*A.a21-A.a01*A.a20),
    A.a01*A.a12-A.a02*A.a11, -(A.a00*A.a12-A.a02*A.a10), A.a00*A.a11-A.a01*A.a10⟩

@[simp] theorem one_mul (A : Mat3 K) : one.mul A = A := by
  cases A; simp [one, mul, Semiring.one_mul, Semiring.zero_mul, Semiring.add_zero]
  congr 1 <;> grind
@[simp] theorem mul_one (A : Mat3 K) : A.mul one = A := by
  cases A; simp [one, mul, Semiring.mul_one, Semiring.mul_zero, Semiring.add_zero]
  congr 1 <;> grind
@[simp] theorem scale_one (A : Mat3 K) : scale 1 A = A := by cases A; simp [scale, Semiring.one_mul]
@[simp] theorem scale_zero (A : Mat3 K) : scale 0 A = zero := by simp [scale, zero, Semiring.zero_mul]
theorem scale_scale (a b : K) (A : Mat3 K) : scale a (scale b A) = scale (a*b) A := by
  simp [scale, Semiring.mul_assoc]
theorem mul_scale (A B : Mat3 K) (a : K) : A.mul (B.scale a) = (A.mul B).scale a := by
  simp only [mul, scale]; congr 1 <;> grind
theorem scale_mul (A B : Mat3 K) (a : K) : (A.scale a).mul B = (A.mul B).scale a := by
  simp only [mul, scale]; congr 1 <;> grind
theorem mul_assoc (A B C : Mat3 K) : (A.mul B).mul C = A.mul (B.mul C) := by
  simp only [mul]; congr 1 <;> grind
theorem transpose_mul (A B : Mat3 K) : (A.mul B).transpose = B.transpose.mul A.transpose := by
  simp only [mul, transpose]; congr 1 <;> grind
omit [Field K] in
@[simp] theorem transpose_twice (A : Mat3 K) : A.transpose.transpose = A := by cases A; rfl
theorem transpose_scale (A : Mat3 K) (a : K) : (A.scale a).transpose = (A.transpose).scale a := rfl
theorem conj_transpose (σ : CoefficientInvolution K) (A : Mat3 K) :
    conj σ A.transpose = (conj σ A).transpose := rfl
@[simp] theorem conj_twice (σ : CoefficientInvolution K) (A : Mat3 K) :
    conj σ (conj σ A) = A := by cases A; simp [conj, σ.involution]
@[simp] theorem conj_one (σ : CoefficientInvolution K) : conj σ (one : Mat3 K) = one := by
  simp [conj, one, σ.zero, σ.one]
theorem conj_mul (σ : CoefficientInvolution K) (A B : Mat3 K) :
    conj σ (A.mul B) = (conj σ A).mul (conj σ B) := by simp [conj, mul, σ.add, σ.mul]
theorem conj_scale (σ : CoefficientInvolution K) (A : Mat3 K) (a : K) :
    conj σ (A.scale a) = (conj σ A).scale (σ.apply a) := by simp [conj, scale, σ.mul]
theorem star_mul (σ : CoefficientInvolution K) (A B : Mat3 K) :
    star σ (A.mul B) = (star σ B).mul (star σ A) := by simp [star, conj_mul, transpose_mul]
@[simp] theorem star_twice (σ : CoefficientInvolution K) (A : Mat3 K) :
    star σ (star σ A) = A := by simp [star, conj_transpose]
theorem star_scale (σ : CoefficientInvolution K) (A : Mat3 K) (a : K) :
    star σ (A.scale a) = (star σ A).scale (σ.apply a) := by
  simp [star, conj_scale, transpose_scale]

@[simp] theorem det_one : (one : Mat3 K).det = 1 := by simp [one, det]; grind
@[simp] theorem det_zero : (zero : Mat3 K).det = 0 := by simp [zero, det]; grind
theorem det_mul (A B : Mat3 K) : (A.mul B).det = A.det * B.det := by
  simp only [det, mul]; grind
theorem det_transpose (A : Mat3 K) : A.transpose.det = A.det := by simp only [det,transpose]; grind
theorem det_conj (σ : CoefficientInvolution K) (A : Mat3 K) :
    (conj σ A).det = σ.apply A.det := by simp [det, conj, σ.add, σ.mul, σ.sub]
theorem det_scale (a : K) (A : Mat3 K) : (A.scale a).det = a*a*a*A.det := by
  simp only [det,scale]; grind
theorem det_cof (A : Mat3 K) : A.cof.det = A.det * A.det := by simp only [det,cof]; grind

theorem adj_mul (A : Mat3 K) : A.cof.transpose.mul A = one.scale A.det := by
  simp only [cof,transpose,mul,det,one,scale]; congr 1 <;> grind
theorem mul_adj (A : Mat3 K) : A.mul A.cof.transpose = one.scale A.det := by
  simp only [cof,transpose,mul,det,one,scale]; congr 1 <;> grind

def inverse (A : Mat3 K) : Mat3 K := A.cof.transpose.scale A.det⁻¹

theorem inv_mul (A : Mat3 K) (h : A.det ≠ 0) : A.inverse.mul A = one := by
  rw [inverse, scale_mul, adj_mul, scale_scale, Field.inv_mul_cancel h, scale_one]
theorem mul_inv (A : Mat3 K) (h : A.det ≠ 0) : A.mul A.inverse = one := by
  rw [inverse, mul_scale, mul_adj, scale_scale, Field.inv_mul_cancel h, scale_one]

theorem left_cancel (A : Mat3 K) (h : A.det ≠ 0) {B C : Mat3 K} (he : A.mul B = A.mul C) :
    B = C := by
  have hx := congrArg (A.inverse.mul ·) he
  rw [← mul_assoc, ← mul_assoc, inv_mul A h, one_mul, one_mul] at hx
  exact hx

theorem right_cancel (A : Mat3 K) (h : A.det ≠ 0) {B C : Mat3 K} (he : B.mul A = C.mul A) :
    B = C := by
  have hx := congrArg (·.mul A.inverse) he
  rw [mul_assoc, mul_assoc, mul_inv A h, mul_one, mul_one] at hx
  exact hx

theorem apply_mul (A B : Mat3 K) (v : Vec3 K) : (A.mul B).apply v = A.apply (B.apply v) := by
  simp only [apply,mul]; congr 1 <;> grind
@[simp] theorem apply_one (v : Vec3 K) : (one : Mat3 K).apply v = v := by
  cases v; simp [one,apply]; congr 1 <;> grind
@[simp] theorem apply_zero_vec (A : Mat3 K) : A.apply Vec3.zero = Vec3.zero := by
  simp [apply,Vec3.zero, Semiring.mul_zero, Semiring.add_zero]
theorem col0_mul (A B : Mat3 K) : (A.mul B).col0 = A.apply B.col0 := rfl
theorem col1_mul (A B : Mat3 K) : (A.mul B).col1 = A.apply B.col1 := rfl
theorem col2_mul (A B : Mat3 K) : (A.mul B).col2 = A.apply B.col2 := rfl

def trace (A : Mat3 K) : K := A.a00 + A.a11 + A.a22
def second (A : Mat3 K) : K :=
  (A.a00*A.a11 - A.a01*A.a10) + (A.a00*A.a22 - A.a02*A.a20) + (A.a11*A.a22 - A.a12*A.a21)
def dual (A : Mat3 K) : Mat3 K := A.cof.scale A.det⁻¹

theorem charPoly_formula (A : Mat3 K) (t : K) :
    (((one : Mat3 K).scale t).sub A).det =
      t*t*t - A.trace*(t*t) + A.second*t - A.det := by
  simp only [det,one,scale,sub,trace,second]; grind
theorem trace_conj (σ : CoefficientInvolution K) (A : Mat3 K) :
    (conj σ A).trace = σ.apply A.trace := by simp [trace, conj, σ.add]
theorem second_conj (σ : CoefficientInvolution K) (A : Mat3 K) :
    (conj σ A).second = σ.apply A.second := by simp [second,conj,σ.add,σ.sub,σ.mul]
theorem trace_dual (A : Mat3 K) : A.dual.trace = A.det⁻¹*A.second := by
  simp only [dual,trace,scale,cof,second]; grind
theorem second_dual (A : Mat3 K) (ha : A.det ≠ 0) : A.dual.second = A.det⁻¹*A.trace := by
  have h (M : Mat3 K) (a : K) : (M.scale a).second = a*a*M.second := by
    simp only [second,scale]; grind
  have hc : A.cof.second = A.det * A.trace := by simp only [second,cof,det,trace]; grind
  rw [dual, h, hc]
  rw [← Semiring.mul_assoc (A.det⁻¹*A.det⁻¹), Semiring.mul_assoc A.det⁻¹ A.det⁻¹ A.det,
    Field.inv_mul_cancel ha, Semiring.mul_one]
theorem det_dual (A : Mat3 K) (ha : A.det ≠ 0) : A.dual.det = A.det⁻¹ := by
  rw [dual,det_scale,det_cof, ← Semiring.mul_assoc (A.det⁻¹*A.det⁻¹*A.det⁻¹),
    Semiring.mul_assoc (A.det⁻¹*A.det⁻¹) A.det⁻¹ A.det, Field.inv_mul_cancel ha,
    Semiring.mul_one, Semiring.mul_assoc A.det⁻¹ A.det⁻¹ A.det, Field.inv_mul_cancel ha, Semiring.mul_one]

end Mat3
end U3Galois.UnitaryDescent
