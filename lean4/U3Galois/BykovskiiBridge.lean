import U3Galois.GlobalHecke

/-! The integral apartment presentation, its twisted quotient on a
transversal, and the comparison with building coinvariants. -/
namespace U3Galois.Bykovskii
open Lean.Grind Building HeckeCosets GlobalHecke
noncomputable section

abbrev Frame := {A : Mat3Z // A.det = 1}

def Frame.mul (A B : Frame) : Frame :=
  ⟨A.val.mul B.val, by rw [Mat3Z.det_mul, A.property, B.property]; decide⟩

def Frame.act {N : Int} (g : LevelMatrix N) (hg : g.IsGamma) (A : Frame) : Frame :=
  Frame.mul ⟨g.val, hg⟩ A

def rotation : Frame := ⟨symbolRotation, by decide⟩

/-- The six permutations in the order used in the certificate generator. -/
def permutationSwaps (i : Fin 6) : List AdjacentSwap :=
  match i.val with
  | 0 => []
  | 1 => [.lastPair]
  | 2 => [.firstPair]
  | 3 => [.firstPair, .lastPair]
  | 4 => [.lastPair, .firstPair]
  | _ => [.firstPair, .lastPair, .firstPair]

def colSign (negative : Bool) : Int := if negative then -1 else 1

def signedMatrix (i : Fin 6) (a b c : Bool) : Mat3Z :=
  (swapProduct (permutationSwaps i)).mul (Mat3Z.diag (colSign a) (colSign b) (colSign c))

/-- The determinant-one signed permutations, indexed by a permutation and
three column signs. -/
structure SignedPermutation where
  permutation : Fin 6
  negative0 : Bool
  negative1 : Bool
  negative2 : Bool
  determinant : (signedMatrix permutation negative0 negative1 negative2).det = 1

def SignedPermutation.swaps (w : SignedPermutation) : List AdjacentSwap := permutationSwaps w.permutation

def SignedPermutation.frame (w : SignedPermutation) : Frame :=
  ⟨_, w.determinant⟩

abbrev SignedPermutation.sign {K : Type} [CommRing K] (w : SignedPermutation) : K :=
  swapSign w.swaps

class SpaceLaws (K V : Type) [CommRing K] [AddCommMonoid V] [SMul K V] : Prop where
  scale_zero : ∀ a : K, a • (0 : V) = 0
  zero_scale : ∀ v : V, (0 : K) • v = 0
  one_scale : ∀ v : V, (1 : K) • v = v
  mul_scale : ∀ (a b : K) (v : V), (a*b) • v = a • (b • v)
  add_scale : ∀ (a b : K) (v : V), (a+b) • v = a • v + b • v
  scale_add : ∀ (a : K) (v w : V), a • (v+w) = a • v + a • w

variable {K : Type} [CommRing K]

structure Linear (K V W : Type) [CommRing K] [AddCommMonoid V] [SMul K V]
    [AddCommMonoid W] [SMul K W] where
  apply : V → W
  zero : apply 0 = 0
  add : ∀ v w, apply (v+w) = apply v + apply w
  scale : ∀ (a : K) v, apply (a • v) = a • apply v

namespace Linear
variable {V W X : Type} [AddCommMonoid V] [SMul K V] [AddCommMonoid W] [SMul K W]
  [AddCommMonoid X] [SMul K X]

def comp (g : Linear K W X) (f : Linear K V W) : Linear K V X where
  apply v := g.apply (f.apply v)
  zero := by rw [f.zero, g.zero]
  add v w := by rw [f.add, g.add]
  scale a v := by rw [f.scale, g.scale]

def id : Linear K V V := ⟨fun v => v, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def scaleMap [SpaceLaws K V] (a : K) : Linear K V V where
  apply v := a • v
  zero := SpaceLaws.scale_zero a
  add := SpaceLaws.scale_add a
  scale b v := by rw [← SpaceLaws.mul_scale, CommSemiring.mul_comm, SpaceLaws.mul_scale]

end Linear

instance : SpaceLaws K (Steinberg K) where
  scale_zero := Steinberg.scale_zero
  zero_scale _ := Steinberg.ext fun _ _ => Semiring.zero_mul _
  one_scale := Steinberg.scale_one
  mul_scale := Steinberg.scale_mul
  add_scale _ _ _ := Steinberg.ext fun _ _ => Semiring.right_distrib _ _ _
  scale_add := Steinberg.scale_add

variable {N : Int} {C : Character N K}

instance : SpaceLaws K (Coinvariants C) where
  scale_zero := Coinvariants.scale_zero
  zero_scale v := by
    induction v using Quot.inductionOn with
    | _ x => exact congrArg Coinvariants.ofCycle (SpaceLaws.zero_scale x)
  one_scale := Coinvariants.scale_one
  mul_scale := Coinvariants.scale_mul
  add_scale a b v := by
    induction v using Quot.inductionOn with
    | _ x => exact congrArg Coinvariants.ofCycle (SpaceLaws.add_scale a b x)
  scale_add := Coinvariants.scale_add

def ofCycle : Linear K (Steinberg K) (Coinvariants C) :=
  ⟨Coinvariants.ofCycle, rfl, Coinvariants.of_add, Coinvariants.of_scale⟩

def push (g : Mat3Z) : Linear K (Steinberg K) (Steinberg K) :=
  ⟨Steinberg.matrixPush g, Steinberg.matrixPush_zero g, Steinberg.matrixPush_add g,
    Steinberg.matrixPush_scale g⟩

/-- The two families of integral relations, in determinant-one frames. -/
structure IntegralRelations {V : Type} [AddCommMonoid V] [SMul K V] (f : Frame → V) : Prop where
  signed : ∀ (A : Frame) (w : SignedPermutation), f (A.mul w.frame) = (w.sign : K) • f A
  three : ∀ A, f A + (f (A.mul rotation) + f ((A.mul rotation).mul rotation)) = 0

/-- The coefficient-wise universal property of the Bykovskii presentation
of the building's Steinberg module (Church–Putman, Theorem B). -/
structure Presentation (K : Type) [CommRing K] : Prop where
  extend : ∀ {V : Type} [AddCommMonoid V] [SMul K V] [SpaceLaws K V]
    (f : Frame → V), IntegralRelations (K := K) f →
      ∃ F : Linear K (Steinberg K) V, ∀ A, F.apply (modularSymbol A.val) = f A
  ext : ∀ {V : Type} [AddCommMonoid V] [SMul K V] [SpaceLaws K V]
    (F G : Linear K (Steinberg K) V),
      (∀ A : Frame, F.apply (modularSymbol A.val) = G.apply (modularSymbol A.val)) → F = G

theorem integral_symbol_relations : IntegralRelations (K := K)
    (fun A => modularSymbol (K := K) A.val) where
  signed A w := by
    have hn (s : Bool) : colSign s ≠ 0 := by cases s <;> decide
    change modularSymbol (K := K) (A.val.mul (signedMatrix w.permutation w.negative0 w.negative1 w.negative2)) = _
    unfold signedMatrix
    rw [← Mat3Z.mul_assoc]
    exact modularSymbol_signed_permutation (K := K) A.val w.swaps _ _ _
      (hn _) (hn _) (hn _)
  three A := by
    change modularSymbol (K := K) A.val + (modularSymbol (A.val.mul symbolRotation) +
      modularSymbol ((A.val.mul symbolRotation).mul symbolRotation)) = 0
    rw [← AddCommMonoid.add_assoc, Mat3Z.mul_assoc]
    exact modularSymbol_three_term (K := K) A.val

/-- A transversal for the left action of Γ₀(N) on integral frames. -/
structure Transversal (N : Int) (I : Type) where
  lift : I → Frame
  index : Frame → I
  gamma : Frame → LevelMatrix N
  gamma_mem : ∀ A, (gamma A).IsGamma
  factor : ∀ A, (gamma A).val.mul (lift (index A)).val = A.val
  index_lift : ∀ i, index (lift i) = i
  index_act : ∀ (g : LevelMatrix N) (hg : g.IsGamma) (A : Frame), index (A.act g hg) = index A

variable {I : Type} (C : Character N K) (S : Transversal N I)

def weight (A : Frame) : K := C.value (S.gamma A).val.a22

private theorem gamma_factor_act (A : Frame) (g : LevelMatrix N) (hg : g.IsGamma) :
    S.gamma (A.act g hg) = g.mul (S.gamma A) := by
  apply Subtype.ext
  let B := (S.lift (S.index A)).val
  have hB : B.det = 1 := (S.lift (S.index A)).property
  have h : (S.gamma (A.act g hg)).val.mul B = (g.mul (S.gamma A)).val.mul B := by
    calc
      _ = (S.gamma (A.act g hg)).val.mul (S.lift (S.index (A.act g hg))).val := by rw [S.index_act]
      _ = (A.act g hg).val := S.factor _
      _ = (g.val.mul (S.gamma A).val).mul B := by
        rw [Mat3Z.mul_assoc, show B = (S.lift (S.index A)).val from rfl, S.factor]
        rfl
  have h' := congrArg (fun M => M.mul B.cof.transpose) h
  simpa only [Mat3Z.mul_assoc, Mat3Z.mul_adj, hB, Mat3Z.one_smul, Mat3Z.mul_id] using h'

theorem weight_act (A : Frame) (g : LevelMatrix N) (hg : g.IsGamma) :
    weight C S (A.act g hg) = C.value g.val.a22 * weight C S A := by
  unfold weight
  rw [gamma_factor_act, C.congr (g.same_lower_right_mod (S.gamma A)), C.mul]

theorem weight_lift (i : I) : weight C S (S.lift i) = 1 := by
  have h := S.factor (S.lift i)
  rw [S.index_lift] at h
  let B := (S.lift i).val
  have hB : B.det = 1 := (S.lift i).property
  have h' := congrArg (fun M => M.mul B.cof.transpose) h
  change ((S.gamma (S.lift i)).val.mul B).mul B.cof.transpose = B.mul B.cof.transpose at h'
  rw [Mat3Z.mul_assoc, Mat3Z.mul_adj, hB, Mat3Z.one_smul, Mat3Z.mul_id] at h'
  unfold weight
  rw [h']
  exact C.one

inductive Term (K I : Type) where
  | zero
  | gen (i : I)
  | add (x y : Term K I)
  | scale (a : K) (x : Term K I)

def normal (A : Frame) : Term K I := .scale (weight C S A) (.gen (S.index A))

/-- The module congruence generated by the two reduced integral relations. -/
inductive Relations : Term K I → Term K I → Prop
  | signed (i : I) (w : SignedPermutation) :
      Relations (normal C S ((S.lift i).mul w.frame)) (.scale w.sign (.gen i))
  | three (i : I) :
      Relations (.add (.gen i) (.add (normal C S ((S.lift i).mul rotation))
        (normal C S (((S.lift i).mul rotation).mul rotation)))) .zero
  | refl (x) : Relations x x
  | symm {x y} : Relations x y → Relations y x
  | trans {x y z} : Relations x y → Relations y z → Relations x z
  | add {x y u v} : Relations x y → Relations u v → Relations (.add x u) (.add y v)
  | scale (a) {x y} : Relations x y → Relations (.scale a x) (.scale a y)
  | add_zero (x) : Relations (.add x .zero) x
  | add_comm (x y) : Relations (.add x y) (.add y x)
  | add_assoc (x y z) : Relations (.add (.add x y) z) (.add x (.add y z))
  | scale_zero (a) : Relations (.scale a .zero) .zero
  | zero_scale (x) : Relations (.scale 0 x) .zero
  | one_scale (x) : Relations (.scale 1 x) x
  | mul_scale (a b x) : Relations (.scale (a*b) x) (.scale a (.scale b x))
  | add_scale (a b x) : Relations (.scale (a+b) x) (.add (.scale a x) (.scale b x))
  | scale_add (a x y) : Relations (.scale a (.add x y)) (.add (.scale a x) (.scale a y))

abbrev FiniteModule := Quot (Relations C S)

namespace FiniteModule

def ofTerm (x : Term K I) : FiniteModule C S := Quot.mk _ x

def gen (i : I) : FiniteModule C S := ofTerm C S (.gen i)

instance : AddCommMonoid (FiniteModule C S) where
  zero := ofTerm C S .zero
  add x y := Quot.lift (fun u => Quot.lift (fun v => ofTerm C S (.add u v))
    (fun _ _ h => Quot.sound (Relations.add (.refl u) h)) y)
    (fun _ _ h => Quot.inductionOn y (fun w => Quot.sound (Relations.add h (.refl w)))) x
  add_zero x := Quot.inductionOn x (fun t => Quot.sound (Relations.add_zero t))
  add_comm x y := Quot.inductionOn x (fun t => Quot.inductionOn y (fun u => Quot.sound (Relations.add_comm t u)))
  add_assoc x y z := Quot.inductionOn x (fun t => Quot.inductionOn y (fun u =>
    Quot.inductionOn z (fun v => Quot.sound (Relations.add_assoc t u v))))

instance : SMul K (FiniteModule C S) :=
  ⟨fun a => Quot.lift (fun x => ofTerm C S (.scale a x)) (fun _ _ h => Quot.sound (Relations.scale a h))⟩

instance : SpaceLaws K (FiniteModule C S) where
  scale_zero a := Quot.sound (Relations.scale_zero a)
  zero_scale x := Quot.inductionOn x (fun t => Quot.sound (Relations.zero_scale t))
  one_scale x := Quot.inductionOn x (fun t => Quot.sound (Relations.one_scale t))
  mul_scale a b x := Quot.inductionOn x (fun t => Quot.sound (Relations.mul_scale a b t))
  add_scale a b x := Quot.inductionOn x (fun t => Quot.sound (Relations.add_scale a b t))
  scale_add a x y := Quot.inductionOn x (fun t => Quot.inductionOn y
    (fun u => Quot.sound (Relations.scale_add a t u)))

def reduced (A : Frame) : FiniteModule C S := ofTerm C S (normal C S A)

theorem reduced_lift (i : I) : reduced C S (S.lift i) = gen C S i := by
  change weight C S (S.lift i) • gen C S (S.index (S.lift i)) = _
  rw [S.index_lift, weight_lift, SpaceLaws.one_scale]

theorem reduced_act (A : Frame) (g : LevelMatrix N) (hg : g.IsGamma) :
    reduced C S (A.act g hg) = C.value g.val.a22 • reduced C S A := by
  change weight C S (A.act g hg) • gen C S (S.index (A.act g hg)) =
    C.value g.val.a22 • (weight C S A • gen C S (S.index A))
  rw [S.index_act, weight_act, SpaceLaws.mul_scale]

structure FiniteRelations {V : Type} [AddCommMonoid V] [SMul K V] (f : I → V) : Prop where
  signed : ∀ (i : I) (w : SignedPermutation), weight C S ((S.lift i).mul w.frame) • f (S.index ((S.lift i).mul w.frame)) =
    (w.sign : K) • f i
  three : ∀ i, f i + (weight C S ((S.lift i).mul rotation) • f (S.index ((S.lift i).mul rotation)) +
    weight C S (((S.lift i).mul rotation).mul rotation) • f (S.index (((S.lift i).mul rotation).mul rotation))) = 0

variable {V : Type} [AddCommMonoid V] [SMul K V] [SpaceLaws K V]

def evaluate (f : I → V) : Term K I → V
  | .zero => 0
  | .gen i => f i
  | .add u v => evaluate f u + evaluate f v
  | .scale a u => a • evaluate f u

private theorem evaluate_respects (f : I → V) (hf : FiniteRelations C S f)
    {x y : Term K I} (h : Relations C S x y) : evaluate f x = evaluate f y := by
  induction h with
  | signed i w => exact hf.signed i w
  | three i => exact hf.three i
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ iu iv => exact iu.trans iv
  | add _ _ iu iv => exact (congrArg (· + _) iu).trans (congrArg (_ + ·) iv)
  | scale a _ ih => exact congrArg (a • ·) ih
  | add_zero => exact AddCommMonoid.add_zero _
  | add_comm => exact AddCommMonoid.add_comm _ _
  | add_assoc => exact AddCommMonoid.add_assoc _ _ _
  | scale_zero => exact SpaceLaws.scale_zero _
  | zero_scale => exact SpaceLaws.zero_scale _
  | one_scale => exact SpaceLaws.one_scale _
  | mul_scale => exact SpaceLaws.mul_scale _ _ _
  | add_scale => exact SpaceLaws.add_scale _ _ _
  | scale_add => exact SpaceLaws.scale_add _ _ _

def lift (f : I → V) (hf : FiniteRelations C S f) : Linear K (FiniteModule C S) V where
  apply := Quot.lift (evaluate f) (fun _ _ h => evaluate_respects C S f hf h)
  zero := rfl
  add x y := Quot.inductionOn x (fun _ => Quot.inductionOn y (fun _ => rfl))
  scale _ x := Quot.inductionOn x (fun _ => rfl)

omit [SpaceLaws K V] in
theorem ext_on_generators (F G : Linear K (FiniteModule C S) V)
    (h : ∀ i, F.apply (gen C S i) = G.apply (gen C S i)) (v : FiniteModule C S) :
    F.apply v = G.apply v := by
  induction v using Quot.inductionOn with
  | _ t =>
    induction t with
    | zero => exact F.zero.trans G.zero.symm
    | gen i => exact h i
    | add x y hx hy =>
      change F.apply (ofTerm C S x) = G.apply (ofTerm C S x) at hx
      change F.apply (ofTerm C S y) = G.apply (ofTerm C S y) at hy
      change F.apply (ofTerm C S x + ofTerm C S y) = G.apply (ofTerm C S x + ofTerm C S y)
      rw [F.add, G.add, hx, hy]
    | scale a x hx =>
      change F.apply (ofTerm C S x) = G.apply (ofTerm C S x) at hx
      change F.apply (a • ofTerm C S x) = G.apply (a • ofTerm C S x)
      rw [F.scale, G.scale, hx]

end FiniteModule
open FiniteModule

def geometric (A : Frame) : Coinvariants C := Coinvariants.ofCycle (modularSymbol A.val)

theorem geometric_normal (A : Frame) :
    geometric C A = weight C S A • geometric C (S.lift (S.index A)) := by
  unfold geometric
  rw [← S.factor A, modularSymbol_mul]
  exact Coinvariants.gamma_eq _ (S.gamma_mem A) _

private theorem geometric_relations : FiniteRelations C S (fun i => geometric C (S.lift i)) where
  signed i w := by
    rw [← geometric_normal]
    exact congrArg Coinvariants.ofCycle ((integral_symbol_relations (K := K)).signed (S.lift i) w)
  three i := by
    rw [← geometric_normal, ← geometric_normal]
    exact congrArg Coinvariants.ofCycle ((integral_symbol_relations (K := K)).three (S.lift i))

def toGeometry : Linear K (FiniteModule C S) (Coinvariants C) :=
  FiniteModule.lift C S (fun i => geometric C (S.lift i)) (geometric_relations C S)

theorem toGeometry_reduced (A : Frame) : (toGeometry C S).apply (reduced C S A) = geometric C A :=
  (geometric_normal C S A).symm

private theorem factor_frame (A : Frame) :
    (S.lift (S.index A)).act (S.gamma A) (S.gamma_mem A) = A := Subtype.ext (S.factor A)

private theorem act_mul (g : LevelMatrix N) (hg : g.IsGamma) (A B : Frame) :
    (A.act g hg).mul B = (A.mul B).act g hg := Subtype.ext (Mat3Z.mul_assoc _ _ _)

private theorem reduced_relations : IntegralRelations (K := K) (reduced C S) where
  signed A w := by
    let g := S.gamma A
    let i := S.index A
    have hg := S.gamma_mem A
    have h := factor_frame S A
    change (S.lift i).act g hg = A at h
    rw [← h, act_mul, reduced_act, reduced_act, reduced_lift, ← SpaceLaws.mul_scale,
      CommSemiring.mul_comm (w.sign : K), SpaceLaws.mul_scale]
    exact congrArg (C.value g.val.a22 • ·) (Quot.sound (Relations.signed i w))
  three A := by
    let g := S.gamma A
    let i := S.index A
    have hg := S.gamma_mem A
    have h := factor_frame S A
    change (S.lift i).act g hg = A at h
    rw [← h, act_mul, act_mul, reduced_act, reduced_act, reduced_act, reduced_lift,
      ← SpaceLaws.scale_add, ← SpaceLaws.scale_add]
    exact (congrArg (C.value g.val.a22 • ·) (Quot.sound (Relations.three i))).trans
      (SpaceLaws.scale_zero _)

def inverseOnCycles (B : Presentation K) : Linear K (Steinberg K) (FiniteModule C S) :=
  Classical.choose (B.extend _ (reduced_relations C S))

theorem inverseOnCycles_symbol (B : Presentation K) (A : Frame) :
    (inverseOnCycles C S B).apply (modularSymbol A.val) = reduced C S A :=
  Classical.choose_spec (B.extend _ (reduced_relations C S)) A

private theorem inverse_gamma (B : Presentation K) (g : LevelMatrix N) (hg : g.IsGamma)
    (x : Steinberg K) :
    (inverseOnCycles C S B).apply (Steinberg.matrixPush g.val x) =
      (inverseOnCycles C S B).apply (C.value g.val.a22 • x) := by
  let F := inverseOnCycles C S B
  have he : F.comp (push g.val) = F.comp (Linear.scaleMap (C.value g.val.a22)) := by
    apply B.ext
    intro A
    change F.apply (Steinberg.matrixPush g.val (modularSymbol A.val)) =
      F.apply (C.value g.val.a22 • modularSymbol A.val)
    rw [F.scale, ← modularSymbol_mul]
    change F.apply (modularSymbol (A.act g hg).val) = _
    simp only [F, inverseOnCycles_symbol, reduced_act]
  exact congrArg (fun f => f.apply x) he

private theorem inverse_respects (B : Presentation K) {x y : Steinberg K}
    (h : CoinvRelation C x y) : (inverseOnCycles C S B).apply x = (inverseOnCycles C S B).apply y := by
  induction h with
  | gamma g hg x => exact inverse_gamma C S B g hg x
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ iu iv => exact iu.trans iv
  | add _ _ iu iv => rw [(inverseOnCycles C S B).add, (inverseOnCycles C S B).add, iu, iv]
  | scale a _ ih => rw [(inverseOnCycles C S B).scale, (inverseOnCycles C S B).scale, ih]

def fromGeometry (B : Presentation K) : Linear K (Coinvariants C) (FiniteModule C S) where
  apply := Quot.lift (inverseOnCycles C S B).apply (fun _ _ h => inverse_respects C S B h)
  zero := (inverseOnCycles C S B).zero
  add x y := by
    induction x using Quot.inductionOn with
    | _ u =>
      induction y using Quot.inductionOn with
      | _ v => exact (inverseOnCycles C S B).add u v
  scale a x := by
    induction x using Quot.inductionOn with
    | _ u => exact (inverseOnCycles C S B).scale a u

theorem fromGeometry_symbol (B : Presentation K) (A : Frame) :
    (fromGeometry C S B).apply (geometric C A) = reduced C S A := inverseOnCycles_symbol C S B A

theorem finite_presentation (B : Presentation K) :
    Function.LeftInverse (fromGeometry C S B).apply (toGeometry C S).apply ∧
    Function.RightInverse (fromGeometry C S B).apply (toGeometry C S).apply := by
  constructor
  · exact ext_on_generators C S ((fromGeometry C S B).comp (toGeometry C S)) Linear.id
      (fun i => (fromGeometry_symbol C S B (S.lift i)).trans (reduced_lift C S i))
  · intro v
    let F := (toGeometry C S).comp (inverseOnCycles C S B)
    have h : F = (ofCycle (C := C)) := by
      apply B.ext
      intro A
      change (toGeometry C S).apply ((inverseOnCycles C S B).apply (modularSymbol A.val)) = geometric C A
      rw [inverseOnCycles_symbol, toGeometry_reduced]
    induction v using Quot.inductionOn with
    | _ x => exact congrArg (fun f => f.apply x) h

#print axioms finite_presentation

end
end U3Galois.Bykovskii
