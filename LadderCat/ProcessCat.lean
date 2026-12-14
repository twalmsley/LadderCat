import LadderCat.Algebra
import LadderCat.Process
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# The process side as algebra and as a monoidal category

1. **Bill of parts as an operad algebra.** `bomAlg` interprets the wiring generators in the
   multiset monoid (`par` is `+`; `connect`, `swap`, `rot` change nothing). `Asm.bom` is its
   fold, and `totalLen` is a homomorphism `bomAlg → lenAlg`.

2. **Process as a (symmetric-style) monoidal preorder.** `Res` is the type of stock with the
   reachability preorder (`s ≤ t` iff some plan turns `s` into `t`). This is exactly a
   *resource theory* in the sense of Coecke–Fritz–Spekkens: a monoidal preorder whose
   tensor is stock union. Mathlib's `MonoidalCategory` structure is provided, with no copying
   or deleting (the tensor is not cartesian).

3. **Conservation as a monoidal functor.** Total length is a monoidal functor from `Res` to
   the discrete monoidal category on `(ℕ, +)`.
-/

namespace LadderCat

open CategoryTheory MonoidalCategory

/-! ## 1. Bill of parts and total length as algebras -/

/-- Specs/designs as an algebra (the relational algebra of `Behaviour`). -/
def specAlg (A : Assign) : WAlg where
  Carrier := Spec
  leaf := A
  par := Spec.par
  connect _ := Spec.connect
  swap := Spec.swap
  rot := Spec.rot

theorem Asm.eval_eq_fold (A : Assign) {i : Iface} (t : Asm i) :
    t.eval A = t.fold (specAlg A) := by
  induction t with
  | leaf c => rfl
  | par s t ihs iht => simp only [Asm.eval, Asm.fold, ihs, iht]; rfl
  | connect h s ih => simp only [Asm.eval, Asm.fold, ih]; rfl
  | swap s ih => simp only [Asm.eval, Asm.fold, ih]; rfl
  | rot s ih => simp only [Asm.eval, Asm.fold, ih]; rfl

/-- Bills of parts: the multiset-monoid algebra. -/
def bomAlg : WAlg where
  Carrier _ := Stock
  leaf := Comp.bom
  par s t := s + t
  connect _ s := s
  swap s := s
  rot s := s

theorem Asm.bom_eq_fold {i : Iface} (t : Asm i) : t.bom = t.fold bomAlg := by
  induction t with
  | leaf c => rfl
  | par s t ihs iht => simp only [Asm.bom, Asm.fold, ihs, iht]; rfl
  | connect h s ih => exact ih
  | swap s ih => exact ih
  | rot s ih => exact ih

/-- Total length: the additive-monoid algebra. -/
def lenAlg : WAlg where
  Carrier _ := ℕ
  leaf c := (Comp.bom c).totalLen
  par s t := s + t
  connect _ s := s
  swap s := s
  rot s := s

theorem Stock.totalLen_add (s t : Stock) : (s + t).totalLen = s.totalLen + t.totalLen := by
  simp [Stock.totalLen]

/-- Total length is a homomorphism of wiring algebras `bomAlg → lenAlg`. -/
def totalLenHom : WAlg.Hom bomAlg lenAlg where
  map _ s := s.totalLen
  map_leaf _ := rfl
  map_par s t := Stock.totalLen_add s t
  map_connect _ _ := rfl
  map_swap _ := rfl
  map_rot _ := rfl

/-- Hence the total length of a bill of parts is the fold of the leaf lengths. -/
theorem Asm.totalLen_bom {i : Iface} (t : Asm i) : t.bom.totalLen = t.fold lenAlg := by
  rw [Asm.bom_eq_fold]; exact totalLenHom.map_fold t

/-! ## 2. Stock as a monoidal preorder (a resource theory) -/

theorem Step.add_right {s t : Stock} (c : Stock) (h : Step s t) : Step (s + c) (t + c) := by
  cases h with
  | cut rest hc hs ht =>
    refine .cut (rest + c) hc ?_ ?_
    · subst hs; simp [Multiset.cons_add]
    · subst ht; simp [Multiset.cons_add]

theorem Plan.add_right {s t : Stock} (c : Stock) (h : Plan s t) : Plan (s + c) (t + c) :=
  Relation.ReflTransGen.lift (p := Step) (· + c) (fun _ _ hst => Step.add_right c hst) _ _ h

theorem Plan.add_left {s t : Stock} (c : Stock) (h : Plan s t) : Plan (c + s) (c + t) := by
  simpa only [add_comm c] using Plan.add_right c h

/-- Stock, with reachability as the order. A synonym so the instances do not clash with
`Multiset`'s own sub-multiset order. -/
def Res : Type := Stock

instance : AddCommMonoid Res := inferInstanceAs (AddCommMonoid Stock)

instance : Preorder Res where
  le s t := Plan (show Stock from s) (show Stock from t)
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

theorem Res.le_iff {s t : Res} : s ≤ t ↔ Plan (show Stock from s) (show Stock from t) := Iff.rfl

instance : MonoidalCategory Res where
  tensorObj X Y := X + Y
  tensorUnit := 0
  whiskerLeft X _ _ f := homOfLE (Plan.add_left (show Stock from X) (leOfHom f))
  whiskerRight f X := homOfLE (Plan.add_right (show Stock from X) (leOfHom f))
  associator X Y Z := eqToIso (add_assoc X Y Z)
  leftUnitor X := eqToIso (zero_add X)
  rightUnitor X := eqToIso (add_zero X)

/-- Process steps are morphisms of the monoidal preorder. -/
def Res.ofPlan {s t : Stock} (h : Plan s t) : (show Res from s) ⟶ (show Res from t) :=
  homOfLE h

/-- Tensor of two plans: run them side by side. -/
theorem Plan.add {s t s' t' : Stock} (h : Plan s t) (h' : Plan s' t') :
    Plan (s + s') (t + t') :=
  Relation.ReflTransGen.trans (Plan.add_right s' h) (Plan.add_left t h')

/-! ## 3. Conservation of length as a monoidal functor -/

/-- Total length of a stock, as an object of the discrete monoidal category on `(ℕ, +)`
(written multiplicatively so Mathlib's `Discrete.monoidal` applies). -/
def lenFunctor : Res ⥤ Discrete (Multiplicative ℕ) where
  obj s := Discrete.mk (Multiplicative.ofAdd (show Stock from s).totalLen)
  map {s t} f := Discrete.eqToHom (by rw [plan_conserves (leOfHom f)])

/-- Length is a *monoidal* functor: it sends tensor (stock union) to addition and the empty
stock to 0, and (being a functor) it sends every plan to an identity, which is exactly the
statement that plans conserve length. -/
instance : lenFunctor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Discrete.eqToIso (by simp [lenFunctor, Stock.totalLen]; rfl)
      μIso := fun X Y => Discrete.eqToIso (by
        show Multiplicative.ofAdd (Stock.totalLen X) * Multiplicative.ofAdd (Stock.totalLen Y) =
          Multiplicative.ofAdd (Stock.totalLen ((X : Stock) + (Y : Stock)))
        exact (congrArg Multiplicative.ofAdd (Stock.totalLen_add X Y)).symm) }

/-- A plan between two stocks forces equal total length (functoriality of `lenFunctor`). -/
theorem Res.len_eq {s t : Res} (f : s ⟶ t) :
    (lenFunctor.obj s).as = (lenFunctor.obj t).as :=
  Discrete.eq_of_hom (lenFunctor.map f)

/-! ## 4. The half-ladder plan as a morphism -/

/-- What is left over after cutting a half-ladder's parts from `rawStock`. -/
def waste : Stock := {.offcut 50, .offcut 1200}

theorem finalStock_eq : finalStock = Asm.halfIn.bom + waste := by decide

/-- In the monoidal category: raw stock converts to (bill of parts ⊗ waste). -/
theorem half_plan_morphism :
    Nonempty ((show Res from rawStock) ⟶ (show Res from Asm.halfIn.bom) ⊗ (show Res from waste)) :=
  ⟨homOfLE (show Plan rawStock (Asm.halfIn.bom + waste) from finalStock_eq ▸ plan_for_half)⟩

/-- Length accounting for free from conservation: raw stock = parts + waste. -/
theorem half_length_balance :
    rawStock.totalLen = Asm.halfIn.bom.totalLen + waste.totalLen := by
  rw [← Stock.totalLen_add, ← finalStock_eq]
  exact plan_conserves plan_for_half

end LadderCat
