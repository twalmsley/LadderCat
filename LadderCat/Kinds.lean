import Mathlib.CategoryTheory.Category.Preorder

/-!
# Kinds: the type hierarchy as a thin category

`ProductKind` is the *type level* (classes of thing). `IsA` is the subtype order.
A `Preorder` is a thin category, so Mathlib gives us `CategoryTheory.Category ProductKind`
for free: there is a morphism `a ⟶ b` exactly when `a` is a subtype of `b`.

The convertible ladder is a subtype of both `StepLadder` and `ExtensionLadder`
(multiple inheritance), which is why this is a poset and not a tree.
-/

namespace LadderCat

inductive ProductKind
  | artefact
  | ladder
  | stepLadder
  | extensionLadder
  | convertibleLadder
  | component
  | rail
  | rung
  | halfLadder
  deriving DecidableEq, Repr

namespace ProductKind

/-- Immediate supertype edges; `IsA` is their reflexive-transitive closure. -/
def parent : ProductKind → ProductKind → Bool
  | ladder, artefact => true
  | stepLadder, ladder => true
  | extensionLadder, ladder => true
  | convertibleLadder, stepLadder => true
  | convertibleLadder, extensionLadder => true
  | component, artefact => true
  | rail, component => true
  | rung, component => true
  | halfLadder, component => true
  | _, _ => false

def all : List ProductKind :=
  [artefact, ladder, stepLadder, extensionLadder, convertibleLadder, component, rail, rung,
    halfLadder]

/-- Subtype order: reflexive-transitive closure of `parent`. -/
def IsA (a b : ProductKind) : Prop :=
  Relation.ReflTransGen (fun x y => parent x y = true) a b

instance : Preorder ProductKind where
  le := IsA
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

/-- The thin category of kinds is available from Mathlib's preorder instance. -/
example : CategoryTheory.Category ProductKind := inferInstance

/-- A morphism in the thin category: a convertible ladder is a step ladder. -/
example : ProductKind.convertibleLadder ⟶ ProductKind.stepLadder :=
  CategoryTheory.homOfLE
    (Relation.ReflTransGen.single (by decide) : IsA convertibleLadder stepLadder)

/-- ... and, transitively, an artefact. -/
example : ProductKind.convertibleLadder ⟶ ProductKind.artefact :=
  CategoryTheory.homOfLE
    ((Relation.ReflTransGen.single (by decide) :
        IsA convertibleLadder stepLadder).trans
      ((Relation.ReflTransGen.single (by decide) : IsA stepLadder ladder).trans
        (Relation.ReflTransGen.single (by decide) : IsA ladder artefact)))

end ProductKind
end LadderCat
