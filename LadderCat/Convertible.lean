import LadderCat.AsBuilt

/-!
# The convertible ladder: both modes together

A convertible design bundles the slide design (extension mode) and the hinge design
(A-frame mode). Each mode is an assembly over the shared signature; requirements of the two
modes are independent, so a convertible ladder satisfies both exactly when each mode does.
-/

namespace LadderCat

structure ConvertibleDesign where
  slide : SlideDesign
  hinge : HingeDesign

/-- Invented requirement set for the convertible ladder. -/
structure ConvertibleReq where
  minOverlap : ℕ
  minAngle : ℕ
  maxAngle : ℕ

/-- Both mode requirements hold of the fully decomposed assemblies. -/
def ConvertibleDesign.Satisfies (D : ConvertibleDesign) (R : ConvertibleReq) : Prop :=
  LadderCat.Satisfies (Slide.fine D.slide) (Slide.extension.expand Comp.decomp)
      (Slide.req R.minOverlap) ∧
  LadderCat.Satisfies (Hinge.fine D.hinge) (Hinge.aframe.expand Comp.decomp)
      (Hinge.req R.minAngle R.maxAngle)

/-- Both modes are checked by their arithmetic obligations only. -/
theorem ConvertibleDesign.satisfies_of_arith (D : ConvertibleDesign) (R : ConvertibleReq)
    (hs : ∀ k < D.slide.holes, R.minOverlap ≤ D.slide.overlapAt k)
    (hh : ∀ j < D.hinge.detents, Hinge.Ok R.minAngle R.maxAngle (D.hinge.angleAt j)) :
    D.Satisfies R :=
  ⟨Slide.fine_satisfies _ _ hs, Hinge.fine_satisfies _ _ _ hh⟩

def D0 : ConvertibleDesign := ⟨Slide.d0, Hinge.h0⟩
def R0 : ConvertibleReq := ⟨Slide.minOverlap, Hinge.minAngle, Hinge.maxAngle⟩

theorem D0_satisfies : D0.Satisfies R0 :=
  D0.satisfies_of_arith R0 Slide.d0_arith Hinge.h0_arith

end LadderCat
