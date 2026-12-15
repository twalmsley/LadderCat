import LadderCat.AsBuilt

/-!
# The convertible ladder: both modes together

One design, one set of rails, two mode assemblies. A convertible design satisfies the
requirement set when both modes' requirements hold of the fully decomposed assembly. The mode
requirements are independent (the slide arithmetic mentions only the slide design, the hinge
arithmetic only the hinge design), so the bundle is checked by the two arithmetic obligations.
-/

namespace LadderCat

/-- Invented requirement set for the convertible ladder. -/
structure ConvertibleReq where
  minOverlap : ℕ
  minAngle : ℕ
  maxAngle : ℕ
  /-- Longest permitted stowed (fully nested) length, mm. -/
  maxStowed : ℕ
  /-- Largest hinge angle that counts as folded flat, degrees. -/
  maxFold : ℕ
  /-- Capability: the ladder can be extended until some slide overlap is at most this, mm
  (for a ladder of given half length this is a minimum reach). -/
  reachOverlap : ℕ
  /-- Capability: the ladder can be locked at an opening angle in `[workLo, workHi]`, degrees. -/
  workLo : ℕ
  workHi : ℕ

/-- Each mode's open-interface requirement holds of the fully decomposed assembly, under that
mode's configurations. -/
def ConvertibleDesign.Satisfies (D : ConvertibleDesign) (R : ConvertibleReq) : Prop :=
  LadderCat.Satisfies (Conv.fine D .extended) (Asm.halves.expand Comp.decomp)
    (Slide.req R.minOverlap) ∧
  LadderCat.Satisfies (Conv.fine D .aFrame) (Asm.halves.expand Comp.decomp)
    (Hinge.req R.minAngle R.maxAngle)

/-- Both modes are checked by their arithmetic obligations only. -/
theorem ConvertibleDesign.satisfies_of_arith (D : ConvertibleDesign) (R : ConvertibleReq)
    (hs : ∀ k < D.slide.holes, R.minOverlap ≤ D.slide.overlapAt k)
    (hh : ∀ j < D.hinge.detents, Hinge.Ok R.minAngle R.maxAngle (D.hinge.angleAt j)) :
    D.Satisfies R :=
  ⟨Slide.fine_satisfies _ _ hs, Hinge.fine_satisfies _ _ _ hh⟩

def D0 : ConvertibleDesign := ⟨Slide.s0, Hinge.h0⟩
def R0 : ConvertibleReq := ⟨Slide.minOverlap, Hinge.minAngle, Hinge.maxAngle, 2500, Hinge.maxFold, 1000, 28, 34⟩

theorem D0_satisfies : D0.Satisfies R0 :=
  D0.satisfies_of_arith R0 Slide.s0_arith Hinge.h0_arith

/-- The design is non-vacuous in all three modes. -/
theorem D0_realisable :
    Realisable (Conv.fine D0 .extended) (Asm.extensionClosed.expand Comp.decomp) ∧
    Realisable (Conv.fine D0 .aFrame) (Asm.aframeClosed.expand Comp.decomp) ∧
    Realisable (Conv.fine D0 .stowed) (Asm.stowedClosed.expand Comp.decomp) :=
  ⟨Conv.realisable_extension_fine D0 (by decide), Conv.realisable_aframe_fine D0 (by decide),
    Conv.realisable_stowed_fine D0⟩

end LadderCat
