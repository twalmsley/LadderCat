import LadderCat.Slide
import LadderCat.Hinge

/-!
# As-built conformance with worst-case tolerances

Design values carry tolerance intervals. The requirement is checked against the worst corner
of the tolerance box; any measured individual inside the box then satisfies it (the
individual-level instance of the type-level design).
-/

namespace LadderCat

structure Tol where
  lo : ℕ
  hi : ℕ
  deriving Repr

def Tol.Mem (t : Tol) (x : ℕ) : Prop := t.lo ≤ x ∧ x ≤ t.hi

/-- A slide design with tolerance boxes on the dimensions that matter. -/
structure TolSlideDesign where
  halfLen : Tol
  pitch : Tol
  holes : ℕ

/-- A measured individual ladder (serial-number level). -/
structure Measured where
  halfLen : ℕ
  pitch : ℕ

def TolSlideDesign.Conforms (d : TolSlideDesign) (x : Measured) : Prop :=
  d.halfLen.Mem x.halfLen ∧ d.pitch.Mem x.pitch

def Measured.toDesign (d : TolSlideDesign) (x : Measured) : SlideDesign :=
  { halfLen := x.halfLen, pitch := x.pitch, holes := d.holes }

/-- Worst corner: shortest halves, largest pitch, last pin hole. -/
def TolSlideDesign.WorstCaseOK (d : TolSlideDesign) (m : ℕ) : Prop :=
  m + (d.holes - 1) * d.pitch.hi ≤ d.halfLen.lo

theorem overlap_conformant (d : TolSlideDesign) (m : ℕ) (hw : d.WorstCaseOK m)
    (x : Measured) (hc : d.Conforms x) :
    ∀ k < d.holes, m ≤ (x.toDesign d).overlapAt k := by
  intro k hk
  obtain ⟨⟨hL, _⟩, _, hp⟩ := hc
  have h1 : k * x.pitch ≤ (d.holes - 1) * d.pitch.hi :=
    Nat.mul_le_mul (by omega) hp
  unfold TolSlideDesign.WorstCaseOK at hw
  unfold SlideDesign.overlapAt Measured.toDesign
  simp only
  omega

/-- **As-built theorem.** A worst-case-checked design makes every conformant individual
satisfy the requirement. -/
theorem asBuilt_satisfies (d : TolSlideDesign) (m : ℕ) (hw : d.WorstCaseOK m)
    (x : Measured) (hc : d.Conforms x) :
    Satisfies (Slide.behaviour (x.toDesign d)) Slide.extension (Slide.req m) :=
  Slide.design_satisfies _ m (overlap_conformant d m hw x hc)

/-- The same conclusion at the fine level: the fully decomposed as-built assembly (halves
expanded into rails and rungs) satisfies the requirement. -/
theorem asBuilt_fine_satisfies (d : TolSlideDesign) (m : ℕ) (hw : d.WorstCaseOK m)
    (x : Measured) (hc : d.Conforms x) :
    Satisfies (Slide.fine (x.toDesign d)) (Slide.extension.expand Comp.decomp) (Slide.req m) :=
  Slide.fine_satisfies _ m (overlap_conformant d m hw x hc)

/-! ## Slice 2: hinge angle -/

structure TolHingeDesign where
  firstAngle : Tol
  step : Tol
  detents : ℕ

structure MeasuredHinge where
  firstAngle : ℕ
  step : ℕ

def TolHingeDesign.Conforms (d : TolHingeDesign) (x : MeasuredHinge) : Prop :=
  d.firstAngle.Mem x.firstAngle ∧ d.step.Mem x.step

def MeasuredHinge.toDesign (d : TolHingeDesign) (x : MeasuredHinge) : HingeDesign :=
  { firstAngle := x.firstAngle, step := x.step, detents := d.detents }

/-- Worst corners: smallest first angle for the lower bound, largest first angle and step at
the last detent for the upper bound. -/
def TolHingeDesign.WorstCaseOK (d : TolHingeDesign) (lo hi : ℕ) : Prop :=
  lo ≤ d.firstAngle.lo ∧ d.firstAngle.hi + (d.detents - 1) * d.step.hi ≤ hi

theorem angle_conformant (d : TolHingeDesign) (lo hi : ℕ) (hw : d.WorstCaseOK lo hi)
    (x : MeasuredHinge) (hc : d.Conforms x) :
    ∀ j < d.detents, Hinge.Ok lo hi ((x.toDesign d).angleAt j) := by
  intro j hj
  obtain ⟨⟨hf1, hf2⟩, _, hs⟩ := hc
  obtain ⟨hw1, hw2⟩ := hw
  have h1 : j * x.step ≤ (d.detents - 1) * d.step.hi := Nat.mul_le_mul (by omega) hs
  unfold Hinge.Ok HingeDesign.angleAt MeasuredHinge.toDesign
  simp only
  omega

/-- **As-built theorem, slice 2.** -/
theorem asBuilt_hinge_satisfies (d : TolHingeDesign) (lo hi : ℕ) (hw : d.WorstCaseOK lo hi)
    (x : MeasuredHinge) (hc : d.Conforms x) :
    Satisfies (Hinge.fine (x.toDesign d)) (Hinge.aframe.expand Comp.decomp) (Hinge.req lo hi) :=
  Hinge.fine_satisfies _ lo hi (angle_conformant d lo hi hw x hc)

def th0 : TolHingeDesign := { firstAngle := ⟨23, 25⟩, step := ⟨5, 7⟩, detents := 3 }

theorem th0_worst : th0.WorstCaseOK 20 40 := by
  unfold TolHingeDesign.WorstCaseOK
  decide

/-- Invented tolerances for the concrete design. -/
def td0 : TolSlideDesign := { halfLen := ⟨2390, 2410⟩, pitch := ⟨299, 301⟩, holes := 6 }

theorem td0_worst : td0.WorstCaseOK 500 := by
  unfold TolSlideDesign.WorstCaseOK
  decide

end LadderCat
