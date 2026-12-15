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

/-! ## Sliding joint -/

structure TolSlideDesign where
  halfLen : Tol
  pitch : Tol
  holes : ℕ

/-- Measured sliding-joint dimensions of an individual ladder. -/
structure MeasuredSlide where
  halfLen : ℕ
  pitch : ℕ

def TolSlideDesign.Conforms (d : TolSlideDesign) (x : MeasuredSlide) : Prop :=
  d.halfLen.Mem x.halfLen ∧ d.pitch.Mem x.pitch

def MeasuredSlide.toDesign (d : TolSlideDesign) (x : MeasuredSlide) : SlideDesign :=
  { halfLen := x.halfLen, pitch := x.pitch, holes := d.holes }

/-- Worst corner: shortest halves, largest pitch, last pin hole. -/
def TolSlideDesign.WorstCaseOK (d : TolSlideDesign) (m : ℕ) : Prop :=
  m + (d.holes - 1) * d.pitch.hi ≤ d.halfLen.lo

theorem overlap_conformant (d : TolSlideDesign) (m : ℕ) (hw : d.WorstCaseOK m)
    (x : MeasuredSlide) (hc : d.Conforms x) :
    ∀ k < d.holes, m ≤ (x.toDesign d).overlapAt k := by
  intro k hk
  obtain ⟨⟨hL, _⟩, _, hp⟩ := hc
  have h1 : k * x.pitch ≤ (d.holes - 1) * d.pitch.hi :=
    Nat.mul_le_mul (by omega) hp
  unfold TolSlideDesign.WorstCaseOK at hw
  unfold SlideDesign.overlapAt MeasuredSlide.toDesign
  simp only
  omega

/-! ## Hinge -/

structure TolHingeDesign where
  firstAngle : Tol
  step : Tol
  detents : ℕ
  foldAngle : Tol

structure MeasuredHinge where
  firstAngle : ℕ
  step : ℕ
  foldAngle : ℕ

def TolHingeDesign.Conforms (d : TolHingeDesign) (x : MeasuredHinge) : Prop :=
  d.firstAngle.Mem x.firstAngle ∧ d.step.Mem x.step ∧ d.foldAngle.Mem x.foldAngle

def MeasuredHinge.toDesign (d : TolHingeDesign) (x : MeasuredHinge) : HingeDesign :=
  { firstAngle := x.firstAngle, step := x.step, detents := d.detents,
    foldAngle := x.foldAngle }

/-- Worst corners: smallest first angle for the lower bound, largest first angle and step at
the last detent for the upper bound. -/
def TolHingeDesign.WorstCaseOK (d : TolHingeDesign) (lo hi : ℕ) : Prop :=
  lo ≤ d.firstAngle.lo ∧ d.firstAngle.hi + (d.detents - 1) * d.step.hi ≤ hi

theorem angle_conformant (d : TolHingeDesign) (lo hi : ℕ) (hw : d.WorstCaseOK lo hi)
    (x : MeasuredHinge) (hc : d.Conforms x) :
    ∀ j < d.detents, Hinge.Ok lo hi ((x.toDesign d).angleAt j) := by
  intro j hj
  obtain ⟨⟨hf1, hf2⟩, ⟨_, hs⟩, _⟩ := hc
  obtain ⟨hw1, hw2⟩ := hw
  have h1 : j * x.step ≤ (d.detents - 1) * d.step.hi := Nat.mul_le_mul (by omega) hs
  unfold Hinge.Ok HingeDesign.angleAt MeasuredHinge.toDesign
  simp only
  omega

/-- Worst case for the stowed length: the longest conformant half. -/
def TolSlideDesign.StowedOK (d : TolSlideDesign) (L : ℕ) : Prop := d.halfLen.hi ≤ L

theorem stowed_conformant (d : TolSlideDesign) (L : ℕ) (hw : d.StowedOK L)
    (x : MeasuredSlide) (hc : d.Conforms x) : (x.toDesign d).stowedLength ≤ L :=
  le_trans hc.1.2 hw

/-- Worst case for the folded angle. -/
def TolHingeDesign.FoldOK (d : TolHingeDesign) (F : ℕ) : Prop := d.foldAngle.hi ≤ F

theorem fold_conformant (d : TolHingeDesign) (F : ℕ) (hw : d.FoldOK F)
    (x : MeasuredHinge) (hc : d.Conforms x) : (x.toDesign d).foldAngle ≤ F :=
  le_trans hc.2.2.2 hw

/-! ## The whole individual -/

/-- Tolerance-bearing design of the convertible ladder. -/
structure TolConvertible where
  slide : TolSlideDesign
  hinge : TolHingeDesign

/-- One physical ladder, as measured. -/
structure MeasuredLadder where
  slide : MeasuredSlide
  hinge : MeasuredHinge

def TolConvertible.Conforms (d : TolConvertible) (x : MeasuredLadder) : Prop :=
  d.slide.Conforms x.slide ∧ d.hinge.Conforms x.hinge

/-- The individual's actual design values. -/
def MeasuredLadder.toDesign (d : TolConvertible) (x : MeasuredLadder) : ConvertibleDesign :=
  ⟨x.slide.toDesign d.slide, x.hinge.toDesign d.hinge⟩

/-- **As-built theorem.** If the tolerance box passes the worst-case check for both modes,
every conformant individual satisfies both mode requirements, at the fully decomposed level. -/
theorem asBuilt_satisfies (d : TolConvertible) (m lo hi : ℕ)
    (hs : d.slide.WorstCaseOK m) (hh : d.hinge.WorstCaseOK lo hi)
    (x : MeasuredLadder) (hc : d.Conforms x) :
    Satisfies (Conv.fine (x.toDesign d) .extended) (Asm.halves.expand Comp.decomp) (Slide.req m) ∧
    Satisfies (Conv.fine (x.toDesign d) .aFrame) (Asm.halves.expand Comp.decomp)
      (Hinge.req lo hi) :=
  ⟨Slide.fine_satisfies _ m (overlap_conformant d.slide m hs x.slide hc.1),
   Hinge.fine_satisfies _ lo hi (angle_conformant d.hinge lo hi hh x.hinge hc.2)⟩

/-- Invented tolerances for the concrete design. -/
def td0 : TolConvertible :=
  { slide := { halfLen := ⟨2390, 2410⟩, pitch := ⟨299, 301⟩, holes := 6 }
    hinge := { firstAngle := ⟨23, 25⟩, step := ⟨5, 7⟩, detents := 3, foldAngle := ⟨1, 3⟩ } }

theorem td0_slide_worst : td0.slide.WorstCaseOK Slide.minOverlap := by
  unfold TolSlideDesign.WorstCaseOK Slide.minOverlap
  decide

theorem td0_hinge_worst : td0.hinge.WorstCaseOK Hinge.minAngle Hinge.maxAngle := by
  unfold TolHingeDesign.WorstCaseOK Hinge.minAngle Hinge.maxAngle
  decide

theorem td0_stowed_worst : td0.slide.StowedOK 2500 := by
  unfold TolSlideDesign.StowedOK; decide

theorem td0_fold_worst : td0.hinge.FoldOK Hinge.maxFold := by
  unfold TolHingeDesign.FoldOK Hinge.maxFold; decide

end LadderCat
