import LadderCat.Slide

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

/-- Invented tolerances for the concrete design. -/
def td0 : TolSlideDesign := { halfLen := ⟨2390, 2410⟩, pitch := ⟨299, 301⟩, holes := 6 }

theorem td0_worst : td0.WorstCaseOK 500 := by
  unfold TolSlideDesign.WorstCaseOK
  decide

end LadderCat
