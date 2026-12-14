import LadderCat.Requirement

/-!
# Slice 1: extension-mode overlap

Requirement (invented, EN 131-shaped): in extended mode the two halves overlap by at least
`minOverlap` mm at every lock-pin position.

Design: each half has length `halfLen`; the lock holes are `holes` positions at `pitch` mm;
at hole `k` the overlap is `halfLen - k * pitch` (hole 0 = fully nested).

All lengths are in millimetres; physics is not modelled, only arithmetic.
-/

namespace LadderCat

structure SlideDesign where
  halfLen : ℕ
  pitch : ℕ
  holes : ℕ
  deriving Repr

def SlideDesign.overlapAt (d : SlideDesign) (k : ℕ) : ℕ := d.halfLen - k * d.pitch

namespace Slide

/-- The extension-mode ladder, joint still open: inner half beside outer half. -/
def extension : Asm [.slideIn, .slideOut] := .par (.leaf .innerHalf) (.leaf .outerHalf)

/-- The same with the sliding joint closed (the two slide ports mated and hidden). -/
def extensionClosed : Asm [] := .connect (by decide) extension

/-- Requirement on the open joint: both sides report an overlap of at least `m`. -/
def req (m : ℕ) : Spec [.slideIn, .slideOut] :=
  {v : ℕ × ℕ × Unit | m ≤ v.1 ∧ m ≤ v.2.1}

/-- Contract allocated to each half: it only ever reports an overlap of at least `m`. -/
def contract (m : ℕ) : Assign
  | .innerHalf => {v : ℕ × Unit | m ≤ v.1}
  | .outerHalf => {v : ℕ × Unit | m ≤ v.1}
  | .rail => Set.univ
  | .rung => Set.univ

/-- Behaviour of the actual design: a half can only sit at one of the pin positions. -/
def behaviour (d : SlideDesign) : Assign
  | .innerHalf => {v : ℕ × Unit | ∃ k < d.holes, v.1 = d.overlapAt k}
  | .outerHalf => {v : ℕ × Unit | ∃ k < d.holes, v.1 = d.overlapAt k}
  | .rail => Set.univ
  | .rung => Set.univ

/-- The contracts compose to the requirement. -/
theorem contracts_meet_req (m : ℕ) : Satisfies (contract m) extension (req m) := by
  intro v hv
  exact hv

/-- The only arithmetic obligation: every pin position gives enough overlap. -/
theorem parts_meet_contracts (d : SlideDesign) (m : ℕ)
    (h : ∀ k < d.holes, m ≤ d.overlapAt k) : ∀ c, behaviour d c ≤ contract m c := by
  intro c
  cases c with
  | innerHalf => intro v ⟨k, hk, hx⟩; show m ≤ v.1; rw [hx]; exact h k hk
  | outerHalf => intro v ⟨k, hk, hx⟩; show m ≤ v.1; rw [hx]; exact h k hk
  | rail => exact fun _ _ => trivial
  | rung => exact fun _ _ => trivial

/-- **Slice 1 theorem.** If the arithmetic holds, the design satisfies the requirement. -/
theorem design_satisfies (d : SlideDesign) (m : ℕ)
    (h : ∀ k < d.holes, m ≤ d.overlapAt k) : Satisfies (behaviour d) extension (req m) :=
  Satisfies.of_leaves (parts_meet_contracts d m h) (contracts_meet_req m)

/-- The design is not vacuous: with the joint closed there is a consistent configuration
(both halves at the same pin position). -/
theorem realisable (d : SlideDesign) (hk : 0 < d.holes) : Realisable (behaviour d) extensionClosed :=
  ⟨(), d.overlapAt 0, ⟨0, hk, rfl⟩, ⟨0, hk, rfl⟩⟩

/-- A concrete invented design. -/
def d0 : SlideDesign := { halfLen := 2400, pitch := 300, holes := 6 }

/-- Invented minimum overlap in mm. -/
def minOverlap : ℕ := 500

theorem d0_arith : ∀ k < d0.holes, minOverlap ≤ d0.overlapAt k := by
  decide

theorem d0_satisfies : Satisfies (behaviour d0) extension (req minOverlap) :=
  design_satisfies d0 minOverlap d0_arith

end Slide
end LadderCat
