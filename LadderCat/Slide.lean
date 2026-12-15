import LadderCat.Design

/-!
# Slice 1: extension-mode overlap

Requirement (invented, EN 131-shaped): in extension mode the two halves overlap by at least `m`
mm on *each* of the four slide ports (two rails, two sides), at every lock-pin position.

The mode assembly is `Asm.halves` with the slide joints to be mated (`Asm.extensionClosed`
mates them and leaves the hinge ports open). As elsewhere, the requirement is stated on the
*open* interface, before the shared overlap value is hidden by `connect`.

* **Coarse level**: two leaves, `innerHalf` and `outerHalf`, with a contract allocated to each.
* **Fine level**: each half is two rails and a rung; satisfaction is transferred down by
  `Satisfies.of_expansion`.

The slide requirement mentions only the slide design: a hinge design is carried along but
plays no part in the arithmetic.
-/

namespace LadderCat
namespace Slide

abbrev Open : Iface := [.slideIn, .hingeFront, .slideIn, .hingeFront,
  .slideOut, .hingeRear, .slideOut, .hingeRear]

/-- Requirement on the open halves: every slide port reports an overlap of at least `m`. -/
def req (m : ℕ) : Spec Open :=
  {v : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Unit |
    m ≤ v.1 ∧ m ≤ v.2.2.1 ∧ m ≤ v.2.2.2.2.1 ∧ m ≤ v.2.2.2.2.2.2.1}

/-- Contract allocated to each half: both of its slide ports only ever report overlap ≥ `m`. -/
def contract (m : ℕ) : Assign
  | .innerHalf => {v : ℕ × ℕ × ℕ × ℕ × Unit | m ≤ v.1 ∧ m ≤ v.2.2.1}
  | .outerHalf => {v : ℕ × ℕ × ℕ × ℕ × Unit | m ≤ v.1 ∧ m ≤ v.2.2.1}
  | _ => Set.univ

/-- The contracts compose to the requirement. -/
theorem contracts_meet_req (m : ℕ) : Satisfies (contract m) Asm.halves (req m) := by
  intro v hv
  exact ⟨hv.1.1, hv.1.2, hv.2.1, hv.2.2⟩

/-- Refinement of the contract by the (derived) behaviour of each half. The only arithmetic
obligation is that every pin position gives enough overlap. -/
theorem parts_meet_contracts (D : ConvertibleDesign) (m : ℕ)
    (h : ∀ k < D.slide.holes, m ≤ D.slide.overlapAt k) :
    ∀ c, Conv.behaviour D .extended c ≤ contract m c := by
  intro c
  cases c with
  | innerHalf =>
    rintro ⟨a, b, c, d, u⟩ hv
    obtain ⟨⟨k, j⟩, ⟨hk, hj⟩, h1, h2, h3, h4⟩ := (Conv.halfIn_iff D _ (a, b, c, d, u)).1 hv
    have := h k hk
    dsimp only at h1 h3 ⊢
    exact ⟨h1 ▸ this, h3 ▸ this⟩
  | outerHalf =>
    rintro ⟨a, b, c, d, u⟩ hv
    obtain ⟨⟨k, j⟩, ⟨hk, hj⟩, h1, h2, h3, h4⟩ := (Conv.halfOut_iff D _ (a, b, c, d, u)).1 hv
    have := h k hk
    dsimp only at h1 h3 ⊢
    exact ⟨h1 ▸ this, h3 ▸ this⟩
  | _ => exact fun _ _ => trivial

/-- **Slice 1, coarse level.** -/
theorem design_satisfies (D : ConvertibleDesign) (m : ℕ)
    (h : ∀ k < D.slide.holes, m ≤ D.slide.overlapAt k) :
    Satisfies (Conv.behaviour D .extended) Asm.halves (req m) :=
  Satisfies.of_leaves (parts_meet_contracts D m h) (contracts_meet_req m)

/-- **Slice 1, fine level.** The fully decomposed assembly (two halves, each of two rails and
a rung) satisfies the same requirement: satisfaction transfers down the hierarchy. -/
theorem fine_satisfies (D : ConvertibleDesign) (m : ℕ)
    (h : ∀ k < D.slide.holes, m ≤ D.slide.overlapAt k) :
    Satisfies (Conv.fine D .extended) (Asm.halves.expand Comp.decomp) (req m) :=
  Satisfies.of_expansion (design_satisfies D m h)

/-- A concrete invented slide design. -/
def s0 : SlideDesign := { halfLen := 2400, pitch := 300, holes := 6 }

/-- Invented minimum overlap in mm. -/
def minOverlap : ℕ := 500

theorem s0_arith : ∀ k < s0.holes, minOverlap ≤ s0.overlapAt k := by
  decide

end Slide
end LadderCat
