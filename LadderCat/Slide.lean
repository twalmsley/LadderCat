import LadderCat.Hierarchy

/-!
# Slice 1: extension-mode overlap, at two levels of decomposition

Requirement (invented, EN 131-shaped): in extended mode the two halves overlap by at least
`minOverlap` mm on *each* rail, at every lock-pin position.

Design: each half has length `halfLen`; the lock holes are `holes` positions at `pitch` mm;
at hole `k` the overlap is `halfLen - k * pitch` (hole 0 = fully nested).

* **Coarse level**: `extension` has two leaves, `innerHalf` and `outerHalf`, each with one
  slide port per rail. Contracts are allocated to the halves.
* **Fine level**: each half is an assembly of two rails and a rung (`Asm.halfIn`,
  `Asm.halfOut`). A rail relates its pin index (at the rung socket) to its overlap (at the
  slide port); the rung forces both of its ends to carry the same pin index. The two rails of
  a half are therefore at the same pin, and the half's behaviour is *derived*, not assumed
  (`halfIn_iff`).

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

/-! ## Coarse assemblies -/

/-- The extension-mode ladder, joints still open: inner half beside outer half. -/
def extension : Asm [.slideIn, .slideIn, .slideOut, .slideOut] :=
  .par (.leaf .innerHalf) (.leaf .outerHalf)

/-- The same with both sliding joints closed (each inner rail mated to its outer rail). -/
def extensionClosed : Asm [] :=
  -- ports: [slideIn₁, slideIn₂, slideOut₁, slideOut₂]
  let t1 : Asm [.slideIn, .slideIn, .slideOut, .slideOut] := extension
  let t2 : Asm [.slideIn, .slideIn, .slideOut, .slideOut] := .swap t1
  -- rot → [slideIn₁, slideOut₁, slideOut₂, slideIn₂]
  let t3 : Asm [.slideIn, .slideOut, .slideOut, .slideIn] := .rot t2
  let t4 : Asm [.slideOut, .slideIn] := .connect (by decide) t3
  .connect (by decide) t4

/-- Requirement on the open joints: every rail reports an overlap of at least `m`. -/
def req (m : ℕ) : Spec [.slideIn, .slideIn, .slideOut, .slideOut] :=
  {v : ℕ × ℕ × ℕ × ℕ × Unit | m ≤ v.1 ∧ m ≤ v.2.1 ∧ m ≤ v.2.2.1 ∧ m ≤ v.2.2.2.1}

/-- Contract allocated to each half: both of its rails only ever report overlap ≥ `m`. -/
def contract (m : ℕ) : Assign
  | .innerHalf => {v : ℕ × ℕ × Unit | m ≤ v.1 ∧ m ≤ v.2.1}
  | .outerHalf => {v : ℕ × ℕ × Unit | m ≤ v.1 ∧ m ≤ v.2.1}
  | _ => Set.univ

/-- Fine-level behaviour of the primitive parts. A rail sits at one pin index `k` and then
has overlap `overlapAt k`; a rung forces equal pin indices at its two ends. The coarse
components `innerHalf`/`outerHalf` are never used at this level (they are decomposed). -/
def fine (d : SlideDesign) : Assign
  | .railIn => {v : ℕ × ℕ × Unit | ∃ k < d.holes, v.1 = k ∧ v.2.1 = d.overlapAt k}
  | .railOut => {v : ℕ × ℕ × Unit | ∃ k < d.holes, v.1 = k ∧ v.2.1 = d.overlapAt k}
  | .rung => {v : ℕ × ℕ × Unit | v.1 = v.2.1}
  | _ => Set.univ

/-- Coarse behaviour of the design: each half behaves as its decomposition does. -/
def behaviour (d : SlideDesign) : Assign := Asm.coarsen Comp.decomp (fine d)

/-! ## The half-ladders are derived from their rails and rung -/

theorem halfIn_iff (d : SlideDesign) (v : ℕ × ℕ × Unit) :
    v ∈ Asm.halfIn.eval (fine d) ↔
      ∃ k < d.holes, v.1 = d.overlapAt k ∧ v.2.1 = d.overlapAt k := by
  obtain ⟨a, b, u⟩ := v
  simp [Asm.halfIn, Asm.ladderPart, Asm.eval, Spec.connect, Spec.rot, Spec.swap, Spec.par,
    Vals.split, fine, Comp.ports]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, h3, h4⟩; exact ⟨x, h1, h2, h4⟩
  · rintro ⟨k, hk, h1, h2⟩; exact ⟨k, ⟨hk, h1⟩, hk, h2⟩

theorem halfOut_iff (d : SlideDesign) (v : ℕ × ℕ × Unit) :
    v ∈ Asm.halfOut.eval (fine d) ↔
      ∃ k < d.holes, v.1 = d.overlapAt k ∧ v.2.1 = d.overlapAt k := by
  obtain ⟨a, b, u⟩ := v
  simp [Asm.halfOut, Asm.ladderPart, Asm.eval, Spec.connect, Spec.rot, Spec.swap, Spec.par,
    Vals.split, fine, Comp.ports]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, h3, h4⟩; exact ⟨x, h1, h2, h4⟩
  · rintro ⟨k, hk, h1, h2⟩; exact ⟨k, ⟨hk, h1⟩, hk, h2⟩

/-! ## Coarse level: contracts compose to the requirement -/

theorem contracts_meet_req (m : ℕ) : Satisfies (contract m) extension (req m) := by
  intro v hv
  exact ⟨hv.1.1, hv.1.2, hv.2.1, hv.2.2⟩

/-- Refinement of the contract by the (derived) behaviour of each half. The only arithmetic
obligation is that every pin position gives enough overlap. -/
theorem parts_meet_contracts (d : SlideDesign) (m : ℕ)
    (h : ∀ k < d.holes, m ≤ d.overlapAt k) : ∀ c, behaviour d c ≤ contract m c := by
  intro c
  cases c with
  | innerHalf =>
    rintro ⟨a, b, u⟩ hv
    obtain ⟨k, hk, h1, h2⟩ := (halfIn_iff d (a, b, u)).1 hv
    exact ⟨h1 ▸ h k hk, h2 ▸ h k hk⟩
  | outerHalf =>
    rintro ⟨a, b, u⟩ hv
    obtain ⟨k, hk, h1, h2⟩ := (halfOut_iff d (a, b, u)).1 hv
    exact ⟨h1 ▸ h k hk, h2 ▸ h k hk⟩
  | _ => exact fun _ _ => trivial

/-- **Slice 1, coarse level.** -/
theorem design_satisfies (d : SlideDesign) (m : ℕ)
    (h : ∀ k < d.holes, m ≤ d.overlapAt k) : Satisfies (behaviour d) extension (req m) :=
  Satisfies.of_leaves (parts_meet_contracts d m h) (contracts_meet_req m)

/-- **Slice 1, fine level.** The fully decomposed assembly (two halves, each of two rails and
a rung) satisfies the same requirement: satisfaction transfers down the hierarchy. -/
theorem fine_satisfies (d : SlideDesign) (m : ℕ)
    (h : ∀ k < d.holes, m ≤ d.overlapAt k) :
    Satisfies (fine d) (extension.expand Comp.decomp) (req m) :=
  Satisfies.of_expansion (design_satisfies d m h)

/-- Non-vacuity at the coarse level: with both joints closed, there is a consistent
configuration (everything at pin 0). -/
theorem realisable (d : SlideDesign) (hk : 0 < d.holes) :
    Realisable (behaviour d) extensionClosed := by
  refine ⟨(), ?_⟩
  simp only [extensionClosed, extension, Asm.eval, Spec.connect, Spec.swap, Spec.rot,
    Spec.par, Vals.split]
  refine ⟨d.overlapAt 0, d.overlapAt 0, ?_⟩
  show _ ∈ Asm.halfIn.eval (fine d) ∧ _ ∈ Asm.halfOut.eval (fine d)
  exact ⟨(halfIn_iff d _).2 ⟨0, hk, rfl, rfl⟩, (halfOut_iff d _).2 ⟨0, hk, rfl, rfl⟩⟩

/-- Non-vacuity at the fine level, by transfer. -/
theorem realisable_fine (d : SlideDesign) (hk : 0 < d.holes) :
    Realisable (fine d) (extensionClosed.expand Comp.decomp) :=
  Realisable.expand_iff.2 (realisable d hk)

/-- A concrete invented design. -/
def d0 : SlideDesign := { halfLen := 2400, pitch := 300, holes := 6 }

/-- Invented minimum overlap in mm. -/
def minOverlap : ℕ := 500

theorem d0_arith : ∀ k < d0.holes, minOverlap ≤ d0.overlapAt k := by
  decide

theorem d0_satisfies : Satisfies (behaviour d0) extension (req minOverlap) :=
  design_satisfies d0 minOverlap d0_arith

theorem d0_fine_satisfies :
    Satisfies (fine d0) (extension.expand Comp.decomp) (req minOverlap) :=
  fine_satisfies d0 minOverlap d0_arith

end Slide
end LadderCat
