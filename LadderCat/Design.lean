import LadderCat.Joint

/-!
# The convertible design

One design, used by both modes.

* Sliding joint: each half has length `halfLen`; the lock holes are `holes` positions at `pitch`
  mm; at hole `k` the overlap is `halfLen - k * pitch` (hole 0 = fully nested).
* Hinge: it locks at `detents` positions; the opening angle at detent `j` is
  `firstAngle + j * step` degrees.

A rail is physically at one pin hole `k` *and* one hinge detent `j`; that pair is the rail's
configuration, carried through the rung socket. The rigid rung forces both rails of a half to
the same `(k, j)`, so each half's behaviour is *derived* from its rails and rung (`halfIn_iff`),
not assumed. The same rails serve both modes.

All lengths are in millimetres and angles in degrees; physics is not modelled, only arithmetic.
-/

namespace LadderCat

structure SlideDesign where
  halfLen : ℕ
  pitch : ℕ
  holes : ℕ
  deriving Repr

def SlideDesign.overlapAt (d : SlideDesign) (k : ℕ) : ℕ := d.halfLen - k * d.pitch

structure HingeDesign where
  firstAngle : ℕ
  step : ℕ
  detents : ℕ
  deriving Repr

/-- Opening angle (degrees) at lock detent `j`. -/
def HingeDesign.angleAt (d : HingeDesign) (j : ℕ) : ℕ := d.firstAngle + j * d.step

structure ConvertibleDesign where
  slide : SlideDesign
  hinge : HingeDesign
  deriving Repr

namespace Conv

/-- Fine-level behaviour of the primitive parts. A rail sits at configuration `(k, j)`
(pin hole, hinge detent) and then reports overlap `overlapAt k` at its slide port and angle
`angleAt j` at its hinge port; a rung forces equal configurations at its two ends. The coarse
components are never used at this level (they are decomposed). -/
def fine (D : ConvertibleDesign) : Assign
  | .railIn =>
    {v : (ℕ × ℕ) × ℕ × ℕ × Unit | ∃ k < D.slide.holes, ∃ j < D.hinge.detents,
      v.1 = (k, j) ∧ v.2.1 = D.slide.overlapAt k ∧ v.2.2.1 = D.hinge.angleAt j}
  | .railOut =>
    {v : (ℕ × ℕ) × ℕ × ℕ × Unit | ∃ k < D.slide.holes, ∃ j < D.hinge.detents,
      v.1 = (k, j) ∧ v.2.1 = D.slide.overlapAt k ∧ v.2.2.1 = D.hinge.angleAt j}
  | .rung => {v : (ℕ × ℕ) × (ℕ × ℕ) × Unit | v.1 = v.2.1}
  | _ => Set.univ

/-- Coarse behaviour of the design: each half behaves as its decomposition does. -/
def behaviour (D : ConvertibleDesign) : Assign := Asm.coarsen Comp.decomp (fine D)

/-- What a half does, derived from its two rails and rung: both rails at one configuration
`(k, j)`. Ports are (slide, hinge) of rail 1, then (slide, hinge) of rail 2. -/
def HalfBehaviour (D : ConvertibleDesign) (v : ℕ × ℕ × ℕ × ℕ × Unit) : Prop :=
  ∃ k < D.slide.holes, ∃ j < D.hinge.detents,
    v.1 = D.slide.overlapAt k ∧ v.2.1 = D.hinge.angleAt j ∧
    v.2.2.1 = D.slide.overlapAt k ∧ v.2.2.2.1 = D.hinge.angleAt j

theorem halfIn_iff (D : ConvertibleDesign) (v : ℕ × ℕ × ℕ × ℕ × Unit) :
    v ∈ Asm.halfIn.eval (fine D) ↔ HalfBehaviour D v := by
  unfold Asm.halfIn HalfBehaviour
  refine (ladderPart_iff .slideIn .hingeFront (.leaf .railIn) (fine D) rfl v).trans ?_
  simp only [Asm.eval, fine, Set.mem_setOf_eq]
  constructor
  · rintro ⟨s, ⟨k, hk, j, hj, h1, h2, h3⟩, ⟨k', hk', j', hj', h1', h2', h3'⟩⟩
    rw [h1] at h1'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1'
    exact ⟨k, hk, j, hj, h2, h3, h2', h3'⟩
  · rintro ⟨k, hk, j, hj, h1, h2, h3, h4⟩
    exact ⟨(k, j), ⟨k, hk, j, hj, rfl, h1, h2⟩, ⟨k, hk, j, hj, rfl, h3, h4⟩⟩

theorem halfOut_iff (D : ConvertibleDesign) (v : ℕ × ℕ × ℕ × ℕ × Unit) :
    v ∈ Asm.halfOut.eval (fine D) ↔ HalfBehaviour D v := by
  unfold Asm.halfOut HalfBehaviour
  refine (ladderPart_iff .slideOut .hingeRear (.leaf .railOut) (fine D) rfl v).trans ?_
  simp only [Asm.eval, fine, Set.mem_setOf_eq]
  constructor
  · rintro ⟨s, ⟨k, hk, j, hj, h1, h2, h3⟩, ⟨k', hk', j', hj', h1', h2', h3'⟩⟩
    rw [h1] at h1'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1'
    exact ⟨k, hk, j, hj, h2, h3, h2', h3'⟩
  · rintro ⟨k, hk, j, hj, h1, h2, h3, h4⟩
    exact ⟨(k, j), ⟨k, hk, j, hj, rfl, h1, h2⟩, ⟨k, hk, j, hj, rfl, h3, h4⟩⟩

/-- Non-vacuity, extension mode: with both slide joints closed there is a consistent
configuration (every rail at pin 0, detent 0). Needs at least one pin hole and one detent. -/
theorem realisable_extension (D : ConvertibleDesign) (hk : 0 < D.slide.holes)
    (hj : 0 < D.hinge.detents) : Realisable (behaviour D) Asm.extensionClosed := by
  refine ⟨(D.hinge.angleAt 0, D.hinge.angleAt 0, D.hinge.angleAt 0, D.hinge.angleAt 0, ()), ?_⟩
  simp [Asm.extensionClosed, Asm.halves, Asm.eval, Spec.connect, Spec.swap, Spec.rot,
    Spec.par, Vals.split, Agree]
  refine ⟨D.slide.overlapAt 0, D.slide.overlapAt 0, ?_⟩
  show _ ∈ Asm.halfIn.eval (fine D) ∧ _ ∈ Asm.halfOut.eval (fine D)
  exact ⟨(halfIn_iff D _).2 ⟨0, hk, 0, hj, rfl, rfl, rfl, rfl⟩,
    (halfOut_iff D _).2 ⟨0, hk, 0, hj, rfl, rfl, rfl, rfl⟩⟩

/-- Non-vacuity, A-frame mode. -/
theorem realisable_aframe (D : ConvertibleDesign) (hk : 0 < D.slide.holes)
    (hj : 0 < D.hinge.detents) : Realisable (behaviour D) Asm.aframeClosed := by
  refine ⟨(D.slide.overlapAt 0, D.slide.overlapAt 0, D.slide.overlapAt 0, D.slide.overlapAt 0,
    ()), ?_⟩
  simp [Asm.aframeClosed, Asm.halves, Asm.eval, Spec.connect, Spec.swap, Spec.rot,
    Spec.par, Vals.split, Agree]
  refine ⟨D.hinge.angleAt 0, D.hinge.angleAt 0, ?_⟩
  show _ ∈ Asm.halfIn.eval (fine D) ∧ _ ∈ Asm.halfOut.eval (fine D)
  exact ⟨(halfIn_iff D _).2 ⟨0, hk, 0, hj, rfl, rfl, rfl, rfl⟩,
    (halfOut_iff D _).2 ⟨0, hk, 0, hj, rfl, rfl, rfl, rfl⟩⟩

/-- The same, for the fully decomposed assemblies (by transfer). -/
theorem realisable_extension_fine (D : ConvertibleDesign) (hk : 0 < D.slide.holes)
    (hj : 0 < D.hinge.detents) : Realisable (fine D) (Asm.extensionClosed.expand Comp.decomp) :=
  Realisable.expand_iff.2 (realisable_extension D hk hj)

theorem realisable_aframe_fine (D : ConvertibleDesign) (hk : 0 < D.slide.holes)
    (hj : 0 < D.hinge.detents) : Realisable (fine D) (Asm.aframeClosed.expand Comp.decomp) :=
  Realisable.expand_iff.2 (realisable_aframe D hk hj)

end Conv
end LadderCat
