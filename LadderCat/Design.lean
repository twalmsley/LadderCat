import LadderCat.Joint
import LadderCat.Operation

/-!
# The convertible design

One design, used by both modes.

* Sliding joint: each half has length `halfLen`; the lock holes are `holes` positions at `pitch`
  mm; at hole `k` the overlap is `halfLen - k * pitch` (hole 0 = fully nested).
* Hinge: it locks at `detents` positions; the opening angle at detent `j` is
  `firstAngle + j * step` degrees.

A rail is physically at one pin hole `k` *and* one hinge position `j`; that pair is the rail's
configuration, carried through the rung socket. Hinge positions `j < detents` are the lock
detents; position `j = detents` is the *folded* (flat) position, at angle `foldAngle`. Which
configurations a ladder can be in depends on its **mode** (`ConvertibleDesign.configs`):
stowed = nested and folded; extended = any pin hole, hinge folded; A-frame = nested, any lock
detent. The rigid rung forces both rails of a half to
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

/-- Stowed length: the halves fully nested (hole 0), so the length of one half. -/
def SlideDesign.stowedLength (d : SlideDesign) : ℕ := d.halfLen

/-- Hole 0 is fully nested: its overlap *is* the stowed length. -/
theorem SlideDesign.overlapAt_zero (d : SlideDesign) : d.overlapAt 0 = d.stowedLength := by
  simp [SlideDesign.overlapAt, SlideDesign.stowedLength]

structure HingeDesign where
  firstAngle : ℕ
  step : ℕ
  detents : ℕ
  /-- Opening angle at the folded (flat) position, which is hinge position `detents`. -/
  foldAngle : ℕ
  deriving Repr

/-- Opening angle (degrees) at lock detent `j`. -/
def HingeDesign.angleAt (d : HingeDesign) (j : ℕ) : ℕ := d.firstAngle + j * d.step

/-- Angle at hinge position `j`: lock detent `j` if `j < detents`, otherwise the folded
position. -/
def HingeDesign.posAngle (d : HingeDesign) (j : ℕ) : ℕ :=
  if j < d.detents then d.angleAt j else d.foldAngle

theorem HingeDesign.posAngle_lock (d : HingeDesign) {j : ℕ} (h : j < d.detents) :
    d.posAngle j = d.angleAt j := if_pos h

theorem HingeDesign.posAngle_fold (d : HingeDesign) : d.posAngle d.detents = d.foldAngle :=
  if_neg (lt_irrefl _)

structure ConvertibleDesign where
  slide : SlideDesign
  hinge : HingeDesign
  deriving Repr

/-- **Mode-dependent configurations.** The `(pin hole, hinge position)` pairs a rail can be in,
in each mode.
* stowed: fully nested (hole 0) and hinge folded;
* extended: any pin hole, hinge folded flat;
* A-frame: nested (hole 0), hinge at any lock detent. -/
def ConvertibleDesign.configs (D : ConvertibleDesign) : Mode → Set (ℕ × ℕ)
  | .stowed => {c | c = (0, D.hinge.detents)}
  | .extended => {c | c.1 < D.slide.holes ∧ c.2 = D.hinge.detents}
  | .aFrame => {c | c.1 = 0 ∧ c.2 < D.hinge.detents}

namespace Conv

/-- Fine-level behaviour of the primitive parts when rails may be in any configuration of `S`.
A rail sits at configuration `(k, j)` and reports overlap `overlapAt k` at its slide port and
angle `posAngle j` at its hinge port; a rung forces equal configurations at its two ends. The
coarse components are never used at this level (they are decomposed). -/
def fineS (D : ConvertibleDesign) (S : Set (ℕ × ℕ)) : Assign
  | .railIn =>
    {v : (ℕ × ℕ) × ℕ × ℕ × Unit | ∃ c ∈ S,
      v.1 = c ∧ v.2.1 = D.slide.overlapAt c.1 ∧ v.2.2.1 = D.hinge.posAngle c.2}
  | .railOut =>
    {v : (ℕ × ℕ) × ℕ × ℕ × Unit | ∃ c ∈ S,
      v.1 = c ∧ v.2.1 = D.slide.overlapAt c.1 ∧ v.2.2.1 = D.hinge.posAngle c.2}
  | .rung => {v : (ℕ × ℕ) × (ℕ × ℕ) × Unit | v.1 = v.2.1}
  | _ => Set.univ

/-- Fine-level behaviour in a given mode. -/
def fine (D : ConvertibleDesign) (m : Mode) : Assign := fineS D (D.configs m)

/-- Coarse behaviour in a given mode: each half behaves as its decomposition does. -/
def behaviour (D : ConvertibleDesign) (m : Mode) : Assign := Asm.coarsen Comp.decomp (fine D m)

/-- What a half does in a mode, derived from its two rails and rung: both rails at one
configuration `(k, j)` of the mode. Ports are (slide, hinge) of rail 1, then (slide, hinge) of
rail 2. -/
def HalfBehaviour (D : ConvertibleDesign) (m : Mode) (v : ℕ × ℕ × ℕ × ℕ × Unit) : Prop :=
  ∃ c ∈ D.configs m,
    v.1 = D.slide.overlapAt c.1 ∧ v.2.1 = D.hinge.posAngle c.2 ∧
    v.2.2.1 = D.slide.overlapAt c.1 ∧ v.2.2.2.1 = D.hinge.posAngle c.2

theorem halfIn_iff (D : ConvertibleDesign) (m : Mode) (v : ℕ × ℕ × ℕ × ℕ × Unit) :
    v ∈ Asm.halfIn.eval (fine D m) ↔ HalfBehaviour D m v := by
  unfold Asm.halfIn HalfBehaviour
  refine (ladderPart_iff .slideIn .hingeFront (.leaf .railIn) (fine D m) rfl v).trans ?_
  simp only [Asm.eval, fine, fineS, Set.mem_setOf_eq]
  constructor
  · rintro ⟨s, ⟨c, hc, h1, h2, h3⟩, ⟨c', hc', h1', h2', h3'⟩⟩
    rw [h1] at h1'
    subst h1'
    exact ⟨c, hc, h2, h3, h2', h3'⟩
  · rintro ⟨c, hc, h1, h2, h3, h4⟩
    exact ⟨c, ⟨c, hc, rfl, h1, h2⟩, ⟨c, hc, rfl, h3, h4⟩⟩

theorem halfOut_iff (D : ConvertibleDesign) (m : Mode) (v : ℕ × ℕ × ℕ × ℕ × Unit) :
    v ∈ Asm.halfOut.eval (fine D m) ↔ HalfBehaviour D m v := by
  unfold Asm.halfOut HalfBehaviour
  refine (ladderPart_iff .slideOut .hingeRear (.leaf .railOut) (fine D m) rfl v).trans ?_
  simp only [Asm.eval, fine, fineS, Set.mem_setOf_eq]
  constructor
  · rintro ⟨s, ⟨c, hc, h1, h2, h3⟩, ⟨c', hc', h1', h2', h3'⟩⟩
    rw [h1] at h1'
    subst h1'
    exact ⟨c, hc, h2, h3, h2', h3'⟩
  · rintro ⟨c, hc, h1, h2, h3, h4⟩
    exact ⟨c, ⟨c, hc, rfl, h1, h2⟩, ⟨c, hc, rfl, h3, h4⟩⟩

/-- Non-vacuity, extension mode: needs at least one pin hole. The open hinge ports report the
folded angle. -/
theorem realisable_extension (D : ConvertibleDesign) (hk : 0 < D.slide.holes) :
    Realisable (behaviour D .extended) Asm.extensionClosed := by
  refine ⟨(D.hinge.posAngle D.hinge.detents, D.hinge.posAngle D.hinge.detents,
    D.hinge.posAngle D.hinge.detents, D.hinge.posAngle D.hinge.detents, ()), ?_⟩
  simp [Asm.extensionClosed, Asm.halves, Asm.eval, Spec.connect, Spec.swap, Spec.rot,
    Spec.par, Vals.split, Agree]
  refine ⟨D.slide.overlapAt 0, D.slide.overlapAt 0, ?_⟩
  show _ ∈ Asm.halfIn.eval (fine D .extended) ∧ _ ∈ Asm.halfOut.eval (fine D .extended)
  exact ⟨(halfIn_iff D _ _).2 ⟨(0, D.hinge.detents), ⟨hk, rfl⟩, rfl, rfl, rfl, rfl⟩,
    (halfOut_iff D _ _).2 ⟨(0, D.hinge.detents), ⟨hk, rfl⟩, rfl, rfl, rfl, rfl⟩⟩

/-- Non-vacuity, A-frame mode: needs at least one lock detent. -/
theorem realisable_aframe (D : ConvertibleDesign) (hj : 0 < D.hinge.detents) :
    Realisable (behaviour D .aFrame) Asm.aframeClosed := by
  refine ⟨(D.slide.overlapAt 0, D.slide.overlapAt 0, D.slide.overlapAt 0, D.slide.overlapAt 0,
    ()), ?_⟩
  simp [Asm.aframeClosed, Asm.halves, Asm.eval, Spec.connect, Spec.swap, Spec.rot,
    Spec.par, Vals.split, Agree]
  refine ⟨D.hinge.posAngle 0, D.hinge.posAngle 0, ?_⟩
  show _ ∈ Asm.halfIn.eval (fine D .aFrame) ∧ _ ∈ Asm.halfOut.eval (fine D .aFrame)
  exact ⟨(halfIn_iff D _ _).2 ⟨(0, 0), ⟨rfl, hj⟩, rfl, rfl, rfl, rfl⟩,
    (halfOut_iff D _ _).2 ⟨(0, 0), ⟨rfl, hj⟩, rfl, rfl, rfl, rfl⟩⟩

/-- Non-vacuity, stowed: always (the nested, folded configuration exists). -/
theorem realisable_stowed (D : ConvertibleDesign) :
    Realisable (behaviour D .stowed) Asm.stowedClosed := by
  refine ⟨(), ?_⟩
  simp [Asm.stowedClosed, Asm.extensionClosed, Asm.halves, Asm.eval, Spec.connect, Spec.swap,
    Spec.rot, Spec.par, Vals.split, Agree]
  refine ⟨D.hinge.posAngle D.hinge.detents, D.hinge.posAngle D.hinge.detents,
    D.slide.overlapAt 0, D.slide.overlapAt 0, ?_⟩
  show _ ∈ Asm.halfIn.eval (fine D .stowed) ∧ _ ∈ Asm.halfOut.eval (fine D .stowed)
  exact ⟨(halfIn_iff D _ _).2 ⟨(0, D.hinge.detents), rfl, rfl, rfl, rfl, rfl⟩,
    (halfOut_iff D _ _).2 ⟨(0, D.hinge.detents), rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The same, for the fully decomposed assemblies (by transfer). -/
theorem realisable_extension_fine (D : ConvertibleDesign) (hk : 0 < D.slide.holes) :
    Realisable (fine D .extended) (Asm.extensionClosed.expand Comp.decomp) :=
  Realisable.expand_iff.2 (realisable_extension D hk)

theorem realisable_aframe_fine (D : ConvertibleDesign) (hj : 0 < D.hinge.detents) :
    Realisable (fine D .aFrame) (Asm.aframeClosed.expand Comp.decomp) :=
  Realisable.expand_iff.2 (realisable_aframe D hj)

theorem realisable_stowed_fine (D : ConvertibleDesign) :
    Realisable (fine D .stowed) (Asm.stowedClosed.expand Comp.decomp) :=
  Realisable.expand_iff.2 (realisable_stowed D)

end Conv
end LadderCat
