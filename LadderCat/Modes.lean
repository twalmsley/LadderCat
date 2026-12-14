import LadderCat.Hidden
import LadderCat.Convertible
import LadderCat.Operation

/-!
# Per-mode requirements, including hidden joint values

Each operating mode now has a requirement, and each is a statement about the values at the
*mated* joints of the corresponding closed assembly, i.e. exactly the hidden connect values:

| mode | assembly | requirement on the hidden joint values |
|---|---|---|
| extended | `extensionClosed` | every slide overlap ≥ `minOverlap` (engagement strength) |
| aFrame | `aframeClosed` | every hinge angle in `[minAngle, maxAngle]` |
| stowed | `extensionClosed` | every slide overlap ≤ `maxStowed` |

The stowed requirement is a bound on the *nested length*: at the fully nested pin hole the
overlap equals the half length, which is the stowed length, and it is the largest overlap
the slide can show (`SlideDesign.overlapAt_le_stowedLength`). So an upper bound on every
hidden overlap bounds the stowed length. It is a *hidden-value* requirement: the overlap at
a mated joint is invisible in the closed assembly's interface, so before `Hidden.lean` the
model could not state it.

Not modelled: a folded (flat) hinge position. The hinge design has only lock detents, so the
stowed requirement concerns length only.
-/

namespace LadderCat

/-- Per-port predicate constraining only slide ports (both colours); other ports free. -/
def slideP (f : ℕ → Prop) : (a : PortColor) → PortVal a → Prop
  | .slideIn, x => f x
  | .slideOut, x => f x
  | _, _ => True

/-- Per-port predicate constraining only hinge ports (both colours); other ports free. -/
def hingeP (f : ℕ → Prop) : (a : PortColor) → PortVal a → Prop
  | .hingeFront, x => f x
  | .hingeRear, x => f x
  | _, _ => True

/-! ## Leaf contracts at the fine level -/

theorem fine_leaves_slideP (D : ConvertibleDesign) (f : ℕ → Prop)
    (hf : ∀ k < D.slide.holes, f (D.slide.overlapAt k)) :
    ∀ c, (c = .railIn ∨ c = .railOut ∨ c = .rung) →
      ∀ v ∈ Conv.fine D c, AllPorts (slideP f) c.ports v := by
  intro c hc v hv
  rcases hc with rfl | rfl | rfl
  · obtain ⟨k, hk, j, hj, h1, h2, h3⟩ := hv
    refine ⟨trivial, ?_, trivial, trivial⟩
    show f v.2.1
    rw [h2]; exact hf k hk
  · obtain ⟨k, hk, j, hj, h1, h2, h3⟩ := hv
    refine ⟨trivial, ?_, trivial, trivial⟩
    show f v.2.1
    rw [h2]; exact hf k hk
  · exact ⟨trivial, trivial, trivial⟩

theorem fine_leaves_hingeP (D : ConvertibleDesign) (f : ℕ → Prop)
    (hf : ∀ j < D.hinge.detents, f (D.hinge.angleAt j)) :
    ∀ c, (c = .railIn ∨ c = .railOut ∨ c = .rung) →
      ∀ v ∈ Conv.fine D c, AllPorts (hingeP f) c.ports v := by
  intro c hc v hv
  rcases hc with rfl | rfl | rfl
  · obtain ⟨k, hk, j, hj, h1, h2, h3⟩ := hv
    refine ⟨trivial, trivial, ?_, trivial⟩
    show f v.2.2.1
    rw [h3]; exact hf j hj
  · obtain ⟨k, hk, j, hj, h1, h2, h3⟩ := hv
    refine ⟨trivial, trivial, ?_, trivial⟩
    show f v.2.2.1
    rw [h3]; exact hf j hj
  · exact ⟨trivial, trivial, trivial⟩

theorem extension_used : ∀ c, (Asm.extensionClosed.expand Comp.decomp).usesB c = true →
    (c = .railIn ∨ c = .railOut ∨ c = .rung) := by
  intro c; cases c <;> decide

theorem aframe_used : ∀ c, (Asm.aframeClosed.expand Comp.decomp).usesB c = true →
    (c = .railIn ∨ c = .railOut ∨ c = .rung) := by
  intro c; cases c <;> decide

/-! ## Hidden joint values in each closed assembly -/

/-- Every hidden slide value in extension mode satisfies `f`, if every pin hole's overlap does. -/
theorem extension_hidden_slide (D : ConvertibleDesign) (f : ℕ → Prop)
    (hf : ∀ k < D.slide.holes, f (D.slide.overlapAt k)) :
    (Asm.extensionClosed.expand Comp.decomp).HiddenOK (Conv.fine D) (slideP f) :=
  Asm.HiddenOK.of_leaves fun c hc => fine_leaves_slideP D f hf c (extension_used c hc)

/-- Every hidden hinge value in A-frame mode satisfies `f`, if every detent's angle does. -/
theorem aframe_hidden_hinge (D : ConvertibleDesign) (f : ℕ → Prop)
    (hf : ∀ j < D.hinge.detents, f (D.hinge.angleAt j)) :
    (Asm.aframeClosed.expand Comp.decomp).HiddenOK (Conv.fine D) (hingeP f) :=
  Asm.HiddenOK.of_leaves fun c hc => fine_leaves_hingeP D f hf c (aframe_used c hc)

/-! ## Stowed length -/

/-- Stowed length: the halves fully nested, so the length of one half. -/
def SlideDesign.stowedLength (d : SlideDesign) : ℕ := d.halfLen

theorem SlideDesign.overlapAt_le_stowedLength (d : SlideDesign) (k : ℕ) :
    d.overlapAt k ≤ d.stowedLength := Nat.sub_le _ _

/-- Hole 0 is fully nested: its overlap *is* the stowed length. -/
theorem SlideDesign.overlapAt_zero (d : SlideDesign) : d.overlapAt 0 = d.stowedLength := by
  simp [SlideDesign.overlapAt, SlideDesign.stowedLength]

/-- The arithmetic obligation for the stowed requirement. -/
theorem SlideDesign.stowed_arith (d : SlideDesign) (L : ℕ) (h : d.stowedLength ≤ L) :
    ∀ k < d.holes, d.overlapAt k ≤ L :=
  fun k _ => (d.overlapAt_le_stowedLength k).trans h

/-- Conversely, with at least one hole, bounding every overlap bounds the stowed length. -/
theorem SlideDesign.stowedLength_le (d : SlideDesign) (L : ℕ) (h0 : 0 < d.holes)
    (h : ∀ k < d.holes, d.overlapAt k ≤ L) : d.stowedLength ≤ L := by
  rw [← d.overlapAt_zero]; exact h 0 h0

/-! ## Exactness at the coarse level

Hidden-value requirements are not only sufficient-checkable; at the coarse level they are
*exactly* characterised by the design parameters, so they are neither vacuous nor stronger
than the arithmetic. -/

theorem extension_used_coarse : ∀ c, Asm.extensionClosed.usesB c = true →
    (c = .innerHalf ∨ c = .outerHalf) := by
  intro c; cases c <;> decide

theorem aframe_used_coarse : ∀ c, Asm.aframeClosed.usesB c = true →
    (c = .innerHalf ∨ c = .outerHalf) := by
  intro c; cases c <;> decide

/-- The tap really sees the joint: for every pin hole there is a behaviour of the closed
extension assembly whose hidden slide value is that hole's overlap. -/
theorem extension_tapped_witness (D : ConvertibleDesign) {k : ℕ} (hk : k < D.slide.holes)
    (hj : 0 < D.hinge.detents) :
    ∃ p ∈ Asm.extensionClosed.evalT (Conv.behaviour D),
      (⟨.slideIn, D.slide.overlapAt k⟩ : HVal) ∈ p.2 := by
  refine ⟨((D.hinge.angleAt 0, D.hinge.angleAt 0, D.hinge.angleAt 0, D.hinge.angleAt 0, ()),
    [(⟨.slideOut, D.slide.overlapAt k⟩ : HVal), ⟨.slideIn, D.slide.overlapAt k⟩]), ?_, by simp⟩
  simp [Asm.extensionClosed, Asm.halves, Asm.evalT, TSpec.connect, TSpec.swap, TSpec.rot,
    TSpec.par, Vals.split, Agree]
  refine ⟨?_, ?_, rfl⟩
  · exact (Conv.halfIn_iff D _).2 ⟨k, hk, 0, hj, rfl, rfl, rfl, rfl⟩
  · exact (Conv.halfOut_iff D _).2 ⟨k, hk, 0, hj, rfl, rfl, rfl, rfl⟩

/-- **Exact characterisation.** A per-slide-port requirement on the *hidden* overlaps of the
closed extension assembly holds iff it holds at every pin hole's overlap. -/
theorem extension_hidden_iff (D : ConvertibleDesign) (hj : 0 < D.hinge.detents)
    (f : ℕ → Prop) :
    (Asm.extensionClosed).HiddenOK (Conv.behaviour D) (slideP f) ↔
      ∀ k < D.slide.holes, f (D.slide.overlapAt k) := by
  constructor
  · intro h k hk
    obtain ⟨p, hp, hm⟩ := extension_tapped_witness D hk hj
    exact h p hp _ hm
  · intro hf
    refine Asm.HiddenOK.of_leaves fun c hc => ?_
    rcases extension_used_coarse c hc with rfl | rfl
    · rintro ⟨a, b, c, d, u⟩ hv
      obtain ⟨k, hk, j, hj', h1, h2, h3, h4⟩ := (Conv.halfIn_iff D (a, b, c, d, u)).1 hv
      dsimp only at h1 h2 h3 h4
      refine ⟨?_, trivial, ?_, trivial, trivial⟩
      · show f a; rw [h1]; exact hf k hk
      · show f c; rw [h3]; exact hf k hk
    · rintro ⟨a, b, c, d, u⟩ hv
      obtain ⟨k, hk, j, hj', h1, h2, h3, h4⟩ := (Conv.halfOut_iff D (a, b, c, d, u)).1 hv
      dsimp only at h1 h2 h3 h4
      refine ⟨?_, trivial, ?_, trivial, trivial⟩
      · show f a; rw [h1]; exact hf k hk
      · show f c; rw [h3]; exact hf k hk

/-- Likewise in A-frame mode, for every detent. -/
theorem aframe_tapped_witness (D : ConvertibleDesign) (hk : 0 < D.slide.holes) {j : ℕ}
    (hj : j < D.hinge.detents) :
    ∃ p ∈ Asm.aframeClosed.evalT (Conv.behaviour D),
      (⟨.hingeFront, D.hinge.angleAt j⟩ : HVal) ∈ p.2 := by
  refine ⟨((D.slide.overlapAt 0, D.slide.overlapAt 0, D.slide.overlapAt 0, D.slide.overlapAt 0,
    ()), [(⟨.hingeRear, D.hinge.angleAt j⟩ : HVal), ⟨.hingeFront, D.hinge.angleAt j⟩]), ?_,
    by simp⟩
  simp [Asm.aframeClosed, Asm.halves, Asm.evalT, TSpec.connect, TSpec.swap, TSpec.rot,
    TSpec.par, Vals.split, Agree]
  refine ⟨?_, ?_, rfl⟩
  · exact (Conv.halfIn_iff D _).2 ⟨0, hk, j, hj, rfl, rfl, rfl, rfl⟩
  · exact (Conv.halfOut_iff D _).2 ⟨0, hk, j, hj, rfl, rfl, rfl, rfl⟩

/-- **Exact characterisation, A-frame.** A per-hinge-port requirement on the hidden angles holds
iff it holds at every lock detent's angle. -/
theorem aframe_hidden_iff (D : ConvertibleDesign) (hk : 0 < D.slide.holes) (f : ℕ → Prop) :
    (Asm.aframeClosed).HiddenOK (Conv.behaviour D) (hingeP f) ↔
      ∀ j < D.hinge.detents, f (D.hinge.angleAt j) := by
  constructor
  · intro h j hj
    obtain ⟨p, hp, hm⟩ := aframe_tapped_witness D hk hj
    exact h p hp _ hm
  · intro hf
    refine Asm.HiddenOK.of_leaves fun c hc => ?_
    rcases aframe_used_coarse c hc with rfl | rfl
    · rintro ⟨a, b, c, d, u⟩ hv
      obtain ⟨k, hk', j, hj, h1, h2, h3, h4⟩ := (Conv.halfIn_iff D (a, b, c, d, u)).1 hv
      dsimp only at h1 h2 h3 h4
      refine ⟨trivial, ?_, trivial, ?_, trivial⟩
      · show f b; rw [h2]; exact hf j hj
      · show f d; rw [h4]; exact hf j hj
    · rintro ⟨a, b, c, d, u⟩ hv
      obtain ⟨k, hk', j, hj, h1, h2, h3, h4⟩ := (Conv.halfOut_iff D (a, b, c, d, u)).1 hv
      dsimp only at h1 h2 h3 h4
      refine ⟨trivial, ?_, trivial, ?_, trivial⟩
      · show f b; rw [h2]; exact hf j hj
      · show f d; rw [h4]; exact hf j hj

/-- The stowed requirement is *exactly* the bound on the stowed length. -/
theorem stowed_hidden_iff (D : ConvertibleDesign) (hk : 0 < D.slide.holes)
    (hj : 0 < D.hinge.detents) (L : ℕ) :
    (Asm.extensionClosed).HiddenOK (Conv.behaviour D) (slideP (· ≤ L)) ↔
      D.slide.stowedLength ≤ L :=
  (extension_hidden_iff D hj _).trans
    ⟨D.slide.stowedLength_le L hk, D.slide.stowed_arith L⟩

/-! ## Mode requirements -/

/-- A mode is *supported* when its closed assembly exists (is realisable) and meets that mode's
requirement on the hidden joint values; the extension and A-frame modes also meet the
open-interface requirement. -/
def Mode.Holds (D : ConvertibleDesign) (R : ConvertibleReq) : Mode → Prop
  | .stowed =>
      Realisable (Conv.fine D) (Asm.extensionClosed.expand Comp.decomp) ∧
      (Asm.extensionClosed.expand Comp.decomp).HiddenOK (Conv.fine D)
        (slideP (· ≤ R.maxStowed))
  | .extended =>
      Satisfies (Conv.fine D) (Asm.halves.expand Comp.decomp) (Slide.req R.minOverlap) ∧
      Realisable (Conv.fine D) (Asm.extensionClosed.expand Comp.decomp) ∧
      (Asm.extensionClosed.expand Comp.decomp).HiddenOK (Conv.fine D)
        (slideP (R.minOverlap ≤ ·))
  | .aFrame =>
      Satisfies (Conv.fine D) (Asm.halves.expand Comp.decomp) (Hinge.req R.minAngle R.maxAngle) ∧
      Realisable (Conv.fine D) (Asm.aframeClosed.expand Comp.decomp) ∧
      (Asm.aframeClosed.expand Comp.decomp).HiddenOK (Conv.fine D)
        (hingeP (Hinge.Ok R.minAngle R.maxAngle))

/-- **All three modes hold from four arithmetic obligations** (and non-emptiness). -/
theorem modes_hold (D : ConvertibleDesign) (R : ConvertibleReq)
    (hk : 0 < D.slide.holes) (hj : 0 < D.hinge.detents)
    (hs : ∀ k < D.slide.holes, R.minOverlap ≤ D.slide.overlapAt k)
    (hst : D.slide.stowedLength ≤ R.maxStowed)
    (hh : ∀ j < D.hinge.detents, Hinge.Ok R.minAngle R.maxAngle (D.hinge.angleAt j)) (m : Mode) :
    Mode.Holds D R m := by
  cases m with
  | stowed =>
    exact ⟨Conv.realisable_extension_fine D hk hj,
      extension_hidden_slide D _ (D.slide.stowed_arith _ hst)⟩
  | extended =>
    exact ⟨Slide.fine_satisfies D _ hs, Conv.realisable_extension_fine D hk hj,
      extension_hidden_slide D _ hs⟩
  | aFrame =>
    exact ⟨Hinge.fine_satisfies D _ _ hh, Conv.realisable_aframe_fine D hk hj,
      aframe_hidden_hinge D _ hh⟩

theorem modes_hold_D0 (m : Mode) : Mode.Holds D0 R0 m :=
  modes_hold D0 R0 (by decide) (by decide) Slide.s0_arith (by decide) Hinge.h0_arith m

/-- A design whose halves are too long is *detected* by the hidden-value requirement. -/
def Dlong : ConvertibleDesign := ⟨{ halfLen := 3000, pitch := 300, holes := 6 }, Hinge.h0⟩

theorem Dlong_not_stowable :
    ¬ (Asm.extensionClosed).HiddenOK (Conv.behaviour Dlong) (slideP (· ≤ R0.maxStowed)) := by
  rw [stowed_hidden_iff _ (by decide) (by decide)]
  decide

theorem D0_stowable :
    (Asm.extensionClosed).HiddenOK (Conv.behaviour D0) (slideP (· ≤ R0.maxStowed)) := by
  rw [stowed_hidden_iff _ (by decide) (by decide)]
  decide

end LadderCat
