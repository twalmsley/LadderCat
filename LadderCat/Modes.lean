import LadderCat.Hidden
import LadderCat.Capability
import LadderCat.TappedExpand
import LadderCat.Convertible
import LadderCat.Operation

/-!
# Per-mode requirements, including hidden joint values

Each operating mode has its own configurations (`ConvertibleDesign.configs`) and its own
closed assembly, and a requirement on that assembly's *hidden joint values*:

| mode | assembly | configurations | requirement on the hidden joint values |
|---|---|---|---|
| extended | `extensionClosed` | any pin hole, hinge folded | every slide overlap ≥ `minOverlap` |
| aFrame | `aframeClosed` | nested, any lock detent | every hinge angle in `[minAngle, maxAngle]` |
| stowed | `stowedClosed` | nested and folded | slide overlap ≤ `maxStowed` *and* hinge angle ≤ `maxFold` |

The stowed requirement is "the ladder folds flat and is no longer than `maxStowed`". It could
not be stated before there was a folded hinge position, and cannot be expressed without
mode-dependent configurations: the folded position would break the A-frame window if every
mode shared one set of configurations.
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

/-- Capability predicates: the joint is a slide (resp. hinge) joint reading `f`. -/
def slideQ (f : ℕ → Prop) : (a : PortColor) → PortVal a → Prop
  | .slideIn, x => f x
  | .slideOut, x => f x
  | _, _ => False

def hingeQ (f : ℕ → Prop) : (a : PortColor) → PortVal a → Prop
  | .hingeFront, x => f x
  | .hingeRear, x => f x
  | _, _ => False

theorem not_slideQ_iff (f : ℕ → Prop) (a : PortColor) (x : PortVal a) :
    ¬ slideQ f a x ↔ slideP (fun y => ¬ f y) a x := by
  cases a <;> simp [slideQ, slideP]

theorem not_hingeQ_iff (f : ℕ → Prop) (a : PortColor) (x : PortVal a) :
    ¬ hingeQ f a x ↔ hingeP (fun y => ¬ f y) a x := by
  cases a <;> simp [hingeQ, hingeP]

/-- The stowed requirement on a joint value: slides at most `L`, hinges at most `F`. -/
def stowP (L F : ℕ) : (a : PortColor) → PortVal a → Prop :=
  fun a x => slideP (· ≤ L) a x ∧ hingeP (· ≤ F) a x

/-! ## Leaf contracts at the fine level, for any set of configurations -/

theorem fineS_leaves_slideP (D : ConvertibleDesign) (S : Set (ℕ × ℕ)) (f : ℕ → Prop)
    (hf : ∀ c ∈ S, f (D.slide.overlapAt c.1)) :
    ∀ c, (c = .railIn ∨ c = .railOut ∨ c = .rung) →
      ∀ v ∈ Conv.fineS D S c, AllPorts (slideP f) c.ports v := by
  intro c hc v hv
  rcases hc with rfl | rfl | rfl
  · obtain ⟨c0, hc0, h1, h2, h3⟩ := hv
    refine ⟨trivial, ?_, trivial, trivial⟩
    show f v.2.1
    rw [h2]; exact hf c0 hc0
  · obtain ⟨c0, hc0, h1, h2, h3⟩ := hv
    refine ⟨trivial, ?_, trivial, trivial⟩
    show f v.2.1
    rw [h2]; exact hf c0 hc0
  · exact ⟨trivial, trivial, trivial⟩

theorem fineS_leaves_hingeP (D : ConvertibleDesign) (S : Set (ℕ × ℕ)) (f : ℕ → Prop)
    (hf : ∀ c ∈ S, f (D.hinge.posAngle c.2)) :
    ∀ c, (c = .railIn ∨ c = .railOut ∨ c = .rung) →
      ∀ v ∈ Conv.fineS D S c, AllPorts (hingeP f) c.ports v := by
  intro c hc v hv
  rcases hc with rfl | rfl | rfl
  · obtain ⟨c0, hc0, h1, h2, h3⟩ := hv
    refine ⟨trivial, trivial, ?_, trivial⟩
    show f v.2.2.1
    rw [h3]; exact hf c0 hc0
  · obtain ⟨c0, hc0, h1, h2, h3⟩ := hv
    refine ⟨trivial, trivial, ?_, trivial⟩
    show f v.2.2.1
    rw [h3]; exact hf c0 hc0
  · exact ⟨trivial, trivial, trivial⟩

theorem extension_used : ∀ c, (Asm.extensionClosed.expand Comp.decomp).usesB c = true →
    (c = .railIn ∨ c = .railOut ∨ c = .rung) := by
  intro c; cases c <;> decide

theorem aframe_used : ∀ c, (Asm.aframeClosed.expand Comp.decomp).usesB c = true →
    (c = .railIn ∨ c = .railOut ∨ c = .rung) := by
  intro c; cases c <;> decide

theorem stowed_used : ∀ c, (Asm.stowedClosed.expand Comp.decomp).usesB c = true →
    (c = .railIn ∨ c = .railOut ∨ c = .rung) := by
  intro c; cases c <;> decide

/-! ## Hidden joint values in each closed assembly (sufficiency, fine level) -/

theorem extension_hidden_slide (D : ConvertibleDesign) (f : ℕ → Prop)
    (hf : ∀ k < D.slide.holes, f (D.slide.overlapAt k)) :
    (Asm.extensionClosed.expand Comp.decomp).HiddenOK (Conv.fine D .extended) (slideP f) :=
  Asm.HiddenOK.of_leaves fun c hc =>
    fineS_leaves_slideP D (D.configs .extended) f
      (fun c0 hc0 => by obtain ⟨hk, _⟩ := hc0; exact hf c0.1 hk) c (extension_used c hc)

theorem aframe_hidden_hinge (D : ConvertibleDesign) (f : ℕ → Prop)
    (hf : ∀ j < D.hinge.detents, f (D.hinge.angleAt j)) :
    (Asm.aframeClosed.expand Comp.decomp).HiddenOK (Conv.fine D .aFrame) (hingeP f) :=
  Asm.HiddenOK.of_leaves fun c hc =>
    fineS_leaves_hingeP D (D.configs .aFrame) f
      (fun c0 hc0 => by
        obtain ⟨_, hj⟩ := hc0
        rw [D.hinge.posAngle_lock hj]; exact hf c0.2 hj) c (aframe_used c hc)

theorem stowed_hidden (D : ConvertibleDesign) (L F : ℕ) (hL : D.slide.stowedLength ≤ L)
    (hF : D.hinge.foldAngle ≤ F) :
    (Asm.stowedClosed.expand Comp.decomp).HiddenOK (Conv.fine D .stowed) (stowP L F) :=
  Asm.HiddenOK.of_leaves fun c hc v hv => by
    show AllPorts (fun a x => slideP (· ≤ L) a x ∧ hingeP (· ≤ F) a x) c.ports v
    refine (AllPorts_and _ _ _ _).2 ⟨?_, ?_⟩
    · refine fineS_leaves_slideP D (D.configs .stowed) (· ≤ L) ?_ c (stowed_used c hc) v hv
      intro c0 hc0
      have : c0 = (0, D.hinge.detents) := hc0
      subst this
      show D.slide.overlapAt 0 ≤ L
      rw [D.slide.overlapAt_zero]; exact hL
    · refine fineS_leaves_hingeP D (D.configs .stowed) (· ≤ F) ?_ c (stowed_used c hc) v hv
      intro c0 hc0
      have : c0 = (0, D.hinge.detents) := hc0
      subst this
      show D.hinge.posAngle D.hinge.detents ≤ F
      rw [D.hinge.posAngle_fold]; exact hF

/-! ## Exactness at the coarse level

Hidden-value requirements are not only checkable by sufficiency; at the coarse level they are
*exactly* characterised by the design parameters, so they are neither vacuous nor stronger
than the arithmetic. -/

theorem extension_used_coarse : ∀ c, Asm.extensionClosed.usesB c = true →
    (c = .innerHalf ∨ c = .outerHalf) := by
  intro c; cases c <;> decide

theorem aframe_used_coarse : ∀ c, Asm.aframeClosed.usesB c = true →
    (c = .innerHalf ∨ c = .outerHalf) := by
  intro c; cases c <;> decide

theorem stowed_used_coarse : ∀ c, Asm.stowedClosed.usesB c = true →
    (c = .innerHalf ∨ c = .outerHalf) := by
  intro c; cases c <;> decide

/-- The tap really sees the joint: for every pin hole there is a behaviour of the closed
extension assembly whose hidden slide value is that hole's overlap. -/
theorem extension_tapped_witness (D : ConvertibleDesign) {k : ℕ} (hk : k < D.slide.holes) :
    ∃ p ∈ Asm.extensionClosed.evalT (Conv.behaviour D .extended),
      (⟨.slideIn, D.slide.overlapAt k⟩ : HVal) ∈ p.2 := by
  refine ⟨((D.hinge.posAngle D.hinge.detents, D.hinge.posAngle D.hinge.detents,
    D.hinge.posAngle D.hinge.detents, D.hinge.posAngle D.hinge.detents, ()),
    [(⟨.slideOut, D.slide.overlapAt k⟩ : HVal), ⟨.slideIn, D.slide.overlapAt k⟩]), ?_, by simp⟩
  simp [Asm.extensionClosed, Asm.halves, Asm.evalT, TSpec.connect, TSpec.swap, TSpec.rot,
    TSpec.par, Vals.split, Agree]
  refine ⟨?_, ?_, rfl⟩
  · exact (Conv.halfIn_iff D _ _).2 ⟨(k, D.hinge.detents), ⟨hk, rfl⟩, rfl, rfl, rfl, rfl⟩
  · exact (Conv.halfOut_iff D _ _).2 ⟨(k, D.hinge.detents), ⟨hk, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- **Exact characterisation.** A per-slide-port requirement on the *hidden* overlaps of the
closed extension assembly holds iff it holds at every pin hole's overlap. -/
theorem extension_hidden_iff (D : ConvertibleDesign) (f : ℕ → Prop) :
    (Asm.extensionClosed).HiddenOK (Conv.behaviour D .extended) (slideP f) ↔
      ∀ k < D.slide.holes, f (D.slide.overlapAt k) := by
  constructor
  · intro h k hk
    obtain ⟨p, hp, hm⟩ := extension_tapped_witness D hk
    exact h p hp _ hm
  · intro hf
    refine Asm.HiddenOK.of_leaves fun c hc => ?_
    rcases extension_used_coarse c hc with rfl | rfl
    · rintro ⟨a, b, c, d, u⟩ hv
      obtain ⟨⟨k, j⟩, ⟨hk, hj⟩, h1, h2, h3, h4⟩ := (Conv.halfIn_iff D _ (a, b, c, d, u)).1 hv
      dsimp only at h1 h2 h3 h4
      refine ⟨?_, trivial, ?_, trivial, trivial⟩
      · show f a; rw [h1]; exact hf k hk
      · show f c; rw [h3]; exact hf k hk
    · rintro ⟨a, b, c, d, u⟩ hv
      obtain ⟨⟨k, j⟩, ⟨hk, hj⟩, h1, h2, h3, h4⟩ := (Conv.halfOut_iff D _ (a, b, c, d, u)).1 hv
      dsimp only at h1 h2 h3 h4
      refine ⟨?_, trivial, ?_, trivial, trivial⟩
      · show f a; rw [h1]; exact hf k hk
      · show f c; rw [h3]; exact hf k hk

/-- Likewise in A-frame mode, for every detent. -/
theorem aframe_tapped_witness (D : ConvertibleDesign) {j : ℕ} (hj : j < D.hinge.detents) :
    ∃ p ∈ Asm.aframeClosed.evalT (Conv.behaviour D .aFrame),
      (⟨.hingeFront, D.hinge.posAngle j⟩ : HVal) ∈ p.2 := by
  refine ⟨((D.slide.overlapAt 0, D.slide.overlapAt 0, D.slide.overlapAt 0, D.slide.overlapAt 0,
    ()), [(⟨.hingeRear, D.hinge.posAngle j⟩ : HVal), ⟨.hingeFront, D.hinge.posAngle j⟩]), ?_,
    by simp⟩
  simp [Asm.aframeClosed, Asm.halves, Asm.evalT, TSpec.connect, TSpec.swap, TSpec.rot,
    TSpec.par, Vals.split, Agree]
  refine ⟨?_, ?_, rfl⟩
  · exact (Conv.halfIn_iff D _ _).2 ⟨(0, j), ⟨rfl, hj⟩, rfl, rfl, rfl, rfl⟩
  · exact (Conv.halfOut_iff D _ _).2 ⟨(0, j), ⟨rfl, hj⟩, rfl, rfl, rfl, rfl⟩

/-- **Exact characterisation, A-frame.** -/
theorem aframe_hidden_iff (D : ConvertibleDesign) (f : ℕ → Prop) :
    (Asm.aframeClosed).HiddenOK (Conv.behaviour D .aFrame) (hingeP f) ↔
      ∀ j < D.hinge.detents, f (D.hinge.angleAt j) := by
  constructor
  · intro h j hj
    obtain ⟨p, hp, hm⟩ := aframe_tapped_witness D hj
    have := h p hp _ hm
    rwa [D.hinge.posAngle_lock hj] at this
  · intro hf
    refine Asm.HiddenOK.of_leaves fun c hc => ?_
    rcases aframe_used_coarse c hc with rfl | rfl
    · rintro ⟨a, b, c, d, u⟩ hv
      obtain ⟨⟨k, j⟩, ⟨hk, hj⟩, h1, h2, h3, h4⟩ := (Conv.halfIn_iff D _ (a, b, c, d, u)).1 hv
      dsimp only at h1 h2 h3 h4
      rw [D.hinge.posAngle_lock hj] at h2 h4
      refine ⟨trivial, ?_, trivial, ?_, trivial⟩
      · show f b; rw [h2]; exact hf j hj
      · show f d; rw [h4]; exact hf j hj
    · rintro ⟨a, b, c, d, u⟩ hv
      obtain ⟨⟨k, j⟩, ⟨hk, hj⟩, h1, h2, h3, h4⟩ := (Conv.halfOut_iff D _ (a, b, c, d, u)).1 hv
      dsimp only at h1 h2 h3 h4
      rw [D.hinge.posAngle_lock hj] at h2 h4
      refine ⟨trivial, ?_, trivial, ?_, trivial⟩
      · show f b; rw [h2]; exact hf j hj
      · show f d; rw [h4]; exact hf j hj

/-- The stowed assembly's tap sees both the nested overlap and the folded angle. -/
theorem stowed_tapped_witness (D : ConvertibleDesign) :
    ∃ p ∈ Asm.stowedClosed.evalT (Conv.behaviour D .stowed),
      (⟨.slideIn, D.slide.overlapAt 0⟩ : HVal) ∈ p.2 ∧
      (⟨.hingeFront, D.hinge.posAngle D.hinge.detents⟩ : HVal) ∈ p.2 := by
  refine ⟨((), [(⟨.hingeFront, D.hinge.posAngle D.hinge.detents⟩ : HVal),
    ⟨.hingeFront, D.hinge.posAngle D.hinge.detents⟩, ⟨.slideOut, D.slide.overlapAt 0⟩,
    ⟨.slideIn, D.slide.overlapAt 0⟩]), ?_, by simp, by simp⟩
  simp [Asm.stowedClosed, Asm.extensionClosed, Asm.halves, Asm.evalT, TSpec.connect,
    TSpec.swap, TSpec.rot, TSpec.par, Vals.split, Agree]
  refine ⟨?_, ?_, rfl⟩
  · exact (Conv.halfIn_iff D _ _).2 ⟨(0, D.hinge.detents), rfl, rfl, rfl, rfl, rfl⟩
  · exact (Conv.halfOut_iff D _ _).2 ⟨(0, D.hinge.detents), rfl, rfl, rfl, rfl, rfl⟩

/-- **The stowed requirement is exactly the stowed length and the fold angle.** -/
theorem stowed_hidden_iff (D : ConvertibleDesign) (L F : ℕ) :
    (Asm.stowedClosed).HiddenOK (Conv.behaviour D .stowed) (stowP L F) ↔
      D.slide.stowedLength ≤ L ∧ D.hinge.foldAngle ≤ F := by
  constructor
  · intro h
    obtain ⟨p, hp, h1, h2⟩ := stowed_tapped_witness D
    have a1 := (h p hp _ h1).1
    have a2 := (h p hp _ h2).2
    refine ⟨?_, ?_⟩
    · have : D.slide.overlapAt 0 ≤ L := a1
      rwa [D.slide.overlapAt_zero] at this
    · have : D.hinge.posAngle D.hinge.detents ≤ F := a2
      rwa [D.hinge.posAngle_fold] at this
  · rintro ⟨hL, hF⟩
    refine Asm.HiddenOK.of_leaves fun c hc => ?_
    have key : ∀ (a b c' d : ℕ), a = D.slide.overlapAt 0 → b = D.hinge.posAngle D.hinge.detents →
        c' = D.slide.overlapAt 0 → d = D.hinge.posAngle D.hinge.detents →
        a ≤ L ∧ b ≤ F ∧ c' ≤ L ∧ d ≤ F := by
      intro a b c' d h1 h2 h3 h4
      rw [h1, D.slide.overlapAt_zero] at *
      rw [h2, D.hinge.posAngle_fold] at *
      subst h3 h4
      exact ⟨hL, hF, hL, hF⟩
    rcases stowed_used_coarse c hc with rfl | rfl
    · rintro ⟨a, b, c, d, u⟩ hv
      obtain ⟨c0, hc0, h1, h2, h3, h4⟩ := (Conv.halfIn_iff D _ (a, b, c, d, u)).1 hv
      have : c0 = (0, D.hinge.detents) := hc0
      subst this
      obtain ⟨k1, k2, k3, k4⟩ := key a b c d h1 h2 h3 h4
      exact ⟨⟨k1, trivial⟩, ⟨trivial, k2⟩, ⟨k3, trivial⟩, ⟨trivial, k4⟩, trivial⟩
    · rintro ⟨a, b, c, d, u⟩ hv
      obtain ⟨c0, hc0, h1, h2, h3, h4⟩ := (Conv.halfOut_iff D _ (a, b, c, d, u)).1 hv
      have : c0 = (0, D.hinge.detents) := hc0
      subst this
      obtain ⟨k1, k2, k3, k4⟩ := key a b c d h1 h2 h3 h4
      exact ⟨⟨k1, trivial⟩, ⟨trivial, k2⟩, ⟨k3, trivial⟩, ⟨trivial, k4⟩, trivial⟩

/-! ## Exactness at the fine level (via tapped expansion)

Fine-level hidden constraints imply the coarse ones (`HiddenOK.of_expand`), and the coarse
ones are exactly the arithmetic, so the fine-level sufficiency theorems are tight too. -/

theorem extension_hidden_iff_fine (D : ConvertibleDesign) (f : ℕ → Prop) :
    (Asm.extensionClosed.expand Comp.decomp).HiddenOK (Conv.fine D .extended) (slideP f) ↔
      ∀ k < D.slide.holes, f (D.slide.overlapAt k) :=
  ⟨fun h => (extension_hidden_iff D f).1 (Asm.HiddenOK.of_expand h),
   extension_hidden_slide D f⟩

theorem aframe_hidden_iff_fine (D : ConvertibleDesign) (f : ℕ → Prop) :
    (Asm.aframeClosed.expand Comp.decomp).HiddenOK (Conv.fine D .aFrame) (hingeP f) ↔
      ∀ j < D.hinge.detents, f (D.hinge.angleAt j) :=
  ⟨fun h => (aframe_hidden_iff D f).1 (Asm.HiddenOK.of_expand h),
   aframe_hidden_hinge D f⟩

theorem stowed_hidden_iff_fine (D : ConvertibleDesign) (L F : ℕ) :
    (Asm.stowedClosed.expand Comp.decomp).HiddenOK (Conv.fine D .stowed) (stowP L F) ↔
      D.slide.stowedLength ≤ L ∧ D.hinge.foldAngle ≤ F :=
  ⟨fun h => (stowed_hidden_iff D L F).1 (Asm.HiddenOK.of_expand h),
   fun h => stowed_hidden D L F h.1 h.2⟩

/-! ## Capabilities (hidden values), exact at both levels -/

/-- *Capability, extension mode*: the ladder can be set so that some slide joint reads `f`
iff some pin hole's overlap satisfies `f`. -/
theorem extension_canHide_iff (D : ConvertibleDesign) (f : ℕ → Prop) :
    (Asm.extensionClosed.expand Comp.decomp).CanHide (Conv.fine D .extended) (slideQ f) ↔
      ∃ k < D.slide.holes, f (D.slide.overlapAt k) := by
  constructor
  · intro h
    rw [Asm.canHide_iff_not_hiddenOK,
      Asm.HiddenOK.congr (not_slideQ_iff f), extension_hidden_iff_fine] at h
    push_neg at h
    exact h
  · rintro ⟨k, hk, hf⟩
    obtain ⟨p, hp, hm⟩ := extension_tapped_witness D hk
    exact Asm.CanHide.expand_of_coarse ⟨p, hp, _, hm, hf⟩

/-- *Capability, A-frame mode*: lockable at some detent whose angle satisfies `f`. -/
theorem aframe_canHide_iff (D : ConvertibleDesign) (f : ℕ → Prop) :
    (Asm.aframeClosed.expand Comp.decomp).CanHide (Conv.fine D .aFrame) (hingeQ f) ↔
      ∃ j < D.hinge.detents, f (D.hinge.angleAt j) := by
  constructor
  · intro h
    rw [Asm.canHide_iff_not_hiddenOK,
      Asm.HiddenOK.congr (not_hingeQ_iff f), aframe_hidden_iff_fine] at h
    push_neg at h
    exact h
  · rintro ⟨j, hj, hf⟩
    obtain ⟨p, hp, hm⟩ := aframe_tapped_witness D hj
    refine Asm.CanHide.expand_of_coarse ⟨p, hp, _, hm, ?_⟩
    show f (D.hinge.posAngle j)
    rw [D.hinge.posAngle_lock hj]; exact hf

/-! ## Mode requirements -/

/-- A mode is *supported* when its closed assembly exists (is realisable) and meets that mode's
requirement on the hidden joint values; the extension and A-frame modes also meet the
open-interface requirement. -/
def Mode.Holds (D : ConvertibleDesign) (R : ConvertibleReq) : Mode → Prop
  | .stowed =>
      Realisable (Conv.fine D .stowed) (Asm.stowedClosed.expand Comp.decomp) ∧
      (Asm.stowedClosed.expand Comp.decomp).HiddenOK (Conv.fine D .stowed)
        (stowP R.maxStowed R.maxFold)
  | .extended =>
      Satisfies (Conv.fine D .extended) (Asm.halves.expand Comp.decomp)
        (Slide.req R.minOverlap) ∧
      Realisable (Conv.fine D .extended) (Asm.extensionClosed.expand Comp.decomp) ∧
      (Asm.extensionClosed.expand Comp.decomp).HiddenOK (Conv.fine D .extended)
        (slideP (R.minOverlap ≤ ·)) ∧
      (Asm.extensionClosed.expand Comp.decomp).CanHide (Conv.fine D .extended)
        (slideQ (· ≤ R.reachOverlap))
  | .aFrame =>
      Satisfies (Conv.fine D .aFrame) (Asm.halves.expand Comp.decomp)
        (Hinge.req R.minAngle R.maxAngle) ∧
      Realisable (Conv.fine D .aFrame) (Asm.aframeClosed.expand Comp.decomp) ∧
      (Asm.aframeClosed.expand Comp.decomp).HiddenOK (Conv.fine D .aFrame)
        (hingeP (Hinge.Ok R.minAngle R.maxAngle)) ∧
      (Asm.aframeClosed.expand Comp.decomp).CanHide (Conv.fine D .aFrame)
        (hingeQ (Hinge.Ok R.workLo R.workHi))

/-- **All three modes hold from arithmetic obligations** (and non-emptiness). -/
theorem modes_hold (D : ConvertibleDesign) (R : ConvertibleReq)
    (hk : 0 < D.slide.holes) (hj : 0 < D.hinge.detents)
    (hs : ∀ k < D.slide.holes, R.minOverlap ≤ D.slide.overlapAt k)
    (hst : D.slide.stowedLength ≤ R.maxStowed) (hf : D.hinge.foldAngle ≤ R.maxFold)
    (hh : ∀ j < D.hinge.detents, Hinge.Ok R.minAngle R.maxAngle (D.hinge.angleAt j))
    (hr : ∃ k < D.slide.holes, D.slide.overlapAt k ≤ R.reachOverlap)
    (hw : ∃ j < D.hinge.detents, Hinge.Ok R.workLo R.workHi (D.hinge.angleAt j))
    (m : Mode) : Mode.Holds D R m := by
  cases m with
  | stowed => exact ⟨Conv.realisable_stowed_fine D, stowed_hidden D _ _ hst hf⟩
  | extended =>
    exact ⟨Slide.fine_satisfies D _ hs, Conv.realisable_extension_fine D hk,
      extension_hidden_slide D _ hs, (extension_canHide_iff D _).2 hr⟩
  | aFrame =>
    exact ⟨Hinge.fine_satisfies D _ _ hh, Conv.realisable_aframe_fine D hj,
      aframe_hidden_hinge D _ hh, (aframe_canHide_iff D _).2 hw⟩

theorem modes_hold_D0 (m : Mode) : Mode.Holds D0 R0 m :=
  modes_hold D0 R0 (by decide) (by decide) Slide.s0_arith (by decide) (by decide)
    Hinge.h0_arith (by decide) (by decide) m

/-- A design whose halves are too long is *detected* by the stowed requirement. -/
def Dlong : ConvertibleDesign := ⟨{ halfLen := 3000, pitch := 300, holes := 6 }, Hinge.h0⟩

theorem Dlong_not_stowable :
    ¬ (Asm.stowedClosed).HiddenOK (Conv.behaviour Dlong .stowed) (stowP R0.maxStowed R0.maxFold) := by
  rw [stowed_hidden_iff]; decide

/-- ... and so is one whose hinge cannot fold flat. -/
def Dstiff : ConvertibleDesign := ⟨Slide.s0, { Hinge.h0 with foldAngle := 24 }⟩

theorem Dstiff_not_stowable :
    ¬ (Asm.stowedClosed).HiddenOK (Conv.behaviour Dstiff .stowed) (stowP R0.maxStowed R0.maxFold) := by
  rw [stowed_hidden_iff]; decide

theorem D0_stowable :
    (Asm.stowedClosed).HiddenOK (Conv.behaviour D0 .stowed) (stowP R0.maxStowed R0.maxFold) := by
  rw [stowed_hidden_iff]; decide

/-- A design whose pin holes are too closely spaced to extend far is *detected* by the
capability (a constraint check alone would pass it: every overlap is large). -/
def Dshort : ConvertibleDesign := ⟨{ halfLen := 2400, pitch := 100, holes := 6 }, Hinge.h0⟩

theorem Dshort_meets_overlap_constraint :
    (Asm.extensionClosed.expand Comp.decomp).HiddenOK (Conv.fine Dshort .extended)
      (slideP (R0.minOverlap ≤ ·)) := by
  rw [extension_hidden_iff_fine]; decide

theorem Dshort_not_extendable :
    ¬ (Asm.extensionClosed.expand Comp.decomp).CanHide (Conv.fine Dshort .extended)
      (slideQ (· ≤ R0.reachOverlap)) := by
  rw [extension_canHide_iff]; decide

end LadderCat
