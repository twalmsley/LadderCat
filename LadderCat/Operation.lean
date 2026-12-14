import Mathlib.Tactic.Common

/-!
# Operation: configurations as a labelled transition system

An individual ladder moves between configurations. The IES reading (see `IES.lean`) is that
each configuration the individual is in over some period is a `State` of that individual.
Safety invariants (invented, EN 131-shaped): when loaded and extended, at least two lock pins
are engaged; when loaded in A-frame mode, at least one lock (the spreader) is engaged. `pins`
counts engaged locks in whichever mode the ladder is in.
-/

namespace LadderCat

inductive Mode
  | stowed | aFrame | extended
  deriving DecidableEq, Repr

structure Cfg where
  mode : Mode
  pins : ℕ
  loaded : Bool
  deriving DecidableEq, Repr

inductive Act
  | toAFrame | extend | stow | engagePin | releasePin | load | unload
  deriving DecidableEq, Repr

/-- Transition relation; guards encode the operating rules. Locks can only be engaged or
released, and the ladder loaded, when it is not stowed. -/
inductive Move : Cfg → Act → Cfg → Prop
  | toAFrame (p) : Move ⟨.stowed, p, false⟩ .toAFrame ⟨.aFrame, p, false⟩
  | extend (p) : Move ⟨.stowed, p, false⟩ .extend ⟨.extended, p, false⟩
  | stow (m p) : m ≠ .stowed → Move ⟨m, p, false⟩ .stow ⟨.stowed, 0, false⟩
  | engagePin (m p l) : m ≠ .stowed → p < 2 → Move ⟨m, p, l⟩ .engagePin ⟨m, p + 1, l⟩
  | releasePin (m p) : m ≠ .stowed → 0 < p → Move ⟨m, p, false⟩ .releasePin ⟨m, p - 1, false⟩
  | load (m p) : m ≠ .stowed → (m = .extended → 2 ≤ p) → (m = .aFrame → 1 ≤ p) → Move ⟨m, p, false⟩ .load ⟨m, p, true⟩
  | unload (m p) : Move ⟨m, p, true⟩ .unload ⟨m, p, false⟩

def Safe (c : Cfg) : Prop :=
  (c.loaded = true → c.mode = .extended → 2 ≤ c.pins) ∧
  (c.loaded = true → c.mode = .aFrame → 1 ≤ c.pins)

/-- Every move preserves the safety invariants. -/
theorem Move.safe_preserved {c c' : Cfg} {a : Act} (h : Move c a c') (hs : Safe c) : Safe c' := by
  obtain ⟨h1, h2⟩ := hs
  cases h with
  | toAFrame => exact ⟨fun hl => by simp at hl, fun hl => by simp at hl⟩
  | extend => exact ⟨fun hl => by simp at hl, fun hl => by simp at hl⟩
  | stow => exact ⟨fun hl => by simp at hl, fun hl => by simp at hl⟩
  | engagePin m p l _ hp =>
    refine ⟨fun hl hm => ?_, fun hl hm => ?_⟩
    · have := h1 hl hm; dsimp only at this ⊢; omega
    · have := h2 hl hm; dsimp only at this ⊢; omega
  | releasePin => exact ⟨fun hl => by simp at hl, fun hl => by simp at hl⟩
  | load m p _ hg1 hg2 => exact ⟨fun _ hm => hg1 hm, fun _ hm => hg2 hm⟩
  | unload => exact ⟨fun hl => by simp at hl, fun hl => by simp at hl⟩

end LadderCat
