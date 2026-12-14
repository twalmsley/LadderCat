import Mathlib.Tactic.Common

/-!
# Operation: configurations as a labelled transition system

An individual ladder moves between configurations. The IES reading (see `IES.lean`) is that
each configuration the individual is in over some period is a `State` of that individual.
Safety invariant (invented, EN 131-shaped): when loaded and extended, at least two lock pins
are engaged.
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

/-- Transition relation; guards encode the operating rules. -/
inductive Move : Cfg → Act → Cfg → Prop
  | toAFrame (p) : Move ⟨.stowed, p, false⟩ .toAFrame ⟨.aFrame, p, false⟩
  | extend (p) : Move ⟨.stowed, p, false⟩ .extend ⟨.extended, p, false⟩
  | stow (m p) : m ≠ .stowed → Move ⟨m, p, false⟩ .stow ⟨.stowed, 0, false⟩
  | engagePin (m p l) : p < 2 → Move ⟨m, p, l⟩ .engagePin ⟨m, p + 1, l⟩
  | releasePin (m p) : 0 < p → Move ⟨m, p, false⟩ .releasePin ⟨m, p - 1, false⟩
  | load (m p) : (m = .extended → 2 ≤ p) → Move ⟨m, p, false⟩ .load ⟨m, p, true⟩
  | unload (m p) : Move ⟨m, p, true⟩ .unload ⟨m, p, false⟩

def Safe (c : Cfg) : Prop := c.loaded = true → c.mode = .extended → 2 ≤ c.pins

/-- Every move preserves the safety invariant. -/
theorem Move.safe_preserved {c c' : Cfg} {a : Act} (h : Move c a c') (hs : Safe c) : Safe c' := by
  cases h with
  | toAFrame => intro hl; simp at hl
  | extend => intro hl; simp at hl
  | stow => intro hl; simp at hl
  | engagePin m p l hp => intro hl hm; have := hs hl hm; dsimp only at this ⊢; omega
  | releasePin => intro hl; simp at hl
  | load m p hg => intro _ hm; exact hg hm
  | unload => intro hl; simp at hl

end LadderCat
