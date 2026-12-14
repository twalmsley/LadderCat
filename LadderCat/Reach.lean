import LadderCat.Operation

/-!
# Safety on reachable configurations

`Move.safe_preserved` says every move preserves `Safe`. Here we add the initial configuration
(stowed, no pins, unloaded) and the reachability relation, and prove:

* `Reach.safe`: every reachable configuration is safe (induction on the run);
* `reach_iff`: reachability is *exactly* characterised by a decidable invariant, so the safety
  claim is not vacuous: the reachable set is large (every safe, structurally sensible
  configuration is reachable) and the unsafe ones are excluded for a stated reason.
-/

namespace LadderCat

/-- The initial configuration: stowed, no locks engaged, unloaded. -/
def Cfg.init : Cfg := ⟨.stowed, 0, false⟩

/-- Reachable from `init` by a finite sequence of moves. -/
inductive Reach : Cfg → Prop
  | init : Reach Cfg.init
  | step {c c' : Cfg} {a : Act} : Reach c → Move c a c' → Reach c'

theorem Cfg.init_safe : Safe Cfg.init := ⟨fun h => by simp [Cfg.init] at h,
  fun h => by simp [Cfg.init] at h⟩

/-- **Safety of every reachable configuration.** -/
theorem Reach.safe {c : Cfg} (h : Reach c) : Safe c := by
  induction h with
  | init => exact Cfg.init_safe
  | step _ hm ih => exact hm.safe_preserved ih

/-- Corollary in the operating rules' own words. -/
theorem Reach.loaded_extended_pinned {c : Cfg} (h : Reach c) (hl : c.loaded = true)
    (hm : c.mode = .extended) : 2 ≤ c.pins :=
  h.safe.1 hl hm

theorem Reach.loaded_aFrame_locked {c : Cfg} (h : Reach c) (hl : c.loaded = true)
    (hm : c.mode = .aFrame) : 1 ≤ c.pins :=
  h.safe.2 hl hm

/-- Structural invariant: at most two locks; stowed means no locks and unloaded. -/
def Shape (c : Cfg) : Prop :=
  c.pins ≤ 2 ∧ (c.mode = .stowed → c.pins = 0 ∧ c.loaded = false)

theorem Move.shape_preserved {c c' : Cfg} {a : Act} (h : Move c a c') (hs : Shape c) :
    Shape c' := by
  obtain ⟨h1, h2⟩ := hs
  cases h with
  | toAFrame => exact ⟨h1, fun h => by simp at h⟩
  | extend => exact ⟨h1, fun h => by simp at h⟩
  | stow => exact ⟨by simp, fun _ => ⟨rfl, rfl⟩⟩
  | engagePin m p l hne hp =>
    exact ⟨by dsimp only; omega, fun hm => absurd hm hne⟩
  | releasePin m p hne hp =>
    exact ⟨by dsimp only at h1 ⊢; omega, fun hm => absurd hm hne⟩
  | load m p hne hg1 hg2 => exact ⟨h1, fun hm => absurd hm hne⟩
  | unload m p => exact ⟨h1, fun hm => ⟨(h2 hm).1, rfl⟩⟩

theorem Reach.shape {c : Cfg} (h : Reach c) : Shape c := by
  induction h with
  | init => exact ⟨by simp [Cfg.init], fun _ => ⟨rfl, rfl⟩⟩
  | step _ hm ih => exact hm.shape_preserved ih

/-- From an unloaded configuration with no locks in a non-stowed mode, locks can be engaged one
at a time up to two. -/
theorem reach_pins {m : Mode} (hm : m ≠ .stowed) (h0 : Reach ⟨m, 0, false⟩) :
    ∀ p, p ≤ 2 → Reach ⟨m, p, false⟩ := by
  intro p
  induction p with
  | zero => intro _; exact h0
  | succ n ih =>
    intro hn
    exact (ih (by omega)).step (Move.engagePin m n false hm (by omega))

/-- **Exact characterisation of the reachable set**: safe, at most two locks, and stowed only
with no locks and unloaded. -/
theorem reach_iff (c : Cfg) : Reach c ↔ Safe c ∧ Shape c := by
  constructor
  · intro h; exact ⟨h.safe, h.shape⟩
  · rintro ⟨hs, hp, hst⟩
    obtain ⟨m, p, l⟩ := c
    dsimp only at hs hp hst
    cases m with
    | stowed =>
      obtain ⟨rfl, rfl⟩ := hst rfl
      exact Reach.init
    | aFrame =>
      have h0 : Reach ⟨.aFrame, 0, false⟩ := Reach.init.step (Move.toAFrame 0)
      have h1 := reach_pins (by simp) h0 p hp
      cases l with
      | false => exact h1
      | true => exact h1.step (Move.load _ _ (by simp) (by simp) (fun _ => hs.2 rfl rfl))
    | extended =>
      have h0 : Reach ⟨.extended, 0, false⟩ := Reach.init.step (Move.extend 0)
      have h1 := reach_pins (by simp) h0 p hp
      cases l with
      | false => exact h1
      | true => exact h1.step (Move.load _ _ (by simp) (fun _ => hs.1 rfl rfl) (by simp))

instance (c : Cfg) : Decidable (Safe c) := by unfold Safe; infer_instance
instance (c : Cfg) : Decidable (Shape c) := by unfold Shape; infer_instance

instance (c : Cfg) : Decidable (Reach c) :=
  decidable_of_iff (Safe c ∧ Shape c) (reach_iff c).symm

/-- The safety property is not vacuous: a loaded extended ladder with both locks is reachable,
and the one-lock loaded extended configuration is not. -/
example : Reach ⟨.extended, 2, true⟩ := by decide
example : ¬ Reach ⟨.extended, 1, true⟩ := by decide
example : ¬ Reach ⟨.aFrame, 0, true⟩ := by decide

end LadderCat
