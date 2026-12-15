import LadderCat.Capability

/-!
# Tapped expansion: hidden values across levels of a hierarchy

`Asm.eval_expand` says evaluating an expansion equals evaluating the original term with each
leaf replaced by the evaluation of its decomposition. This file proves the same composition
law for the *tapped* semantics, where it has real content: the hidden values of the fine
assembly are the hidden values of the coarse assembly **together with** the hidden values
inside each used decomposition.

* `Asm.evalTL`: tapped evaluation with a *tapped assignment* (each leaf already carries its
  own trace). `Asm.evalT` is the special case with empty leaf traces (`evalT_eq_evalTL`).
* `Asm.evalTL_expand`: operadic composition law for the tapped semantics (an equality).
* `Asm.evalT_lift`: every coarse behaviour with its trace lifts to a fine behaviour whose
  trace contains it.
* `Asm.evalT_decompose`: conversely, every hidden value of a fine behaviour is a hidden value
  of a coarse behaviour or one inside a used decomposition.
* Consequences: `HiddenOK.of_expand`, `HiddenOK.expand_of`, `CanHide.expand_of_coarse`.
  Hidden constraints and capabilities thus transfer between levels with no loss: this is what
  lets coarse exactness theorems give fine-level ones.
-/

namespace LadderCat

/-- A tapped assignment: each component comes with traces of its own. -/
abbrev TAssign : Type := (c : Comp) → TSpec c.ports

/-- Tapped evaluation under a tapped assignment. -/
def Asm.evalTL (L : TAssign) : {i : Iface} → Asm i → TSpec i
  | _, .leaf c => L c
  | _, .par s t => TSpec.par (s.evalTL L) (t.evalTL L)
  | _, .connect _ s => TSpec.connect (s.evalTL L)
  | _, .swap s => TSpec.swap (s.evalTL L)
  | _, .rot s => TSpec.rot (s.evalTL L)

/-- An ordinary assignment as a tapped one: no hidden values inside a primitive. -/
def leafT (A : Assign) : TAssign := fun c => {p | p.1 ∈ A c ∧ p.2 = []}

theorem Asm.evalT_eq_evalTL (A : Assign) {i : Iface} (t : Asm i) :
    t.evalT A = t.evalTL (leafT A) := by
  induction t with
  | leaf c => rfl
  | par s t ihs iht => simp only [Asm.evalT, Asm.evalTL, ihs, iht]
  | connect _ s ih => simp only [Asm.evalT, Asm.evalTL, ih]
  | swap s ih => simp only [Asm.evalT, Asm.evalTL, ih]
  | rot s ih => simp only [Asm.evalT, Asm.evalTL, ih]

/-- **Composition law for the tapped semantics.** -/
theorem Asm.evalTL_expand (σ : (c : Comp) → Asm c.ports) (L : TAssign) {i : Iface} (t : Asm i) :
    (t.expand σ).evalTL L = t.evalTL (fun c => (σ c).evalTL L) := by
  induction t with
  | leaf c => rfl
  | par s t ihs iht => simp only [Asm.expand, Asm.evalTL, ihs, iht]
  | connect h s ih => simp only [Asm.expand, Asm.evalTL, ih]
  | swap s ih => simp only [Asm.expand, Asm.evalTL, ih]
  | rot s ih => simp only [Asm.expand, Asm.evalTL, ih]

/-- The fine tapped behaviour is the coarse term with each leaf's tapped decomposition. -/
theorem Asm.evalT_expand (σ : (c : Comp) → Asm c.ports) (A : Assign) {i : Iface} (t : Asm i) :
    (t.expand σ).evalT A = t.evalTL (fun c => (σ c).evalT A) := by
  rw [Asm.evalT_eq_evalTL, Asm.evalTL_expand]
  congr 1
  funext c
  rw [Asm.evalT_eq_evalTL]

/-! ## Lifting and decomposing traces -/

/-- `S` is simulated by `T`: every behaviour of `S` is a behaviour of `T` whose trace contains
the original trace. -/
def TSpec.Sim {i : Iface} (S T : TSpec i) : Prop :=
  ∀ p ∈ S, ∃ w, (p.1, w) ∈ T ∧ ∀ h ∈ p.2, h ∈ w

theorem Asm.evalTL_sim {L1 L2 : TAssign} (hL : ∀ c, (L1 c).Sim (L2 c)) :
    ∀ {i : Iface} (t : Asm i), (t.evalTL L1).Sim (t.evalTL L2) := by
  intro i t
  induction t with
  | leaf c => exact hL c
  | par s t ihs iht =>
    rintro p ⟨w1, w2, m1, m2, e⟩
    obtain ⟨u1, n1, c1⟩ := ihs _ m1
    obtain ⟨u2, n2, c2⟩ := iht _ m2
    refine ⟨u1 ++ u2, ⟨u1, u2, n1, n2, rfl⟩, ?_⟩
    intro h hh
    rw [e, List.mem_append] at hh
    rw [List.mem_append]
    exact hh.imp (c1 h) (c2 h)
  | connect _ s ih =>
    rintro p ⟨x, y, w, hxy, m, e⟩
    obtain ⟨u, n, c⟩ := ih _ m
    refine ⟨_ :: u, ⟨x, y, u, hxy, n, rfl⟩, ?_⟩
    intro h hh
    rw [e, List.mem_cons] at hh
    rw [List.mem_cons]
    exact hh.imp id (c h)
  | swap s ih =>
    intro p hp
    obtain ⟨u, n, c⟩ := ih _ hp
    exact ⟨u, n, c⟩
  | rot s ih =>
    intro p hp
    obtain ⟨u, n, c⟩ := ih _ hp
    exact ⟨u, n, c⟩

/-- **Lift.** Every coarse tapped behaviour lifts to a fine tapped behaviour with the same
open values and a trace that contains the coarse one. -/
theorem Asm.evalT_lift (σ : (c : Comp) → Asm c.ports) (A : Assign) {i : Iface} (t : Asm i) :
    (t.evalT (Asm.coarsen σ A)).Sim ((t.expand σ).evalT A) := by
  rw [Asm.evalT_eq_evalTL, Asm.evalT_expand]
  refine Asm.evalTL_sim (fun c => ?_) t
  rintro p ⟨h1, h2⟩
  obtain ⟨w, hw⟩ := (Asm.eval_iff_evalT A (σ c) p.1).1 h1
  exact ⟨w, hw, by simp [h2]⟩

/-- **Decompose.** Every hidden value of a fine behaviour is a hidden value of a coarse
behaviour with the same open values, or one hidden inside a decomposition of a used leaf. -/
theorem Asm.evalT_decompose (σ : (c : Comp) → Asm c.ports) (A : Assign) :
    ∀ {i : Iface} (t : Asm i), ∀ p ∈ (t.expand σ).evalT A, ∃ w0,
      (p.1, w0) ∈ t.evalT (Asm.coarsen σ A) ∧
      ∀ h ∈ p.2, h ∈ w0 ∨ ∃ c, t.usesB c = true ∧ ∃ q ∈ (σ c).evalT A, h ∈ q.2 := by
  intro i t
  induction t with
  | leaf c =>
    intro p hp
    refine ⟨[], ⟨(Asm.eval_iff_evalT A (σ c) p.1).2 ⟨p.2, hp⟩, rfl⟩, ?_⟩
    intro h hh
    exact Or.inr ⟨c, by simp [Asm.usesB], p, hp, hh⟩
  | par s t ihs iht =>
    rintro p ⟨w1, w2, m1, m2, e⟩
    obtain ⟨u1, n1, c1⟩ := ihs _ m1
    obtain ⟨u2, n2, c2⟩ := iht _ m2
    refine ⟨u1 ++ u2, ⟨u1, u2, n1, n2, rfl⟩, ?_⟩
    intro h hh
    rw [e, List.mem_append] at hh
    rcases hh with hh | hh
    · rcases c1 h hh with h1 | ⟨c, hc, q⟩
      · exact Or.inl (List.mem_append.2 (Or.inl h1))
      · exact Or.inr ⟨c, by simp [Asm.usesB, hc], q⟩
    · rcases c2 h hh with h1 | ⟨c, hc, q⟩
      · exact Or.inl (List.mem_append.2 (Or.inr h1))
      · exact Or.inr ⟨c, by simp [Asm.usesB, hc], q⟩
  | connect _ s ih =>
    rintro p ⟨x, y, w, hxy, m, e⟩
    obtain ⟨u, n, c⟩ := ih _ m
    refine ⟨_ :: u, ⟨x, y, u, hxy, n, rfl⟩, ?_⟩
    intro h hh
    rw [e, List.mem_cons] at hh
    rcases hh with rfl | hh
    · exact Or.inl (List.mem_cons_self ..)
    · rcases c h hh with h1 | ⟨c', hc, q⟩
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · exact Or.inr ⟨c', by simpa [Asm.usesB] using hc, q⟩
  | swap s ih =>
    intro p hp
    obtain ⟨u, n, c⟩ := ih _ hp
    exact ⟨u, n, fun h hh => by simpa [Asm.usesB] using c h hh⟩
  | rot s ih =>
    intro p hp
    obtain ⟨u, n, c⟩ := ih _ hp
    exact ⟨u, n, fun h hh => by simpa [Asm.usesB] using c h hh⟩

/-! ## Consequences -/

/-- A hidden constraint at the fine level holds at the coarse level. -/
theorem Asm.HiddenOK.of_expand {σ : (c : Comp) → Asm c.ports} {A : Assign} {i : Iface}
    {t : Asm i} {P : (a : PortColor) → PortVal a → Prop}
    (h : (t.expand σ).HiddenOK A P) : t.HiddenOK (Asm.coarsen σ A) P := by
  intro p hp k hk
  obtain ⟨w, hw, hc⟩ := Asm.evalT_lift σ A t p hp
  exact h _ hw k (hc k hk)

/-- **Hidden constraints compose across a level.** The fine assembly meets a joint constraint
if the coarse assembly does and every used decomposition does (its own hidden values, in every
behaviour of the decomposition by itself). The converse needs the inner behaviours to occur in
some behaviour of the whole, so only the coarse half is an implication the other way
(`HiddenOK.of_expand`). -/
theorem Asm.HiddenOK.expand_of {σ : (c : Comp) → Asm c.ports} {A : Assign} {i : Iface}
    {t : Asm i} {P : (a : PortColor) → PortVal a → Prop}
    (h1 : t.HiddenOK (Asm.coarsen σ A) P)
    (h2 : ∀ c, t.usesB c = true → (σ c).HiddenOK A P) : (t.expand σ).HiddenOK A P := by
  intro p hp k hk
  obtain ⟨w0, hw0, hc⟩ := Asm.evalT_decompose σ A t p hp
  rcases hc k hk with hk0 | ⟨c, hc', q, hq, hkq⟩
  · exact h1 _ hw0 k hk0
  · exact h2 c hc' q hq k hkq

/-- A coarse hidden capability gives a fine one. -/
theorem Asm.CanHide.expand_of_coarse {σ : (c : Comp) → Asm c.ports} {A : Assign} {i : Iface}
    {t : Asm i} {Q : (a : PortColor) → PortVal a → Prop}
    (h : t.CanHide (Asm.coarsen σ A) Q) : (t.expand σ).CanHide A Q := by
  obtain ⟨p, hp, k, hk, hq⟩ := h
  obtain ⟨w, hw, hc⟩ := Asm.evalT_lift σ A t p hp
  exact ⟨_, hw, k, hc k hk, hq⟩

end LadderCat
