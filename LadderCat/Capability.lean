import LadderCat.Hidden
import LadderCat.Hierarchy

/-!
# Capability requirements

A *constraint* says every behaviour of the design lies in `R` (`Satisfies`, `HiddenOK`). A
*capability* says **some** behaviour lies in `C`: "the ladder *can* be set up so that ...".
Capabilities are existential, and that flips the compositional logic:

| | constraint (`eval ≤ R`) | capability (`eval ∩ C ≠ ∅`) |
|---|---|---|
| monotone in the design | antitone: smaller behaviour is safer | monotone: larger behaviour is more capable |
| leaf contracts | *upper* bounds, `design c ≤ spec c` | *lower* bounds, `spec c ≤ design c` |
| non-vacuity | needs `Realisable` | is `Realisable` (for `C = univ`) |

`Capable.of_leaves` is the dual of `Satisfies.of_leaves`. The two kinds are linked by
complement duality (`capable_iff_not_satisfies_compl`, `canHide_iff_not_hiddenOK`), so every
exactness result for hidden constraints yields one for hidden capabilities for free.

Both an untapped form (`Capable`, over the open interface) and a tapped form (`CanHide`, over
hidden joint values) are given.
-/

namespace LadderCat

/-! ## Untapped capability -/

/-- Some behaviour of the assembly lies in `C`. -/
def Capable {i : Iface} (A : Assign) (t : Asm i) (C : Spec i) : Prop :=
  ∃ v, v ∈ t.eval A ∧ v ∈ C

/-- `Realisable` is the capability of anything. -/
theorem realisable_iff_capable_univ {i : Iface} (A : Assign) (t : Asm i) :
    Realisable A t ↔ Capable A t Set.univ :=
  ⟨fun ⟨v, hv⟩ => ⟨v, hv, trivial⟩, fun ⟨v, hv, _⟩ => ⟨v, hv⟩⟩

theorem Capable.mono_req {i : Iface} {A : Assign} {t : Asm i} {C C' : Spec i}
    (h : Capable A t C) (hC : C ≤ C') : Capable A t C' :=
  let ⟨v, hv, hc⟩ := h
  ⟨v, hv, hC hc⟩

/-- Capability is monotone in the design: a larger behaviour is at least as capable. -/
theorem Capable.mono_design {i : Iface} {A B : Assign} {t : Asm i} {C : Spec i}
    (hAB : ∀ c, A c ≤ B c) (h : Capable A t C) : Capable B t C :=
  let ⟨v, hv, hc⟩ := h
  ⟨v, Asm.eval_mono hAB t hv, hc⟩

/-- **Compositional capability** (dual of `Satisfies.of_leaves`). Allocate a *lower* contract
`spec` to each leaf. If every part does at least what its contract promises, and the contracts
compose to the capability, then the whole design has the capability. -/
theorem Capable.of_leaves {i : Iface} {design spec : Assign} {t : Asm i} {C : Spec i}
    (hparts : ∀ c, spec c ≤ design c) (hwhole : Capable spec t C) : Capable design t C :=
  hwhole.mono_design hparts

/-- Constraints and capabilities duality. -/
theorem capable_iff_not_satisfies_compl {i : Iface} (A : Assign) (t : Asm i) (C : Spec i) :
    Capable A t C ↔ ¬ Satisfies A t Cᶜ := by
  unfold Capable Satisfies
  constructor
  · rintro ⟨v, hv, hc⟩ h
    exact h hv hc
  · intro h
    by_contra hn
    apply h
    intro v hv hc
    exact hn ⟨v, hv, hc⟩

/-- A design that satisfies the constraint `R` and is capable of `C` is capable of `C`
*within* `R`: the capability is not bought by violating the constraint. -/
theorem Capable.inter_of_satisfies {i : Iface} {A : Assign} {t : Asm i} {R C : Spec i}
    (hR : Satisfies A t R) (hC : Capable A t C) : Capable A t (C ∩ R) :=
  let ⟨v, hv, hc⟩ := hC
  ⟨v, hv, hc, hR hv⟩

/-- Capability transfers between a fine assembly and its coarse view (both directions). -/
theorem Capable.expand_iff {i : Iface} {σ : (c : Comp) → Asm c.ports} {fine : Assign}
    {t : Asm i} {C : Spec i} :
    Capable fine (t.expand σ) C ↔ Capable (Asm.coarsen σ fine) t C := by
  unfold Capable
  rw [Asm.eval_expand]
  rfl

/-! ## Tapped capability: capabilities about hidden joint values -/

theorem Asm.evalT_mono {A B : Assign} (h : ∀ c, A c ≤ B c) {i : Iface} (t : Asm i) :
    ∀ p ∈ t.evalT A, p ∈ t.evalT B := by
  induction t with
  | leaf c => rintro p ⟨h1, h2⟩; exact ⟨h c h1, h2⟩
  | par s t ihs iht =>
    rintro p ⟨w1, w2, m1, m2, e⟩
    exact ⟨w1, w2, ihs _ m1, iht _ m2, e⟩
  | connect _ s ih =>
    rintro p ⟨x, y, w, hxy, m, e⟩
    exact ⟨x, y, w, hxy, ih _ m, e⟩
  | swap s ih => intro p hp; exact ih _ hp
  | rot s ih => intro p hp; exact ih _ hp

/-- Some behaviour of the assembly hides a joint value satisfying `Q`: "the ladder can be set
up so that some joint reads ...". -/
def Asm.CanHide (A : Assign) {i : Iface} (t : Asm i)
    (Q : (a : PortColor) → PortVal a → Prop) : Prop :=
  ∃ p ∈ t.evalT A, ∃ h ∈ p.2, Q h.1 h.2

theorem Asm.CanHide.mono_design {A B : Assign} {i : Iface} {t : Asm i}
    {Q : (a : PortColor) → PortVal a → Prop} (hAB : ∀ c, A c ≤ B c) (h : t.CanHide A Q) :
    t.CanHide B Q :=
  let ⟨p, hp, k, hk, hq⟩ := h
  ⟨p, Asm.evalT_mono hAB t p hp, k, hk, hq⟩

/-- Lower-contract rule for hidden capabilities. -/
theorem Asm.CanHide.of_leaves {design spec : Assign} {i : Iface} {t : Asm i}
    {Q : (a : PortColor) → PortVal a → Prop} (hparts : ∀ c, spec c ≤ design c)
    (hwhole : t.CanHide spec Q) : t.CanHide design Q :=
  hwhole.mono_design hparts

theorem Asm.CanHide.mono_pred {A : Assign} {i : Iface} {t : Asm i}
    {Q Q' : (a : PortColor) → PortVal a → Prop} (h : t.CanHide A Q)
    (hQ : ∀ a x, Q a x → Q' a x) : t.CanHide A Q' :=
  let ⟨p, hp, k, hk, hq⟩ := h
  ⟨p, hp, k, hk, hQ _ _ hq⟩

/-- Duality: a hidden capability is the failure of the complementary hidden constraint. -/
theorem Asm.canHide_iff_not_hiddenOK {A : Assign} {i : Iface} (t : Asm i)
    (Q : (a : PortColor) → PortVal a → Prop) :
    t.CanHide A Q ↔ ¬ t.HiddenOK A (fun a x => ¬ Q a x) := by
  unfold Asm.CanHide Asm.HiddenOK
  constructor
  · rintro ⟨p, hp, k, hk, hq⟩ h
    exact h p hp k hk hq
  · intro h
    by_contra hn
    apply h
    intro p hp k hk hq
    exact hn ⟨p, hp, k, hk, hq⟩

/-- Pointwise-equivalent joint predicates give equivalent hidden constraints. -/
theorem Asm.HiddenOK.congr {A : Assign} {i : Iface} {t : Asm i}
    {P Q : (a : PortColor) → PortVal a → Prop} (hPQ : ∀ a x, P a x ↔ Q a x) :
    t.HiddenOK A P ↔ t.HiddenOK A Q :=
  ⟨fun h => h.mono fun a x => (hPQ a x).1, fun h => h.mono fun a x => (hPQ a x).2⟩

end LadderCat
