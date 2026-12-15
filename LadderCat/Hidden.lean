import LadderCat.Requirement

/-!
# Hidden connect values

`Spec.connect` hides the value shared by a mated pair of ports (it is existentially
quantified), so a requirement `R : Spec r` on a *closed* assembly cannot mention it. Until
now the model dealt with this by a convention: state the requirement on the *open* assembly
(see `Slide.req`). This file makes the hidden values first-class.

* `Asm.evalT` is the *tapped* behaviour: the same relational semantics as `Asm.eval`, but each
  behaviour comes with the list of values that were hidden at the `connect` nodes, one entry
  per `connect`, in order.
* `Asm.eval_iff_evalT`: adequacy. The tap changes nothing observable: `v` is a behaviour of
  the untapped assembly iff it is the first component of some tapped behaviour.
* A *joint requirement* is a predicate `P` on (colour, value) pairs. `HiddenOK A t P` says every
  hidden value in every behaviour satisfies `P`.
* `HiddenOK.of_leaves`: if every behaviour of every leaf *used* in `t` has all of its port
  values satisfying `P`, then `HiddenOK A t P`. So hidden-value requirements are discharged by
  per-port contracts on the leaves, compositionally, exactly as ordinary requirements are,
  with no appeal to the open-interface convention.
-/

namespace LadderCat

/-- A hidden value: a colour with a value of that colour. -/
abbrev HVal := Σ a : PortColor, PortVal a

/-- Behaviours together with their trace of hidden joint values. -/
abbrev TSpec (i : Iface) : Type := Set (Vals i × List HVal)

namespace TSpec

def par {i j : Iface} (S : TSpec i) (T : TSpec j) : TSpec (i ++ j) :=
  {p | ∃ w1 w2, ((Vals.split i j p.1).1, w1) ∈ S ∧ ((Vals.split i j p.1).2, w2) ∈ T ∧
    p.2 = w1 ++ w2}

def connect {a b : PortColor} {r : Iface} (S : TSpec (a :: b :: r)) : TSpec r :=
  {p | ∃ x y w, Agree a b x y ∧ ((x, y, p.1), w) ∈ S ∧ p.2 = ⟨a, x⟩ :: w}

def swap {a b : PortColor} {r : Iface} (S : TSpec (a :: b :: r)) : TSpec (b :: a :: r) :=
  {p | ((p.1.2.1, p.1.1, p.1.2.2), p.2) ∈ S}

def rot {a : PortColor} {r : Iface} (S : TSpec (a :: r)) : TSpec (r ++ [a]) :=
  {p | (((Vals.split r [a] p.1).2.1, (Vals.split r [a] p.1).1), p.2) ∈ S}

end TSpec

/-- Tapped evaluation. -/
def Asm.evalT (A : Assign) : {i : Iface} → Asm i → TSpec i
  | _, .leaf c => {p | p.1 ∈ A c ∧ p.2 = []}
  | _, .par s t => TSpec.par (s.evalT A) (t.evalT A)
  | _, .connect _ s => TSpec.connect (s.evalT A)
  | _, .swap s => TSpec.swap (s.evalT A)
  | _, .rot s => TSpec.rot (s.evalT A)

/-- **Adequacy.** Tapping does not change which behaviours exist. -/
theorem Asm.eval_iff_evalT (A : Assign) {i : Iface} (t : Asm i) (v : Vals i) :
    v ∈ t.eval A ↔ ∃ w, (v, w) ∈ t.evalT A := by
  induction t with
  | leaf c => exact ⟨fun h => ⟨[], h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
  | par s t ihs iht =>
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨w1, hw1⟩ := (ihs _).1 h1
      obtain ⟨w2, hw2⟩ := (iht _).1 h2
      exact ⟨w1 ++ w2, w1, w2, hw1, hw2, rfl⟩
    · rintro ⟨w, w1, w2, hw1, hw2, -⟩
      exact ⟨(ihs _).2 ⟨w1, hw1⟩, (iht _).2 ⟨w2, hw2⟩⟩
  | connect _ s ih =>
    constructor
    · rintro ⟨x, y, hxy, h⟩
      obtain ⟨w, hw⟩ := (ih _).1 h
      exact ⟨⟨_, x⟩ :: w, x, y, w, hxy, hw, rfl⟩
    · rintro ⟨_, x, y, w, hxy, hw, -⟩
      exact ⟨x, y, hxy, (ih _).2 ⟨w, hw⟩⟩
  | swap s ih => exact ih _
  | rot s ih => exact ih _

/-! ## Per-port invariants -/

/-- Every port value of the tuple satisfies the per-colour predicate `P`. -/
def AllPorts (P : (a : PortColor) → PortVal a → Prop) : (i : Iface) → Vals i → Prop
  | [], _ => True
  | a :: r, v => P a v.1 ∧ AllPorts P r v.2

theorem AllPorts_append (P : (a : PortColor) → PortVal a → Prop) (i j : Iface) :
    ∀ v : Vals (i ++ j), AllPorts P (i ++ j) v ↔
      AllPorts P i (Vals.split i j v).1 ∧ AllPorts P j (Vals.split i j v).2 := by
  induction i with
  | nil => intro v; simp [AllPorts, Vals.split]
  | cons a i ih =>
    intro v
    obtain ⟨x, v⟩ := v
    show (P a x ∧ AllPorts P (i ++ j) v) ↔
      (P a x ∧ AllPorts P i (Vals.split i j v).1) ∧ AllPorts P j (Vals.split i j v).2
    rw [ih v]
    tauto

/-- Conjunction of per-port predicates is checked portwise. -/
theorem AllPorts_and (P Q : (a : PortColor) → PortVal a → Prop) (i : Iface) :
    ∀ v : Vals i, AllPorts (fun a x => P a x ∧ Q a x) i v ↔ AllPorts P i v ∧ AllPorts Q i v := by
  induction i with
  | nil => intro v; simp [AllPorts]
  | cons a i ih =>
    intro v
    obtain ⟨x, v⟩ := v
    show (P a x ∧ Q a x) ∧ AllPorts (fun a x => P a x ∧ Q a x) i v ↔
      (P a x ∧ AllPorts P i v) ∧ (Q a x ∧ AllPorts Q i v)
    rw [ih v]
    tauto

/-- Which components an assembly actually uses. -/
def Asm.usesB (c : Comp) : {i : Iface} → Asm i → Bool
  | _, .leaf c' => decide (c' = c)
  | _, .par s t => s.usesB c || t.usesB c
  | _, .connect _ s => s.usesB c
  | _, .swap s => s.usesB c
  | _, .rot s => s.usesB c

/-- **Propagation.** If every used leaf respects the per-port predicate `P`, then so does every
behaviour of the assembly, and so does every hidden value in its trace. -/
theorem Asm.evalT_inv (A : Assign) (P : (a : PortColor) → PortVal a → Prop) :
    ∀ {i : Iface} (t : Asm i), (∀ c, t.usesB c = true → ∀ v ∈ A c, AllPorts P c.ports v) →
      ∀ p ∈ t.evalT A, AllPorts P i p.1 ∧ ∀ h ∈ p.2, P h.1 h.2 := by
  intro i t
  induction t with
  | leaf c' =>
    intro hl p hp
    obtain ⟨h1, h2⟩ := hp
    exact ⟨hl c' (by simp [Asm.usesB]) _ h1, by simp [h2]⟩
  | par s t ihs iht =>
    intro hl p hp
    obtain ⟨w1, w2, h1, h2, hw⟩ := hp
    have a1 := ihs (fun c hc => hl c (by simp [Asm.usesB, hc])) _ h1
    have a2 := iht (fun c hc => hl c (by simp [Asm.usesB, hc])) _ h2
    refine ⟨(AllPorts_append P _ _ p.1).2 ⟨a1.1, a2.1⟩, ?_⟩
    intro h hh
    rw [hw, List.mem_append] at hh
    exact hh.elim (a1.2 h) (a2.2 h)
  | connect _ s ih =>
    intro hl p hp
    obtain ⟨x, y, w, hxy, h1, hw⟩ := hp
    have a := ih (fun c hc => hl c (by simpa [Asm.usesB] using hc)) _ h1
    refine ⟨a.1.2.2, ?_⟩
    intro h hh
    rw [hw, List.mem_cons] at hh
    rcases hh with rfl | hh
    · exact a.1.1
    · exact a.2 h hh
  | swap s ih =>
    intro hl p hp
    have a := ih (fun c hc => hl c (by simpa [Asm.usesB] using hc)) _ hp
    exact ⟨⟨a.1.2.1, a.1.1, a.1.2.2⟩, a.2⟩
  | rot s ih =>
    intro hl p hp
    have a := ih (fun c hc => hl c (by simpa [Asm.usesB] using hc)) _ hp
    refine ⟨?_, a.2⟩
    rw [AllPorts_append]
    exact ⟨a.1.2, a.1.1, trivial⟩

/-- A joint requirement holds of the assembly when every hidden value, in every behaviour,
satisfies it. -/
def Asm.HiddenOK (A : Assign) {i : Iface} (t : Asm i)
    (P : (a : PortColor) → PortVal a → Prop) : Prop :=
  ∀ p ∈ t.evalT A, ∀ h ∈ p.2, P h.1 h.2

/-- Hidden-value requirements are discharged by per-port contracts on the used leaves. -/
theorem Asm.HiddenOK.of_leaves {A : Assign} {i : Iface} {t : Asm i}
    {P : (a : PortColor) → PortVal a → Prop}
    (h : ∀ c, t.usesB c = true → ∀ v ∈ A c, AllPorts P c.ports v) : t.HiddenOK A P :=
  fun p hp => (t.evalT_inv A P h p hp).2

/-- ... and the open interface satisfies the same per-port predicate. -/
theorem Asm.AllPorts_of_leaves {A : Assign} {i : Iface} {t : Asm i}
    {P : (a : PortColor) → PortVal a → Prop}
    (h : ∀ c, t.usesB c = true → ∀ v ∈ A c, AllPorts P c.ports v) :
    ∀ v ∈ t.eval A, AllPorts P i v := by
  intro v hv
  obtain ⟨w, hw⟩ := (Asm.eval_iff_evalT A t v).1 hv
  exact (t.evalT_inv A P h _ hw).1

/-- Joint requirements are monotone: weakening `P` weakens the claim. -/
theorem Asm.HiddenOK.mono {A : Assign} {i : Iface} {t : Asm i}
    {P Q : (a : PortColor) → PortVal a → Prop} (h : t.HiddenOK A P)
    (hPQ : ∀ a x, P a x → Q a x) : t.HiddenOK A Q :=
  fun p hp k hk => hPQ _ _ (h p hp k hk)

end LadderCat
