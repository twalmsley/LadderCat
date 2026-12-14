import LadderCat.Requirement

/-!
# Hierarchical decomposition

`Asm.expand σ` substitutes an assembly for every leaf (operadic composition). Because `eval`
is the unique fold into the relational algebra, evaluating an expansion is the same as
evaluating the original term with each leaf replaced by the evaluation of its decomposition
(`eval_expand`): this is the operad-algebra composition law.

Hence a coarse design behaviour can be *defined* as the behaviour of the fine assembly
(`Asm.coarsen`), and satisfaction transfers down a level (`Satisfies.of_expansion`).
-/

namespace LadderCat

/-- Evaluating an expansion = evaluating the original with leaves replaced by the
evaluation of their decompositions. -/
theorem Asm.eval_expand (σ : (c : Comp) → Asm c.ports) (A : Assign) {i : Iface} (t : Asm i) :
    (t.expand σ).eval A = t.eval (fun c => (σ c).eval A) := by
  induction t with
  | leaf c => rfl
  | par s t ihs iht => simp only [Asm.expand, Asm.eval, ihs, iht]
  | connect h s ih => simp only [Asm.expand, Asm.eval, ih]
  | swap s ih => simp only [Asm.expand, Asm.eval, ih]
  | rot s ih => simp only [Asm.expand, Asm.eval, ih]

/-- The coarse view of a fine design: each coarse leaf behaves as its decomposition does. -/
def Asm.coarsen (σ : (c : Comp) → Asm c.ports) (fine : Assign) : Assign :=
  fun c => (σ c).eval fine

/-- **Satisfaction transfers down a level.** If the coarse view of the fine design satisfies
the requirement on a coarse assembly, then the fully expanded fine design does. -/
theorem Satisfies.of_expansion {i : Iface} {σ : (c : Comp) → Asm c.ports} {fine : Assign}
    {t : Asm i} {R : Spec i} (h : Satisfies (Asm.coarsen σ fine) t R) :
    Satisfies fine (t.expand σ) R := by
  unfold Satisfies at *
  rw [Asm.eval_expand]
  exact h

/-- Realisability transfers likewise (and in both directions). -/
theorem Realisable.expand_iff {i : Iface} {σ : (c : Comp) → Asm c.ports} {fine : Assign}
    {t : Asm i} : Realisable fine (t.expand σ) ↔ Realisable (Asm.coarsen σ fine) t := by
  unfold Realisable
  rw [Asm.eval_expand]
  rfl

/-- Bill-of-parts-style folds commute with expansion when the leaf values agree; stated for
any fold that is a homomorphism of the five generators. -/
theorem Asm.eval_expand_mono {A B : Assign} (σ : (c : Comp) → Asm c.ports)
    (h : ∀ c, (σ c).eval A ≤ B c) {i : Iface} (t : Asm i) :
    (t.expand σ).eval A ≤ t.eval B := by
  rw [Asm.eval_expand]
  exact Asm.eval_mono h t

end LadderCat
