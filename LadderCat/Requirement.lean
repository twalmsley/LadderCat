import LadderCat.Behaviour

/-!
# Requirements and satisfaction

A requirement on an interface is a `Spec`, i.e. a `Set` of admissible behaviours. `Set` is a
complete Heyting algebra, so requirements are ordered by implication (stronger ≤ weaker) and
can be conjoined/disjoined for free.

The primary arrow is **design → spec**: a design *satisfies* a requirement when its behaviour
is included in it. Allocation of requirements to parts is a relation and is *not* forced to be
a functor; see the roadmap in the README.
-/

namespace LadderCat

/-- The assembly `t`, with leaves behaving as `design`, satisfies requirement `R`. -/
def Satisfies {i : Iface} (design : Assign) (t : Asm i) (R : Spec i) : Prop :=
  t.eval design ≤ R

/-- Non-vacuity: some behaviour actually exists (guards against satisfying by being empty). -/
def Realisable {i : Iface} (design : Assign) (t : Asm i) : Prop :=
  (t.eval design).Nonempty

/-- **Compositional satisfaction.** Allocate a contract `spec` to each leaf. If every part
meets its contract, and the contracts compose to meet the requirement, then the whole design
meets the requirement. -/
theorem Satisfies.of_leaves {i : Iface} {design spec : Assign} {t : Asm i} {R : Spec i}
    (hparts : ∀ c, design c ≤ spec c) (hwhole : Satisfies spec t R) :
    Satisfies design t R :=
  le_trans (Asm.eval_mono hparts t) hwhole

/-- Weakening a requirement preserves satisfaction. -/
theorem Satisfies.mono {i : Iface} {design : Assign} {t : Asm i} {R R' : Spec i}
    (h : Satisfies design t R) (hR : R ≤ R') : Satisfies design t R' :=
  le_trans h hR

end LadderCat
