import LadderCat.Wiring
import Mathlib.Data.Set.Basic

/-!
# Behaviour: the relational algebra over the wiring operad

A *spec* (or a design's behaviour) over an interface is a set of admissible port-value
tuples. Wiring acts on specs by:

* `par`     independent product of the two behaviours
* `connect` the two mated ports must carry the same value; the shared value is then hidden
* `swap`/`rot` permute the tuple

Both specs ("what is required of a box") and designs ("what this box really does") live in
this *same* algebra; they differ only in how leaves are assigned. Satisfaction is then
inclusion, and because every operation is monotone the check composes (`eval_mono`).
This is the "design → spec is a morphism of algebras, leafwise ≤" idea in executable form.

Ports carry natural numbers (millimetres, degrees). The rung sockets and rung ends carry a
*pair* `(pin index, detent index)`, the rail's configuration, so that a rigid rung forces both
rails of a half into the same configuration for both joints at once. `Agree` says what "mated"
means for each mating pair of colours (equality).
-/

namespace LadderCat

/-- What flows through a port of a given colour. -/
abbrev PortVal : PortColor → Type
  | .rungSocket | .rungEnd => ℕ × ℕ
  | _ => ℕ

/-- Mated ports carry equal values. -/
def Agree : (a b : PortColor) → PortVal a → PortVal b → Prop
  | .slideIn, .slideOut, x, y => x = y
  | .slideOut, .slideIn, x, y => x = y
  | .hingeFront, .hingeRear, x, y => x = y
  | .hingeRear, .hingeFront, x, y => x = y
  | .rungSocket, .rungEnd, x, y => x = y
  | .rungEnd, .rungSocket, x, y => x = y
  | _, _, _, _ => False

/-- Tuples of port values for an interface. -/
abbrev Vals : Iface → Type
  | [] => Unit
  | a :: r => PortVal a × Vals r

def Vals.split : (i j : Iface) → Vals (i ++ j) → Vals i × Vals j
  | [], _, v => ((), v)
  | _ :: i, j, (x, v) => ((x, (Vals.split i j v).1), (Vals.split i j v).2)

/-- A spec over an interface: the set of admissible behaviours. -/
abbrev Spec (i : Iface) : Type := Set (Vals i)

namespace Spec

def par {i j : Iface} (S : Spec i) (T : Spec j) : Spec (i ++ j) :=
  {v | (Vals.split i j v).1 ∈ S ∧ (Vals.split i j v).2 ∈ T}

def connect {a b : PortColor} {r : Iface} (S : Spec (a :: b :: r)) : Spec r :=
  {v | ∃ x y, Agree a b x y ∧ (x, y, v) ∈ S}

def swap {a b : PortColor} {r : Iface} (S : Spec (a :: b :: r)) : Spec (b :: a :: r) :=
  {v | (v.2.1, v.1, v.2.2) ∈ S}

def rot {a : PortColor} {r : Iface} (S : Spec (a :: r)) : Spec (r ++ [a]) :=
  {v | ((Vals.split r [a] v).2.1, (Vals.split r [a] v).1) ∈ S}

theorem par_mono {i j : Iface} {S S' : Spec i} {T T' : Spec j} (hS : S ≤ S') (hT : T ≤ T') :
    par S T ≤ par S' T' :=
  fun _ ⟨h1, h2⟩ => ⟨hS h1, hT h2⟩

theorem connect_mono {a b : PortColor} {r : Iface} {S S' : Spec (a :: b :: r)} (h : S ≤ S') :
    connect S ≤ connect S' :=
  fun _ ⟨x, y, hxy, hx⟩ => ⟨x, y, hxy, h hx⟩

theorem swap_mono {a b : PortColor} {r : Iface} {S S' : Spec (a :: b :: r)} (h : S ≤ S') :
    swap S ≤ swap S' :=
  fun _ hv => h hv

theorem rot_mono {a : PortColor} {r : Iface} {S S' : Spec (a :: r)} (h : S ≤ S') :
    rot S ≤ rot S' :=
  fun _ hv => h hv

end Spec

/-- Assignment of a spec (or design behaviour) to every primitive component. -/
abbrev Assign : Type := (c : Comp) → Spec c.ports

/-- The unique fold of an assembly into the relational algebra. -/
def Asm.eval (A : Assign) : {i : Iface} → Asm i → Spec i
  | _, .leaf c => A c
  | _, .par s t => Spec.par (s.eval A) (t.eval A)
  | _, .connect _ s => Spec.connect (s.eval A)
  | _, .swap s => Spec.swap (s.eval A)
  | _, .rot s => Spec.rot (s.eval A)

/-- Leafwise refinement implies refinement of every assembly: checking is compositional. -/
theorem Asm.eval_mono {A B : Assign} (h : ∀ c, A c ≤ B c) {i : Iface} (t : Asm i) :
    t.eval A ≤ t.eval B := by
  induction t with
  | leaf c => exact h c
  | par s t ihs iht => exact Spec.par_mono ihs iht
  | connect _ s ih => exact Spec.connect_mono ih
  | swap s ih => exact Spec.swap_mono ih
  | rot s ih => exact Spec.rot_mono ih

end LadderCat
