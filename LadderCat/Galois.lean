import LadderCat.Slide
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Data.Set.Lattice

/-!
# Galois connections between requirements and designs

Two connections, of different strength.

## 1. The polarity (always exists)

For a fixed assembly `t`, satisfaction is a relation between designs (`Assign`) and
requirements (`Spec i`). Any relation induces an antitone Galois connection between the power
sets (`polarity_gc`): the requirements met by *every* design in a set `D`, and the designs
meeting *every* requirement in a set. Its closed sets are exactly the "specification-closed"
sets of designs. Its principal case is the key fact: the strongest requirement a design meets
is its own behaviour (`mem_reqsOf_singleton`), and the closure of a single design is the set of
designs that behaviourally refine it (`mem_designsOf_reqsOf_singleton`).

## 2. Residuation at a leaf (exists when the leaf is used once)

Fix the whole assembly `t`, a requirement `R` and a design `d` for every *other* component.
The map `S ↦ eval t (d[c := S])` from candidate behaviours of the component `c` to behaviours
of the whole is a *left adjoint* provided `c` occurs exactly once in `t` (it then preserves
arbitrary unions, because the wiring operations do). Its right adjoint is the **residual**
`residual d c t R`: the weakest contract for `c` that still makes the whole meet `R`
(`residual_gc`). This is the sharp answer to "what may I require of this part?", and any
allocated contract is sound exactly when it lies below the residual. If `c` occurs twice,
`eval` is not union-preserving (a product of unions is not a union of products), so no such
adjoint exists in general: we do not claim one.
-/

namespace LadderCat

/-! ## 1. Polarity -/

section Polarity

variable {i : Iface} (t : Asm i)

/-- Requirements met by every design in `D`. -/
def reqsOf (D : Set Assign) : Set (Spec i) := {R | ∀ d ∈ D, Satisfies d t R}

/-- Designs meeting every requirement in `Rs`. -/
def designsOf (Rs : Set (Spec i)) : Set Assign := {d | ∀ R ∈ Rs, Satisfies d t R}

theorem polarity {D : Set Assign} {Rs : Set (Spec i)} :
    Rs ⊆ reqsOf t D ↔ D ⊆ designsOf t Rs :=
  ⟨fun h _ hd _ hR => h hR _ hd, fun h _ hR _ hd => h hd _ hR⟩

/-- The antitone Galois connection induced by satisfaction. -/
theorem polarity_gc :
    GaloisConnection (fun D : Set Assign => OrderDual.toDual (reqsOf t D))
      (fun Rs : (Set (Spec i))ᵒᵈ => designsOf t (OrderDual.ofDual Rs)) :=
  fun _ _ => polarity t

/-- The strongest requirement a design meets is its own behaviour: the requirements met by
`d` are exactly the up-set of `eval d`. -/
theorem mem_reqsOf_singleton {d : Assign} {R : Spec i} :
    R ∈ reqsOf t {d} ↔ t.eval d ≤ R := by
  simp [reqsOf, Satisfies]

/-- The closure of a single design: exactly the designs whose behaviour is included in its. -/
theorem mem_designsOf_reqsOf_singleton {d d' : Assign} :
    d' ∈ designsOf t (reqsOf t {d}) ↔ t.eval d' ≤ t.eval d :=
  ⟨fun h => h _ ((mem_reqsOf_singleton t).2 le_rfl),
   fun h _ hR => h.trans ((mem_reqsOf_singleton t).1 hR)⟩

/-- Closure is extensive: every design lies in the closure of any set containing it. -/
theorem subset_closure (D : Set Assign) : D ⊆ designsOf t (reqsOf t D) :=
  (polarity t).1 le_rfl

/-- Refining a design leafwise never loses a requirement: `designsOf` is leafwise downward closed. -/
theorem designsOf_leafwise_down {Rs : Set (Spec i)} {d d' : Assign} (h : ∀ c, d' c ≤ d c)
    (hd : d ∈ designsOf t Rs) : d' ∈ designsOf t Rs :=
  fun R hR => (Asm.eval_mono h t).trans (hd R hR)

end Polarity

/-! ## 2. Residuation at a leaf -/

namespace Asm

/-- How many times component `c` is used in the assembly. -/
def occ (c : Comp) : {i : Iface} → Asm i → ℕ
  | _, .leaf c' => if c' = c then 1 else 0
  | _, .par s t => occ c s + occ c t
  | _, .connect _ s => occ c s
  | _, .swap s => occ c s
  | _, .rot s => occ c s

end Asm

namespace Spec

theorem par_iUnion_left {i j : Iface} {κ : Type} (S : κ → Spec i) (T : Spec j) :
    par (⋃ k, S k) T = ⋃ k, par (S k) T := by
  ext v; simp [par]

theorem par_iUnion_right {i j : Iface} {κ : Type} (S : Spec i) (T : κ → Spec j) :
    par S (⋃ k, T k) = ⋃ k, par S (T k) := by
  ext v; simp [par]

theorem connect_iUnion {a b : PortColor} {r : Iface} {κ : Type} (S : κ → Spec (a :: b :: r)) :
    connect (⋃ k, S k) = ⋃ k, connect (S k) := by
  ext v
  simp only [connect, Set.mem_setOf_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨x, y, hxy, k, hk⟩; exact ⟨k, x, y, hxy, hk⟩
  · rintro ⟨k, x, y, hxy, hk⟩; exact ⟨x, y, hxy, k, hk⟩

theorem swap_iUnion {a b : PortColor} {r : Iface} {κ : Type} (S : κ → Spec (a :: b :: r)) :
    swap (⋃ k, S k) = ⋃ k, swap (S k) := by
  ext v; simp [swap]

theorem rot_iUnion {a : PortColor} {r : Iface} {κ : Type} (S : κ → Spec (a :: r)) :
    rot (⋃ k, S k) = ⋃ k, rot (S k) := by
  ext v; simp [rot]

end Spec

namespace Asm

/-- Changing a component that is not used does not change the behaviour. -/
theorem eval_update_of_occ_zero (d : Assign) (c : Comp) (S : Spec c.ports) :
    ∀ {i : Iface} (t : Asm i), t.occ c = 0 → t.eval (Function.update d c S) = t.eval d := by
  intro i t
  induction t with
  | leaf c' =>
    intro h
    have hne : c' ≠ c := fun e => by simp [occ, e] at h
    simp [Asm.eval, Function.update_of_ne hne]
  | par s t ihs iht =>
    intro h
    have h' : s.occ c = 0 ∧ t.occ c = 0 := by simpa [occ] using h
    simp only [Asm.eval, ihs h'.1, iht h'.2]
  | connect _ s ih => intro h; simp only [Asm.eval, ih h]
  | swap s ih => intro h; simp only [Asm.eval, ih h]
  | rot s ih => intro h; simp only [Asm.eval, ih h]

/-- **Linearity.** If `c` occurs exactly once, behaviour is union-preserving in `c`'s spec. -/
theorem eval_update_iUnion (d : Assign) (c : Comp) {κ : Type} (S : κ → Spec c.ports) :
    ∀ {i : Iface} (t : Asm i), t.occ c = 1 →
      t.eval (Function.update d c (⋃ k, S k)) = ⋃ k, t.eval (Function.update d c (S k)) := by
  intro i t
  induction t with
  | leaf c' =>
    intro h
    have e : c' = c := by
      by_contra hne
      simp [occ, hne] at h
    subst e
    simp [Asm.eval]
  | par s t ihs iht =>
    intro h
    have h' : s.occ c + t.occ c = 1 := h
    rcases Nat.add_eq_one_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [Asm.eval, eval_update_of_occ_zero d c _ s h1, iht h2]
      exact Spec.par_iUnion_right _ _
    · simp only [Asm.eval, eval_update_of_occ_zero d c _ t h2, ihs h1]
      exact Spec.par_iUnion_left _ _
  | connect _ s ih => intro h; simp only [Asm.eval, ih h]; exact Spec.connect_iUnion _
  | swap s ih => intro h; simp only [Asm.eval, ih h]; exact Spec.swap_iUnion _
  | rot s ih => intro h; simp only [Asm.eval, ih h]; exact Spec.rot_iUnion _

/-- Updating one component monotonically refines the whole. -/
theorem eval_update_mono (d : Assign) (c : Comp) {S S' : Spec c.ports} (h : S ≤ S')
    {i : Iface} (t : Asm i) :
    t.eval (Function.update d c S) ≤ t.eval (Function.update d c S') := by
  apply Asm.eval_mono
  intro c'
  by_cases hc : c' = c
  · subst hc; simpa using h
  · simp [Function.update_of_ne hc]

/-- The weakest contract for `c` that lets the whole meet `R`, given the other components. -/
def residual (d : Assign) (c : Comp) {i : Iface} (t : Asm i) (R : Spec i) : Spec c.ports :=
  ⋃ k : {S : Spec c.ports // t.eval (Function.update d c S) ≤ R}, k.1

/-- **Galois connection (residuation).** For a component used once, `S ↦ eval t d[c := S]` is
left adjoint to the residual: `S` meets the requirement iff `S` lies below the residual. -/
theorem residual_gc (d : Assign) (c : Comp) {i : Iface} (t : Asm i) (h : t.occ c = 1) :
    GaloisConnection (fun S : Spec c.ports => t.eval (Function.update d c S))
      (fun R : Spec i => residual d c t R) := by
  intro S R
  constructor
  · intro hS
    exact Set.subset_iUnion (fun k : {S : Spec c.ports // t.eval (Function.update d c S) ≤ R} =>
      k.1) ⟨S, hS⟩
  · intro hS
    have hu := eval_update_iUnion d c
      (fun k : {S : Spec c.ports // t.eval (Function.update d c S) ≤ R} => k.1) t h
    calc t.eval (Function.update d c S)
        ≤ t.eval (Function.update d c (residual d c t R)) := eval_update_mono d c hS t
      _ = _ := hu
      _ ≤ R := Set.iUnion_subset fun k => k.2

/-- Satisfaction of a requirement is equivalent to lying below the residual. -/
theorem satisfies_update_iff_le_residual (d : Assign) (c : Comp) {i : Iface} (t : Asm i)
    (h : t.occ c = 1) (S : Spec c.ports) (R : Spec i) :
    Satisfies (Function.update d c S) t R ↔ S ≤ residual d c t R :=
  residual_gc d c t h S R

end Asm

/-! ## Application: the slide requirement allocated to the inner half -/

namespace Slide

theorem halves_occ_innerHalf : Asm.halves.occ .innerHalf = 1 := by decide

/-- The contract allocated to the inner half is sound because it lies below the weakest
contract the requirement allows, given the actual outer half. -/
theorem contract_le_residual (D : ConvertibleDesign) (m : ℕ)
    (h : ∀ k < D.slide.holes, m ≤ D.slide.overlapAt k) :
    contract m .innerHalf ≤
      Asm.residual (Conv.behaviour D .extended) .innerHalf Asm.halves (req m) := by
  refine (Asm.residual_gc (Conv.behaviour D .extended) .innerHalf Asm.halves halves_occ_innerHalf _ _).1 ?_
  refine Satisfies.of_leaves (spec := contract m) ?_ (contracts_meet_req m)
  intro c
  by_cases hc : c = .innerHalf
  · subst hc; simp
  · rw [Function.update_of_ne hc]; exact parts_meet_contracts D m h c

/-- So is the actual behaviour of the inner half. -/
theorem innerHalf_le_residual (D : ConvertibleDesign) (m : ℕ)
    (h : ∀ k < D.slide.holes, m ≤ D.slide.overlapAt k) :
    Conv.behaviour D .extended .innerHalf ≤
      Asm.residual (Conv.behaviour D .extended) .innerHalf Asm.halves (req m) :=
  (parts_meet_contracts D m h .innerHalf).trans (contract_le_residual D m h)

end Slide

end LadderCat
