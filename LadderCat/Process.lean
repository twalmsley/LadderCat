import LadderCat.Wiring
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Logic.Relation

/-!
# Manufacturing process: a non-cartesian (resource) model

Objects are multisets of items, each with a length in mm. A `Step` rewrites some of the
stock and leaves the rest alone (the "⊗ with the rest" closure). There is no copying or
deleting: `Step` conserves total length, which `step_conserves` proves.

A `Plan` is a path of steps (the free category on the step graph).

The design side is a map from assemblies to a bill of parts (`Asm.bom`); the process-plan
theorem says a plan from stock produces at least the design's bill of parts.
-/

namespace LadderCat

inductive Item
  | tube (len : ℕ)
  | rail (len : ℕ)
  | rung (len : ℕ)
  | offcut (len : ℕ)
  deriving DecidableEq, Repr

def Item.len : Item → ℕ
  | .tube n | .rail n | .rung n | .offcut n => n

abbrev Stock := Multiset Item

def Stock.totalLen (s : Stock) : ℕ := (s.map Item.len).sum

/-- A cut turns a tube or offcut into a part (or offcut) plus an offcut (kerf ignored). -/
inductive Cut : Item → ℕ → Item → Prop
  | tubeRail (l a : ℕ) : a ≤ l → Cut (.tube l) a (.rail a)
  | tubeRung (l a : ℕ) : a ≤ l → Cut (.tube l) a (.rung a)
  | offcutRail (l a : ℕ) : a ≤ l → Cut (.offcut l) a (.rail a)
  | offcutRung (l a : ℕ) : a ≤ l → Cut (.offcut l) a (.rung a)

/-- One process step: cut one piece out of one stock item, applied in the context of the
rest of the stock (equations are stated up to multiset equality). -/
inductive Step : Stock → Stock → Prop
  | cut {s t : Stock} {x y : Item} {a : ℕ} (rest : Stock) :
      Cut x a y → s = x ::ₘ rest → t = y ::ₘ Item.offcut (x.len - a) ::ₘ rest → Step s t

/-- A plan is a sequence of steps. -/
abbrev Plan := Relation.ReflTransGen Step

theorem step_conserves {s t : Stock} (h : Step s t) : s.totalLen = t.totalLen := by
  cases h with
  | cut rest hc hs ht =>
    rename_i x y a
    have hy : y.len = a := by cases hc <;> rfl
    have ha : a ≤ x.len := by cases hc <;> assumption
    have ho : (Item.offcut (x.len - a)).len = x.len - a := rfl
    subst hs ht
    simp only [Stock.totalLen, Multiset.map_cons, Multiset.sum_cons, hy, ho]
    omega

theorem plan_conserves {s t : Stock} (h : Plan s t) : s.totalLen = t.totalLen := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (step_conserves hs)

/-! ## Bill of parts of a design -/

/-- Invented dimensions of primitive components. -/
def Comp.bom : Comp → Stock
  | .innerHalf | .outerHalf => {.rail 2400, .rail 2400, .rung 400}
  | .railIn | .railOut => {.rail 2400}
  | .rung => {.rung 400}

def Asm.bom : {i : Iface} → Asm i → Stock
  | _, .leaf c => c.bom
  | _, .par s t => s.bom + t.bom
  | _, .connect _ s => s.bom
  | _, .swap s => s.bom
  | _, .rot s => s.bom

/-- The bill of parts is unchanged by decomposition: it is a homomorphism of the wiring
generators, so expanding leaves into assemblies with the same parts preserves it. -/
theorem Asm.bom_expand (σ : (c : Comp) → Asm c.ports) (h : ∀ c, (σ c).bom = c.bom)
    {i : Iface} (t : Asm i) : (t.expand σ).bom = t.bom := by
  induction t with
  | leaf c => exact h c
  | par s t ihs iht => simp only [Asm.expand, Asm.bom, ihs, iht]
  | connect _ s ih => simp only [Asm.expand, Asm.bom, ih]
  | swap s ih => simp only [Asm.expand, Asm.bom, ih]
  | rot s ih => simp only [Asm.expand, Asm.bom, ih]

/-- The standard decomposition (halves into rails and rung) preserves the bill of parts. -/
theorem decomp_bom (c : Comp) : (Comp.decomp c).bom = c.bom := by
  cases c <;> decide

/-- The whole ladder's bill of parts (both halves), before and after decomposition. -/
theorem halves_bom_stable : (Asm.halves.expand Comp.decomp).bom = Asm.halves.bom :=
  Asm.bom_expand Comp.decomp decomp_bom _

/-- Raw stock: one 6000 mm tube for the rails and one 450 mm tube for the rung. -/
def rawStock : Stock := {.tube 6000, .tube 450}

theorem half_bom : Asm.halfIn.bom = ({.rung 400, .rail 2400, .rail 2400} : Stock) := by
  decide

/-- Stock after the concrete plan below. -/
def finalStock : Stock := {.rung 400, .offcut 50, .rail 2400, .rail 2400, .offcut 1200}

/-- A concrete plan: cut two rails from the long tube and a rung from the short one. -/
theorem plan_for_half : Plan rawStock finalStock := by
  have s1 : Step rawStock {.rail 2400, .offcut 3600, .tube 450} :=
    .cut {.tube 450} (.tubeRail 6000 2400 (by decide)) (by decide) (by decide)
  have s2 : Step {.rail 2400, .offcut 3600, .tube 450}
      {.rail 2400, .rail 2400, .offcut 1200, .tube 450} :=
    .cut {.rail 2400, .tube 450} (.offcutRail 3600 2400 (by decide)) (by decide) (by decide)
  have s3 : Step {.rail 2400, .rail 2400, .offcut 1200, .tube 450} finalStock :=
    .cut {.rail 2400, .rail 2400, .offcut 1200} (.tubeRung 450 400 (by decide))
      (by decide) (by decide)
  exact (Relation.ReflTransGen.single s1).tail s2 |>.tail s3

/-- **Process-plan theorem (for this slice).** The plan's output covers the design's bill of
parts; the difference is offcuts. -/
theorem plan_covers_bom : Asm.halfIn.bom ≤ finalStock := by decide

end LadderCat
