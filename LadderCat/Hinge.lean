import LadderCat.Joint
import LadderCat.Slide

/-!
# Slice 2: A-frame hinge and lock angle

Requirement (invented, EN 131-shaped): in A-frame mode, at every lock detent the opening angle
between the two leg frames lies in `[lo, hi]` degrees.

Design: the hinge locks at `detents` positions, `firstAngle + j * step` degrees at detent `j`.

Same method as slice 1, reusing the generic rail-and-rung lemma `ladderPart_iff`:
the two leg frames are leaves at the coarse level, assemblies of rails and a rung at the fine
level, the hinge ports are mated pairwise, and the shared value at a mated pair is the angle.

Modelling note: the A-frame and extension modes use different component *views* of the same
physical ladder (`frontHalf`/`rearHalf` here, `innerHalf`/`outerHalf` in slice 1). In IES terms
the joints are properties of states of the parts, so each mode is the assembly that describes
the ladder during one kind of state. Identifying the physical rails across modes (one rail with
both a slide and a hinge port) is future work.
-/

namespace LadderCat

structure HingeDesign where
  firstAngle : ℕ
  step : ℕ
  detents : ℕ
  deriving Repr

/-- Opening angle (degrees) at lock detent `j`. -/
def HingeDesign.angleAt (d : HingeDesign) (j : ℕ) : ℕ := d.firstAngle + j * d.step

namespace Hinge

/-- The A-frame ladder, hinges open: front leg frame beside rear leg frame. -/
def aframe : Asm [.hingeFront, .hingeFront, .hingeRear, .hingeRear] :=
  .par (.leaf .frontHalf) (.leaf .rearHalf)

/-- The same with both hinges closed (each front rail mated to its rear rail). -/
def aframeClosed : Asm [] :=
  let t1 : Asm [.hingeFront, .hingeFront, .hingeRear, .hingeRear] := aframe
  let t2 : Asm [.hingeFront, .hingeFront, .hingeRear, .hingeRear] := .swap t1
  let t3 : Asm [.hingeFront, .hingeRear, .hingeRear, .hingeFront] := .rot t2
  let t4 : Asm [.hingeRear, .hingeFront] := .connect (by decide) t3
  .connect (by decide) t4

/-- An angle is acceptable. -/
def Ok (lo hi a : ℕ) : Prop := lo ≤ a ∧ a ≤ hi

/-- Requirement on the open hinges: all four reported angles are acceptable. -/
def req (lo hi : ℕ) : Spec [.hingeFront, .hingeFront, .hingeRear, .hingeRear] :=
  {v : ℕ × ℕ × ℕ × ℕ × Unit | Ok lo hi v.1 ∧ Ok lo hi v.2.1 ∧ Ok lo hi v.2.2.1 ∧
    Ok lo hi v.2.2.2.1}

/-- Contract allocated to each leg frame. -/
def contract (lo hi : ℕ) : Assign
  | .frontHalf => {v : ℕ × ℕ × Unit | Ok lo hi v.1 ∧ Ok lo hi v.2.1}
  | .rearHalf => {v : ℕ × ℕ × Unit | Ok lo hi v.1 ∧ Ok lo hi v.2.1}
  | _ => Set.univ

/-- Fine-level behaviour: a rail sits at one detent `j` and reports `angleAt j`; a rung forces
equal detents at its two ends. -/
def fine (d : HingeDesign) : Assign
  | .railFront => {v : ℕ × ℕ × Unit | ∃ j < d.detents, v.1 = j ∧ v.2.1 = d.angleAt j}
  | .railRear => {v : ℕ × ℕ × Unit | ∃ j < d.detents, v.1 = j ∧ v.2.1 = d.angleAt j}
  | .rung => {v : ℕ × ℕ × Unit | v.1 = v.2.1}
  | _ => Set.univ

/-- Coarse behaviour: each leg frame behaves as its decomposition does. -/
def behaviour (d : HingeDesign) : Assign := Asm.coarsen Comp.decomp (fine d)

theorem halfFront_iff (d : HingeDesign) (v : ℕ × ℕ × Unit) :
    v ∈ Asm.halfFront.eval (fine d) ↔
      ∃ j < d.detents, v.1 = d.angleAt j ∧ v.2.1 = d.angleAt j := by
  unfold Asm.halfFront
  refine (ladderPart_iff .hingeFront (.leaf .railFront) (fine d) rfl v).trans ?_
  simp only [Asm.eval, fine, Set.mem_setOf_eq]
  constructor
  · rintro ⟨s, ⟨j, hj, h1, h2⟩, ⟨j', hj', h1', h2'⟩⟩
    subst h1 h1'
    exact ⟨_, hj, h2, h2'⟩
  · rintro ⟨j, hj, h1, h2⟩
    exact ⟨j, ⟨j, hj, rfl, h1⟩, ⟨j, hj, rfl, h2⟩⟩

theorem halfRear_iff (d : HingeDesign) (v : ℕ × ℕ × Unit) :
    v ∈ Asm.halfRear.eval (fine d) ↔
      ∃ j < d.detents, v.1 = d.angleAt j ∧ v.2.1 = d.angleAt j := by
  unfold Asm.halfRear
  refine (ladderPart_iff .hingeRear (.leaf .railRear) (fine d) rfl v).trans ?_
  simp only [Asm.eval, fine, Set.mem_setOf_eq]
  constructor
  · rintro ⟨s, ⟨j, hj, h1, h2⟩, ⟨j', hj', h1', h2'⟩⟩
    subst h1 h1'
    exact ⟨_, hj, h2, h2'⟩
  · rintro ⟨j, hj, h1, h2⟩
    exact ⟨j, ⟨j, hj, rfl, h1⟩, ⟨j, hj, rfl, h2⟩⟩

theorem contracts_meet_req (lo hi : ℕ) : Satisfies (contract lo hi) aframe (req lo hi) := by
  intro v hv
  exact ⟨hv.1.1, hv.1.2, hv.2.1, hv.2.2⟩

/-- The only arithmetic obligation: every lock detent gives an acceptable angle. -/
theorem parts_meet_contracts (d : HingeDesign) (lo hi : ℕ)
    (h : ∀ j < d.detents, Ok lo hi (d.angleAt j)) : ∀ c, behaviour d c ≤ contract lo hi c := by
  intro c
  cases c with
  | frontHalf =>
    rintro ⟨a, b, u⟩ hv
    obtain ⟨j, hj, h1, h2⟩ := (halfFront_iff d (a, b, u)).1 hv
    exact ⟨h1 ▸ h j hj, h2 ▸ h j hj⟩
  | rearHalf =>
    rintro ⟨a, b, u⟩ hv
    obtain ⟨j, hj, h1, h2⟩ := (halfRear_iff d (a, b, u)).1 hv
    exact ⟨h1 ▸ h j hj, h2 ▸ h j hj⟩
  | _ => exact fun _ _ => trivial

/-- **Slice 2, coarse level.** -/
theorem design_satisfies (d : HingeDesign) (lo hi : ℕ)
    (h : ∀ j < d.detents, Ok lo hi (d.angleAt j)) :
    Satisfies (behaviour d) aframe (req lo hi) :=
  Satisfies.of_leaves (parts_meet_contracts d lo hi h) (contracts_meet_req lo hi)

/-- **Slice 2, fine level.** -/
theorem fine_satisfies (d : HingeDesign) (lo hi : ℕ)
    (h : ∀ j < d.detents, Ok lo hi (d.angleAt j)) :
    Satisfies (fine d) (aframe.expand Comp.decomp) (req lo hi) :=
  Satisfies.of_expansion (design_satisfies d lo hi h)

/-- Non-vacuity: with both hinges closed there is a consistent configuration (detent 0). -/
theorem realisable (d : HingeDesign) (hj : 0 < d.detents) :
    Realisable (behaviour d) aframeClosed := by
  refine ⟨(), ?_⟩
  simp only [aframeClosed, aframe, Asm.eval, Spec.connect, Spec.swap, Spec.rot,
    Spec.par, Vals.split]
  refine ⟨d.angleAt 0, d.angleAt 0, ?_⟩
  show _ ∈ Asm.halfFront.eval (fine d) ∧ _ ∈ Asm.halfRear.eval (fine d)
  exact ⟨(halfFront_iff d _).2 ⟨0, hj, rfl, rfl⟩, (halfRear_iff d _).2 ⟨0, hj, rfl, rfl⟩⟩

/-- A concrete invented design: detents at 24°, 30°, 36°. -/
def h0 : HingeDesign := { firstAngle := 24, step := 6, detents := 3 }

/-- Invented acceptable window for the opening angle, degrees. -/
def minAngle : ℕ := 20
def maxAngle : ℕ := 40

theorem h0_arith : ∀ j < h0.detents, Ok minAngle maxAngle (h0.angleAt j) := by
  intro j hj
  unfold Ok HingeDesign.angleAt h0 minAngle maxAngle at *
  simp only at hj ⊢
  omega

theorem h0_satisfies : Satisfies (behaviour h0) aframe (req minAngle maxAngle) :=
  design_satisfies h0 minAngle maxAngle h0_arith

theorem h0_fine_satisfies :
    Satisfies (fine h0) (aframe.expand Comp.decomp) (req minAngle maxAngle) :=
  fine_satisfies h0 minAngle maxAngle h0_arith

end Hinge
end LadderCat
