import LadderCat.Slide

/-!
# Slice 2: A-frame hinge and lock angle

Requirement (invented, EN 131-shaped): in A-frame mode, at every lock detent the opening angle
at each of the four hinge ports lies in `[lo, hi]` degrees.

The mode assembly is `Asm.halves` again, with the hinge joints to be mated
(`Asm.aframeClosed`). The *same two coarse leaves, the same rails and the same fine
assignment* as slice 1: nothing here is a separate component view. Only the contract, the
requirement and the arithmetic differ.
-/

namespace LadderCat
namespace Hinge

/-- An angle is acceptable. -/
def Ok (lo hi a : ℕ) : Prop := lo ≤ a ∧ a ≤ hi

instance (lo hi a : ℕ) : Decidable (Ok lo hi a) := by unfold Ok; infer_instance

/-- Requirement on the open halves: every hinge port reports an acceptable angle. -/
def req (lo hi : ℕ) : Spec Slide.Open :=
  {v : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Unit |
    Ok lo hi v.2.1 ∧ Ok lo hi v.2.2.2.1 ∧ Ok lo hi v.2.2.2.2.2.1 ∧
      Ok lo hi v.2.2.2.2.2.2.2.1}

/-- Contract allocated to each half: both of its hinge ports report acceptable angles. -/
def contract (lo hi : ℕ) : Assign
  | .innerHalf => {v : ℕ × ℕ × ℕ × ℕ × Unit | Ok lo hi v.2.1 ∧ Ok lo hi v.2.2.2.1}
  | .outerHalf => {v : ℕ × ℕ × ℕ × ℕ × Unit | Ok lo hi v.2.1 ∧ Ok lo hi v.2.2.2.1}
  | _ => Set.univ

theorem contracts_meet_req (lo hi : ℕ) : Satisfies (contract lo hi) Asm.halves (req lo hi) := by
  intro v hv
  exact ⟨hv.1.1, hv.1.2, hv.2.1, hv.2.2⟩

/-- The only arithmetic obligation: every lock detent gives an acceptable angle. -/
theorem parts_meet_contracts (D : ConvertibleDesign) (lo hi : ℕ)
    (h : ∀ j < D.hinge.detents, Ok lo hi (D.hinge.angleAt j)) :
    ∀ c, Conv.behaviour D .aFrame c ≤ contract lo hi c := by
  intro c
  cases c with
  | innerHalf =>
    rintro ⟨a, b, c, d, u⟩ hv
    obtain ⟨⟨k, j⟩, ⟨hk, hj⟩, h1, h2, h3, h4⟩ := (Conv.halfIn_iff D _ (a, b, c, d, u)).1 hv
    have := h j hj
    rw [D.hinge.posAngle_lock hj] at h2 h4
    dsimp only at h2 h4 ⊢
    exact ⟨h2 ▸ this, h4 ▸ this⟩
  | outerHalf =>
    rintro ⟨a, b, c, d, u⟩ hv
    obtain ⟨⟨k, j⟩, ⟨hk, hj⟩, h1, h2, h3, h4⟩ := (Conv.halfOut_iff D _ (a, b, c, d, u)).1 hv
    have := h j hj
    rw [D.hinge.posAngle_lock hj] at h2 h4
    dsimp only at h2 h4 ⊢
    exact ⟨h2 ▸ this, h4 ▸ this⟩
  | _ => exact fun _ _ => trivial

/-- **Slice 2, coarse level.** -/
theorem design_satisfies (D : ConvertibleDesign) (lo hi : ℕ)
    (h : ∀ j < D.hinge.detents, Ok lo hi (D.hinge.angleAt j)) :
    Satisfies (Conv.behaviour D .aFrame) Asm.halves (req lo hi) :=
  Satisfies.of_leaves (parts_meet_contracts D lo hi h) (contracts_meet_req lo hi)

/-- **Slice 2, fine level.** -/
theorem fine_satisfies (D : ConvertibleDesign) (lo hi : ℕ)
    (h : ∀ j < D.hinge.detents, Ok lo hi (D.hinge.angleAt j)) :
    Satisfies (Conv.fine D .aFrame) (Asm.halves.expand Comp.decomp) (req lo hi) :=
  Satisfies.of_expansion (design_satisfies D lo hi h)

/-- A concrete invented hinge design: detents at 24°, 30°, 36°. -/
def h0 : HingeDesign := { firstAngle := 24, step := 6, detents := 3, foldAngle := 2 }

/-- Invented acceptable window for the opening angle, degrees. -/
def minAngle : ℕ := 20
def maxAngle : ℕ := 40

/-- Invented largest angle that counts as folded flat, degrees. -/
def maxFold : ℕ := 5

theorem h0_fold : h0.foldAngle ≤ maxFold := by decide

theorem h0_arith : ∀ j < h0.detents, Ok minAngle maxAngle (h0.angleAt j) := by
  intro j hj
  unfold Ok HingeDesign.angleAt h0 minAngle maxAngle at *
  simp only at hj ⊢
  omega

end Hinge
end LadderCat
