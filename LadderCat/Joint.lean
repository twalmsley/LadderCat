import LadderCat.Hierarchy

/-!
# Joints: a generic fact about "two rails and a rung"

Whatever the joint (sliding, hinged, ...), a half assembled by `Asm.ladderPart` has the same
shape: the rung forces its two ends, hence both rails, to carry the *same* socket value.
`ladderPart_iff` states this once; each slice only supplies the rail behaviour.
-/

namespace LadderCat

/-- Behaviour of `ladderPart x rail` when the rung is rigid (`left end = right end`):
both rails sit at the same socket value `s`. -/
theorem ladderPart_iff (x : PortColor) (rail : Asm [.rungSocket, x]) (A : Assign)
    (hr : A .rung = {v : ℕ × ℕ × Unit | v.1 = v.2.1}) (v : ℕ × ℕ × Unit) :
    v ∈ (Asm.ladderPart x rail).eval A ↔
      ∃ s, (s, v.1, ()) ∈ rail.eval A ∧ (s, v.2.1, ()) ∈ rail.eval A := by
  obtain ⟨a, b, u⟩ := v
  simp [Asm.ladderPart, Asm.eval, Spec.connect, Spec.rot, Spec.swap, Spec.par,
    Vals.split, Comp.ports, hr]

end LadderCat
