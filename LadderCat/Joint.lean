import LadderCat.Hierarchy

/-!
# Two rails and a rung: a generic fact

For any rail with a socket and two further ports, a half assembled by `Asm.ladderPart` has the
same shape: the rung forces its two ends, hence both rails, to carry the *same* socket value
(the rail configuration). `ladderPart_iff` states this once; the design supplies the rail
behaviour.
-/

namespace LadderCat

/-- Behaviour of `ladderPart x y rail` when the rung is rigid (`left end = right end`):
both rails sit at the same socket value `s`. Ports are `(x₁, y₁, x₂, y₂)`. -/
theorem ladderPart_iff (x y : PortColor) (rail : Asm [.rungSocket, x, y]) (A : Assign)
    (hr : A .rung = {v : (ℕ × ℕ) × (ℕ × ℕ) × Unit | v.1 = v.2.1})
    (v : PortVal x × PortVal y × PortVal x × PortVal y × Unit) :
    v ∈ (Asm.ladderPart x y rail).eval A ↔
      ∃ s, (s, v.1, v.2.1, ()) ∈ rail.eval A ∧ (s, v.2.2.1, v.2.2.2.1, ()) ∈ rail.eval A := by
  obtain ⟨a, b, c, d, u⟩ := v
  simp [Asm.ladderPart, Asm.eval, Spec.connect, Spec.rot, Spec.swap, Spec.par,
    Vals.split, Comp.ports, hr, Agree]

end LadderCat
