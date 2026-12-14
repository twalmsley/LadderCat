import Mathlib.Data.List.Basic

/-!
# Wiring: part-whole composition with typed interfaces

Assemblies are *terms* of the free wiring syntax over a signature of components. This is the
free coloured operad (equivalently, a free compact-closed-style presentation) on that
signature: associativity/unit laws hold by construction because we never quotient.
Algebras over it (specs, designs, bills of parts, ...) are given by interpreting the five
generators below, and `eval` is the unique fold.

* `leaf`    a primitive component with its port interface
* `par`     put two assemblies side by side (⊗): interfaces concatenate
* `connect` mate the first two ports (they must be a mating pair) and hide them
* `swap`    exchange the first two ports
* `rot`     move the first port to the end

`swap` and `rot` generate all permutations of ports, so any pair of ports can be brought to
the front and mated.
-/

namespace LadderCat

/-- Port colours = interface types. -/
inductive PortColor
  | slideIn | slideOut      -- the sliding joint between the two halves
  | rungSocket | rungEnd    -- rung-to-rail joint
  | lockHole                -- pin/hole lock position on a rail
  deriving DecidableEq, Repr

/-- Ordered list of ports. -/
abbrev Iface := List PortColor

/-- Which colours may be mated (symmetric). -/
def MatesB : PortColor → PortColor → Bool
  | .slideIn, .slideOut => true
  | .slideOut, .slideIn => true
  | .rungSocket, .rungEnd => true
  | .rungEnd, .rungSocket => true
  | _, _ => false

def Mates (a b : PortColor) : Prop := MatesB a b = true

instance (a b : PortColor) : Decidable (Mates a b) := inferInstanceAs (Decidable (_ = true))

theorem Mates.symm {a b : PortColor} (h : Mates a b) : Mates b a := by
  cases a <;> cases b <;> simp_all [Mates, MatesB]

/-- Primitive components (signature of the operad). -/
inductive Comp
  | innerHalf   -- the half that slides inside the other
  | outerHalf   -- the half that the other slides in
  | rail
  | rung
  deriving DecidableEq, Repr

def Comp.ports : Comp → Iface
  | .innerHalf => [.slideIn]
  | .outerHalf => [.slideOut]
  | .rail => [.rungSocket, .lockHole]
  | .rung => [.rungEnd, .rungEnd]

/-- Assemblies, indexed by their *external* interface. -/
inductive Asm : Iface → Type
  | leaf (c : Comp) : Asm c.ports
  | par {i j : Iface} : Asm i → Asm j → Asm (i ++ j)
  | connect {a b : PortColor} {r : Iface} : Mates a b → Asm (a :: b :: r) → Asm r
  | swap {a b : PortColor} {r : Iface} : Asm (a :: b :: r) → Asm (b :: a :: r)
  | rot {a : PortColor} {r : Iface} : Asm (a :: r) → Asm (r ++ [a])

namespace Asm

/-- Two rails and a rung, with both rung ends plugged into the rail sockets.
The open interface left over is the two lock-hole ports. -/
def frame : Asm [.lockHole, .lockHole] :=
  -- ports: [rungEnd, rungEnd, rungSocket, lockHole, rungSocket, lockHole]
  let t0 : Asm [.rungEnd, .rungEnd, .rungSocket, .lockHole, .rungSocket, .lockHole] :=
    .par (.par (.leaf .rung) (.leaf .rail)) (.leaf .rail)
  -- rot → [rungEnd, rungSocket, lockHole, rungSocket, lockHole, rungEnd]
  let t1 : Asm [.rungEnd, .rungSocket, .lockHole, .rungSocket, .lockHole, .rungEnd] := .rot t0
  -- connect first two → [lockHole, rungSocket, lockHole, rungEnd]
  let t2 : Asm [.lockHole, .rungSocket, .lockHole, .rungEnd] := .connect (by decide) t1
  -- rot → [rungSocket, lockHole, rungEnd, lockHole]
  let t3 : Asm [.rungSocket, .lockHole, .rungEnd, .lockHole] := .rot t2
  -- swap → [lockHole, rungSocket, rungEnd, lockHole]
  let t4 : Asm [.lockHole, .rungSocket, .rungEnd, .lockHole] := .swap t3
  -- rot → [rungSocket, rungEnd, lockHole, lockHole]
  let t5 : Asm [.rungSocket, .rungEnd, .lockHole, .lockHole] := .rot t4
  .connect (by decide) t5

end Asm
end LadderCat
