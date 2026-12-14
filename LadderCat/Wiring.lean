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
  | hingeFront | hingeRear  -- the top hinge between the two legs in A-frame mode
  | rungSocket | rungEnd    -- rung-to-rail joint
  | lockHole                -- pin/hole lock position on a rail
  deriving DecidableEq, Repr

/-- Ordered list of ports. -/
abbrev Iface := List PortColor

/-- Which colours may be mated (symmetric). -/
def MatesB : PortColor → PortColor → Bool
  | .slideIn, .slideOut => true
  | .slideOut, .slideIn => true
  | .hingeFront, .hingeRear => true
  | .hingeRear, .hingeFront => true
  | .rungSocket, .rungEnd => true
  | .rungEnd, .rungSocket => true
  | _, _ => false

def Mates (a b : PortColor) : Prop := MatesB a b = true

instance (a b : PortColor) : Decidable (Mates a b) := inferInstanceAs (Decidable (_ = true))

theorem Mates.symm {a b : PortColor} (h : Mates a b) : Mates b a := by
  cases a <;> cases b <;> simp_all [Mates, MatesB]

/-- Primitive components (signature of the operad). -/
inductive Comp
  | innerHalf   -- the half that slides inside the other (coarse: one slide port per rail)
  | outerHalf   -- the half that the other slides in
  | frontHalf  -- A-frame mode: the front leg frame (steps side)
  | rearHalf   -- A-frame mode: the rear leg frame
  | rail
  | railFront | railRear
  | railIn      -- a rail of the inner half, exposing its slide port
  | railOut     -- a rail of the outer half
  | rung
  deriving DecidableEq, Repr

def Comp.ports : Comp → Iface
  | .innerHalf => [.slideIn, .slideIn]
  | .outerHalf => [.slideOut, .slideOut]
  | .rail => [.rungSocket, .lockHole]
  | .frontHalf => [.hingeFront, .hingeFront]
  | .rearHalf => [.hingeRear, .hingeRear]
  | .railFront => [.rungSocket, .hingeFront]
  | .railRear => [.rungSocket, .hingeRear]
  | .railIn => [.rungSocket, .slideIn]
  | .railOut => [.rungSocket, .slideOut]
  | .rung => [.rungEnd, .rungEnd]

/-- Assemblies, indexed by their *external* interface. -/
inductive Asm : Iface → Type
  | leaf (c : Comp) : Asm c.ports
  | par {i j : Iface} : Asm i → Asm j → Asm (i ++ j)
  | connect {a b : PortColor} {r : Iface} : Mates a b → Asm (a :: b :: r) → Asm r
  | swap {a b : PortColor} {r : Iface} : Asm (a :: b :: r) → Asm (b :: a :: r)
  | rot {a : PortColor} {r : Iface} : Asm (a :: r) → Asm (r ++ [a])

namespace Asm

/-- Two copies of a rail joined by one rung, both rung ends plugged into the rail sockets.
The open interface left over is the two `x` ports, one per rail. -/
def ladderPart (x : PortColor) (rail : Asm [.rungSocket, x]) : Asm [x, x] :=
  -- ports: [rungEnd, rungEnd, rungSocket, x, rungSocket, x]
  let t0 : Asm [.rungEnd, .rungEnd, .rungSocket, x, .rungSocket, x] :=
    .par (.par (.leaf .rung) rail) rail
  -- rot → [rungEnd, rungSocket, x, rungSocket, x, rungEnd]
  let t1 : Asm [.rungEnd, .rungSocket, x, .rungSocket, x, .rungEnd] := .rot t0
  -- connect first two → [x, rungSocket, x, rungEnd]
  let t2 : Asm [x, .rungSocket, x, .rungEnd] := .connect (by decide) t1
  -- rot → [rungSocket, x, rungEnd, x]
  let t3 : Asm [.rungSocket, x, .rungEnd, x] := .rot t2
  -- swap → [x, rungSocket, rungEnd, x]
  let t4 : Asm [x, .rungSocket, .rungEnd, x] := .swap t3
  -- rot → [rungSocket, rungEnd, x, x]
  let t5 : Asm [.rungSocket, .rungEnd, x, x] := .rot t4
  .connect (by decide) t5

/-- Two rails and a rung, with both rung ends plugged into the rail sockets.
The open interface left over is the two lock-hole ports. -/
def frame : Asm [.lockHole, .lockHole] := ladderPart .lockHole (.leaf .rail)

/-- The inner half-ladder as an assembly of two inner rails and a rung. -/
def halfIn : Asm [.slideIn, .slideIn] := ladderPart .slideIn (.leaf .railIn)

/-- The outer half-ladder as an assembly of two outer rails and a rung. -/
def halfOut : Asm [.slideOut, .slideOut] := ladderPart .slideOut (.leaf .railOut)

/-- The front leg frame of the A-frame: two front rails and a rung. -/
def halfFront : Asm [.hingeFront, .hingeFront] := ladderPart .hingeFront (.leaf .railFront)

/-- The rear leg frame of the A-frame: two rear rails and a rung. -/
def halfRear : Asm [.hingeRear, .hingeRear] := ladderPart .hingeRear (.leaf .railRear)

/-- Substitute an assembly for every leaf (operadic composition). -/
def expand (σ : (c : Comp) → Asm c.ports) : {i : Iface} → Asm i → Asm i
  | _, .leaf c => σ c
  | _, .par s t => .par (s.expand σ) (t.expand σ)
  | _, .connect h s => .connect h (s.expand σ)
  | _, .swap s => .swap (s.expand σ)
  | _, .rot s => .rot (s.expand σ)

end Asm

/-- The standard decomposition: each coarse half becomes the assembly of its rails and rung;
every other component stays primitive. -/
def Comp.decomp : (c : Comp) → Asm c.ports
  | .innerHalf => Asm.halfIn
  | .outerHalf => Asm.halfOut
  | .frontHalf => Asm.halfFront
  | .rearHalf => Asm.halfRear
  | c => .leaf c

end LadderCat
