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
the front and mated. The traces below were found by breadth-first search over port orders and
are checked by the type checker.

The convertible ladder has *one* set of physical rails. Each rail exposes a slide port and a
hinge port, so the same components take part in both modes: extension mode mates the slide
ports and leaves the hinge ports open; A-frame mode does the reverse.
-/

namespace LadderCat

/-- Port colours = interface types. -/
inductive PortColor
  | slideIn | slideOut      -- the sliding joint between the two halves
  | hingeFront | hingeRear  -- the top hinge between the two halves in A-frame mode
  | rungSocket | rungEnd    -- rung-to-rail joint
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
  | innerHalf   -- coarse: the half that slides inside the other (front leg frame in A-frame)
  | outerHalf   -- coarse: the half the other slides in (rear leg frame in A-frame)
  | railIn      -- a rail of the inner half
  | railOut     -- a rail of the outer half
  | rung
  deriving DecidableEq, Repr

/-- A half's ports, in order: (slide, hinge) of rail 1, then (slide, hinge) of rail 2. -/
def Comp.ports : Comp → Iface
  | .innerHalf => [.slideIn, .hingeFront, .slideIn, .hingeFront]
  | .outerHalf => [.slideOut, .hingeRear, .slideOut, .hingeRear]
  | .railIn => [.rungSocket, .slideIn, .hingeFront]
  | .railOut => [.rungSocket, .slideOut, .hingeRear]
  | .rung => [.rungEnd, .rungEnd]

/-- Assemblies, indexed by their *external* interface. -/
inductive Asm : Iface → Type
  | leaf (c : Comp) : Asm c.ports
  | par {i j : Iface} : Asm i → Asm j → Asm (i ++ j)
  | connect {a b : PortColor} {r : Iface} : Mates a b → Asm (a :: b :: r) → Asm r
  | swap {a b : PortColor} {r : Iface} : Asm (a :: b :: r) → Asm (b :: a :: r)
  | rot {a : PortColor} {r : Iface} : Asm (a :: r) → Asm (r ++ [a])

namespace Asm

/-- Two copies of a rail (with a slide-like port `x` and a hinge-like port `y`) joined by one
rung, both rung ends plugged into the rail sockets. The open interface is `[x, y, x, y]`:
the two ports of rail 1, then the two ports of rail 2. -/
def ladderPart (x y : PortColor) (rail : Asm [.rungSocket, x, y]) : Asm [x, y, x, y] :=
  let t0 : Asm [.rungEnd, .rungEnd, .rungSocket, x, y, .rungSocket, x, y] :=
    .par (.par (.leaf .rung) rail) rail
  let t1 : Asm [.rungEnd, .rungSocket, x, y, .rungSocket, x, y, .rungEnd] := .rot t0
  let t2 : Asm [x, y, .rungSocket, x, y, .rungEnd] := .connect (by decide) t1
  let t3 : Asm [y, .rungSocket, x, y, .rungEnd, x] := .rot t2
  let t4 : Asm [.rungSocket, x, y, .rungEnd, x, y] := .rot t3
  let t5 : Asm [x, .rungSocket, y, .rungEnd, x, y] := .swap t4
  let t6 : Asm [.rungSocket, y, .rungEnd, x, y, x] := .rot t5
  let t7 : Asm [y, .rungSocket, .rungEnd, x, y, x] := .swap t6
  let t8 : Asm [.rungSocket, .rungEnd, x, y, x, y] := .rot t7
  let t9 : Asm [x, y, x, y] := .connect (by decide) t8
  t9

/-- The inner half-ladder as an assembly of two inner rails and a rung. -/
def halfIn : Asm [.slideIn, .hingeFront, .slideIn, .hingeFront] :=
  ladderPart .slideIn .hingeFront (.leaf .railIn)

/-- The outer half-ladder as an assembly of two outer rails and a rung. -/
def halfOut : Asm [.slideOut, .hingeRear, .slideOut, .hingeRear] :=
  ladderPart .slideOut .hingeRear (.leaf .railOut)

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
  | c => .leaf c

/-! ## The two modes of the convertible ladder

Both are assemblies of the *same* two coarse leaves. The open ports of the `…Closed`
assemblies are the other mode's joint, left unmated. -/

/-- Both halves side by side, no joints closed. Ports (indices 0–7):
inner rail 1 (slide, hinge), inner rail 2 (slide, hinge), outer rail 1, outer rail 2. -/
def Asm.halves : Asm [.slideIn, .hingeFront, .slideIn, .hingeFront,
    .slideOut, .hingeRear, .slideOut, .hingeRear] :=
  .par (.leaf .innerHalf) (.leaf .outerHalf)

/-- Extension mode: each inner rail's slide port mated to the matching outer rail's. -/
def Asm.extensionClosed : Asm [.hingeFront, .hingeFront, .hingeRear, .hingeRear] :=
  let t0 := Asm.halves
  let t1 : Asm [.hingeFront, .slideIn, .slideIn, .hingeFront, .slideOut, .hingeRear, .slideOut, .hingeRear] := .swap t0
  let t2 : Asm [.slideIn, .slideIn, .hingeFront, .slideOut, .hingeRear, .slideOut, .hingeRear, .hingeFront] := .rot t1
  let t3 : Asm [.slideIn, .slideIn, .hingeFront, .slideOut, .hingeRear, .slideOut, .hingeRear, .hingeFront] := .swap t2
  let t4 : Asm [.slideIn, .hingeFront, .slideOut, .hingeRear, .slideOut, .hingeRear, .hingeFront, .slideIn] := .rot t3
  let t5 : Asm [.hingeFront, .slideIn, .slideOut, .hingeRear, .slideOut, .hingeRear, .hingeFront, .slideIn] := .swap t4
  let t6 : Asm [.slideIn, .slideOut, .hingeRear, .slideOut, .hingeRear, .hingeFront, .slideIn, .hingeFront] := .rot t5
  let t7 : Asm [.hingeRear, .slideOut, .hingeRear, .hingeFront, .slideIn, .hingeFront] := .connect (by decide) t6
  let t8 : Asm [.slideOut, .hingeRear, .hingeFront, .slideIn, .hingeFront, .hingeRear] := .rot t7
  let t9 : Asm [.hingeRear, .slideOut, .hingeFront, .slideIn, .hingeFront, .hingeRear] := .swap t8
  let t10 : Asm [.slideOut, .hingeFront, .slideIn, .hingeFront, .hingeRear, .hingeRear] := .rot t9
  let t11 : Asm [.hingeFront, .slideOut, .slideIn, .hingeFront, .hingeRear, .hingeRear] := .swap t10
  let t12 : Asm [.slideOut, .slideIn, .hingeFront, .hingeRear, .hingeRear, .hingeFront] := .rot t11
  let t13 : Asm [.hingeFront, .hingeRear, .hingeRear, .hingeFront] := .connect (by decide) t12
  let t14 : Asm [.hingeRear, .hingeRear, .hingeFront, .hingeFront] := .rot t13
  let t15 : Asm [.hingeRear, .hingeFront, .hingeFront, .hingeRear] := .rot t14
  let t16 : Asm [.hingeFront, .hingeFront, .hingeRear, .hingeRear] := .rot t15
  t16

/-- A-frame mode: each inner rail's hinge port mated to the matching outer rail's. -/
def Asm.aframeClosed : Asm [.slideIn, .slideIn, .slideOut, .slideOut] :=
  let t0 := Asm.halves
  let t1 : Asm [.hingeFront, .slideIn, .hingeFront, .slideOut, .hingeRear, .slideOut, .hingeRear, .slideIn] := .rot t0
  let t2 : Asm [.slideIn, .hingeFront, .hingeFront, .slideOut, .hingeRear, .slideOut, .hingeRear, .slideIn] := .swap t1
  let t3 : Asm [.hingeFront, .hingeFront, .slideOut, .hingeRear, .slideOut, .hingeRear, .slideIn, .slideIn] := .rot t2
  let t4 : Asm [.hingeFront, .hingeFront, .slideOut, .hingeRear, .slideOut, .hingeRear, .slideIn, .slideIn] := .swap t3
  let t5 : Asm [.hingeFront, .slideOut, .hingeRear, .slideOut, .hingeRear, .slideIn, .slideIn, .hingeFront] := .rot t4
  let t6 : Asm [.slideOut, .hingeFront, .hingeRear, .slideOut, .hingeRear, .slideIn, .slideIn, .hingeFront] := .swap t5
  let t7 : Asm [.hingeFront, .hingeRear, .slideOut, .hingeRear, .slideIn, .slideIn, .hingeFront, .slideOut] := .rot t6
  let t8 : Asm [.slideOut, .hingeRear, .slideIn, .slideIn, .hingeFront, .slideOut] := .connect (by decide) t7
  let t9 : Asm [.hingeRear, .slideIn, .slideIn, .hingeFront, .slideOut, .slideOut] := .rot t8
  let t10 : Asm [.slideIn, .hingeRear, .slideIn, .hingeFront, .slideOut, .slideOut] := .swap t9
  let t11 : Asm [.hingeRear, .slideIn, .hingeFront, .slideOut, .slideOut, .slideIn] := .rot t10
  let t12 : Asm [.slideIn, .hingeRear, .hingeFront, .slideOut, .slideOut, .slideIn] := .swap t11
  let t13 : Asm [.hingeRear, .hingeFront, .slideOut, .slideOut, .slideIn, .slideIn] := .rot t12
  let t14 : Asm [.slideOut, .slideOut, .slideIn, .slideIn] := .connect (by decide) t13
  let t15 : Asm [.slideOut, .slideIn, .slideIn, .slideOut] := .rot t14
  let t16 : Asm [.slideIn, .slideIn, .slideOut, .slideOut] := .rot t15
  t16

/-- Stowed: the extension assembly with its hinge joints mated as well, so both joints are
closed (halves nested and folded together). No ports remain open; everything the model says
about it is a statement about the hidden joint values. Rails 1 and 2 of a half are forced to
the same configuration by the rung, so which inner/outer rails are mated does not matter. -/
def Asm.stowedClosed : Asm [] :=
  let t0 := Asm.extensionClosed
  let t1 : Asm [.hingeFront, .hingeRear, .hingeRear, .hingeFront] := .rot t0
  let t2 : Asm [.hingeRear, .hingeFront] := .connect (by decide) t1
  let t3 : Asm [.hingeFront, .hingeRear] := .swap t2
  .connect (by decide) t3

end LadderCat
