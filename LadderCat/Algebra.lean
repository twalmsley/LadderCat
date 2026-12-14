import LadderCat.Hierarchy

/-!
# Algebras over the wiring operad, and the universal property of `Asm`

A `WAlg` interprets the five wiring generators (and the primitive components). Specs/designs
(`Behaviour`), bills of parts (`Process`) and total lengths are all instances. `Asm` itself is
the *free* one (`freeAlg`), so `Asm.fold` is the unique homomorphism extending a choice of
leaf values (`fold_unique`): that is the universal property of the free coloured operad,
stated and proved for our concrete syntax.
-/

namespace LadderCat

/-- An algebra over the wiring operad on the signature `Comp`. -/
structure WAlg where
  Carrier : Iface → Type
  leaf : (c : Comp) → Carrier c.ports
  par : {i j : Iface} → Carrier i → Carrier j → Carrier (i ++ j)
  connect : {a b : PortColor} → {r : Iface} → Mates a b → Carrier (a :: b :: r) → Carrier r
  swap : {a b : PortColor} → {r : Iface} → Carrier (a :: b :: r) → Carrier (b :: a :: r)
  rot : {a : PortColor} → {r : Iface} → Carrier (a :: r) → Carrier (r ++ [a])

/-- The unique fold of an assembly into any algebra. -/
def Asm.fold (A : WAlg) : {i : Iface} → Asm i → A.Carrier i
  | _, .leaf c => A.leaf c
  | _, .par s t => A.par (s.fold A) (t.fold A)
  | _, .connect h s => A.connect h (s.fold A)
  | _, .swap s => A.swap (s.fold A)
  | _, .rot s => A.rot (s.fold A)

/-- The free algebra: carriers are assemblies, operations are the constructors. -/
def freeAlg : WAlg where
  Carrier := Asm
  leaf := .leaf
  par := .par
  connect := .connect
  swap := .swap
  rot := .rot

/-- Homomorphism of algebras: a family of maps commuting with every operation. -/
structure WAlg.Hom (A B : WAlg) where
  map : (i : Iface) → A.Carrier i → B.Carrier i
  map_leaf : ∀ c, map _ (A.leaf c) = B.leaf c
  map_par : ∀ {i j : Iface} (s : A.Carrier i) (t : A.Carrier j),
    map _ (A.par s t) = B.par (map i s) (map j t)
  map_connect : ∀ {a b : PortColor} {r : Iface} (h : Mates a b) (s : A.Carrier (a :: b :: r)),
    map _ (A.connect h s) = B.connect h (map _ s)
  map_swap : ∀ {a b : PortColor} {r : Iface} (s : A.Carrier (a :: b :: r)),
    map _ (A.swap s) = B.swap (map _ s)
  map_rot : ∀ {a : PortColor} {r : Iface} (s : A.Carrier (a :: r)),
    map _ (A.rot s) = B.rot (map _ s)

/-- `fold` is a homomorphism out of the free algebra. -/
def WAlg.Hom.fold (A : WAlg) : WAlg.Hom freeAlg A where
  map _ t := t.fold A
  map_leaf _ := rfl
  map_par _ _ := rfl
  map_connect _ _ := rfl
  map_swap _ := rfl
  map_rot _ := rfl

/-- **Universal property.** Any homomorphism out of the free algebra is the fold of its
values on the leaves. -/
theorem WAlg.Hom.eq_fold {A : WAlg} (h : WAlg.Hom freeAlg A) {i : Iface} (t : Asm i) :
    h.map i t = t.fold A := by
  induction t with
  | leaf c => exact h.map_leaf c
  | par s t ihs iht => exact (h.map_par s t).trans (by rw [ihs, iht]; rfl)
  | connect hm s ih => exact (h.map_connect hm s).trans (by rw [ih]; rfl)
  | swap s ih => exact (h.map_swap s).trans (by rw [ih]; rfl)
  | rot s ih => exact (h.map_rot s).trans (by rw [ih]; rfl)

/-- Composing the fold with a homomorphism of algebras gives the fold in the target: algebra
homomorphisms commute with evaluation. -/
theorem WAlg.Hom.map_fold {A B : WAlg} (f : WAlg.Hom A B) {i : Iface} (t : Asm i) :
    f.map i (t.fold A) = t.fold B := by
  induction t with
  | leaf c => exact f.map_leaf c
  | par s t ihs iht => exact (f.map_par _ _).trans (by rw [ihs, iht]; rfl)
  | connect hm s ih => exact (f.map_connect hm _).trans (by rw [ih]; rfl)
  | swap s ih => exact (f.map_swap _).trans (by rw [ih]; rfl)
  | rot s ih => exact (f.map_rot _).trans (by rw [ih]; rfl)

end LadderCat
