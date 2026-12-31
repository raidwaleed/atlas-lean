/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Hom.Lattice
public import Mathlib.Order.ModularLattice

/-!
# Distributive and modular lattices: the sublattices `M₃` and `N₅`

`M₃` is the five-element lattice `0 < a, b, c < 1` with `a`, `b`, `c` pairwise incomparable, and
`N₅` the five-element lattice with `0 < a < b < 1` and `0 < c < 1`, where `c` is incomparable to `a`
and `b`. A lattice fails a distributive law exactly when `M₃` or `N₅` embeds into it (Birkhoff), and
it is not modular exactly when `N₅` embeds into it (Dedekind).

## Main results

- `MathlibExt.Order.ForbiddenSublattices.not_distrib_not_modular_iff_embeds`

## Implementation notes

* `M₃` and `N₅` are inductive types with five constructors, ordered by explicit formulas; joins and
  meets of comparable elements are the larger and the smaller one, and those of incomparable
  elements are the top and the bottom. They have no docstrings, and so no pages of their own: the
  theorem's docstring describes them.
* An embedding is an injective lattice homomorphism, a map preserving binary joins and meets but not
  necessarily the bottom or the top, so its image is a sublattice isomorphic to its source.
* For a nonmodular lattice, elements `x ≤ z` and `y` with `(x ⊔ y) ⊓ z ≰ x ⊔ y ⊓ z` give a copy of
  `N₅` with middle elements `x ⊔ y ⊓ z < (x ⊔ y) ⊓ z` and `y`. For a modular lattice that is not
  distributive, Birkhoff's construction gives a copy of `M₃` between
  `d = a ⊓ b ⊔ a ⊓ c ⊔ b ⊓ c` and `e = (a ⊔ b) ⊓ (a ⊔ c) ⊓ (b ⊔ c)`; the joins follow from the meets
  by duality.

## References

* S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, the Millennium Edition,
  Chapter I, Section 3, Theorems 3.5 and 3.6.
  <https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra.pdf>
-/

@[expose] public section

namespace MathlibExt.Order.ForbiddenSublattices

/-! ### The lattices `M₃` and `N₅` -/

-- The five elements of the lattice `M₃`: a bottom, three pairwise incomparable middle elements and
-- a top. It has no docstring, and so no page of its own; `not_distrib_not_modular_iff_embeds`
-- describes it.
@[nolint docBlame]
inductive M₃ | bot | a | b | c | top
  deriving DecidableEq

-- The five elements of the lattice `N₅`: a bottom, a chain `a < b`, an element `c` incomparable to
-- `a` and `b`, and a top. It has no docstring, and so no page of its own;
-- `not_distrib_not_modular_iff_embeds` describes it.
@[nolint docBlame]
inductive N₅ | bot | a | b | c | top
  deriving DecidableEq

namespace M₃

instance : Lattice M₃ where
  le x y := x = bot ∨ y = top ∨ x = y
  lt x y := (x = bot ∨ y = top ∨ x = y) ∧ ¬(y = bot ∨ x = top ∨ y = x)
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  sup x y := if x = bot ∨ y = top ∨ x = y then y else if y = bot ∨ x = top ∨ y = x then x else top
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf x y := if x = bot ∨ y = top ∨ x = y then x else if y = bot ∨ x = top ∨ y = x then y else bot
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

instance : DecidableRel (α := M₃) (· ≤ ·) := fun x y =>
  inferInstanceAs (Decidable (x = bot ∨ y = top ∨ x = y))

private lemma sup_eq (x y : M₃) :
    x ⊔ y = if x = bot ∨ y = top ∨ x = y then y else if y = bot ∨ x = top ∨ y = x then x else top :=
  rfl

private lemma inf_eq (x y : M₃) :
    x ⊓ y = if x = bot ∨ y = top ∨ x = y then x else if y = bot ∨ x = top ∨ y = x then y else bot :=
  rfl

end M₃

namespace N₅

instance : Lattice N₅ where
  le x y := x = bot ∨ y = top ∨ x = y ∨ (x = a ∧ y = b)
  lt x y := (x = bot ∨ y = top ∨ x = y ∨ (x = a ∧ y = b)) ∧
    ¬(y = bot ∨ x = top ∨ y = x ∨ (y = a ∧ x = b))
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  sup x y := if x = bot ∨ y = top ∨ x = y ∨ (x = a ∧ y = b) then y
    else if y = bot ∨ x = top ∨ y = x ∨ (y = a ∧ x = b) then x else top
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf x y := if x = bot ∨ y = top ∨ x = y ∨ (x = a ∧ y = b) then x
    else if y = bot ∨ x = top ∨ y = x ∨ (y = a ∧ x = b) then y else bot
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

instance : DecidableRel (α := N₅) (· ≤ ·) := fun x y =>
  inferInstanceAs (Decidable (x = bot ∨ y = top ∨ x = y ∨ (x = a ∧ y = b)))

private lemma sup_eq (x y : N₅) :
    x ⊔ y = if x = bot ∨ y = top ∨ x = y ∨ (x = a ∧ y = b) then y
      else if y = bot ∨ x = top ∨ y = x ∨ (y = a ∧ x = b) then x else top :=
  rfl

private lemma inf_eq (x y : N₅) :
    x ⊓ y = if x = bot ∨ y = top ∨ x = y ∨ (x = a ∧ y = b) then x
      else if y = bot ∨ x = top ∨ y = x ∨ (y = a ∧ x = b) then y else bot :=
  rfl

end N₅

variable {L : Type*} [Lattice L]

/-! ### Embeddings preserve and reflect the laws -/

-- An injective lattice homomorphism pulls the first distributive law back.
private lemma distrib₁_of_injective {A : Type*} [Lattice A] (f : LatticeHom A L)
    (hf : Function.Injective f) (h : ∀ x y z : L, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) (x y z : A) :
    x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z :=
  hf (by simp only [map_sup, map_inf]; exact h _ _ _)

-- An injective lattice homomorphism pulls the modular law back.
private lemma isModularLattice_of_injective {A : Type*} [Lattice A] (f : LatticeHom A L)
    (hf : Function.Injective f) [IsModularLattice L] : IsModularLattice A :=
  ⟨fun {_} y {_} hxz => (orderEmbeddingOfInjective f hf).le_iff_le.1 (by
    simp only [orderEmbeddingOfInjective_apply, map_sup, map_inf]
    exact IsModularLattice.sup_inf_le_assoc_of_le (f y) (OrderHomClass.mono f hxz))⟩

-- `M₃` fails the first distributive law.
private lemma m₃_not_distrib₁ : ¬ ∀ x y z : M₃, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z := fun h => by
  have := h .a .b .c
  revert this
  decide

-- `N₅` fails the first distributive law.
private lemma n₅_not_distrib₁ : ¬ ∀ x y z : N₅, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z := fun h => by
  have := h .b .a .c
  revert this
  decide

-- `N₅` is not modular.
private lemma n₅_not_isModularLattice : ¬ IsModularLattice N₅ := fun h => by
  have := h.sup_inf_le_assoc_of_le (x := .a) (z := .b) .c (by decide)
  revert this
  decide

/-! ### Copies of `N₅` and `M₃` -/

/-- Elements `p < q` and `r` of a lattice with `r ⊓ q ≤ p` and `q ≤ r ⊔ p` span a copy of `N₅`. -/
private lemma exists_n₅ {p q r : L} (hpq : p < q) (hm : r ⊓ q ≤ p) (hj : q ≤ r ⊔ p) :
    ∃ f : LatticeHom N₅ L, Function.Injective f := by
  have hm' : r ⊓ q = r ⊓ p := le_antisymm (le_inf inf_le_left hm) (inf_le_inf_left r hpq.le)
  have hj' : r ⊔ q = r ⊔ p := le_antisymm (sup_le le_sup_left hj) (sup_le_sup_left hpq.le r)
  have h₁ : p ⊔ q = q := sup_eq_right.2 hpq.le
  have h₂ : p ⊓ q = p := inf_eq_left.2 hpq.le
  have h₃ : p ≠ q := hpq.ne
  have hp : p ⊔ r ⊓ p = p := sup_eq_left.2 inf_le_right
  have hq : q ⊓ (r ⊔ p) = q := inf_eq_left.2 hj
  have hr : r ⊔ r ⊓ p = r ∧ r ⊓ (r ⊔ p) = r := ⟨sup_inf_self, inf_sup_self⟩
  let g : N₅ → L := fun x => match x with
    | .bot => r ⊓ p | .a => p | .b => q | .c => r | .top => r ⊔ p
  refine ⟨{ toFun := g, map_sup' := fun x y => ?_, map_inf' := fun x y => ?_ }, fun x y hxy => ?_⟩
  · cases x <;> cases y <;> simp only [N₅.sup_eq, g] <;> grind
  · cases x <;> cases y <;> simp only [N₅.inf_eq, g] <;> grind
  · change g x = g y at hxy
    cases x <;> cases y <;> simp only [g] at hxy <;> grind

/-- Three elements of a lattice whose pairwise meets are `o` and whose pairwise joins are `i ≠ o`
span a copy of `M₃`. -/
private lemma exists_m₃ {o i x y z : L} (hxy : x ⊓ y = o) (hxz : x ⊓ z = o) (hyz : y ⊓ z = o)
    (hxy' : x ⊔ y = i) (hxz' : x ⊔ z = i) (hyz' : y ⊔ z = i) (hoi : o ≠ i) :
    ∃ f : LatticeHom M₃ L, Function.Injective f := by
  have hx : x ⊔ o = x ∧ x ⊓ i = x := ⟨hxy ▸ sup_inf_self, hxy' ▸ inf_sup_self⟩
  have hy : y ⊔ o = y ∧ y ⊓ i = y := ⟨hyz ▸ sup_inf_self, hyz' ▸ inf_sup_self⟩
  have hz : z ⊔ o = z ∧ z ⊓ i = z :=
    ⟨sup_eq_left.2 (hyz ▸ inf_le_right), inf_eq_left.2 (hyz' ▸ le_sup_right)⟩
  let g : M₃ → L := fun w => match w with
    | .bot => o | .a => x | .b => y | .c => z | .top => i
  refine ⟨{ toFun := g, map_sup' := fun u v => ?_, map_inf' := fun u v => ?_ }, fun u v huv => ?_⟩
  · cases u <;> cases v <;> simp only [M₃.sup_eq, g] <;> grind
  · cases u <;> cases v <;> simp only [M₃.inf_eq, g] <;> grind
  · change g u = g v at huv
    cases u <;> cases v <;> simp only [g] at huv <;> grind [sup_comm, inf_comm]

/-! ### Birkhoff's construction -/

/-- For any elements `a`, `b`, `c` of a lattice, the join of the pairwise meets lies below the meet
of the pairwise joins. -/
private lemma birkhoff_le (a b c : L) :
    a ⊓ b ⊔ a ⊓ c ⊔ b ⊓ c ≤ (a ⊔ b) ⊓ (a ⊔ c) ⊓ (b ⊔ c) := by
  simp only [sup_le_iff, le_inf_iff]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩ <;>
    first
    | exact inf_le_left.trans le_sup_left | exact inf_le_left.trans le_sup_right
    | exact inf_le_right.trans le_sup_left | exact inf_le_right.trans le_sup_right

-- In a modular lattice, with `d = a ⊓ b ⊔ a ⊓ c ⊔ b ⊓ c` and `e = (a ⊔ b) ⊓ (a ⊔ c) ⊓ (b ⊔ c)`,
-- the elements `a ⊓ e ⊔ d` and `b ⊓ e ⊔ d` meet in `d`.
private lemma birkhoff_inf [IsModularLattice L] {d e : L} (a b c : L)
    (hd : d = a ⊓ b ⊔ a ⊓ c ⊔ b ⊓ c) (he : e = (a ⊔ b) ⊓ (a ⊔ c) ⊓ (b ⊔ c)) :
    (a ⊓ e ⊔ d) ⊓ (b ⊓ e ⊔ d) = d := by
  have hac : a ⊓ c ≤ d := by rw [hd]; exact le_sup_right.trans le_sup_left
  have hba : b ⊓ a ≤ d := by rw [hd, inf_comm b a]; exact le_sup_left.trans le_sup_left
  have hde : d ≤ e := hd ▸ he ▸ birkhoff_le a b c
  have hae : a ⊓ e = a ⊓ (b ⊔ c) := by rw [he]; simp only [← inf_assoc, inf_sup_self]
  have hbd : b ⊔ d = b ⊔ a ⊓ c := by
    rw [hd]
    refine le_antisymm (sup_le le_sup_left (sup_le (sup_le ?_ le_sup_right) ?_))
      (sup_le le_sup_left ((le_sup_right.trans le_sup_left).trans le_sup_right))
    · exact inf_le_right.trans le_sup_left
    · exact inf_le_left.trans le_sup_left
  calc (a ⊓ e ⊔ d) ⊓ (b ⊓ e ⊔ d)
      = d ⊔ a ⊓ e ⊓ (b ⊓ e ⊔ d) := by
        rw [sup_comm (a ⊓ e), sup_inf_assoc_of_le _ le_sup_right]
    _ = d ⊔ a ⊓ e ⊓ ((d ⊔ b) ⊓ e) := by rw [sup_comm (b ⊓ e) d, ← sup_inf_assoc_of_le b hde]
    _ = d ⊔ a ⊓ e ⊓ (b ⊔ d) := by
        rw [inf_comm (d ⊔ b) e, ← inf_assoc, inf_assoc a e e, inf_idem, sup_comm d b]
    _ = d ⊔ a ⊓ ((b ⊔ a ⊓ c) ⊓ (b ⊔ c)) := by
        rw [hae, hbd, inf_assoc, inf_comm (b ⊔ c)]
    _ = d ⊔ a ⊓ (b ⊔ a ⊓ c) := by
        rw [sup_inf_assoc_of_le (a ⊓ c) (le_sup_left : b ≤ b ⊔ c),
          inf_eq_left.2 (inf_le_right.trans le_sup_right : a ⊓ c ≤ b ⊔ c)]
    _ = d ⊔ (a ⊓ c ⊔ b ⊓ a) := by
        rw [inf_comm a (b ⊔ a ⊓ c), sup_comm b (a ⊓ c), sup_inf_assoc_of_le b inf_le_left]
    _ = d := sup_eq_left.2 (sup_le hac hba)

-- The dual statement: `(a ⊔ d) ⊓ e` and `(b ⊔ d) ⊓ e` join to `e`.
private lemma birkhoff_sup [IsModularLattice L] {d e : L} (a b c : L)
    (hd : d = a ⊓ b ⊔ a ⊓ c ⊔ b ⊓ c) (he : e = (a ⊔ b) ⊓ (a ⊔ c) ⊓ (b ⊔ c)) :
    (a ⊔ d) ⊓ e ⊔ (b ⊔ d) ⊓ e = e :=
  birkhoff_inf (L := Lᵒᵈ) (d := e) (e := d) a b c he hd

-- In a modular lattice in which `a ⊓ (b ⊔ c) ≠ a ⊓ b ⊔ a ⊓ c`, Birkhoff's elements span a copy of
-- `M₃`.
private lemma exists_m₃_of_modular [IsModularLattice L] {a b c : L}
    (hne : a ⊓ (b ⊔ c) ≠ a ⊓ b ⊔ a ⊓ c) : ∃ f : LatticeHom M₃ L, Function.Injective f := by
  obtain ⟨d, hd⟩ : ∃ d, d = a ⊓ b ⊔ a ⊓ c ⊔ b ⊓ c := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = (a ⊔ b) ⊓ (a ⊔ c) ⊓ (b ⊔ c) := ⟨_, rfl⟩
  -- the permuted forms of `d` and `e`
  have hd₁ : d = a ⊓ c ⊔ a ⊓ b ⊔ c ⊓ b := by rw [hd]; ac_rfl
  have he₁ : e = (a ⊔ c) ⊓ (a ⊔ b) ⊓ (c ⊔ b) := by rw [he]; ac_rfl
  have hd₂ : d = b ⊓ c ⊔ b ⊓ a ⊔ c ⊓ a := by rw [hd]; ac_rfl
  have he₂ : e = (b ⊔ c) ⊓ (b ⊔ a) ⊓ (c ⊔ a) := by rw [he]; ac_rfl
  have hde : d ≤ e := hd ▸ he ▸ birkhoff_le a b c
  -- `d < e`
  have hae : a ⊓ e = a ⊓ (b ⊔ c) := by rw [he]; simp only [← inf_assoc, inf_sup_self]
  have had : a ⊓ d = a ⊓ b ⊔ a ⊓ c := by
    have hw : a ⊓ b ⊔ a ⊓ c ≤ a := sup_le inf_le_left inf_le_left
    have hbca : b ⊓ c ⊓ a ≤ a ⊓ b ⊔ a ⊓ c :=
      (le_inf inf_le_right (inf_le_left.trans inf_le_left)).trans le_sup_left
    rw [hd, inf_comm a (a ⊓ b ⊔ a ⊓ c ⊔ b ⊓ c), sup_inf_assoc_of_le (b ⊓ c) hw,
      sup_eq_left.2 hbca]
  have hde' : d ≠ e := fun h => hne (by rw [← hae, ← had, h])
  -- the joins, from the dual statement
  have hx : ∀ u : L, u ⊓ e ⊔ d = (u ⊔ d) ⊓ e := fun u => by
    rw [sup_comm, ← sup_inf_assoc_of_le u hde, sup_comm]
  refine exists_m₃ (o := d) (i := e) (birkhoff_inf a b c hd he) (birkhoff_inf a c b hd₁ he₁)
    (birkhoff_inf b c a hd₂ he₂) ?_ ?_ ?_ hde'
  · rw [hx, hx]; exact birkhoff_sup a b c hd he
  · rw [hx, hx]; exact birkhoff_sup a c b hd₁ he₁
  · rw [hx, hx]; exact birkhoff_sup b c a hd₂ he₂

/-! ### The theorem -/

/-- **A lattice is distributive exactly when it has no sublattice $M_3$ or $N_5$.** Let $M_3$ be
the five-element lattice $\{0, a, b, c, 1\}$ in which $a$, $b$, $c$ are pairwise incomparable, with
$x \wedge y = 0$ and $x \vee y = 1$ for any two distinct $x, y \in \{a, b, c\}$, and let $N_5$ be
the five-element lattice $\{0, a, b, c, 1\}$ with $0 < a < b < 1$ and $0 < c < 1$, where $c$ is
incomparable to $a$ and to $b$, and $a \wedge c = b \wedge c = 0$ and $a \vee c = b \vee c = 1$.
A lattice $K$ embeds into a lattice $L$ when some injective map $K \to L$ preserves binary joins and
meets; such an image is a sublattice of $L$ isomorphic to $K$. For every lattice $L$:

1. $x \wedge (y \vee z) \ne (x \wedge y) \vee (x \wedge z)$ for some $x, y, z \in L$ if and only if
   $M_3$ or $N_5$ embeds into $L$;
2. $x \vee (y \wedge z) \ne (x \vee y) \wedge (x \vee z)$ for some $x, y, z \in L$ if and only if
   $M_3$ or $N_5$ embeds into $L$;
3. $L$ is not modular, that is, $(x \vee y) \wedge z \not\le x \vee (y \wedge z)$ for some
   $x, y, z \in L$ with $x \le z$, if and only if $N_5$ embeds into $L$.

Source: S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, the Millennium Edition,
Chapter I, Section 3, Theorem 3.6 (Birkhoff) for items 1 and 2 and Theorem 3.5 (Dedekind) for
item 3, which are stated there with $M_5$ for $M_3$, with a lattice called distributive when it
satisfies either of the two distributive laws of items 1 and 2 (Definition 3.1 and Theorem 3.2),
with the modular law $x \le y \Rightarrow x \vee (y \wedge z) = y \wedge (x \vee z)$
(Definition 3.3), and with embedding into $L$ meaning isomorphism to a sublattice of $L$
(Definition 2.5), <https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra.pdf>. -/
theorem not_distrib_not_modular_iff_embeds (L : Type*) [Lattice L] :
    ((¬ ∀ x y z : L, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) ↔
        (∃ f : LatticeHom M₃ L, Function.Injective f) ∨
          ∃ f : LatticeHom N₅ L, Function.Injective f) ∧
      ((¬ ∀ x y z : L, x ⊔ y ⊓ z = (x ⊔ y) ⊓ (x ⊔ z)) ↔
        (∃ f : LatticeHom M₃ L, Function.Injective f) ∨
          ∃ f : LatticeHom N₅ L, Function.Injective f) ∧
      (¬ IsModularLattice L ↔ ∃ f : LatticeHom N₅ L, Function.Injective f) := by
  -- Dedekind's theorem
  have dedekind : ¬ IsModularLattice L ↔ ∃ f : LatticeHom N₅ L, Function.Injective f := by
    constructor
    · refine fun hnm => by_contra fun hf => hnm ⟨fun {x} y {z} hxz => by_contra fun hnot => hf ?_⟩
      have hle : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z :=
        sup_le (le_inf le_sup_left hxz) (le_inf (inf_le_left.trans le_sup_right) inf_le_right)
      exact exists_n₅ (r := y) (lt_of_le_not_ge hle hnot)
        ((inf_le_inf_left y inf_le_right).trans le_sup_right)
        (inf_le_left.trans (sup_le (le_sup_left.trans le_sup_right) le_sup_left))
    · rintro ⟨f, hf⟩ hm
      exact n₅_not_isModularLattice (isModularLattice_of_injective f hf)
  -- the two distributive laws hold together
  have d₁₂ : (∀ x y z : L, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) ↔
      ∀ x y z : L, x ⊔ y ⊓ z = (x ⊔ y) ⊓ (x ⊔ z) := by
    constructor
    · intro h
      let _ : DistribLattice L := DistribLattice.ofInfSupLe fun a b c => (h a b c).le
      exact sup_inf_left
    · intro h
      let _ : DistribLattice L := { ‹Lattice L› with le_sup_inf := fun a b c => (h a b c).ge }
      exact inf_sup_left
  -- Birkhoff's theorem
  have birkhoff : (¬ ∀ x y z : L, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) ↔
      (∃ f : LatticeHom M₃ L, Function.Injective f) ∨
        ∃ f : LatticeHom N₅ L, Function.Injective f := by
    constructor
    · intro hnd
      by_cases hmod : IsModularLattice L
      · obtain ⟨a, b, c, hne⟩ : ∃ a b c : L, a ⊓ (b ⊔ c) ≠ a ⊓ b ⊔ a ⊓ c := by
          by_contra! h
          exact hnd h
        exact Or.inl (exists_m₃_of_modular hne)
      · exact Or.inr (dedekind.1 hmod)
    · rintro (⟨f, hf⟩ | ⟨f, hf⟩) h
      · exact m₃_not_distrib₁ (distrib₁_of_injective f hf h)
      · exact n₅_not_distrib₁ (distrib₁_of_injective f hf h)
  exact ⟨birkhoff, by rw [← d₁₂]; exact birkhoff, dedekind⟩

end MathlibExt.Order.ForbiddenSublattices
