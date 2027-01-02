/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanar.Internal.Drawing
public import MathlibExt.Combinatorics.SimpleGraph.VisibleOrder
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The line graph as a union of stars

The line graph `H` of the expanded graph is the union of the stars of the vertices of the cubic
graph `G` (`Stars`). Hence it is 4-regular (`Stars.regular`).

If `G` is planar, then it has an order `SimpleGraph.VisibleOrder`, by
`SimpleGraph.VisibleOrder.of_planar`. We put the star of every vertex at the place of this vertex,
and an edge that joins two triangles into the star of its earlier end. This gives such an order of
`H`, so `H` is planar (`Stars.planar`). Inside a star the neighbors have to be listed clockwise
(`exists_fan`), and a vertex with three earlier neighbors on the same side has to be moved first
(`exists_centered`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanar.Internal

variable {V W : Type*}

/-! ### The neighbors of a vertex in clockwise order -/

/-- The side of the neighbor `u i` of `v` for the orders `x` and `y`: `0` if it is earlier (in `y`)
and on the left (in `x`), `2` if it is earlier and not on the left, and `1` if it is not earlier. -/
def side (x y : V → ℕ) (v : V) (u : Fin 3 → V) : Sides :=
  fun i => if y (u i) < y v then if x (u i) < x v then 0 else 2 else 1

section Side

variable {x y : V → ℕ} {v : V} {u : Fin 3 → V} {i : Fin 3}

private theorem side_zero : side x y v u i = 0 ↔ y (u i) < y v ∧ x (u i) < x v := by
  unfold side
  split_ifs <;> simp [*]

private theorem side_one : side x y v u i = 1 ↔ y v ≤ y (u i) := by
  unfold side
  split_ifs <;> simp [*]
  omega

private theorem side_two : side x y v u i = 2 ↔ y (u i) < y v ∧ x v ≤ x (u i) := by
  unfold side
  split_ifs <;> simp [*]
  omega

end Side

/-- The neighbors `u i` of `v` are in clockwise order, starting below `v`: first the earlier ones on
the left, the nearest first, then the later ones, then the earlier ones on the right, the nearest
last. Among the later ones, those on the left come first, by increasing insertion time, then
those on the right, by decreasing insertion time. -/
structure Fan (x y : V → ℕ) (v : V) (u : Fin 3 → V) : Prop where
  clockwise : Clockwise (side x y v u)
  left : side x y v u 1 = 0 → x (u 1) < x (u 0)
  right : side x y v u 1 = 2 → x (u 2) < x (u 1)
  later : ∀ i j, i < j → side x y v u i = 1 → side x y v u j = 1 →
    (x v < x (u i) → y (u j) < y (u i)) ∧ (x (u j) < x v → y (u i) < y (u j))

-- If `x` and `y` are injective, and the three different vertices `u i` differ from `v` and are
-- neither all earlier and on the left of `v` nor all earlier and on the right, then some reordering
-- of them is a `Fan`.
theorem exists_fan {x y : V → ℕ} {v : V} {u : Fin 3 → V} (hx : Function.Injective x)
    (hy : Function.Injective y) (hu : Function.Injective u) (hv : ∀ i, u i ≠ v)
    (hl : ∃ i, y (u i) < y v → x v < x (u i)) (hr : ∃ i, y (u i) < y v → x (u i) < x v) :
    ∃ σ : Equiv.Perm (Fin 3), Fan x y v (u ∘ σ) := by
  -- sort the neighbors by a key
  let N : ℤ := 1 + x v + y v + ∑ i, ((x (u i) : ℤ) + y (u i))
  let key (z : V) : ℤ :=
    if y z < y v then if x z < x v then -10 * N - x z else 10 * N - x z
    else if x z < x v then -5 * N + y z else 5 * N - y z
  have hN (i) : (x (u i) : ℤ) + y (u i) + x v + y v < N := by
    have := Finset.single_le_sum (f := fun i => ((x (u i) : ℤ) + y (u i))) (s := Finset.univ)
      (fun i _ => by omega) (Finset.mem_univ i)
    simp only [N]
    omega
  refine ⟨Tuple.sort (key ∘ u), ?_⟩
  have hs : StrictMono ((key ∘ u) ∘ Tuple.sort (key ∘ u)) := by
    refine (Tuple.monotone_sort _).strictMono_of_injective (.comp (fun i j hij => ?_)
      (Equiv.injective _))
    have h₁ := hN i
    have h₂ := hN j
    have h₃ : x (u i) = x (u j) → i = j := fun h => hu (hx h)
    have h₄ : y (u i) = y (u j) → i = j := fun h => hu (hy h)
    by_contra h₅
    simp only [h₅, imp_false] at h₃ h₄
    simp only [Function.comp_apply, key] at hij
    split_ifs at hij <;> omega
  generalize Tuple.sort (key ∘ u) = σ at hs ⊢
  have h₀₁ : key (u (σ 0)) < key (u (σ 1)) := hs (by decide)
  have h₁₂ : key (u (σ 1)) < key (u (σ 2)) := hs (by decide)
  have b₀ := hN (σ 0)
  have b₁ := hN (σ 1)
  have b₂ := hN (σ 2)
  have x₀ := hx.ne (hv (σ 0))
  have x₁ := hx.ne (hv (σ 1))
  have x₂ := hx.ne (hv (σ 2))
  have hl' : ¬∀ i, y (u (σ i)) < y v ∧ x (u (σ i)) < x v := fun h => by
    obtain ⟨i, hi⟩ := hl
    have := h (σ.symm i)
    rw [σ.apply_symm_apply] at this
    omega
  have hr' : ¬∀ i, y (u (σ i)) < y v ∧ x v < x (u (σ i)) := fun h => by
    obtain ⟨i, hi⟩ := hr
    have := h (σ.symm i)
    rw [σ.apply_symm_apply] at this
    omega
  rw [Fin.forall_fin_succ, Fin.forall_fin_two] at hl' hr'
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at hl' hr'
  simp only [key] at h₀₁ h₁₂
  constructor
  · simp only [Clockwise, ne_eq, side_zero, side_two, Function.comp_apply]
    split_ifs at h₀₁ h₁₂ <;> omega
  · simp only [side_zero, Function.comp_apply]
    split_ifs at h₀₁ h₁₂ <;> omega
  · simp only [side_two, Function.comp_apply]
    split_ifs at h₀₁ h₁₂ <;> omega
  · intro i j hij
    have hk : key (u (σ i)) < key (u (σ j)) := hs hij
    have b₃ := hN (σ i)
    have b₄ := hN (σ j)
    simp only [side_one, Function.comp_apply]
    simp only [key] at hk
    split_ifs at hk <;> omega

-- If the neighbors of every vertex `v` are the three different vertices `u v i`, then a visible
-- order `x, y` can be changed to a visible order `x', y` in which no vertex has three earlier
-- neighbors on the same side.
theorem exists_centered {G : SimpleGraph V} {x y : V → ℕ} (hv : G.VisibleOrder x y)
    {u : V → Fin 3 → V} (hu : ∀ v, Function.Injective (u v))
    (ha : ∀ v w, G.Adj v w ↔ ∃ i, u v i = w) :
    ∃ x', G.VisibleOrder x' y ∧ ∀ v, (∃ i, y (u v i) < y v → x' v < x' (u v i)) ∧
      ∃ i, y (u v i) < y v → x' (u v i) < x' v := by
  classical
  -- the neighbors from left to right
  have hs (v) : ∃ l m r, x l < x m ∧ x m < x r ∧ (∃ i, u v i = l) ∧ (∃ i, u v i = r) ∧
      ∀ w, G.Adj v w ↔ w = l ∨ w = m ∨ w = r := by
    let σ := Tuple.sort (x ∘ u v)
    have h : StrictMono ((x ∘ u v) ∘ σ) := (Tuple.monotone_sort _).strictMono_of_injective
      ((hv.1.comp (hu v)).comp σ.injective)
    refine ⟨u v (σ 0), u v (σ 1), u v (σ 2), h (by decide), h (by decide), ⟨_, rfl⟩, ⟨_, rfl⟩,
      fun w => ?_⟩
    rw [ha, σ.surjective.exists, Fin.exists_fin_succ, Fin.exists_fin_two]
    simp [eq_comm]
  choose l m r hlm hmr hl hr hadj using hs
  have adj (v) : G.Adj v (l v) ∧ G.Adj v (m v) ∧ G.Adj v (r v) := by simp [hadj]
  let top (v : V) : Prop := ∀ i, y (u v i) < y v
  have top_adj {v w} (h : top v) (h' : G.Adj v w) : y w < y v := by
    obtain ⟨i, rfl⟩ := (ha v w).1 h'
    exact h i
  -- the edges at such a vertex hide everything between its outer neighbors
  have hidden {v c d} (h : top v) (h₁ : x (l v) < x c) (h₂ : x c < x (r v)) (h₃ : c ≠ v)
      (h₄ : y c < y v) (h₅ : G.Adj c d) : y d ≤ y v := by
    have hl := top_adj h (adj v).1
    have hr := top_adj h (adj v).2.2
    rcases lt_or_gt_of_ne (hv.1.ne h₃) with h₆ | h₆
    · have := hv.2.2 (adj v).1.symm h₅ h₁ h₆ (by omega)
      omega
    · have := hv.2.2 (adj v).2.2 h₅ h₆ h₂ (by omega)
      omega
  let x' (v : V) : ℕ := if top v then 2 * x (m v) + 1 else 2 * x v
  have x_top {v} (h : top v) : x' v = 2 * x (m v) + 1 := ite_eq_left h
  have x_low {v} (h : ¬top v) : x' v = 2 * x v := ite_eq_right h
  have low {v w} (h : top v) (h' : G.Adj v w) : ¬top w := fun h₁ =>
    (top_adj h h').asymm (top_adj h₁ h'.symm)
  have inj {v w} (hv' : top v) (hw : top w) (h : m v = m w) (hne : y v < y w) : False := by
    have h₁ := top_adj hv' (adj v).2.1
    have := hidden hv' (hlm v) (hmr v) (adj v).2.1.ne' h₁ (h ▸ (adj w).2.1.symm)
    omega
  refine ⟨x', ⟨fun v w hvw => ?_, hv.2.1, fun a b c d hab hcd h₁ h₂ h₃ => ?_⟩, fun v => ?_⟩
  · by_cases hv' : top v <;> by_cases hw : top w
    · rw [x_top hv', x_top hw] at hvw
      have h : m v = m w := hv.1 (by omega)
      by_contra hne
      rcases lt_or_gt_of_ne (hv.2.1.ne hne) with h₁ | h₁
      · exact inj hv' hw h h₁
      · exact inj hw hv' h.symm h₁
    · rw [x_top hv', x_low hw] at hvw
      omega
    · rw [x_low hv', x_top hw] at hvw
      omega
    · rw [x_low hv', x_low hw] at hvw
      exact hv.1 (by omega)
  · by_cases hc : top c
    · exact (top_adj hc hcd).le.trans h₃.le
    rw [x_low hc] at h₁ h₂
    by_cases ha' : top a
    · have hba := top_adj ha' hab
      rw [x_top ha'] at h₁
      rw [x_low (low ha' hab)] at h₂
      have := hlm a
      have := hmr a
      have hbr : b = r a := by
        rcases (hadj a b).1 hab with rfl | rfl | rfl
        · omega
        · omega
        · rfl
      subst hbr
      have := hidden ha' (by omega) (by omega) (by rintro rfl; exact hc ha') (by omega) hcd
      omega
    · rw [x_low ha'] at h₁
      by_cases hb : top b
      · have hba := top_adj hb hab.symm
        rw [x_top hb] at h₂
        have := hlm b
        have := hmr b
        have hal : a = l b := by
          rcases (hadj b a).1 hab.symm with rfl | rfl | rfl
          · rfl
          · omega
          · omega
        subst hal
        have := hidden hb (by omega) (by omega) (by rintro rfl; exact hc hb) (by omega) hcd
        omega
      · rw [x_low hb] at h₂
        exact hv.2.2 hab hcd (by omega) (by omega) h₃
  · by_cases ht : top v
    · obtain ⟨i, hi⟩ := hl v
      obtain ⟨j, hj⟩ := hr v
      have := hlm v
      have := hmr v
      refine ⟨⟨j, fun _ => ?_⟩, i, fun _ => ?_⟩
      · rw [hj, x_top ht, x_low (low ht (adj v).2.2)]
        omega
      · rw [hi, x_top ht, x_low (low ht (adj v).1)]
        omega
    · obtain ⟨i, hi⟩ : ∃ i, ¬y (u v i) < y v := by simpa [top] using ht
      exact ⟨⟨i, fun h => absurd h hi⟩, i, fun h => absurd h hi⟩

/-! ### The whole graph -/

/-- The graph `H` consists of one star for each vertex `v` of `G`, whose neighbors are `u v i`, and
`Is v n c` says that the vertex `c` of `H` is the edge `n` in the star of `v`. Each edge of a star
is one vertex of `H`. The edge `ext i` in the star of `v` is also an edge `ext j` in the star of
`u v i`, there are no other coincidences, and two vertices of `H` are adjacent exactly when they are
adjacent in some star. -/
structure Stars (G : SimpleGraph V) (H : SimpleGraph W) (u : V → Fin 3 → V)
    (o : V → Option (Fin 3)) (Is : V → Node → W → Prop) : Prop where
  adj : ∀ v i, G.Adj v (u v i)
  valid : ∀ ⦃v n c⦄, Is v n c → Valid (o v) n
  exists_star : ∀ c, ∃ v n, Is v n c
  exists_is : ∀ ⦃v n⦄, Valid (o v) n → ∃ c, Is v n c
  flip : ∀ ⦃v i c⦄, Is v (.ext i) c → ∃ j, Is (u v i) (.ext j) c ∧ u (u v i) j = v
  unique : ∀ ⦃v n c c'⦄, Is v n c → Is v n c' → c = c'
  cases : ∀ ⦃v n v' n' c⦄, Is v n c → Is v' n' c → (v = v' ∧ n = n') ∨
    ∃ i j, n = .ext i ∧ n' = .ext j ∧ u v i = v' ∧ u v' j = v
  star : ∀ ⦃c c'⦄, H.Adj c c' ↔ ∃ v n n', Is v n c ∧ Is v n' c' ∧ Near (o v) n n'

namespace Stars

variable {G : SimpleGraph V} {H : SimpleGraph W} {u : V → Fin 3 → V} {o : V → Option (Fin 3)}
  {Is : V → Node → W → Prop} (h : Stars G H u o Is)

include h

-- In one star, different edges are different vertices.
private theorem inj {v n n' c} (h₁ : Is v n c) (h₂ : Is v n' c) : n = n' := by
  rcases h.cases h₁ h₂ with ⟨-, h₃⟩ | ⟨i, -, -, -, h₃, -⟩
  · exact h₃
  · exact absurd h₃.symm (h.adj v i).ne

-- A graph that consists of stars is 4-regular.
theorem regular [Fintype W] [DecidableRel H.Adj] : H.IsRegularOfDegree 4 := by
  classical
  intro c
  obtain ⟨v, n, hc⟩ := h.exists_star c
  -- the vertex of `H` for each edge in a star
  let f (v : V) (n : Node) : W := if hn : Valid (o v) n then (h.exists_is hn).choose else c
  have hf {v n} (hn : Valid (o v) n) : Is v n (f v n) := by
    simp only [f, hn, ↓reduceDIte]
    exact (h.exists_is hn).choose_spec
  let N (v : V) (n : Node) : Finset W := (Finset.univ.filter (Near (o v) n)).image (f v)
  have mem_N {v n c'} : c' ∈ N v n ↔ ∃ n', Is v n' c' ∧ Near (o v) n n' := by
    simp only [N, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨n', h₁, rfl⟩
      exact ⟨n', hf h₁.2.2.1, h₁⟩
    · rintro ⟨n', h₁, h₂⟩
      exact ⟨n', h₂, h.unique (hf h₂.2.2.1) h₁⟩
  have card_N {v n} (hn : Valid (o v) n) : (N v n).card = if ∃ i, n = .ext i then 2 else 4 := by
    rw [← card_near _ _ hn]
    refine Finset.card_image_of_injOn fun n₁ h₁ n₂ h₂ he => ?_
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h₁ h₂
    exact h.inj (hf h₁.2.2.1) (he ▸ hf h₂.2.2.1)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hn : ∃ i, n = .ext i
  · obtain ⟨i, rfl⟩ := hn
    obtain ⟨j, hc', hj⟩ := h.flip hc
    have : H.neighborFinset c = N v (.ext i) ∪ N (u v i) (.ext j) := by
      ext c'
      rw [SimpleGraph.mem_neighborFinset, h.star, Finset.mem_union, mem_N, mem_N]
      constructor
      · rintro ⟨w, n₁, n₂, h₁, h₂, h₃⟩
        rcases h.cases hc h₁ with ⟨rfl, rfl⟩ | ⟨i', j', h₄, rfl, rfl, h₅⟩
        · exact .inl ⟨n₂, h₂, h₃⟩
        · obtain rfl : i = i' := by simpa using h₄
          obtain h₆ : Node.ext j = .ext j' := h.inj hc' h₁
          exact .inr ⟨n₂, h₂, h₆ ▸ h₃⟩
      · rintro (⟨n', h₁, h₂⟩ | ⟨n', h₁, h₂⟩)
        exacts [⟨v, _, n', hc, h₁, h₂⟩, ⟨_, _, n', hc', h₁, h₂⟩]
    rw [this, Finset.card_union_of_disjoint, card_N (h.valid hc), card_N (h.valid hc')]
    · simp
    · rw [Finset.disjoint_left]
      intro c' h₁ h₂
      obtain ⟨n₁, h₁, h₃⟩ := mem_N.1 h₁
      obtain ⟨n₂, h₂, -⟩ := mem_N.1 h₂
      rcases h.cases h₁ h₂ with ⟨h₄, -⟩ | ⟨i', -, rfl, -⟩
      · exact (h.adj v i).ne h₄
      · exact near_ext h₃
  · have : H.neighborFinset c = N v n := by
      ext c'
      rw [SimpleGraph.mem_neighborFinset, h.star, mem_N]
      constructor
      · rintro ⟨w, n₁, n₂, h₁, h₂, h₃⟩
        rcases h.cases hc h₁ with ⟨rfl, rfl⟩ | ⟨i, -, rfl, -⟩
        · exact ⟨n₂, h₂, h₃⟩
        · exact absurd ⟨i, rfl⟩ hn
      · rintro ⟨n', h₁, h₂⟩
        exact ⟨v, n, n', hc, h₁, h₂⟩
    rw [this, card_N (h.valid hc), ite_eq_right hn]

-- A finite graph that consists of the stars of `G` is planar if `G` has a visible order in which
-- the neighbors of every vertex form a `Fan`.
theorem planar [Finite W] {x y : V → ℕ} (hv : G.VisibleOrder x y)
    (hf : ∀ v, Fan x y v (u v)) : H.IsPlanar := by
  let S (v : V) : Sides := side x y v (u v)
  let pX (v : V) (n : Node) : ℕ := posX (S v) ((o v).getD 0) n
  let pY (v : V) (n : Node) : ℕ := posY (S v) ((o v).getD 0) n
  have hne (v i) : x (u v i) ≠ x v ∧ y (u v i) ≠ y v :=
    ⟨hv.1.ne (h.adj v i).ne', hv.2.1.ne (h.adj v i).ne'⟩
  have down {v i} (hs : S v i ≠ 1) : y (u v i) < y v ∧
      ((S v i = 0 ∧ x (u v i) < x v) ∨ (S v i = 2 ∧ x v < x (u v i))) := by
    have h₁ := (hne v i).1
    simp only [S, ne_eq, side_one, side_zero, side_two] at hs ⊢
    omega
  -- the home of a vertex `c` of `H` is the star of its earlier end
  have home (c) : ∃ v n, Is v n c ∧ ∀ i, n = .ext i → S v i = 1 := by
    obtain ⟨v, n, hc⟩ := h.exists_star c
    by_cases hn : ∀ i, n = .ext i → S v i = 1
    · exact ⟨v, n, hc, hn⟩
    · push Not at hn
      obtain ⟨i, rfl, hs⟩ := hn
      obtain ⟨j, hc', hj⟩ := h.flip hc
      refine ⟨u v i, .ext j, hc', fun j' hj' => ?_⟩
      obtain rfl : j = j' := by simpa using hj'
      simp only [S, side_one, hj]
      exact (down hs).1.le
  choose hd nd his hup using home
  let X (c : W) : ℕ := 256 * x (hd c) + pX (hd c) (nd c)
  let Y (c : W) : ℕ := 256 * y (hd c) + pY (hd c) (nd c)
  have bX (c : W) : 2 ≤ pX (hd c) (nd c) ∧ pX (hd c) (nd c) < 200 := posX_bounds _ _ _ (hup c)
  have bY (c : W) : 1 ≤ pY (hd c) (nd c) ∧ pY (hd c) (nd c) < 200 := posY_bounds _ _ _ (hup c)
  -- in the star of `v`, the home of an edge is `v` or an earlier neighbor of `v`
  have place {v n c} (hc : Is v n c) : (hd c = v ∧ nd c = n) ∨ ∃ i j, n = .ext i ∧
      nd c = .ext j ∧ u v i = hd c ∧ u (hd c) j = v ∧ y (hd c) < y v ∧ S v i ≠ 1 := by
    rcases h.cases hc (his c) with ⟨rfl, rfl⟩ | ⟨i, j, rfl, hj, hi, hj'⟩
    · exact .inl ⟨rfl, rfl⟩
    · have h₁ := hup c j hj
      have h₂ := (hne (hd c) j).2
      simp only [S, side_one, hj'] at h₁
      rw [hj'] at h₂
      refine .inr ⟨i, j, rfl, hj, hi, hj', by omega, ?_⟩
      simp only [S, ne_eq, side_one, hi]
      omega
  have left {v i} (hs : S v i = 0) : pX v (.ext i) = 1 - i := by simp [pX, posX, hs]
  have right {v i} (hs : S v i = 2) : pX v (.ext i) = 202 - i := by simp [pX, posX, hs]
  -- the two orders of `H` agree with the ones in a star
  have mono {v n n' c c'} (hc : Is v n c) (hc' : Is v n' c') (hlt : pX v n < pX v n') :
      X c < X c' := by
    have b₁ := bX c
    have b₂ := bX c'
    rcases place hc with ⟨rfl, rfl⟩ | ⟨i, j, rfl, hj, hi, -, -, hs⟩ <;>
      rcases place hc' with ⟨h₁, h₂⟩ | ⟨i', j', rfl, hj', hi', -, -, hs'⟩
    · simp only [X, h₁, h₂]
      omega
    · rcases (down hs').2 with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
      · rw [left h₃] at hlt
        omega
      · simp only [X, ← hi']
        omega
    · rw [h₁, h₂] at b₂
      rcases (down hs).2 with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
      · simp only [X, h₁, h₂, ← hi]
        rw [← hi] at b₁
        omega
      · rw [right h₃] at hlt
        omega
    · simp only [X, ← hi, ← hi']
      rw [← hi] at b₁
      rcases (down hs).2 with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;>
        rcases (down hs').2 with ⟨h₃', h₄'⟩ | ⟨h₃', h₄'⟩
      · rw [left h₃, left h₃'] at hlt
        have : i ≠ 2 := by rintro rfl; exact (hf v).clockwise.2.1 h₃
        obtain rfl : i' = 0 := by omega
        obtain rfl : i = 1 := by omega
        have := (hf v).left h₃
        omega
      · omega
      · rw [right h₃, left h₃'] at hlt
        omega
      · rw [right h₃, right h₃'] at hlt
        have : i' ≠ 0 := by rintro rfl; exact (hf v).clockwise.2.2.1 h₃'
        obtain rfl : i = 2 := by omega
        obtain rfl : i' = 1 := by omega
        have := (hf v).right h₃'
        omega
  have ltX {v n n' c c'} (hc : Is v n c) (hc' : Is v n' c') (hlt : X c < X c') :
      pX v n < pX v n' := by
    rcases lt_trichotomy (pX v n) (pX v n') with h₁ | h₁ | h₁
    · exact h₁
    · obtain rfl := posX_inj _ _ (hf v).clockwise _ _ (h.valid hc) (h.valid hc') h₁
      exact absurd hlt (h.unique hc hc' ▸ lt_irrefl _)
    · exact absurd (mono hc' hc h₁) hlt.asymm
  have ht {v n c} (hc : Is v n c) : (Y c = 256 * y v + pY v n ∧ 1 ≤ pY v n ∧ pY v n < 200) ∨
      (Y c < 256 * y v ∧ pY v n = 0 ∧ ∃ i, n = .ext i) := by
    rcases place hc with ⟨rfl, rfl⟩ | ⟨i, j, rfl, hj, hi, -, h₃, hs⟩
    · exact .inl ⟨rfl, bY c⟩
    · have b := bY c
      exact .inr ⟨by simp only [Y]; omega, by simp [pY, posY, hs], i, rfl⟩
  have inj {c c'} (h₁ : hd c = hd c') (h₂ : nd c = nd c') : c = c' :=
    h.unique (his c) (h₁ ▸ h₂ ▸ his c')
  refine SimpleGraph.VisibleOrder.planar (x := X) (y := Y) ⟨fun c c' hcc => ?_,
    fun c c' hcc => ?_, fun a b c d hab hcd h₁ h₂ h₃ => ?_⟩
  · have b₁ := bX c
    have b₂ := bX c'
    have h₁ : hd c = hd c' := hv.1 (by simp only [X] at hcc; omega)
    refine inj h₁ (posX_inj (o (hd c)) _ (hf (hd c)).clockwise _ _ (h.valid (his c))
      (h₁ ▸ h.valid (his c')) ?_)
    simp only [X, h₁] at hcc
    rw [h₁]
    exact Nat.add_left_cancel hcc
  · have b₁ := bY c
    have b₂ := bY c'
    have h₁ : hd c = hd c' := hv.2.1 (by simp only [Y] at hcc; omega)
    refine inj h₁ (posY_inj (o (hd c)) _ (hf (hd c)).clockwise _ _ (h.valid (his c))
      (h₁ ▸ h.valid (his c')) (hup c) (h₁ ▸ hup c') ?_)
    simp only [Y, h₁] at hcc
    rw [h₁]
    exact Nat.add_left_cancel hcc
  -- the edge `a, b` in the star of `v` hides `c`, and `c, d` is an edge in the star of `w`
  obtain ⟨v, n₁, n₂, ha, hb, hN⟩ := h.star.1 hab
  obtain ⟨w, n₃, n₄, hc, hd', hN'⟩ := h.star.1 hcd
  have top : 256 * y v < max (Y a) (Y b) := by
    rcases ht ha with h₄ | ⟨-, -, i, rfl⟩ <;> rcases ht hb with h₅ | ⟨-, -, j, rfl⟩ <;> try omega
    exact (near_ext hN).elim
  have near {i} (hi : n₃ = .ext i) : hd d = w := by
    subst hi
    rcases place hd' with ⟨h₄, -⟩ | ⟨j, -, rfl, -⟩
    · exact h₄
    · exact (near_ext hN').elim
  have fin (h₄ : y (hd d) < y v) : Y d ≤ max (Y a) (Y b) := by
    have := bY d
    have : Y d < 256 * y v := by simp only [Y]; omega
    omega
  by_cases hcv : ∃ n, Is v n c
  · -- if `c` is in the star of `v`, look at this star
    obtain ⟨n, hn⟩ := hcv
    have hid : Hides (S v) ((o v).getD 0) n₁ n₂ n := ⟨ltX ha hn h₁, ltX hn hb h₂, by
      change pY v n < max (pY v n₁) (pY v n₂)
      rcases ht ha with h₄ | h₄ <;> rcases ht hb with h₅ | h₅ <;> rcases ht hn with h₆ | h₆ <;>
        omega⟩
    have hdone := near_visible (o v) _ (hf v).clockwise n₁ n₂ hN n (h.valid hn) hid
    rcases h.cases hn hc with ⟨rfl, rfl⟩ | ⟨i, j, rfl, rfl, rfl, hj⟩
    · have : pY v n₄ ≤ max (pY v n₁) (pY v n₂) := hdone.2 n₄ hN'
      rcases ht ha with h₄ | h₄ <;> rcases ht hb with h₅ | h₅ <;> rcases ht hd' with h₆ | h₆ <;>
        omega
    · exact fin (near rfl ▸ (down (hdone.1 i rfl)).1)
  -- otherwise the edge `c` of the expanded graph lies between `v` and an earlier neighbor
  have hz : hd c ≠ v := fun h₄ => hcv ⟨nd c, h₄ ▸ his c⟩
  have hw : w ≠ v := fun h₄ => hcv ⟨n₃, h₄ ▸ hc⟩
  have hzx := hv.1.ne hz
  have hzy := hv.2.1.ne hz
  have hwy := hv.2.1.ne hw
  have hzv : y (hd c) < y v := by
    have : Y c < 256 * (y v + 1) := by
      rcases ht ha with h₄ | h₄ <;> rcases ht hb with h₅ | h₅ <;> omega
    simp only [Y] at this
    omega
  rcases place hc with ⟨rfl, -⟩ | ⟨i, j, rfl, hj, hi', hj', hzw, -⟩
  · rcases place hd' with ⟨h₅, -⟩ | ⟨-, -, -, -, -, -, h₅, -⟩
    · exact fin (h₅ ▸ hzv)
    · exact fin (h₅.trans hzv)
  -- if it leaves the star of its earlier end, its later end comes before `v`
  refine fin (near rfl ▸ ?_)
  have bc := bX c
  have ba := bX a
  have bb := bX b
  have sc := hup c j hj
  have up {v i} (hs : S v i = 1) : pX v (.ext i) = ![2, 62, 102] i := by simp [pX, posX, hs]
  have tab : ∀ i j : Fin 3, ![2, 62, 102] i < ![2, 62, 102] j → i < j := by decide
  rcases place ha with ⟨h₄, -⟩ | ⟨i₁, j₁, rfl, h₄, h₅, h₆, h₇, -⟩ <;>
    rcases place hb with ⟨h₄', -⟩ | ⟨i₂, j₂, rfl, h₄', h₅', h₆', h₇', -⟩
  · simp only [X, h₄, h₄'] at h₁ h₂ ba bb
    omega
  · have hvz : x v < x (hd c) := by simp only [X, h₄] at h₁ ba; omega
    by_cases hbc : hd b = hd c
    · have sb := hup b j₂ h₄'
      simp only [X, h₄', hj, hbc] at h₂ sb
      rw [up sc, up sb] at h₂
      have := ((hf (hd c)).later j j₂ (tab _ _ (by omega)) sc sb).2
      rw [← hbc, h₆', hbc, hj'] at this
      exact this hvz
    · have := hv.1.ne hbc
      have := hv.2.2 (h₆' ▸ (h.adj (hd b) j₂).symm) (hj' ▸ h.adj (hd c) j) hvz
        (by simp only [X] at h₂; omega) (by omega)
      omega
  · have hvz : x (hd c) < x v := by simp only [X, h₄'] at h₂ bb; omega
    by_cases hac : hd a = hd c
    · have sa := hup a j₁ h₄
      simp only [X, h₄, hj, hac] at h₁ sa
      rw [up sc, up sa] at h₁
      have := ((hf (hd c)).later j₁ j (tab _ _ (by omega)) sa sc).1
      rw [← hac, h₆, hac, hj'] at this
      exact this hvz
    · have := hv.1.ne hac
      have := hv.2.2 (h₆ ▸ h.adj (hd a) j₁) (hj' ▸ h.adj (hd c) j)
        (by simp only [X] at h₁; omega) hvz (by omega)
      omega
  · exact (near_ext hN).elim

end Stars

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanar.Internal
