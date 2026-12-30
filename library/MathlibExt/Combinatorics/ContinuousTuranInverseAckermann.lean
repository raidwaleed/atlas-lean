/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Ackermann
public import MathlibExt.Combinatorics.ContinuousTuranDiscreteLowerBound
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost linear continuous Turán numbers

An `(r, s)` formation consists of `r` columns each meeting the same `s` successive,
disjoint groups of rows. It contains any pattern with `r` columns, `s` rows and at most
one point per row. We prove the discrete bound by splitting the rows into blocks.
Columns local to a block are charged once. Within a block, columns also meeting an
earlier block must avoid an `(r, s - 1)` formation when `s > 0`, since we could prepend
a layer to it. The same holds for columns meeting a later block. Contracting each
block to one row controls the total number of charges to these nonlocal columns.

For fixed `D ≥ s` and sufficiently large `Q` depending on `r, D`, the induction bounds
the number of occupied cells in a formation-free matrix with `m` rows and `n` columns
by `cost Q s i * (n + (j + 1) ^ s * m)` when `m ≤ (ack i j + 1) ^ D`. Increasing `j`
by one pays for both shorter problems. For `i > 0` the contracted matrix uses the
preceding Ackermann level, with argument `ack i j` and hence row charge at most the
block size `(ack i j + 1) ^ D`.

Geneson names the inverse Ackermann function without fixing a normalization. We use the
inverse of Mathlib's diagonal, with its elementary properties moved here from
`WantedExt.Combinatorics.ContinuousTuranWanted`. The column embedding in `cells_of_formation`
follows the order-embedding construction in
`MathlibExt.Combinatorics.ContinuousTuranExistsOpxIsBigORpow`.

## References

* [Jesse Geneson, *Continuous Turán Numbers* (§3.2, Corollary 3.8, p. 14)][geneson2024continuous].
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Inverse Ackermann function.** For a natural number $n$, the inverse Ackermann function
$\alpha(n)$ is the least natural number $k$ with $n \le A(k, k)$, where $A$ is the two-argument
Ackermann function, given for all natural numbers $m$ and $j$ by $A(0, j) = j + 1$,
$A(m + 1, 0) = A(m, 1)$ and $A(m + 1, j + 1) = A(m, A(m + 1, j))$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Section 3.2
(the inverse Ackermann function `α(n)` in Keszegh's bound quoted before Corollary 3.8). -/
public def inverseAckermann (n : ℕ) : ℕ :=
  Nat.find (⟨n, (lt_ack_left n n).le⟩ : ∃ k, n ≤ ack k k)

/-- **Defining inequality of the inverse Ackermann function.** For every natural number $n$,
$n \le A(\alpha(n), \alpha(n))$, where $\alpha$ is the inverse Ackermann function and $A$ is the
two-argument Ackermann function.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Section 3.2
(the inverse Ackermann function `α(n)`). -/
public theorem le_ack_inverseAckermann (n : ℕ) :
    n ≤ ack (inverseAckermann n) (inverseAckermann n) :=
  Nat.find_spec (⟨n, (lt_ack_left n n).le⟩ : ∃ k, n ≤ ack k k)

/-- **Upper bound for the inverse Ackermann function.** For all natural numbers $n$ and $k$, if
$n \le A(k, k)$, where $A$ is the two-argument Ackermann function, then $\alpha(n) \le k$, where
$\alpha$ is the inverse Ackermann function.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Section 3.2
(the inverse Ackermann function `α(n)`). -/
public theorem inverseAckermann_le {n k : ℕ} (h : n ≤ ack k k) : inverseAckermann n ≤ k :=
  Nat.find_min' _ h

/-- **The inverse Ackermann function at 2.** The inverse Ackermann function $\alpha$ satisfies
$\alpha(2) = 1$, since $A(0, 0) = 1 < 2 \le 3 = A(1, 1)$, where $A$ is the two-argument
Ackermann function.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Section 3.2
(the inverse Ackermann function `α(n)`). -/
public theorem inverseAckermann_two : inverseAckermann 2 = 1 := by
  rw [inverseAckermann, Nat.find_eq_iff]
  refine ⟨by simp, fun k hk => ?_⟩
  interval_cases k
  simp [ack_zero]

/-- **The inverse Ackermann function at 8.** The inverse Ackermann function $\alpha$ satisfies
$\alpha(8) = 3$, since $A(2, 2) = 7 < 8 \le 61 = A(3, 3)$, where $A$ is the two-argument
Ackermann function.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Section 3.2
(the inverse Ackermann function `α(n)`). -/
public theorem inverseAckermann_eight : inverseAckermann 8 = 3 := by
  rw [inverseAckermann, Nat.find_eq_iff]
  refine ⟨by simp, fun k hk => ?_⟩
  interval_cases k <;> simp

end

namespace RowFormation

open Finset

-- Within each layer the selected rows may coincide; between layers they are strictly ordered.
private def Has (r s : ℕ) (X Y : Finset ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  ∃ W ⊆ X, r ≤ W.card ∧ ∃ f : ℕ → ℕ → ℕ,
    (∀ i < s, ∀ x ∈ W, f i x ∈ Y ∧ R x (f i x)) ∧
    ∀ i j, i < j → j < s → ∀ x ∈ W, ∀ z ∈ W, f i x < f j z

open Classical in
private noncomputable def weight (X Y : Finset ℕ) (R : ℕ → ℕ → Prop) : ℕ :=
  ∑ y ∈ Y, (X.filter fun x => R x y).card

-- A uniform estimate for matrices with at most `M` rows.
private def Bound (r s M C w : ℕ) : Prop :=
  ∀ (X Y : Finset ℕ) (R : ℕ → ℕ → Prop), Y.card ≤ M → ¬ Has r s X Y R →
    weight X Y R ≤ C * (X.card + w * Y.card)

variable {r s : ℕ} {X Y : Finset ℕ} {R : ℕ → ℕ → Prop}

private lemma weight_le (X Y : Finset ℕ) (R : ℕ → ℕ → Prop) :
    weight X Y R ≤ Y.card * X.card := by
  classical
  simpa [weight] using sum_le_sum (s := Y) (fun y _ => card_filter_le X (fun x => R x y))

-- Number the rows in order, then group their ranks in consecutive intervals of size `b`.
private lemma partition_rows (Y : Finset ℕ) {b m : ℕ} (hb : 0 < b) (hY : b ≤ Y.card)
    (hm : Y.card ≤ m * b) :
    ∃ g : ℕ → ℕ, MonotoneOn g Y ∧ (∀ q, (Y.filter fun y => g y = q).card ≤ b) ∧
      (Y.image g).card ≤ m ∧ b * (Y.image g).card ≤ 2 * Y.card := by
  let k (y : ℕ) := Y.sort.idxOf y
  have hk : StrictMonoOn k Y := by
    intro x hx y hy hxy
    exact (Y.orderIsoOfFin rfl).symm.strictMono (show (⟨x, hx⟩ : Y) < ⟨y, hy⟩ from hxy)
  have hlt (y : ℕ) (hy : y ∈ Y) : k y < Y.card :=
    ((Y.orderIsoOfFin rfl).symm ⟨y, hy⟩).isLt
  let g (y : ℕ) := k y / b
  have hsize (n : ℕ) (hn : Y.card ≤ n * b) : (Y.image g).card ≤ n := by
    rw [← card_range n]
    apply card_le_card
    intro q hq
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hb).mpr ((hlt y hy).trans_le hn))
  refine ⟨g, fun _ hx _ hy h => Nat.div_le_div_right (hk.monotoneOn hx hy h), ?_, hsize m hm, ?_⟩
  · intro q
    let S := Y.filter fun y => g y = q
    have hsub : S.image k ⊆ Ico (q * b) ((q + 1) * b) := by
      intro t ht
      obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
      have he : k y / b = q := (mem_filter.mp hy).2
      exact mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hb).mp he.ge,
        (Nat.div_lt_iff_lt_mul hb).mp (by omega)⟩
    have he := card_image_iff.mpr (hk.injOn.mono (show (S : Set ℕ) ⊆ Y from filter_subset _ _))
    simpa only [he, Nat.card_Ico, add_mul, one_mul, Nat.add_sub_cancel_left] using card_le_card hsub
  · have hu := hsize (Y.card / b + 1)
      ((Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)).le
    calc
      _ ≤ b * (Y.card / b + 1) := Nat.mul_le_mul_left _ hu
      _ ≤ 2 * Y.card := by
        rw [mul_add, mul_one, two_mul]
        exact add_le_add (Nat.mul_div_le _ _) hY

-- A formation in the contracted matrix lifts by picking a witness in each occupied block.
private lemma lift_blocks {G : Finset ℕ} {g : ℕ → ℕ} (hg : MonotoneOn g Y) (hG : G ⊆ X)
    (h : Has r s G (Y.image g) (fun x q => ∃ y ∈ Y, g y = q ∧ R x y)) : Has r s X Y R := by
  obtain ⟨W, hW, hr, f, hf, ho⟩ := h
  choose! u hu he hR using fun i hi x hx => (hf i hi x hx).2
  refine ⟨W, hW.trans hG, hr, u, fun i hi x hx => ⟨hu i hi x hx, hR i hi x hx⟩, ?_⟩
  intro i j hij hj x hx z hz
  apply lt_of_not_ge
  intro hle
  have hh := hg (hu j hj z hz) (hu i (hij.trans hj) x hx) hle
  rw [he j hj z hz, he i (hij.trans hj) x hx] at hh
  exact (ho i j hij hj x hx z hz).not_ge hh

-- If all selected columns also occur on one side of the block, add a layer on that side.
private lemma extend {Z U : Finset ℕ} (hU : U ⊆ X) (hZ : Z ⊆ Y)
    (h : Has r s U Z R)
    (hout : (∀ x ∈ U, ∃ y ∈ Y, R x y ∧ ∀ z ∈ Z, y < z) ∨
      (∀ x ∈ U, ∃ y ∈ Y, R x y ∧ ∀ z ∈ Z, z < y)) : Has r (s + 1) X Y R := by
  obtain ⟨W, hW, hr, f, hf, ho⟩ := h
  refine ⟨W, hW.trans hU, hr, ?_⟩
  rcases hout with h | h
  · choose! a ha hR hlt using h
    refine ⟨fun i => Nat.casesOn i a f, ?_, ?_⟩
    · rintro (_ | i) hi x hx
      · exact ⟨ha x (hW hx), hR x (hW hx)⟩
      · obtain ⟨hy, hy'⟩ := hf i (by omega) x hx
        exact ⟨hZ hy, hy'⟩
    · rintro i (_ | j) hij hj x hx z hz
      · omega
      cases i with
      | zero => exact hlt x (hW hx) _ (hf j (by omega) z hz).1
      | succ i => exact ho i j (by omega) (by omega) x hx z hz
  · choose! a ha hR hlt using h
    refine ⟨fun i => if i < s then f i else a, ?_, ?_⟩
    · intro i hi x hx
      dsimp only
      split
      · obtain ⟨hy, hy'⟩ := hf i (by omega) x hx
        exact ⟨hZ hy, hy'⟩
      · exact ⟨ha x (hW hx), hR x (hW hx)⟩
    · intro i j hij hj x hx z hz
      have hi : i < s := by omega
      simp only [ite_eq_left hi]
      split
      · exact ho i j hij (by omega) x hx z hz
      · exact hlt z (hW hz) _ (hf i hi x hx).1

-- A column not confined to a single block is counted by the contracted matrix each
-- time it appears. In this block it belongs to at least one of the two shorter problems.
private lemma block_weight {b C v c w : ℕ} (hfree : ¬ Has r (s + 1) X Y R)
    (hloc : Bound r (s + 1) b C v) (hshort : Bound r s b c w)
    {g : ℕ → ℕ} (hg : MonotoneOn g Y) (q : ℕ)
    (Z L G : Finset ℕ) (hZ : Z = Y.filter fun y => g y = q) (hb : Z.card ≤ b)
    (hL : L ⊆ X) (hG : G ⊆ X)
    (hcover : ∀ x ∈ X, ∀ y ∈ Z, R x y → x ∈ L ∨
      x ∈ G ∧ ∃ u ∈ Y, R x u ∧ g u ≠ q) :
    weight X Z R ≤ C * (L.card + v * Z.card) + 2 * c * (G.card + w * Z.card) := by
  classical
  let E := G.filter fun x => ∃ u ∈ Y, R x u ∧ g u < q
  let F := G.filter fun x => ∃ u ∈ Y, R x u ∧ q < g u
  have hsub : Z ⊆ Y := hZ ▸ filter_subset _ _
  have hq (z : ℕ) (hz : z ∈ Z) : g z = q := by
    rw [hZ] at hz
    exact (mem_filter.mp hz).2
  have he : ¬ Has r s E Z R := by
    intro h
    apply hfree
    apply extend ((filter_subset _ G).trans hG) hsub h
    left
    intro x hx
    obtain ⟨u, hu, hR, hlt⟩ := (mem_filter.mp hx).2
    exact ⟨u, hu, hR, fun z hz => lt_of_not_ge fun hle =>
      hlt.not_ge ((hq z hz).symm.le.trans (hg (hsub hz) hu hle))⟩
  have hf : ¬ Has r s F Z R := by
    intro h
    apply hfree
    apply extend ((filter_subset _ G).trans hG) hsub h
    right
    intro x hx
    obtain ⟨u, hu, hR, hlt⟩ := (mem_filter.mp hx).2
    exact ⟨u, hu, hR, fun z hz => lt_of_not_ge fun hle =>
      hlt.not_ge ((hg hu (hsub hz) hle).trans (hq z hz).le)⟩
  have hl : ¬ Has r (s + 1) L Z R := by
    rintro ⟨W, hW, hr, f, h, ho⟩
    exact hfree ⟨W, hW.trans hL, hr, f, fun i hi x hx =>
      ⟨hsub (h i hi x hx).1, (h i hi x hx).2⟩, ho⟩
  calc
    _ ≤ weight L Z R + (weight E Z R + weight F Z R) := by
      unfold weight
      rw [← sum_add_distrib, ← sum_add_distrib]
      apply sum_le_sum
      intro y hy
      have hrow : X.filter (fun x => R x y) ⊆ L.filter (fun x => R x y) ∪
          (E.filter (fun x => R x y) ∪ F.filter (fun x => R x y)) := by
        intro x hx
        obtain ⟨hx, hR⟩ := mem_filter.mp hx
        rcases hcover x hx y hy hR with h | ⟨h, u, hu, hRu, hne⟩
        · exact mem_union_left _ (mem_filter.mpr ⟨h, hR⟩)
        apply mem_union_right
        rcases hne.lt_or_gt with ht | ht
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨h, u, hu, hRu, ht⟩, hR⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨h, u, hu, hRu, ht⟩, hR⟩)
      exact (card_le_card hrow).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_union_le _ _) _))
    _ ≤ _ := by
      rw [two_mul, add_mul]
      exact add_le_add (hloc L Z R hb hl) (add_le_add
        ((hshort E Z R hb he).trans (Nat.mul_le_mul_left _
          (Nat.add_le_add_right (card_filter_le _ _) _)))
        ((hshort F Z R hb hf).trans (Nat.mul_le_mul_left _
          (Nat.add_le_add_right (card_filter_le _ _) _))))

-- The extra row charge `w` pays for both the shorter problems and the contraction.
private lemma pay {a l m C c p v w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w) (hC : 6 * c * p ≤ C) :
    C * (l + v * m) + 2 * c * (p * (a + 2 * m) + w * m) ≤
      C * (a + l + (v + w) * m) := by
  have hem : m ≤ w * m := Nat.le_mul_of_pos_left m hw
  have hpm : w * m ≤ p * (w * m) := Nat.le_mul_of_pos_left _ hp
  have h : p * (a + 2 * m) + w * m ≤ 3 * p * (a + w * m) := by
    calc
      _ ≤ p * (a + 2 * (w * m)) + p * (w * m) := by gcongr
      _ ≤ _ := by nlinarith only [Nat.zero_le (p * a)]
  calc
    _ ≤ C * (l + v * m) + 2 * c * (3 * p * (a + w * m)) := by gcongr
    _ = C * (l + v * m) + 6 * c * p * (a + w * m) := by ring
    _ ≤ C * (l + v * m) + C * (a + w * m) := by gcongr
    _ = _ := by ring

private lemma Bound.blocks {b M m C c p v w : ℕ} (hb : 0 < b) (hM : M ≤ m * b)
    (hloc : Bound r (s + 1) b C v) (hshort : Bound r s b c w)
    (hcontract : Bound r (s + 1) m p b) (hp : 1 ≤ p) (hw : 1 ≤ w) (hC : 6 * c * p ≤ C) :
    Bound r (s + 1) M C (v + w) := by
  classical
  intro X Y R hY hfree
  rcases le_total Y.card b with h | h
  · exact (hloc X Y R h hfree).trans (by gcongr; omega)
  obtain ⟨g, hg, hsize, hm, hpad⟩ := partition_rows Y hb h (hY.trans hM)
  let B := Y.image g
  let Z (q : ℕ) := Y.filter fun y => g y = q
  let T (x q : ℕ) := ∃ y ∈ Y, g y = q ∧ R x y
  let L := X.filter fun x => ∃ a, ∀ q, T x q → q = a
  let G := X \ L
  have hL : L ⊆ X := filter_subset _ _
  have hG : G ⊆ X := sdiff_subset
  choose! a ha using fun x (hx : x ∈ L) => (mem_filter.mp hx).2
  let Lq (q : ℕ) := L.filter fun x => a x = q
  let Gq (q : ℕ) := G.filter fun x => T x q
  have hblock (q : ℕ) : weight X (Z q) R ≤ C * ((Lq q).card + v * (Z q).card) +
      2 * c * ((Gq q).card + w * (Z q).card) := by
    apply block_weight hfree hloc hshort hg q _ _ _ rfl (hsize q)
      ((filter_subset _ _).trans hL) ((filter_subset _ _).trans hG)
    intro x hx y hy hR
    obtain ⟨hy, he⟩ := mem_filter.mp hy
    have hT : T x q := ⟨y, hy, he, hR⟩
    by_cases hxL : x ∈ L
    · exact Or.inl (mem_filter.mpr ⟨hxL, (ha x hxL q hT).symm⟩)
    right
    refine ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx, hxL⟩, hT⟩, ?_⟩
    by_contra hn
    apply hxL
    refine mem_filter.mpr ⟨hx, q, ?_⟩
    rintro t ⟨u, hu, rfl, hRu⟩
    exact not_not.mp fun hne => hn ⟨u, hu, hRu, hne⟩
  have hsum : ∑ q ∈ B, (Z q).card = Y.card :=
    (card_eq_sum_card_fiberwise fun _ => mem_image_of_mem g).symm
  have hlocal : ∑ q ∈ B, (Lq q).card ≤ L.card := by
    unfold Lq
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  have hglobal : ∑ q ∈ B, (Gq q).card ≤ p * (G.card + 2 * Y.card) := by
    have hT := hcontract G B T hm (fun h => hfree (lift_blocks hg hG h))
    apply le_trans _ (hT.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hpad _)))
    unfold weight
    apply sum_le_sum
    intro q _
    apply le_of_eq
    unfold Gq
    congr
  calc
    _ = ∑ q ∈ B, weight X (Z q) R :=
      (sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem g) _).symm
    _ ≤ C * (L.card + v * Y.card) + 2 * c * (p * (G.card + 2 * Y.card) + w * Y.card) := by
      apply (sum_le_sum (fun q _ => hblock q)).trans
      simp only [sum_add_distrib, ← mul_sum, hsum]
      gcongr
    _ ≤ C * (G.card + L.card + (v + w) * Y.card) := pay hp hw hC
    _ = _ := by rw [show G.card + L.card = X.card from card_sdiff_add_card_eq_card hL]

private lemma Bound.increase {M C v w : ℕ} (h : Bound r s M C v) (hvw : v ≤ w) :
    Bound r s M C w := by
  intro X Y R hY hf
  exact (h X Y R hY hf).trans (by gcongr)

private lemma small_matrix {M C w : ℕ} (h : M ≤ C) : Bound r s M C w := by
  intro X Y R hY _
  exact (weight_le X Y R).trans (Nat.mul_le_mul (hY.trans h) (Nat.le_add_right _ _))

-- Multiplicative constants for the three nested inductions (length, level, argument).
private def cost (Q s i : ℕ) := Q ^ ((i + 2) ^ (s + 1))

private lemma cost_step {Q : ℕ} (hQ : 1 ≤ Q) (s i : ℕ) :
    Q * cost Q s (i + 1) * cost Q (s + 1) i ≤ cost Q (s + 1) (i + 1) := by
  unfold cost
  rw [← pow_succ', ← pow_add]
  apply Nat.pow_le_pow_right hQ
  have h : (i + 2) ^ (s + 1) + 1 ≤ (i + 1 + 2) ^ (s + 1) :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  rw [pow_succ (i + 2) (s + 1), pow_succ (i + 1 + 2) (s + 1)]
  nlinarith only [Nat.mul_le_mul_right (i + 2) h, Nat.zero_le i]

-- Raising the row cutoff to a fixed power D makes room for the row charge at the
-- preceding Ackermann level: it is at most the block size `(ack i j + 1) ^ D`.
private lemma ack_bound {D Q : ℕ} (hr : r ≤ Q) (hQ : 6 * 2 ^ D ≤ Q) (s : ℕ) (hs : s ≤ D)
    (i j : ℕ) : Bound r s ((ack i j + 1) ^ D) (cost Q s i) ((j + 1) ^ s) := by
  have hpow : 0 < 2 ^ D := by positivity
  have h1 : 1 ≤ Q := by omega
  have hcost (t k : ℕ) : Q ≤ cost Q t k := Nat.le_self_pow (by positivity) _
  induction s generalizing i j with
  | zero =>
    intro X Y R _ hf
    have hX : X.card < r := by
      by_contra! hx
      exact hf ⟨X, Subset.rfl, hx, fun _ _ => 0, by simp, by simp⟩
    rw [pow_zero, one_mul]
    apply (weight_le X Y R).trans
    rw [mul_comm]
    exact Nat.mul_le_mul (hX.le.trans (hr.trans (hcost _ _))) (Nat.le_add_left _ _)
  | succ s shorter =>
    induction i using Nat.strong_induction_on generalizing j with
    | ind i lower =>
      induction j with
      | zero =>
        cases i with
        | zero =>
          rw [ack_zero]
          exact small_matrix (le_trans (by omega : 2 ^ D ≤ Q) (hcost _ _))
        | succ i =>
          rw [ack_succ_zero, zero_add, one_pow]
          intro X Y R hY hf
          have hstep : 2 ^ (s + 1) * cost Q (s + 1) i ≤ cost Q (s + 1) (i + 1) := by
            apply le_trans _ (cost_step h1 s i)
            apply Nat.mul_le_mul_right
            exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs).trans
              ((show 2 ^ D ≤ Q by omega).trans (Nat.le_mul_of_pos_right _ (h1.trans (hcost _ _))))
          apply (lower i (by omega) 1 X Y R hY hf).trans
          rw [one_mul]
          calc
            _ ≤ cost Q (s + 1) i * (2 ^ (s + 1) * X.card + 2 ^ (s + 1) * Y.card) := by
              exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
                (Nat.le_mul_of_pos_left _ (by positivity)) _)
            _ = 2 ^ (s + 1) * cost Q (s + 1) i * (X.card + Y.card) := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ hstep
      | succ j localIH =>
        have grow : (j + 1) ^ (s + 1) + (j + 1) ^ s ≤ (j + 1 + 1) ^ (s + 1) := by
          rw [pow_succ, ← Nat.mul_succ, pow_succ]
          gcongr
          omega
        apply Bound.increase _ grow
        have short := shorter (by omega) i j
        cases i with
        | zero =>
          apply Bound.blocks (m := 2 ^ D) (p := 2 ^ D) (by positivity) _ localIH short
            (small_matrix le_rfl) hpow (one_le_pow₀ (Nat.succ_pos j))
          · calc
              _ = 6 * 2 ^ D * cost Q s 0 := by ring
              _ ≤ Q * cost Q s 0 := Nat.mul_le_mul_right _ hQ
              _ ≤ cost Q (s + 1) 0 := by
                unfold cost
                rw [← pow_succ']
                apply Nat.pow_le_pow_right h1
                rw [pow_succ _ (s + 1)]
                have : 0 < (0 + 2 : ℕ) ^ (s + 1) := by positivity
                omega
          · rw [ack_zero, ack_zero, ← mul_pow]
            exact Nat.pow_le_pow_left (by omega) _
        | succ i =>
          have hc := (lower i (by omega) (ack (i + 1) j)).increase
            (Nat.pow_le_pow_right (by omega) hs)
          apply Bound.blocks (by positivity) _ localIH short hc (h1.trans (hcost _ _))
            (one_le_pow₀ (Nat.succ_pos j))
          · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (show 6 ≤ Q by omega))).trans (cost_step h1 s i)
          · rw [ack_succ_succ]
            exact Nat.le_mul_of_pos_right _ (by positivity)

-- Two more levels put the diagonal below the cutoff with argument zero. Eventually an
-- extra power of the inverse absorbs the fixed base and the shift of the exponent.
private lemma eventual_bound (r s : ℕ) : ∀ᶠ n : ℕ in Filter.atTop,
    Bound r s n (2 ^ (inverseAckermann n ^ (s + 2))) 1 := by
  let k := r + 6 * 2 ^ (s + 1)
  let N := 4 + k * 2 ^ (s + 1)
  filter_upwards [Filter.eventually_gt_atTop (ack N N)] with n hn
  let a := inverseAckermann n
  have ha : N < a := by
    by_contra! h
    exact hn.not_ge ((le_ack_inverseAckermann n).trans (ack_le_ack h h))
  have hexp : cost (2 ^ k) s (a + 2) ≤ 2 ^ (a ^ (s + 2)) := by
    unfold cost
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ ≤ k * (2 * a) ^ (s + 1) := by
        have h : a + 2 + 2 ≤ 2 * a := by unfold N at ha; omega
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
      _ = k * 2 ^ (s + 1) * a ^ (s + 1) := by rw [mul_pow, mul_assoc]
      _ ≤ a * a ^ (s + 1) := Nat.mul_le_mul_right _ (by unfold N at ha; omega)
      _ = _ := (pow_succ' _ _).symm
  have hsize : n ≤ (ack (a + 2) 0 + 1) ^ (s + 1) := by
    apply le_trans _ (Nat.le_self_pow (by omega) _)
    rw [ack_succ_zero, ack_succ_succ]
    have h : a ≤ ack (a + 1) 0 := (Nat.le_succ a).trans (lt_ack_left _ _).le
    exact (le_ack_inverseAckermann n).trans ((ack_mono_right a h).trans (Nat.le_succ _))
  have hk : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  have h := ack_bound (D := s + 1) ((Nat.le_add_right r _).trans hk)
    ((Nat.le_add_left _ _).trans hk) s (Nat.le_succ s) (a + 2) 0
  rw [zero_add, one_pow] at h
  intro X Y R hY hf
  exact (h X Y R (hY.trans hsize) hf).trans (Nat.mul_le_mul_right _ hexp)

-- Assign each pattern row to its own layer, using the unique column in that row.
private lemma cells_of_formation {P : Set (ℝ × ℝ)} (hP : P.Finite)
    (hrow : Set.InjOn Prod.snd P) {A : Finset (ℕ × ℕ)}
    (h : Has (hP.image Prod.fst).toFinset.card (hP.image Prod.snd).toFinset.card X Y
      (fun x y => (x, y) ∈ A)) : CellsContainPattern (A : Set (ℕ × ℕ)) P := by
  classical
  let S := (hP.image Prod.fst).toFinset
  let T := (hP.image Prod.snd).toFinset
  obtain ⟨W, -, hW, f, hf, ho⟩ := h
  let col (x : ℝ) := if hx : x ∈ S then
    W.orderEmbOfCardLe hW ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩) else 0
  let row (y : ℝ) := T.sort.idxOf y
  have hs {x : ℝ} (hx : x ∈ Prod.fst '' P) : x ∈ S := by simpa [S] using hx
  have ht {y : ℝ} (hy : y ∈ Prod.snd '' P) : y ∈ T := by simpa [T] using hy
  have hc (p : ℝ × ℝ) (hp : p ∈ P) : col p.1 ∈ W := by
    simp only [col, dite_eq_left (hs (Set.mem_image_of_mem Prod.fst hp))]
    exact W.orderEmbOfCardLe_mem hW _
  have hr (p : ℝ × ℝ) (hp : p ∈ P) : row p.2 < T.card :=
    ((T.orderIsoOfFin rfl).symm ⟨p.2, ht (Set.mem_image_of_mem Prod.snd hp)⟩).isLt
  refine ⟨col, fun y => f (row y) (col (Function.invFunOn Prod.snd P y).1), ?_, ?_, ?_⟩
  · intro x hx z hz hxz
    simp only [col, dite_eq_left (hs hx), dite_eq_left (hs hz)]
    exact (W.orderEmbOfCardLe hW).strictMono ((S.orderIsoOfFin rfl).symm.strictMono hxz)
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    simp only [hrow.leftInvOn_invFunOn hp, hrow.leftInvOn_invFunOn hq]
    exact ho _ _ ((T.orderIsoOfFin rfl).symm.strictMono
      (show (⟨p.2, ht (Set.mem_image_of_mem Prod.snd hp)⟩ : T) <
        ⟨q.2, ht (Set.mem_image_of_mem Prod.snd hq)⟩ from hpq)) (hr q hq) _ (hc p hp) _ (hc q hq)
  · intro p hp
    simp only [hrow.leftInvOn_invFunOn hp]
    exact (hf _ (hr p hp) _ (hc p hp)).2

private lemma discrete_bound {P : Set (ℝ × ℝ)} (hP : P.Finite) (hrow : Set.InjOn Prod.snd P) :
    ∃ t : ℕ, (fun n : ℕ => (patternEx n P : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) * 2 ^ (inverseAckermann n ^ t)) := by
  let r := (hP.image Prod.fst).toFinset.card
  let s := (hP.image Prod.snd).toFinset.card
  refine ⟨s + 2, Asymptotics.IsBigO.of_bound 2 ?_⟩
  filter_upwards [eventual_bound r s] with n hn
  have hb : patternEx n P ≤ 2 ^ (inverseAckermann n ^ (s + 2)) * (n + n) := by
    apply csSup_le'
    rintro _ ⟨A, hA, rfl, hf⟩
    have hm := hn (range n) (range n) (fun x y => (x, y) ∈ A) (card_range _).le
      (fun h => hf (cells_of_formation hP hrow h))
    rw [card_range, one_mul] at hm
    apply le_trans _ hm
    conv_lhs => rw [← filter_mem_eq_of_subset hA, card_filter, sum_product_right]
    unfold weight
    apply sum_le_sum
    intro y _
    rw [← card_filter]
    apply le_of_eq
    congr
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (2 : ℝ) ^ (inverseAckermann n ^ (s + 2)) * (n + (n : ℝ)) := by exact_mod_cast hb
    _ = _ := by ring

end RowFormation

/-- **Almost linear bound for patterns with at most one point in each row.** Let
$P \subseteq \mathbb{R}^2$ be a finite set whose points have pairwise distinct $y$-coordinates.
Then there is a natural number $t$ such that $\operatorname{opx}(n, P) = O(n \cdot 2^{\alpha(n)^t})$
as the natural number $n$ tends to infinity, where $\operatorname{opx}$ is the continuous Turán
number and $\alpha$ is the inverse Ackermann function.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Corollary 3.8
(`integers-2024-A1-cor-3-8`). -/
public theorem exists_opx_isBigO_inverseAckermann {P : Set (ℝ × ℝ)} (hP : P.Finite)
    (hrow : Set.InjOn Prod.snd P) :
    ∃ t : ℕ, (fun n : ℕ => opx n P) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) * 2 ^ (inverseAckermann n ^ t)) := by
  obtain ⟨t, ht⟩ := RowFormation.discrete_bound hP hrow
  exact ⟨t, (opx_isBigO_patternEx hP).trans ht⟩

end MetaMathlibExt
