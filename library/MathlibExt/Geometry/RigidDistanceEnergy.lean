/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Metric
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ordered distance energy and direct rigid motions

Two ordered segments of the same positive length determine one direct motion.
Grouping the ordered pairs in `P.offDiag` by length uses `distanceSet` and
`distinctDistances` from `MathlibExt.Geometry.Metric`. We apply
`Finset.sum_mul_sq_le_sq_mul_sq` to their multiplicities. Grouping instead by motion
uses `Finset.sum_card_fiberwise_eq_card_filter`. After separating the translations,
`harmonic_le_one_add_log` bounds the remaining sum over overlap sizes.
-/

open Set

noncomputable section

namespace RigidDistanceEnergy

/-- An orientation-preserving rigid motion of the plane, given by a complex multiplier
of norm one and a translation vector. -/
public abbrev Motion := {u : ℂ // ‖u‖ = 1} × ℂ

/-- Two ordered pairs of points of the complex plane. -/
public abbrev Quad := (ℂ × ℂ) × (ℂ × ℂ)

/-- The image of a point under the motion with parameters `(u,v)` is `u z + v`. -/
@[expose] public def act (g : Motion) (z : ℂ) : ℂ := g.1.val * z + g.2

/-- Pairs of ordered segments in `P` of the same positive length. The segments may
share endpoints or coincide. -/
@[expose] public def energySet (P : Finset ℂ) : Set Quad :=
  {q | q.1.1 ∈ P ∧ q.1.2 ∈ P ∧ q.2.1 ∈ P ∧ q.2.2 ∈ P ∧
    0 < dist q.1.1 q.1.2 ∧ dist q.1.1 q.1.2 = dist q.2.1 q.2.2}

/-- Number of points common to `P` and its image under `g`. -/
@[expose] public def count (P : Finset ℂ) (g : Motion) : ℕ :=
  ((P : Set ℂ) ∩ act g '' (P : Set ℂ)).ncard

/-- The motions for which `P` and its image share at least `k` points. -/
@[expose] public def rich (P : Finset ℂ) (k : ℕ) : Set Motion := {g | k ≤ count P g}

/-- The nontranslations among the motions with at least `k` matches. -/
@[expose] public def rotates (P : Finset ℂ) (k : ℕ) : Set Motion :=
  {g ∈ rich P k | g.1.val ≠ 1}

/-- The motion sends the first ordered pair to the second in the indicated order. -/
@[expose] public def carries (q : Quad) (g : Motion) : Prop :=
  act g q.1.1 = q.2.1 ∧ act g q.1.2 = q.2.2

variable {P : Finset ℂ} {q : Quad}

private theorem unique_motion (hq : q ∈ energySet P) : ∃! g : Motion, carries q g := by
  obtain ⟨⟨a, b⟩, c, d⟩ := q
  obtain ⟨_, _, _, _, hp, he⟩ := hq
  change 0 < dist a b at hp
  change dist a b = dist c d at he
  have hab := sub_ne_zero.mpr (dist_pos.mp hp)
  let u := (c - d) / (a - b)
  have hu : ‖u‖ = 1 := by
    rw [Complex.dist_eq, Complex.dist_eq] at he
    unfold u
    rw [norm_div, ← he, div_self (norm_ne_zero_iff.mpr hab)]
  have hmul : u * (a - b) = c - d := div_mul_cancel₀ _ hab
  refine ⟨(⟨u, hu⟩, c - u * a), ?_, ?_⟩
  · change u * a + (c - u * a) = c ∧ u * b + (c - u * a) = d
    rw [mul_sub] at hmul
    exact ⟨by ring, by linear_combination -hmul⟩
  · rintro ⟨⟨r, hr⟩, v⟩ ⟨ha, hb⟩
    change r * a + v = c at ha
    change r * b + v = d at hb
    have er : r = u := by
      apply mul_right_cancel₀ hab
      rw [hmul, ← ha, ← hb, mul_sub, add_sub_add_right_eq_sub]
    subst r
    exact Prod.ext rfl (show v = c - u * a by rw [← ha]; ring)

private def carrier (q : Quad) : Motion :=
  @Classical.epsilon Motion ⟨(⟨1, norm_one⟩, 0)⟩ (carries q)

private theorem carrier_eq (hq : q ∈ energySet P) (g : Motion) :
    carrier q = g ↔ carries q g := by
  have h : carries q (carrier q) := Classical.epsilon_spec (unique_motion hq).exists
  exact ⟨fun he => he ▸ h, (unique_motion hq).unique h⟩

private theorem act_dist (g : Motion) (a b : ℂ) : dist (act g a) (act g b) = dist a b := by
  rw [Complex.dist_eq, Complex.dist_eq, act, act, add_sub_add_right_eq_sub, ← mul_sub,
    norm_mul, g.1.property, one_mul]

private def sources (P : Finset ℂ) (g : Motion) := P.filter fun a => act g a ∈ P

private theorem count_eq (P : Finset ℂ) (g : Motion) : count P g = (sources P g).card := by
  have hi : Function.Injective (act g) := by
    intro a b h
    apply dist_eq_zero.mp
    rw [← act_dist g, h, dist_self]
  have he : (P : Set ℂ) ∩ act g '' (P : Set ℂ) = act g '' (sources P g : Set ℂ) := by
    ext y
    constructor
    · rintro ⟨hy, a, ha, rfl⟩
      exact ⟨a, Finset.mem_filter.mpr ⟨ha, hy⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨ha, hb⟩ := Finset.mem_filter.mp ha
      exact ⟨hb, a, ha, rfl⟩
  rw [count, he, Set.ncard_image_of_injective _ hi, Set.ncard_coe_finset]

private def quads (P : Finset ℂ) : Finset Quad :=
  (P.offDiag ×ˢ P.offDiag).filter fun q => dist q.1.1 q.1.2 = dist q.2.1 q.2.2

private theorem mem_quads : q ∈ quads P ↔ q ∈ energySet P := by
  simp only [quads, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag,
    energySet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨ha, hb, hab⟩, hc, hd, _⟩, h⟩
    exact ⟨ha, hb, hc, hd, dist_pos.mpr hab, h⟩
  · rintro ⟨ha, hb, hc, hd, hp, h⟩
    exact ⟨⟨⟨ha, hb, dist_pos.mp hp⟩, hc, hd, dist_pos.mp (h ▸ hp)⟩, h⟩

private theorem fiber_card (P : Finset ℂ) (g : Motion) :
    ((quads P).filter fun q => carrier q = g).card = count P g * (count P g - 1) := by
  rw [count_eq, Nat.mul_sub_left_distrib, mul_one, ← Finset.offDiag_card]
  symm
  refine Finset.card_bij (fun p _ => (p, act g p.1, act g p.2)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨ha, hc⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hd⟩ := Finset.mem_filter.mp hb
    have hq : (p, act g p.1, act g p.2) ∈ energySet P :=
      ⟨ha, hb, hc, hd, dist_pos.mpr hab, (act_dist g _ _).symm⟩
    exact Finset.mem_filter.mpr ⟨mem_quads.mpr hq, (carrier_eq hq g).mpr ⟨rfl, rfl⟩⟩
  · exact fun _ _ _ _ he => congrArg Prod.fst he
  · intro q hq
    obtain ⟨hq, he⟩ := Finset.mem_filter.mp hq
    have h := mem_quads.mp hq
    obtain ⟨hac, hbd⟩ := (carrier_eq h g).mp he
    obtain ⟨ha, hb, hc, hd, hp, _⟩ := h
    refine ⟨q.1, Finset.mem_offDiag.mpr ⟨?_, ?_, dist_pos.mp hp⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨ha, hac.symm ▸ hc⟩
    · exact Finset.mem_filter.mpr ⟨hb, hbd.symm ▸ hd⟩
    · exact Prod.ext rfl (Prod.ext hac hbd)

private theorem energy_card (P : Finset ℂ) : (energySet P).ncard = (quads P).card := by
  have he : energySet P = ↑(quads P) := Set.ext fun _ => mem_quads.symm
  rw [he, Set.ncard_coe_finset]

private theorem fiber_ncard (P : Finset ℂ) (g : Motion) :
    {q ∈ energySet P | carries q g}.ncard = count P g * (count P g - 1) := by
  have he : {q ∈ energySet P | carries q g} =
      ↑((quads P).filter fun q => carrier q = g) := by
    ext q
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, mem_quads]
    exact and_congr_right fun hq => (carrier_eq hq g).symm
  rw [he, Set.ncard_coe_finset, fiber_card]

private def motions (P : Finset ℂ) := (quads P).image carrier

private theorem mem_motions (g : Motion) : g ∈ motions P ↔ 2 ≤ count P g := by
  rw [motions, Finset.mem_image, ← Finset.filter_nonempty_iff, ← Finset.card_pos,
    fiber_card, Nat.pos_iff_ne_zero, mul_ne_zero_iff]
  omega

private theorem rich_two (P : Finset ℂ) : rich P 2 = ↑(motions P) :=
  Set.ext fun g => (mem_motions g).symm

private theorem distance_bound (P : Finset ℂ) :
    P.card ^ 2 * (P.card - 1) ^ 2 ≤ distinctDistances P * (energySet P).ncard := by
  let d := fun p : ℂ × ℂ => dist p.1 p.2
  let A := fun r => P.offDiag.filter fun p => d p = r
  have total : ∑ r ∈ distanceSet P, (A r).card = P.card * (P.card - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← Finset.offDiag_card]
    exact (Finset.card_eq_sum_card_image d P.offDiag).symm
  have sq : (quads P).card = ∑ r ∈ distanceSet P, (A r).card ^ 2 := by
    have hm : MapsTo (fun q : Quad => d q.1) (quads P : Set Quad) (distanceSet P) := by
      intro q hq
      exact Finset.mem_image_of_mem d (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
    rw [Finset.card_eq_sum_card_fiberwise hm]
    refine Finset.sum_congr rfl fun r _ => ?_
    have he : ((quads P).filter fun q => d q.1 = r) = A r ×ˢ A r := by
      ext q
      simp only [quads, A, d, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, he⟩, hr⟩
        exact ⟨⟨ha, hr⟩, hb, he.symm.trans hr⟩
      · rintro ⟨⟨ha, hr⟩, hb, hs⟩
        exact ⟨⟨⟨ha, hb⟩, hr.trans hs.symm⟩, hr⟩
    rw [he, Finset.card_product, sq]
  rw [← mul_pow, ← total, energy_card, sq, distinctDistances]
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (distanceSet P) (fun _ => (1 : ℕ))
    (fun r => (A r).card)

private def weight (P : Finset ℂ) (g : Motion) := count P g * (count P g - 1)

private theorem motion_sum (P : Finset ℂ) :
    (energySet P).ncard = ∑ g ∈ motions P, weight P g := by
  rw [energy_card, Finset.card_eq_sum_card_image carrier]
  exact Finset.sum_congr rfl fun g _ => fiber_card P g

private theorem finsum_weight (P : Finset ℂ) (s : Set Motion) (T : Finset Motion)
    (he : s = ↑T) : (∑ᶠ g : s, count P g.val * (count P g.val - 1)) = ∑ g ∈ T, weight P g := by
  subst s
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_finset_coe (weight P) T

private theorem sum_weights (m : ℕ) : ∑ k ∈ Finset.Icc 2 m, (2 * k - 2) = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst m; simp
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel,
      show 2 * (m + 1) - 2 = 2 * m by omega]
    have he : m * (m - 1) + m = m * m := by
      rw [← Nat.mul_succ, show (m - 1).succ = m by omega]
    rw [two_mul, ← add_assoc, he, Nat.succ_mul]

-- Restricting the finite set of motions lets the same count separate nontranslations.
private theorem level_sum (P : Finset ℂ) (T : Finset Motion) (R : ℕ → Set Motion)
    (hR : ∀ k ≥ 2, R k = ↑(T.filter fun g => k ≤ count P g)) :
    ∑ g ∈ T, weight P g = ∑ k ∈ Finset.Icc 2 P.card, (2 * k - 2) * (R k).ncard := by
  have expand (g : Motion) : weight P g =
      ∑ k ∈ Finset.Icc 2 P.card, if k ≤ count P g then 2 * k - 2 else 0 := by
    have hle : count P g ≤ P.card := by
      rw [count_eq]
      exact Finset.card_filter_le _ _
    have he : ((Finset.Icc 2 P.card).filter fun k => k ≤ count P g) =
        Finset.Icc 2 (count P g) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [← Finset.sum_filter, he, sum_weights, weight]
  simp_rw [expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm,
    hR k (Finset.mem_Icc.mp hk).1, Set.ncard_coe_finset]

private theorem rich_sum (P : Finset ℂ) :
    (energySet P).ncard = ∑ k ∈ Finset.Icc 2 P.card, (2 * k - 2) * (rich P k).ncard := by
  rw [motion_sum]
  apply level_sum
  intro k hk
  ext g
  simp only [rich, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, mem_motions]
  exact ⟨fun h => ⟨hk.trans h, h⟩, And.right⟩

/-- For any finite point set in the complex plane, each pair of ordered segments of equal
positive length determines a unique direct motion. Finitely many motions have at least two
matches. Each such motion with `m` matches has a fiber of size `m(m−1)`, giving the energy as
the sum of these counts and as the sum of `2k−2` times the number of motions with at least
`k` matches for `2 ≤ k ≤ n`. The energy times the number of distinct positive distances is
at least `n²(n−1)²`, where `n` is the number of points.

Source: derived here. -/
public theorem ordered_energy_fibers_all (P : Finset ℂ) :
    let n := P.card
    let Q := energySet P
    (∀ q ∈ Q, ∃! g : Motion, carries q g) ∧
    (rich P 2).Finite ∧
    (∀ g ∈ rich P 2, {q ∈ Q | carries q g}.ncard = count P g * (count P g - 1)) ∧
    n ^ 2 * (n - 1) ^ 2 ≤ distinctDistances P * Q.ncard ∧
    Q.ncard = (∑ᶠ g : ↥(rich P 2), count P g.val * (count P g.val - 1)) ∧
    Q.ncard = ∑ k ∈ Finset.Icc 2 n, (2 * k - 2) * (rich P k).ncard := by
  refine ⟨fun _ hq => unique_motion hq, ?_, fun g _ => fiber_ncard P g,
    distance_bound P, (motion_sum P).trans (finsum_weight P _ _ (rich_two P)).symm, rich_sum P⟩
  rw [rich_two]
  exact (motions P).finite_toSet

/-- **Ordered distance energy and rigid motion fibers.** For `n ≥ 2` points `P` in the complex
plane, count ordered quadruples `(a,b,c,d)` with `dist a b = dist c d > 0`. The two segments
may coincide or share endpoints. Each quadruple determines a unique motion `z ↦ uz + v` with
`‖u‖ = 1` sending `a` to `c` and `b` to `d`. Only finitely many motions have `m ≥ 2` points
of `P` in the image of `P`, and their fibers have size `m(m−1)`. The energy is the sum of
these sizes, equivalently the sum for `2 ≤ k ≤ n` of `2k−2` times the number of motions with
at least `k` matches. Multiplying it by the number of distinct positive distances gives at
least `n²(n−1)²`. The hypothesis `_hn` is retained although the identities also hold for
zero or one point, when there are no positive-length segments.

The argument is derived here. The following reference gives context only.

Source: [L. Guth and N. H. Katz, *On the Erdős distinct distances
problem in the plane*, Annals of Mathematics 181 (2015), 155–190 (arXiv:1011.4105v3, 2011,
§2, Lemmas 2.1 and 2.4 and Proposition 2.3)][guth2011distinct] (not read; unverified). -/
public theorem ordered_energy_fibers (P : Finset ℂ) (_hn : 2 ≤ P.card) :
    let n := P.card
    let Q := energySet P
    (∀ q ∈ Q, ∃! g : Motion, carries q g) ∧
    (rich P 2).Finite ∧
    (∀ g ∈ rich P 2, {q ∈ Q | carries q g}.ncard = count P g * (count P g - 1)) ∧
    n ^ 2 * (n - 1) ^ 2 ≤ distinctDistances P * Q.ncard ∧
    Q.ncard = (∑ᶠ g : ↥(rich P 2), count P g.val * (count P g.val - 1)) ∧
    Q.ncard = ∑ k ∈ Finset.Icc 2 n, (2 * k - 2) * (rich P k).ncard :=
  ordered_energy_fibers_all P

private def translations (P : Finset ℂ) := (motions P).filter fun g => g.1.val = 1

private theorem translation_bound (P : Finset ℂ) :
    ∑ g ∈ translations P, weight P g ≤ P.card ^ 2 * (P.card - 1) := by
  let T := (quads P).filter fun q => carrier q ∈ translations P
  have last (q : Quad) (hq : q ∈ T) : q.2.2 = q.1.2 + (q.2.1 - q.1.1) := by
    obtain ⟨h, ht⟩ := Finset.mem_filter.mp hq
    have h1 := (Finset.mem_filter.mp ht).2
    obtain ⟨ha, hb⟩ := (carrier_eq (mem_quads.mp h) (carrier q)).mp rfl
    rw [← ha, ← hb, act, act, h1]
    ring
  calc
    _ = T.card := by
      simp only [weight, ← fiber_card, Finset.sum_card_fiberwise_eq_card_filter, T]
    _ ≤ (P.offDiag ×ˢ P).card := by
      refine Finset.card_le_card_of_injOn (fun q => (q.1, q.2.1)) ?_ ?_
      · intro q hq
        have h := (Finset.mem_filter.mp hq).1
        exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp h).1).1,
          (mem_quads.mp h).2.2.1⟩
      · intro q hq r hr he
        change (q.1, q.2.1) = (r.1, r.2.1) at he
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
        exact Prod.ext h₁ (Prod.ext h₂ (by rw [last q hq, last r hr, h₁, h₂]))
    _ = _ := by
      rw [Finset.card_product, Finset.offDiag_card,
        show P.card * P.card - P.card = P.card * (P.card - 1) by
          rw [Nat.mul_sub_left_distrib, mul_one]]
      ring

private theorem translation_finsum (P : Finset ℂ) :
    (∑ᶠ g : ↥(rich P 2 \ rotates P 2), count P g.val * (count P g.val - 1)) ≤
      P.card ^ 2 * (P.card - 1) := by
  have he : rich P 2 \ rotates P 2 = ↑(translations P) := by
    ext g
    by_cases hg : g ∈ motions P <;> simp [rotates, rich_two, translations, hg]
  exact (finsum_weight P _ _ he).trans_le (translation_bound P)

private theorem split_energy (P : Finset ℂ) :
    (energySet P).ncard = (∑ g ∈ translations P, weight P g) +
      ∑ k ∈ Finset.Icc 2 P.card, (2 * k - 2) * (rotates P k).ncard := by
  rw [motion_sum, ← Finset.sum_filter_add_sum_filter_not (motions P)
    (fun g => g.1.val = 1) (weight P)]
  refine congrArg (_ + ·) (level_sum P _ _ ?_)
  intro k hk
  ext g
  simp only [rotates, rich, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, mem_motions]
  exact ⟨fun h => ⟨⟨hk.trans h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

private theorem sum_inv_bound {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n, (k : ℝ)⁻¹ ≤ Real.log n := by
  have he : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc, he, Finset.sum_insert (by simp)] at h
  simpa only [Nat.cast_one, inv_one, Rat.cast_add, Rat.cast_one, Rat.cast_sum,
    Rat.cast_inv, Rat.cast_natCast, add_le_add_iff_left] using h

private theorem energy_upper (hn : 2 ≤ P.card) {C : ℝ} (hC : 0 < C)
    (hr : ∀ k ∈ Finset.Icc 2 P.card,
      ((rotates P k).ncard : ℝ) ≤ C * (P.card : ℝ) ^ 3 / (k : ℝ) ^ 2) :
    ((energySet P).ncard : ℝ) ≤ (P.card : ℝ) ^ 3 * (1 + 2 * C * Real.log P.card) := by
  have ht : (∑ g ∈ translations P, weight P g) ≤ P.card ^ 3 := by
    refine (translation_bound P).trans ?_
    rw [pow_succ P.card 2]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hrot : (∑ k ∈ Finset.Icc 2 P.card, ((2 * k - 2 : ℕ) : ℝ) * (rotates P k).ncard) ≤
      2 * C * (P.card : ℝ) ^ 3 * Real.log P.card := by
    calc
      _ ≤ ∑ k ∈ Finset.Icc 2 P.card, 2 * C * (P.card : ℝ) ^ 3 * (k : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk0 : (0 : ℝ) < k := by
          exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_Icc.mp hk).1
        have hc : ((2 * k - 2 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
          exact_mod_cast Nat.sub_le (2 * k) 2
        refine (mul_le_mul hc (hr k hk) (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
        field_simp
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_inv_bound hn) (by positivity)
  rw [split_energy, Nat.cast_add]
  have ht' : ((∑ g ∈ translations P, weight P g : ℕ) : ℝ) ≤ (P.card : ℝ) ^ 3 := by
    exact_mod_cast ht
  simp only [Nat.cast_sum, Nat.cast_mul] at ht' ⊢
  exact (add_le_add ht' hrot).trans_eq (by ring)

private theorem distance_lower (hn : 2 ≤ P.card) {C : ℝ} (hC : 0 < C)
    (h : ((energySet P).ncard : ℝ) ≤ (P.card : ℝ) ^ 3 * (1 + 2 * C * Real.log P.card)) :
    (P.card : ℝ) / (4 * (1 + 2 * C * Real.log P.card)) ≤ distinctDistances P := by
  have hn' : (2 : ℝ) ≤ P.card := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < P.card := by linarith
  have hl := Real.log_pos (show (1 : ℝ) < P.card by linarith)
  have hs := (Nat.cast_le (α := ℝ)).mpr (distance_bound P)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one,
    Nat.cast_mul] at hs
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (pow_pos hn0 3)
  calc
    _ = 4 * ((P.card : ℝ) ^ 2 * ((P.card : ℝ) / 2) ^ 2) := by ring
    _ ≤ 4 * ((P.card : ℝ) ^ 2 * ((P.card : ℝ) - 1) ^ 2) := by
      gcongr
      linarith
    _ ≤ 4 * ((distinctDistances P : ℝ) *
        ((P.card : ℝ) ^ 3 * (1 + 2 * C * Real.log P.card))) := by
      exact mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left h
        (Nat.cast_nonneg _))) (by norm_num)
    _ = _ := by ring

private theorem uniform_lower (hn : 2 ≤ P.card) {C : ℝ} (hC : 0 < C) :
    1 / (4 * (1 / Real.log 2 + 2 * C)) * P.card / Real.log P.card ≤
      (P.card : ℝ) / (4 * (1 + 2 * C * Real.log P.card)) := by
  have hn' : (2 : ℝ) ≤ P.card := by exact_mod_cast hn
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn'
  have hpos := h₂.trans_le hlog
  have h1 := (one_le_div h₂).mpr hlog
  rw [one_div, inv_mul_eq_div, div_div]
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
  rw [div_eq_mul_inv] at h1
  rw [one_div]
  linarith

/-- **Counting rich nontranslation motions gives a distance lower bound.** For any `n ≥ 2`
points of the complex plane, the translations with at least two matches, including the
identity, contribute at most `n²(n−1)` to the ordered distance energy. For `C > 0`, suppose
that for each integer `2 ≤ k ≤ n` there are at most `C n³/k²` direct nontranslation motions
with at least `k` matches. Then the energy is at most `n³(1 + 2C log n)` and the number of
distinct positive distances is at least `n/(4(1 + 2C log n))`. If the same `C` works for
all such point sets, there is a single `c > 0` giving a lower bound of `c n/log n` for
all of them. All logarithms are natural.

The argument is derived here. The following reference gives context only.

Source: [L. Guth and N. H. Katz, *On the Erdős distinct distances
problem in the plane*, Annals of Mathematics 181 (2015), 155–190 (arXiv:1011.4105v3, 2011,
§2, Propositions 2.2 and 2.5)][guth2011distinct] (not read; unverified). -/
public theorem rich_rotations_distance_bound :
    (∀ P : Finset ℂ, 2 ≤ P.card →
      let n := P.card
      (∑ᶠ g : ↥(rich P 2 \ rotates P 2), count P g.val * (count P g.val - 1)) ≤ n ^ 2 * (n - 1) ∧
      ∀ C : ℝ, 0 < C →
        (∀ k ∈ Finset.Icc 2 n, ((rotates P k).ncard : ℝ) ≤ C * (n : ℝ) ^ 3 / (k : ℝ) ^ 2) →
        ((energySet P).ncard : ℝ) ≤ (n : ℝ) ^ 3 * (1 + 2 * C * Real.log n) ∧
        (n : ℝ) / (4 * (1 + 2 * C * Real.log n)) ≤ distinctDistances P) ∧
    (∀ C : ℝ, 0 < C →
      (∀ P : Finset ℂ, 2 ≤ P.card → ∀ k ∈ Finset.Icc 2 P.card,
        ((rotates P k).ncard : ℝ) ≤ C * (P.card : ℝ) ^ 3 / (k : ℝ) ^ 2) →
      ∃ c : ℝ, 0 < c ∧ ∀ P : Finset ℂ, 2 ≤ P.card →
        c * (P.card : ℝ) / Real.log P.card ≤ distinctDistances P) := by
  constructor
  · intro P hn
    refine ⟨translation_finsum P, ?_⟩
    intro C hC hr
    have h := energy_upper hn hC hr
    exact ⟨h, distance_lower hn hC h⟩
  · intro C hC hr
    have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨1 / (4 * (1 / Real.log 2 + 2 * C)), by positivity, ?_⟩
    intro P hn
    exact (uniform_lower hn hC).trans (distance_lower hn hC (energy_upper hn hC (hr P hn)))

end RigidDistanceEnergy
