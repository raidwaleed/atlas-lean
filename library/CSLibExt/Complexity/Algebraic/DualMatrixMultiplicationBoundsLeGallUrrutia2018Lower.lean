/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CoppersmithWinogradLaserMethod
public import CSLibExt.Complexity.Algebraic.DualMatrixMultiplicationBoundsRectangularOperationRankBridge
import CSLibExt.Complexity.Algebraic.StothersDavieBound.Rating
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Data.Fintype.Perm

/-!
# The Le Gall–Urrutia lower bound on the dual exponent

We apply two partitions of the square of the Coppersmith–Winograd tensor at once. The
constituents with no zero index in the coarse partition are the inputs to the fine
partition. Including a fixed stock of these constituents lets us use a single matching
for both partitions, then repeat the restriction without replenishing the stock.

The integer table `row` specifies the frequencies of all the blocks. `masses` checks
the multiplicative inequalities that make the third margin the limiting one.
`table_matching` counts independent blocks by hashing. `deck_restriction` gives the
wiring, and `repeat_size` absorbs the fixed stock and interpolation cost. Finally
`hasRectangularCircuitExponent_of_restricts` gives the circuit bound.
-/

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.DualMatrixMultiplicationBoundsWanted

open MatrixMultiplicationExponent LaserMethod Finset Filter

universe u

noncomputable section

namespace LeGallUrrutia

/-! ### The simultaneous partition of pairs

Group 0 consists of full pairs of coordinates, split by the sum of their block labels.
The other groups are pairs already in blocks (1,1,2), (1,2,1), (2,1,1); they are split
by the first coordinate. We add 2 to the third label in these groups, so that all
support triples have sum 4. The first partition returns exactly as many non-trivial
blocks as the other groups consume.
-/

private abbrev GroupId := Fin 4

private def arity : GroupId → ℕ := ![13, 4, 2, 2]

private abbrev Cell (c : GroupId) := Fin (arity c)

private structure Entry where
  x : ℕ
  y : ℕ
  z : ℕ
  w : ℕ
  m : ℕ
  p : ℕ
  r : ℕ
  stock : GroupId

-- In order: three labels, frequency, three matrix dimensions, and the stock group
-- returned by the block (0 for an ordinary matrix multiplication).
private def row : (c : GroupId) → Cell c → Entry :=
  Fin.cases (motive := fun c : GroupId => Cell c → Entry)
    ![⟨0, 0, 4, 30, 1, 1, 1, 0⟩, ⟨0, 1, 3, 150, 1, 1, 10, 0⟩,
      ⟨0, 2, 2, 216, 1, 1, 27, 0⟩, ⟨0, 3, 1, 10, 1, 1, 10, 0⟩,
      ⟨1, 0, 3, 150, 10, 1, 1, 0⟩, ⟨1, 1, 2, 378, 1, 1, 1, 1⟩,
      ⟨1, 2, 1, 140, 1, 1, 1, 2⟩, ⟨1, 3, 0, 3, 1, 10, 1, 0⟩,
      ⟨2, 0, 2, 216, 27, 1, 1, 0⟩, ⟨2, 1, 1, 140, 1, 1, 1, 3⟩,
      ⟨2, 2, 0, 24, 1, 27, 1, 0⟩, ⟨3, 0, 1, 10, 10, 1, 1, 0⟩,
      ⟨3, 1, 0, 3, 1, 10, 1, 0⟩]
    (Fin.cases ![⟨0, 0, 4, 14, 1, 5, 1, 0⟩, ⟨0, 1, 3, 175, 5, 1, 5, 0⟩,
      ⟨1, 0, 3, 175, 5, 1, 5, 0⟩, ⟨1, 1, 2, 14, 1, 5, 1, 0⟩]
    (Fin.cases ![⟨0, 1, 3, 70, 1, 5, 5, 0⟩, ⟨1, 1, 2, 70, 1, 5, 5, 0⟩]
    (Fin.cases ![⟨1, 0, 3, 70, 5, 5, 1, 0⟩, ⟨1, 1, 2, 70, 5, 5, 1, 0⟩] (fun i => Fin.elim0 i))))

private def weight (c : GroupId) (e : Cell c) : ℕ := (row c e).w

private def total (c : GroupId) : ℕ := ∑ e, weight c e

private abbrev Slots (n : ℕ) (c : GroupId) := LaserMethod.Slots weight n c

private abbrev Places (n : ℕ) := LaserMethod.Places weight n

private abbrev Deck (n : ℕ) := LaserMethod.Deck weight n

private def dealt {n : ℕ} (π : Deck n) (i : Places n) : Entry := row i.1 (π i.1 i.2).1

private def Compatible {n : ℕ} (π σ τ : Deck n) : Prop :=
  ∀ i, (dealt π i).x + (dealt σ i).y + (dealt τ i).z = 4

private def side : ℕ := 10 ^ 160 * 27 ^ 216 * 5 ^ 490

private def innerSize : ℕ := 10 ^ 6 * 27 ^ 24 * 5 ^ 308

private def inputLength (n d : ℕ) := 2 * (658 * n + 1470 * n * d)

private def Efficient (δ : ℝ) (n t : ℕ) : Prop :=
  ((7 : ℝ) ^ (2940 * n : ℕ)) ≤ t * ((side : ℝ) ^ (2 * n : ℕ)) ^ (1 + δ)

private abbrev Lab := Entry → ℕ

private def maxMass := board weight (marginal row weight Entry.z)

private def baseMass := board weight weight

private def totalMass := board weight (fun c _ => total c)

private def scale (c : GroupId) := if c = 0 then 98 else 1

-- A factorisation of the frequencies into functions of the three labels, up to scale.
private def fx (c : GroupId) (x : ℕ) : ℕ :=
  if c ≠ 0 then 1 else match x with
    | 0 => 1
    | 1 => 7
    | 2 => 28
    | _ => 14

private def fz (c : GroupId) (z : ℕ) : ℕ :=
  if c = 0 then match z with
    | 0 => 3
    | 1 => 70
    | 2 => 756
    | 3 => 2100
    | _ => 2940
  else if c = 1 then (if z = 3 then 175 else 14) else 70

private theorem table_facts : ∀ (c : GroupId) (e : Cell c),
    0 < weight c e ∧ 0 < total c ∧ 0 < scale c ∧
    (row c e).x + (row c e).y + (row c e).z = 4 ∧
    fx c (row c e).x * fx c (row c e).y * fz c (row c e).z = scale c * weight c e ∧
    ∀ j, (row c e).x = (row c j).x → (row c e).y = (row c j).y → e = j := by
  decide +kernel

private theorem table_closed : ∀ (c : GroupId) (i j k : Cell c),
    (row c i).x + (row c j).y + (row c k).z = 4 →
    ∃ l : Cell c, (row c l).x = (row c i).x ∧ (row c l).y = (row c j).y ∧
      (row c l).z = (row c k).z := by
  decide +kernel

-- Each side contributes the product of its marginal counts, raised to those counts.
-- The largest product gives the fewest words, here on the output side.
private theorem masses :
    0 < baseMass ∧ baseMass ≤ maxMass ∧ board weight (marginal row weight Entry.x) ≤ maxMass ∧
      board weight (marginal row weight Entry.y) ≤ maxMass ∧
      totalMass * side ^ 2 = maxMass * 7 ^ 2940 := by
  decide +kernel

private abbrev Word (n : ℕ) := LaserMethod.Word weight n

-- Every valid combination of three marginal words has the same product of weights.
private theorem score_cross {n : ℕ} (π σ τ : Deck n) (f : Word n)
    (hx : ∀ i, (row i.1 (f i)).x = (dealt π i).x)
    (hy : ∀ i, (row i.1 (f i)).y = (dealt σ i).y)
    (hz : ∀ i, (row i.1 (f i)).z = (dealt τ i).z) : score f = baseMass ^ n := by
  have hs : 0 < ∏ i : Places n, scale i.1 := prod_pos fun i _ => (table_facts i.1 i.2.1).2.2.1
  apply Nat.eq_of_mul_eq_mul_left hs
  have h (p : Word n) : (∏ i : Places n, scale i.1) * score p =
      (∏ i, fx i.1 (row i.1 (p i)).x) * (∏ i, fx i.1 (row i.1 (p i)).y) *
        (∏ i, fz i.1 (row i.1 (p i)).z) := by
    rw [score, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => (table_facts i.1 (p i)).2.2.2.2.1.symm
  rw [show baseMass ^ n = score (deal π) from (board_prod π weight).symm, h f, h (deal π)]
  simp only [hx, hy, hz, show ∀ p : Deck n, ∀ i, dealt p i = row i.1 (deal p i) from
    fun _ _ => rfl]
  have hY (p : Deck n) := board_prod p (fun c e => fx c (row c e).y)
  have hZ (p : Deck n) := board_prod p (fun c e => fz c (row c e).z)
  rw [hY σ, hY π, hZ τ, hZ π]

private abbrev Len (n : ℕ) := LaserMethod.Len weight n

private def triple {n : ℕ} (π σ τ : Deck n) : Tri (Len n) :=
  (readAt row (deal π) Entry.x, readAt row (deal σ) Entry.y, readAt row (deal τ) Entry.z)

private theorem compat_iff {n : ℕ} (π σ τ : Deck n) :
    Valid 4 (triple π σ τ) ↔ Compatible π σ τ := by
  constructor
  · intro h i
    simpa only [triple, read_eq, dealt, deal] using h (Fintype.equivFin _ i)
  · intro h j
    exact h ((Fintype.equivFin _).symm j)

private theorem self_valid {n : ℕ} (π : Deck n) : Valid 4 (triple π π π) :=
  (compat_iff _ _ _).mpr fun i => (table_facts i.1 (deal π i)).2.2.2.1

private def targets (n : ℕ) : Finset (Tri (Len n)) :=
  univ.image fun π : Deck n => triple π π π

open scoped Classical in
private def hull (n : ℕ) : Finset (Tri (Len n)) :=
  (univ.image fun p : Deck n × Deck n × Deck n => triple p.1 p.2.1 p.2.2).filter (Valid 4)

private theorem hull_spec {n : ℕ} {u : Tri (Len n)} :
    u ∈ hull n ↔ (∃ π σ τ : Deck n, triple π σ τ = u) ∧ Valid 4 u := by
  classical
  simp [hull]

private def degree (n : ℕ) := (3 * maxMass ^ n) / (baseMass ^ n)

open scoped Classical in
private theorem degree_bound {n : ℕ} (u : Tri (Len n)) (hu : u ∈ targets n) :
    #{v ∈ hull n | v ≠ u ∧ Shares u v} ≤ degree n := by
  classical
  obtain ⟨π, -, rfl⟩ := Finset.mem_image.mp hu
  have hH : ∀ u ∈ hull n, ∃ f : Word n, (readAt row f Entry.x, readAt row f Entry.y,
      readAt row f Entry.z) = u ∧ score f = baseMass ^ n := by
    intro u hu
    obtain ⟨⟨π, σ, τ, rfl⟩, hv⟩ := hull_spec.mp hu
    exact decoded table_closed score_cross π σ τ ((compat_iff _ _ _).mp hv)
  have hx := star_bound hH π Entry.x Prod.fst (fun _ => rfl)
  have hy := star_bound hH π Entry.y (fun v => v.2.1) (fun _ => rfl)
  have hz := star_bound hH π Entry.z (fun v => v.2.2) (fun _ => rfl)
  let A := {v ∈ hull n | v.1 = readAt row (deal π) Entry.x}
  let B := {v ∈ hull n | v.2.1 = readAt row (deal π) Entry.y}
  let C := {v ∈ hull n | v.2.2 = readAt row (deal π) Entry.z}
  have hsub : {v ∈ hull n | v ≠ triple π π π ∧ Shares (triple π π π) v} ⊆ A ∪ B ∪ C := by
    intro v hv
    obtain ⟨h, -, h'⟩ := mem_filter.mp hv
    rcases h' with h' | h' | h'
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h, h'.symm⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h, h'.symm⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨h, h'.symm⟩)
  apply (card_le_card hsub).trans
  apply (card_union_le (A ∪ B) C).trans
  apply (Nat.add_le_add_right (card_union_le A B) _).trans
  apply (Nat.le_div_iff_mul_le (pow_pos masses.1 n)).mpr
  rw [add_mul, add_mul]
  have ha : A.card * baseMass ^ n ≤ maxMass ^ n := hx.trans (Nat.pow_le_pow_left masses.2.2.1 _)
  have hb : B.card * baseMass ^ n ≤ maxMass ^ n := hy.trans (Nat.pow_le_pow_left masses.2.2.2.1 _)
  have hc : C.card * baseMass ^ n ≤ maxMass ^ n := hz
  omega

private theorem chosen (n : ℕ) :
    ∃ (t : ℕ) (P : Fin t → Deck n),
      (∀ i j k, Compatible (P i) (P j) (P k) → i = j ∧ j = k) ∧
      ((targets n).card : ℝ) ≤ 36 * ((degree n + 5 : ℕ) : ℝ) *
        Real.exp (4 * √(Real.log (4 * ((degree n + 5 : ℕ) : ℝ)))) * t := by
  classical
  have hsub : targets n ⊆ hull n := by
    intro u hu
    obtain ⟨π, -, rfl⟩ := mem_image.mp hu
    exact hull_spec.mpr ⟨⟨π, π, π, rfl⟩, self_valid π⟩
  have hclose : ∀ x ∈ hull n, ∀ y ∈ hull n, ∀ z ∈ hull n,
      Valid 4 (x.1, y.2.1, z.2.2) → (x.1, y.2.1, z.2.2) ∈ hull n := by
    intro x hx y hy z hz hv
    obtain ⟨p, _, _, rfl⟩ := (hull_spec.mp hx).1
    obtain ⟨_, q, _, rfl⟩ := (hull_spec.mp hy).1
    obtain ⟨_, _, r, rfl⟩ := (hull_spec.mp hz).1
    exact hull_spec.mpr ⟨⟨p, q, r, rfl⟩, hv⟩
  obtain ⟨D, hD, hm, hd⟩ := laser_matching_bound (hull n) (targets n) hsub
    (fun _ h => (hull_spec.mp h).2) hclose (degree n) degree_bound
  let e := D.equivFin.symm
  choose P _ hP using fun i : Fin D.card => Finset.mem_image.mp (hD (e i).property)
  refine ⟨D.card, P, ?_, hd⟩
  intro i j k h
  have hv := (compat_iff _ _ _).mpr h
  have hv' : Valid 4 ((e i).val.1, (e j).val.2.1, (e k).val.2.2) := by
    rw [← hP i, ← hP j, ← hP k]
    exact hv
  obtain ⟨h₁, h₂⟩ := hm _ (e i).property _ (e j).property _ (e k).property hv'
  exact ⟨e.injective (Subtype.ext h₁), e.injective (Subtype.ext h₂)⟩

/-! ### Quantitative count

We take the scale `n` to be `k²`. Then both the errors in the factorial estimates and
the logarithm of the loss in the progression-free set are bounded by constants times `k`.
-/

private theorem total_pos : ∀ c, 0 < total c := by decide +kernel

private theorem weight_pos (c : GroupId) (e : Cell c) : 0 < weight c e := (table_facts c e).1

private theorem upper_fact {w k : ℕ} (hw : 0 < w) (hw' : w ≤ 1470) (hk : 0 < k) :
    Real.log (w * k ^ 2).factorial ≤ (↑(k ^ 2 : ℕ) : ℝ) * (w * Real.log w) +
      (w : ℝ) * (↑(k ^ 2 : ℕ) * (Real.log (k ^ 2 : ℕ) - 1)) + 1474 * k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hw'' : (w : ℝ) ≤ 1470 := by exact_mod_cast hw'
  have h := Real.sum_log_le (show 1 ≤ ((↑(w * k ^ 2 : ℕ)) : ℝ) by
    exact_mod_cast (show 1 ≤ w * k ^ 2 by exact Nat.one_le_iff_ne_zero.mpr (by positivity)))
  rw [Nat.floor_natCast, Real.sum_log_eq_log_factorial, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)] at h
  simp only [Nat.cast_pow, Real.log_pow] at h ⊢
  push_cast at h ⊢
  linarith [Real.log_le_self (show 0 ≤ (k : ℝ) by positivity),
    Real.log_le_self (show 0 ≤ (w : ℝ) by positivity)]

private theorem log_facts {k : ℕ} (hk : 0 < k) :
    (↑(k ^ 2 : ℕ) : ℝ) * Real.log totalMass ≤ Real.log (targets (k ^ 2)).card +
      ↑(k ^ 2 : ℕ) * Real.log baseMass + 30954 * k := by
  classical
  have h : (∏ c, (total c * k ^ 2).factorial) ≤ (targets (k ^ 2)).card *
      ∏ c, ∏ e, (weight c e * k ^ 2).factorial :=
    target_card (fun c e => (table_facts c e).2.2.2.2.2) (k ^ 2)
  have hf : 0 < ∏ c, (total c * k ^ 2).factorial := prod_pos fun _ _ => Nat.factorial_pos _
  have hp := Nat.pos_of_mul_pos_right (hf.trans_le h)
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hf) (Nat.cast_le.mpr h)
  rw [Nat.cast_mul, Real.log_mul (by positivity)
    (by exact_mod_cast (prod_pos fun c _ => prod_pos fun e _ => Nat.factorial_pos
      (weight c e * k ^ 2)).ne')] at hlog
  simp only [Nat.cast_prod] at hlog
  rw [Real.log_prod (by intro c _; exact (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'),
    Real.log_prod (by intro c _; exact (prod_pos fun e _ =>
      Nat.cast_pos.mpr (Nat.factorial_pos _)).ne')] at hlog
  let n := k ^ 2
  let R : ℝ := n * (Real.log n - 1)
  have low : (n : ℝ) * Real.log totalMass + (∑ c, (total c : ℝ)) * R ≤
      ∑ c, Real.log (total c * k ^ 2).factorial := by
    rw [show Real.log totalMass = _ from log_total total_pos, mul_sum, sum_mul,
      ← sum_add_distrib]
    exact sum_le_sum fun c _ => le_log_factorial_mul (total_pos c) (pow_pos hk 2)
  have up : (∑ c, Real.log (∏ e, ((weight c e * k ^ 2).factorial : ℝ))) ≤
      (n : ℝ) * Real.log baseMass + (∑ c, (total c : ℝ)) * R + 30954 * k := by
    have hw : ∀ c e, weight c e ≤ 1470 := by decide +kernel
    have hnum : ∑ c, arity c = 21 := by decide +kernel
    have hm : 30954 * (k : ℝ) = ∑ c, ∑ _e : Cell c, 1474 * (k : ℝ) := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul, ← Nat.cast_sum,
        hnum]
      ring
    rw [hm, baseMass, log_board _ weight_pos, mul_sum, sum_mul, ← sum_add_distrib,
      ← sum_add_distrib]
    apply sum_le_sum
    intro c _
    rw [Real.log_prod (by intro e _; exact (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'),
      total, Nat.cast_sum, mul_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun e _ => upper_fact (weight_pos c e) (hw c e) hk
  change (n : ℝ) * Real.log totalMass ≤ _ + (n : ℝ) * Real.log baseMass + _
  linarith only [low, up, hlog]

private theorem targets_pos (n : ℕ) : 0 < (targets n).card :=
  Finset.card_pos.mpr ⟨_, mem_image.mpr ⟨fun _ => Equiv.refl _, mem_univ _, rfl⟩⟩

private theorem degree_log (n : ℕ) :
    Real.log (degree n + 5 : ℕ) + n * Real.log baseMass ≤ 8 + n * Real.log maxMass := by
  have hb := masses.1
  have hz := hb.trans_le masses.2.1
  have h : (degree n + 5) * baseMass ^ n ≤ 8 * maxMass ^ n := by
    rw [add_mul]
    have h₁ : degree n * baseMass ^ n ≤ 3 * maxMass ^ n := Nat.div_mul_le_self _ _
    have h₂ := Nat.pow_le_pow_left masses.2.1 n
    omega
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (show 0 < (degree n + 5) * baseMass ^ n by
    positivity)) (Nat.cast_le.mpr h)
  simp only [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity :
    (↑(degree n + 5 : ℕ) : ℝ) ≠ 0) (by positivity : (baseMass : ℝ) ^ n ≠ 0),
    Real.log_mul (by positivity : (↑(8 : ℕ) : ℝ) ≠ 0) (by positivity : (maxMass : ℝ) ^ n ≠ 0),
    Real.log_pow] at hlog
  refine hlog.trans (add_le_add_left ?_ _)
  exact (Real.log_le_self (by positivity)).trans (by norm_num)

private def loss : ℝ := 31000 + 4 * √(12 + Real.log maxMass)

private theorem behrend_log {k t : ℕ} (hk : 0 < k) (ht : 0 < t)
    (hd : ((targets (k ^ 2)).card : ℝ) ≤ 36 * ((degree (k ^ 2) + 5 : ℕ) : ℝ) *
      Real.exp (4 * √(Real.log (4 * ((degree (k ^ 2) + 5 : ℕ) : ℝ)))) * t) :
    (↑(k ^ 2 : ℕ) : ℝ) * Real.log totalMass ≤
      Real.log t + ↑(k ^ 2 : ℕ) * Real.log maxMass + loss * k := by
  let D : ℝ := ↑(degree (k ^ 2) + 5 : ℕ)
  have hD : 0 < D := by unfold D; positivity
  have hdeg := degree_log (k ^ 2)
  have hb : 0 ≤ Real.log baseMass := Real.log_nonneg (by exact_mod_cast masses.1)
  have hz : 0 ≤ Real.log maxMass := Real.log_nonneg (by exact_mod_cast masses.1.trans_le masses.2.1)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsq : √(Real.log (4 * D)) ≤ √(12 + Real.log maxMass) * k := by
    rw [← Real.sqrt_sq (show 0 ≤ (k : ℝ) by positivity), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [Real.log_mul (by positivity) hD.ne']
    change Real.log D + _ ≤ _ at hdeg
    rw [Nat.cast_pow] at hdeg
    nlinarith [Real.log_le_self (show (0 : ℝ) ≤ 4 by norm_num),
      mul_nonneg (sq_nonneg (k : ℝ)) hb]
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (targets_pos _)) hd
  change _ ≤ Real.log (36 * D * Real.exp (4 * √(Real.log (4 * D))) * t) at hlog
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp] at hlog
  change Real.log D + _ ≤ _ at hdeg
  unfold loss
  linarith only [log_facts hk, hlog, hdeg, hk', hsq,
    Real.log_le_self (show (0 : ℝ) ≤ 36 by norm_num)]

private theorem table_matching (δ : ℝ) (hδ : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ ∃ t : ℕ, 0 < t ∧ ∃ P : Fin t → Deck n,
      (∀ i j k, Compatible (P i) (P j) (P k) → i = j ∧ j = k) ∧ Efficient δ n t := by
  have hs : (1 : ℝ) < side := by exact_mod_cast (show 1 < side by decide +kernel)
  have hls := Real.log_pos hs
  have hpos : 0 < 2 * δ * Real.log side := by positivity
  obtain ⟨k, hk'⟩ := exists_nat_gt (loss / (2 * δ * Real.log side))
  have hk : 0 < k := by
    have hl : 0 < loss := by unfold loss; positivity
    exact_mod_cast (div_pos hl hpos).trans hk'
  obtain ⟨t, P, hm, hd⟩ := chosen (k ^ 2)
  have ht : 0 < t := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero] at hd
    exact (Nat.cast_pos.mpr (targets_pos _)).not_ge hd
  refine ⟨k ^ 2, pow_pos hk _, t, ht, P, hm, ?_⟩
  have hlog := behrend_log hk ht hd
  have hrate : loss * (k : ℝ) ≤ (↑(k ^ 2 : ℕ) : ℝ) * (2 * δ * Real.log side) := by
    rw [Nat.cast_pow, sq, mul_assoc]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left
      ((div_lt_iff₀ hpos).mp hk').le (by positivity))
  have hz := masses.1.trans_le masses.2.1
  have hm' := masses.2.2.2.2
  have ha : 0 < totalMass := Nat.pos_of_mul_pos_right (hm'.symm ▸
    (show 0 < maxMass * 7 ^ 2940 by positivity) : 0 < totalMass * side ^ 2)
  have he := congrArg (fun a : ℕ => Real.log a) hm'
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at he
  unfold Efficient
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_pow, Real.log_pow]
  have he' := congrArg (fun a : ℝ => (↑(k ^ 2 : ℕ) : ℝ) * a) he
  push_cast at he' hrate hlog ⊢
  linarith only [he', hrate, hlog]

/-! ### Wiring a pair of coordinates

Use ordinary reindexings and zeroing, so we can work with the support first. A pair of
coordinates from a block with one zero label gives an inner product: on each coordinate
the other two symbols are complementary (swap `0` and `6`, fix `1` through `5`). The
pairs with no zero label pass to the next step. There we split according to the labels
in the first coordinate, and take one matrix multiplication in each coordinate.
-/

/-- A pair consists of two digits from zero through six. -/
public abbrev Pair := Fin 7 × Fin 7

/-- Three pairs are linked if their digits are accepted in both positions. -/
public abbrev Linked (x y z : Pair) := Accept x.1 y.1 z.1 ∧ Accept x.2 y.2 z.2

private def coarse (x : Pair) := cwWeight x.1 + cwWeight x.2

private def label (c : GroupId) (x : Pair) := if c = 0 then coarse x else cwWeight x.1

private def offset (c : GroupId) := if c = 0 then 0 else 2

private def sx : GroupId → ℕ := ![0, 1, 1, 2]
private def sy : GroupId → ℕ := ![0, 1, 2, 1]
private def sz : GroupId → ℕ := ![0, 2, 1, 1]

private theorem linked_sum {x y z : Pair} (h : Linked x y z) (c : GroupId) :
    label c x + label c y + (label c z + offset c) = 4 := by
  have e : ∀ a b d, Accept a b d → cwWeight a + cwWeight b + cwWeight d = 2 := by decide +kernel
  have e₁ := e _ _ _ h.1
  have e₂ := e _ _ _ h.2
  by_cases hc : c = 0 <;> simp only [label, offset, hc, ite_true, ite_false, coarse] <;> omega

private def counterpart (v : Pair) : Pair := (cwReverse v.1, cwReverse v.2)

private def letter (i : ℕ) : Fin 7 := ⟨i % 5 + 1, by omega⟩

-- Enumerate the block of weight `b`. We only use indices in its range.
private def spell (b i : ℕ) : Pair := match b with
  | 0 => (0, 0)
  | 1 => if i < 5 then (0, letter i) else (letter i, 0)
  | 2 => if i < 25 then (letter (i / 5), letter i) else if i = 25 then (0, 6) else (6, 0)
  | 3 => if i < 5 then (6, letter i) else (letter i, 6)
  | _ => (6, 6)

-- A middle symbol carries the index shared with the other middle symbol.
private def piece (a b u v : ℕ) : Fin 7 :=
  if a = 0 then 0 else if a = 2 then 6 else if b = 1 then letter u else letter v

private def writeX (c : GroupId) (e : Entry) (m p : ℕ) : Pair :=
  if c = 0 then if e.x = 0 then (0, 0) else spell e.x (if e.y = 0 then m else p)
  else (piece e.x e.y p m, piece (sx c - e.x) (sy c - e.y) p m)

private def writeY (c : GroupId) (e : Entry) (p r : ℕ) : Pair :=
  if c = 0 then if e.x = 0 then spell e.y r else if e.y = 0 then (0, 0)
    else counterpart (spell e.x p)
  else (piece e.y (e.z - 2) r p, piece (sy c - e.y) (sz c - (e.z - 2)) r p)

private def writeZ (c : GroupId) (e : Entry) (r m : ℕ) : Pair :=
  if c = 0 then if e.x = 0 then counterpart (spell e.y r) else if e.y = 0 then
    counterpart (spell e.x m) else (0, 0)
  else (piece (e.z - 2) e.x m r, piece (sz c - (e.z - 2)) (sx c - e.x) m r)

private abbrev Located (c : GroupId) (v : Pair) (s b o : ℕ) :=
  (c ≠ 0 → coarse v = s) ∧ label c v + o = b

private theorem write_labels : ∀ c i, let e := row c i; e.stock = 0 →
    (∀ m : Fin e.m, ∀ p : Fin e.p, Located c (writeX c e m p) (sx c) e.x 0) ∧
    (∀ p : Fin e.p, ∀ r : Fin e.r, Located c (writeY c e p r) (sy c) e.y 0) ∧
    (∀ r : Fin e.r, ∀ m : Fin e.m, Located c (writeZ c e r m) (sz c) e.z (offset c)) := by
  decide +kernel

private theorem write_links : ∀ c i, let e := row c i; e.stock = 0 →
    ∀ m m' : Fin e.m, ∀ p p' : Fin e.p, ∀ r r' : Fin e.r,
      Linked (writeX c e m p) (writeY c e p' r) (writeZ c e r' m') ↔
        m = m' ∧ p = p' ∧ r = r' := by
  decide +kernel

private def inventory : GroupId → ℕ := ![0, 378, 140, 140]

private theorem stock_labels : ∀ c i, let e := row c i; e.stock ≠ 0 →
    c = 0 ∧ e.x = sx e.stock ∧ e.y = sy e.stock ∧ e.z = sz e.stock ∧
    e.m = 1 ∧ e.p = 1 ∧ e.r = 1 ∧ weight c i = inventory e.stock := by
  decide +kernel

private theorem stock_full : ∀ c : GroupId, c ≠ 0 → ∃ i : Cell 0, (row 0 i).stock = c := by
  decide +kernel

private abbrev Stock (n : ℕ) := (c : GroupId) → Fin (inventory c * n) → Pair

private def Sized {n : ℕ} (s : Stock n) (b : GroupId → ℕ) :=
  ∀ c j, coarse (s c j) = b c

private def Together {n : ℕ} (s t u : Stock n) := ∀ c j, Linked (s c j) (t c j) (u c j)

private theorem nonzero_stock {n : ℕ} {c : GroupId} (j : Fin (inventory c * n)) : c ≠ 0 :=
  fun h => by simpa [h, inventory] using j.pos

private def cardAt {n : ℕ} (i : Places n) := row i.1 i.2.1

private abbrev Index (n : ℕ) (a : Lab) := (i : Places n) → Fin (a (cardAt i))

private def readStock {n : ℕ} (s : Stock n) (i : Places n) : Pair :=
  if h : (cardAt i).stock ≠ 0 then
    s (cardAt i).stock ⟨i.2.2.val, by
      have he := (stock_labels i.1 i.2.1 h).2.2.2.2.2.2.2
      change _ < inventory (row i.1 i.2.1).stock * n
      rw [← he]
      exact i.2.2.isLt⟩
  else (0, 0)

private theorem readStock_size {n : ℕ} {s : Stock n} {b : GroupId → ℕ} (hs : Sized s b)
    (i : Places n) (h : (cardAt i).stock ≠ 0) :
    coarse (readStock s i) = b (cardAt i).stock := by
  unfold readStock
  rw [dite_eq_left h]
  apply hs

private theorem readStock_links {n : ℕ} (s t u : Stock n) :
    (∀ i : Places n, (cardAt i).stock ≠ 0 → Linked (readStock s i) (readStock t i)
      (readStock u i)) ↔ Together s t u := by
  constructor
  · intro h c j
    obtain ⟨e, he⟩ := stock_full c (nonzero_stock j)
    have hc : (row 0 e).stock ≠ 0 := he.symm ▸ nonzero_stock j
    have hw : weight 0 e = inventory c := (stock_labels 0 e hc).2.2.2.2.2.2.2.trans
      (congrArg inventory he)
    let i : Places n := ⟨0, e, ⟨j.val, by rw [hw]; exact j.isLt⟩⟩
    have hh (x : Stock n) : readStock x i = x c j := by
      unfold readStock
      rw [dite_eq_left (show (cardAt i).stock ≠ 0 from hc)]
      have eq : (cardAt i).stock = c := he
      have aux {a b : GroupId} (hab : a = b) (r : Fin (inventory a * n))
          (v : Fin (inventory b * n)) (hr : r.val = v.val) : x a r = x b v := by
        subst b
        rw [Fin.ext hr]
      exact aux eq _ _ rfl
    simpa only [hh] using h i hc
  · intro h i hi
    unfold readStock
    rw [dite_eq_left hi, dite_eq_left hi, dite_eq_left hi]
    apply h

private def emit {n : ℕ} {a b : Lab} (f : GroupId → Entry → ℕ → ℕ → Pair)
    (s : Stock n) (v : Index n a) (w : Index n b) (i : Places n) : Pair :=
  if (cardAt i).stock = 0 then f i.1 (cardAt i) (v i) (w i) else readStock s i

private theorem emitted_labels {n : ℕ} {s t u : Stock n} (hs : Sized s sx) (ht : Sized t sy)
    (hu : Sized u sz) (m m' : Index n Entry.m) (p p' : Index n Entry.p) (r r' : Index n Entry.r)
    (i : Places n) :
    Located i.1 (emit writeX s m p i) (sx i.1) (cardAt i).x 0 ∧
    Located i.1 (emit writeY t p' r i) (sy i.1) (cardAt i).y 0 ∧
    Located i.1 (emit writeZ u r' m' i) (sz i.1) (cardAt i).z (offset i.1) := by
  unfold emit
  split_ifs with h
  · obtain ⟨hx, hy, hz⟩ := write_labels i.1 i.2.1 h
    exact ⟨hx _ _, hy _ _, hz _ _⟩
  · obtain ⟨hc, hx, hy, hz, -⟩ := stock_labels i.1 i.2.1 h
    simp only [Located, label, offset, hc, ite_true, add_zero, readStock_size hs i h,
      readStock_size ht i h, readStock_size hu i h, cardAt, hx, hy, hz, ne_eq, not_true_eq_false,
      false_implies, true_and]

private theorem emitted_links {n : ℕ} (s t u : Stock n)
    (m m' : Index n Entry.m) (p p' : Index n Entry.p) (r r' : Index n Entry.r) :
    (∀ i, Linked (emit writeX s m p i) (emit writeY t p' r i) (emit writeZ u r' m' i)) ↔
      m = m' ∧ p = p' ∧ r = r' ∧ Together s t u := by
  have hlocal (i : Places n) :
      Linked (emit writeX s m p i) (emit writeY t p' r i) (emit writeZ u r' m' i) ↔
      m i = m' i ∧ p i = p' i ∧ r i = r' i ∧
        ((cardAt i).stock ≠ 0 → Linked (readStock s i) (readStock t i) (readStock u i)) := by
    unfold emit
    split_ifs with h
    · rw [show Linked (writeX i.1 (cardAt i) (m i) (p i)) (writeY i.1 (cardAt i) (p' i) (r i))
        (writeZ i.1 (cardAt i) (r' i) (m' i)) ↔ _ from
          write_links i.1 i.2.1 h (m i) (m' i) (p i) (p' i) (r i) (r' i)]
      simp [h]
      rfl
    · obtain ⟨_, _, _, _, hm, hp, hr, _⟩ := stock_labels i.1 i.2.1 h
      have eq {a : Lab} (ha : a (cardAt i) = 1) (v w : Index n a) : v i = w i :=
        Fin.ext (by have hv := (v i).isLt; have hw := (w i).isLt; omega)
      simp only [eq (a := Entry.m) hm m m', eq (a := Entry.p) hp p p', eq (a := Entry.r) hr r r',
        true_and]
      exact ⟨fun hv _ => hv, fun hv => hv h⟩
  rw [← readStock_links]
  simp only [hlocal, forall_and, ← funext_iff]

private abbrev Free (n : ℕ) := Slots n 0 → Pair

private def slotStock {n : ℕ} (c : GroupId) (j : Fin (inventory c * n)) : Slots n c :=
  let h : ∀ b : GroupId, b ≠ 0 → total b = inventory b := by decide +kernel
  Fintype.equivFinOfCardEq (α := Slots n c) (by
    rw [← h c (nonzero_stock j)]
    simp [Slots, total, sum_mul]) |>.symm <| j

private theorem slotStock_onto {n : ℕ} (c : GroupId) (hc : c ≠ 0) (a : Slots n c) :
    ∃ j : Fin (inventory c * n), slotStock c j = a := by
  have h : ∀ b : GroupId, b ≠ 0 → total b = inventory b := by decide +kernel
  let e : Slots n c ≃ Fin (inventory c * n) := Fintype.equivFinOfCardEq (by
    rw [← h c hc]
    simp [Slots, total, sum_mul])
  exact ⟨e a, e.symm_apply_apply _⟩

private def separate {n : ℕ} (v : Places n → Pair) : Stock n × Free n :=
  (fun c j => v ⟨c, slotStock c j⟩, fun j => v ⟨0, j⟩)

private theorem split_links {n : ℕ} (v w z : Places n → Pair) :
    (Together (separate v).1 (separate w).1 (separate z).1 ∧
      ∀ j, Linked ((separate v).2 j) ((separate w).2 j) ((separate z).2 j)) ↔
    ∀ i, Linked (v i) (w i) (z i) := by
  constructor
  · rintro ⟨h₁, h₂⟩ ⟨c, a⟩
    by_cases hc : c = 0
    · subst c
      exact h₂ _
    obtain ⟨j, rfl⟩ := slotStock_onto c hc a
    exact h₁ c j
  exact fun h => ⟨fun c j => h ⟨c, slotStock c j⟩, fun j => h ⟨0, j⟩⟩

private def shuffle {n : ℕ} (π : Deck n) : Equiv.Perm (Places n) := Equiv.sigmaCongrRight π

private def wire {n : ℕ} {a b : Lab} (f : GroupId → Entry → ℕ → ℕ → Pair)
    (π : Deck n) (s : Stock n) (v : Index n a) (w : Index n b) : Stock n × Free n :=
  separate fun i => emit f s v w (shuffle π i)

private theorem one_step {n t : ℕ} (P : Fin t → Deck n)
    (hm : ∀ i j k, Compatible (P i) (P j) (P k) → i = j ∧ j = k)
    (i j k : Fin t) {a b c : Stock n} (ha : Sized a sx) (hb : Sized b sy) (hc : Sized c sz)
    (m m' : Index n Entry.m) (p p' : Index n Entry.p) (r r' : Index n Entry.r) :
    let x := wire writeX (P i) a m p
    let y := wire writeY (P j) b p' r
    let z := wire writeZ (P k) c r' m'
    Sized x.1 sx ∧ Sized y.1 sy ∧ Sized z.1 sz ∧
    ((Together x.1 y.1 z.1 ∧ ∀ l, Linked (x.2 l) (y.2 l) (z.2 l)) ↔
      i = j ∧ j = k ∧ m = m' ∧ p = p' ∧ r = r' ∧ Together a b c) := by
  let x := fun l => emit writeX a m p (shuffle (P i) l)
  let y := fun l => emit writeY b p' r (shuffle (P j) l)
  let z := fun l => emit writeZ c r' m' (shuffle (P k) l)
  have hl := emitted_labels ha hb hc m m' p p' r r'
  refine ⟨fun g v => (hl (shuffle (P i) ⟨g, slotStock g v⟩)).1.1 (nonzero_stock v),
    fun g v => (hl (shuffle (P j) ⟨g, slotStock g v⟩)).2.1.1 (nonzero_stock v),
    fun g v => (hl (shuffle (P k) ⟨g, slotStock g v⟩)).2.2.1 (nonzero_stock v), ?_⟩
  refine (split_links x y z).trans ?_
  have same : (∀ l, Linked (x l) (y l) (z l)) → i = j ∧ j = k := by
    intro h
    apply hm
    intro l
    have ex : label l.1 (x l) = (dealt (P i) l).x := (hl (shuffle (P i) l)).1.2
    have ey : label l.1 (y l) = (dealt (P j) l).y := (hl (shuffle (P j) l)).2.1.2
    have ez : label l.1 (z l) + offset l.1 = (dealt (P k) l).z := (hl (shuffle (P k) l)).2.2.2
    rw [← ex, ← ey, ← ez]
    exact linked_sum (h l) _
  by_cases hs : i = j ∧ j = k
  · obtain ⟨rfl, rfl⟩ := hs
    simp only [x, y, z, true_and]
    exact (Equiv.forall_congr_right (shuffle (P i)) (q := fun l =>
      Linked (emit writeX a m p l) (emit writeY b p' r l) (emit writeZ c r' m' l))).trans
      (emitted_links a b c m m' p p' r r')
  · exact iff_of_false (fun h => hs (same h)) (fun h => hs ⟨h.1, h.2.1⟩)

/-! ### Iterate the wiring, reusing the stock

At step zero, put one supported triple in every stock block. Each further step takes
the wires for the previous stock as its stock outputs. It needs just one new group
of free pairs. The result has `d` independent copy indices and three `d`-tuples of
matrix indices, and still uses only the original number of stock pairs.
-/

private def seedX : GroupId → Pair := ![(0, 0), (1, 0), (1, 0), (1, 1)]
private def seedY : GroupId → Pair := ![(0, 0), (0, 1), (1, 1), (1, 0)]
private def seedZ : GroupId → Pair := ![(0, 0), (1, 1), (0, 1), (0, 1)]

private theorem seeds : ∀ c : GroupId, c ≠ 0 → coarse (seedX c) = sx c ∧
    coarse (seedY c) = sy c ∧ coarse (seedZ c) = sz c ∧ Linked (seedX c) (seedY c) (seedZ c) := by
  decide +kernel

private abbrev Input (n d : ℕ) := Stock n × (Fin d → Free n)

private def Connected {n d : ℕ} (x y z : Input n d) :=
  Together x.1 y.1 z.1 ∧ ∀ l j, Linked (x.2 l j) (y.2 l j) (z.2 l j)

private def iterateWire {n t : ℕ} {a b : Lab} (P : Fin t → Deck n)
    (f : GroupId → Entry → ℕ → ℕ → Pair) (init : GroupId → Pair) :
    (d : ℕ) → (Fin d → Fin t) → (Fin d → Index n a) → (Fin d → Index n b) → Input n d
  | 0, _, _, _ => (fun c _ => init c, fun j => Fin.elim0 j)
  | d + 1, i, v, w =>
    let tail := iterateWire P f init d (Fin.tail i) (Fin.tail v) (Fin.tail w)
    let next := wire f (P (i 0)) tail.1 (v 0) (w 0)
    (next.1, Fin.cons next.2 tail.2)

private theorem iterated {n t : ℕ} (P : Fin t → Deck n)
    (hm : ∀ i j k, Compatible (P i) (P j) (P k) → i = j ∧ j = k) (d : ℕ)
    (i j k : Fin d → Fin t) (m m' : Fin d → Index n Entry.m) (p p' : Fin d → Index n Entry.p)
    (r r' : Fin d → Index n Entry.r) :
    let x := iterateWire P writeX seedX d i m p
    let y := iterateWire P writeY seedY d j p' r
    let z := iterateWire P writeZ seedZ d k r' m'
    Sized x.1 sx ∧ Sized y.1 sy ∧ Sized z.1 sz ∧
    (Connected x y z ↔ i = j ∧ j = k ∧ m = m' ∧ p = p' ∧ r = r') := by
  induction d with
  | zero =>
    refine ⟨fun c v => (seeds c (nonzero_stock v)).1,
      fun c v => (seeds c (nonzero_stock v)).2.1, fun c v => (seeds c (nonzero_stock v)).2.2.1,
      fun _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
        Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ => ⟨fun c v => (seeds c (nonzero_stock v)).2.2.2, fun l => Fin.elim0 l⟩⟩
  | succ d ih =>
    obtain ⟨ha, hb, hc, htail⟩ := ih (Fin.tail i) (Fin.tail j) (Fin.tail k) (Fin.tail m)
      (Fin.tail m') (Fin.tail p) (Fin.tail p') (Fin.tail r) (Fin.tail r')
    obtain ⟨hx, hy, hz, he⟩ := one_step P hm (i 0) (j 0) (k 0) ha hb hc (m 0) (m' 0)
      (p 0) (p' 0) (r 0) (r' 0)
    refine ⟨hx, hy, hz, ?_⟩
    simp only [Connected, iterateWire, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    have head_tail {A : Type} (v w : Fin (d + 1) → A) :
        v = w ↔ v 0 = w 0 ∧ Fin.tail v = Fin.tail w :=
      (Fin.consEquiv fun _ => A).symm.injective.eq_iff.symm.trans Prod.ext_iff
    rw [← and_assoc, he, head_tail i j, head_tail j k, head_tail m m', head_tail p p',
      head_tail r r']
    unfold Connected at htail
    tauto

private abbrev Component (n d : ℕ) :=
  (Σ c : GroupId, Fin (inventory c * n)) ⊕ (Fin d × Slots n 0)

private def address (n d : ℕ) : Fin (inputLength n d) ≃ Component n d × Bool :=
  (Fintype.equivFinOfCardEq (by
    have hi : ∑ c, inventory c = 658 := by decide +kernel
    have ht : total 0 = 1470 := by decide +kernel
    have hs : Fintype.card (Slots n 0) = total 0 * n := by simp [Slots, total, sum_mul]
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_sigma, Fintype.card_fin, hs]
    simp only [Fintype.card_fin, ← sum_mul, hi, ht, inputLength]
    ring)).symm

private def readPair {n d : ℕ} (x : Input n d) : Component n d → Pair
  | .inl j => x.1 j.1 j.2
  | .inr j => x.2 j.1 j.2

private def flatten {n d : ℕ} (x : Input n d) (l : Fin (inputLength n d)) : Fin 7 :=
  let j := address n d l
  if j.2 then (readPair x j.1).2 else (readPair x j.1).1

private theorem all_accept {n d : ℕ} (x y z : Input n d) :
    (∀ l, Accept (flatten x l) (flatten y l) (flatten z l)) ↔ Connected x y z := by
  let test (j : Component n d × Bool) (w : Input n d) :=
    if j.2 then (readPair w j.1).2 else (readPair w j.1).1
  refine (Equiv.forall_congr_right (address n d)
    (q := fun j => Accept (test j x) (test j y) (test j z))).trans ?_
  constructor
  · intro h
    exact ⟨fun c i => ⟨h (.inl ⟨c, i⟩, false), h (.inl ⟨c, i⟩, true)⟩,
      fun l i => ⟨h (.inr (l, i), false), h (.inr (l, i), true)⟩⟩
  · rintro ⟨h₁, h₂⟩ ⟨⟨c, i⟩ | ⟨l, i⟩, b⟩
    · cases b
      · exact (h₁ c i).1
      · exact (h₁ c i).2
    · cases b
      · exact (h₂ l i).1
      · exact (h₂ l i).2

private theorem dimensions :
    board weight (fun c e => (row c e).m) = side ∧
      board weight (fun c e => (row c e).p) = innerSize ∧
      board weight (fun c e => (row c e).r) = side := by decide +kernel

private def coordinate (n d : ℕ) (a : Lab) {b : ℕ}
    (h : board weight (fun c e => a (row c e)) = b) : Fin (b ^ (n * d)) ≃ (Fin d → Index n a) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    congr 1
    rw [Fintype.card_pi, ← h, ← board_prod (fun c => Equiv.refl (Slots n c))]
    exact prod_congr rfl fun i _ => Fintype.card_fin (a (cardAt i)))).symm

private theorem deck_restriction {F : Type u} [Field F] {n t : ℕ} (P : Fin t → Deck n)
    (hm : ∀ i j k, Compatible (P i) (P j) (P k) → i = j ∧ j = k) (d : ℕ) :
    Restricts (cwPow F 5 (by decide) (inputLength n d))
      (copies F (t ^ d) (side ^ (n * d)) (innerSize ^ (n * d)) (side ^ (n * d))) := by
  classical
  let e : Fin (t ^ d) ≃ (Fin d → Fin t) := (Fintype.equivFinOfCardEq (by simp)).symm
  let M := coordinate n d Entry.m dimensions.1
  let B := coordinate n d Entry.p dimensions.2.1
  let R := coordinate n d Entry.r dimensions.2.2
  refine ⟨fun a => flatten (iterateWire P writeX seedX d (e a.1) (M a.2.1) (B a.2.2)),
    fun b => flatten (iterateWire P writeY seedY d (e b.1) (B b.2.1) (R b.2.2)),
    fun c => flatten (iterateWire P writeZ seedZ d (e c.1) (R c.2.1) (M c.2.2)), ?_⟩
  rintro ⟨i, m, p⟩ ⟨j, p', r⟩ ⟨k, r', m'⟩
  simp only [cwPow_five, all_accept, copies, matrixMultiplicationTensor]
  have h := (iterated P hm d (e i) (e j) (e k) (M m) (M m') (B p) (B p') (R r) (R r')).2.2.2
  simp only [EmbeddingLike.apply_eq_iff_eq] at h
  rw [← ite_and]
  exact if_congr (by rw [h]; tauto) rfl rfl

private theorem side_gt : 1 < side := by decide +kernel

private theorem inner_power : side ^ 11 ≤ innerSize ^ 35 := by decide +kernel

private theorem aspect_le : (side : ℝ) ^ ((31389 : ℝ) / 100000) ≤ innerSize := by
  have hs : (1 : ℝ) < side := by exact_mod_cast side_gt
  have hi : (side : ℝ) ^ (11 : ℕ) ≤ (innerSize : ℝ) ^ (35 : ℕ) := by exact_mod_cast inner_power
  apply le_of_pow_le_pow_left₀ (n := 35) (by decide) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity)]
  refine le_trans ?_ hi
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hs.le (by norm_num)

-- The initial stock and the interpolation factor are negligible after repeated use.
private theorem stock_cost {A : ℝ} (hA : 1 < A) (n : ℕ) :
    ∃ d : ℕ, 0 < d ∧ 2 ≤ A ^ d ∧
      ((7 * inputLength n d + 1 : ℕ) : ℝ) * (7 : ℝ) ^ (1316 * n : ℕ) ≤ A ^ d := by
  let C : ℝ := (7 * (1316 * n + 2940 * n) + 1) * (7 : ℝ) ^ (1316 * n : ℕ)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hA
  have ht' := tendsto_pow_atTop_atTop_of_one_lt hA
  obtain ⟨d, hd, h₂, h₃⟩ := ((eventually_gt_atTop 0).and
    ((ht'.eventually (eventually_ge_atTop 2)).and
    ((ht.const_mul C).eventually (gt_mem_nhds (show C * 0 < 1 by simp))))).exists
  refine ⟨d, hd, h₂, ?_⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hCd : C * d ≤ A ^ d := by
    rw [pow_one, ← mul_div_assoc, div_lt_one (by positivity)] at h₃
    exact h₃.le
  refine le_trans ?_ hCd
  unfold C inputLength
  push_cast
  rw [mul_right_comm _ ((7 : ℝ) ^ (1316 * n : ℕ))]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith

private theorem repeat_size (ε : ℝ) (hε : 0 < ε) {n t : ℕ} (hn : 0 < n)
    (he : Efficient (ε / 2) n t) :
    ∃ d : ℕ, 0 < d ∧ (2 : ℝ) ≤ ((side ^ (n * d) * side ^ (n * d) : ℕ) : ℝ) ^ ε ∧
      ((side ^ (n * d) : ℕ) : ℝ) ^ ((31389 : ℝ) / 100000) ≤ ↑(innerSize ^ (n * d) : ℕ) ∧
      (((7 * inputLength n d + 1) * (5 + 2) ^ inputLength n d : ℕ) : ℝ) ≤
        ((t ^ d : ℕ) : ℝ) * ((side ^ (n * d) * side ^ (n * d) : ℕ) : ℝ) ^ (1 + ε) := by
  set X : ℝ := (side : ℝ) ^ (2 * n : ℕ) with hX
  have hs : (1 : ℝ) < side := by exact_mod_cast side_gt
  have hx : 1 < X := one_lt_pow₀ hs (by omega)
  have hx0 : 0 < X := by linarith
  have hA : 1 < X ^ (ε / 2) := Real.one_lt_rpow hx (by positivity)
  obtain ⟨d, hd, h₂, h₃⟩ := stock_cost hA n
  have hmul : ((side ^ (n * d) * side ^ (n * d) : ℕ) : ℝ) = X ^ d := by
    push_cast
    rw [hX, ← pow_mul, ← pow_add, show n * d + n * d = 2 * n * d by ring]
  refine ⟨d, hd, ?_, ?_, ?_⟩
  · rw [hmul, ← Real.rpow_natCast_mul hx0.le, mul_comm, Real.rpow_mul_natCast hx0.le]
    exact h₂.trans (pow_le_pow_left₀ (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)) _)
  · push_cast
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm (↑(n * d) : ℝ),
      Real.rpow_mul_natCast (by positivity)]
    exact pow_le_pow_left₀ (by positivity) aspect_le _
  · change (7 : ℝ) ^ (2940 * n : ℕ) ≤ t * X ^ (1 + ε / 2) at he
    rw [hmul, Nat.cast_mul, Nat.cast_pow, show ((↑(5 + 2 : ℕ)) : ℝ) = 7 by norm_num,
      show inputLength n d = 1316 * n + 2940 * n * d by unfold inputLength; ring,
      pow_add, pow_mul _ (2940 * n) d, ← mul_assoc]
    have hh : (7 * (1316 * n + 2940 * n * d) + 1 : ℕ) = 7 * inputLength n d + 1 := by
      unfold inputLength
      ring
    rw [hh]
    refine (mul_le_mul h₃ (pow_le_pow_left₀ (by positivity) he d) (by positivity)
      (by positivity)).trans ?_
    rw [← mul_pow, ← Real.rpow_natCast_mul hx0.le, mul_comm (↑d : ℝ),
      Real.rpow_mul_natCast hx0.le, Nat.cast_pow, ← mul_pow, mul_left_comm,
      ← Real.rpow_add hx0, show ε / 2 + (1 + ε / 2) = 1 + ε by ring]

private theorem cw_laser {F : Type u} [Field F] (ε : ℝ) (hε : 0 < ε) :
    ∃ q N m p t : ℕ, ∃ hq : 0 < q, 0 < t ∧ (2 : ℝ) ≤ ((m * m : ℕ) : ℝ) ^ ε ∧
      (m : ℝ) ^ ((31389 : ℝ) / 100000) ≤ p ∧
      (((7 * N + 1) * (q + 2) ^ N : ℕ) : ℝ) ≤ t * ((m * m : ℕ) : ℝ) ^ (1 + ε) ∧
      Restricts (cwPow F q hq N) (copies F t m p m) := by
  obtain ⟨n, hn, t, ht, P, hm, hsize⟩ := table_matching (ε / 2) (by positivity)
  obtain ⟨d, -, h₂, h₃, h₄⟩ := repeat_size ε hε hn hsize
  exact ⟨5, inputLength n d, side ^ (n * d), innerSize ^ (n * d), t ^ d,
    by decide, pow_pos ht _, h₂, h₃, h₄, deck_restriction P hm d⟩

private theorem admissible {F : Type u} [Field F] [Infinite F] :
    HasRectangularCircuitExponent F ((31389 : ℝ) / 100000) 2 :=
  hasRectangularCircuitExponent_of_restricts (by norm_num) cw_laser

-- Other proofs use these names from this namespace; they now live in the shared module.
export LaserMethod (cwPow cw_power_decomposition Seq Tri Valid Seed hX hY valid_sum
  count_kept_hash count_conflict Accept cw_digit)

end LeGallUrrutia

/-- **Le Gall–Urrutia bound on the dual exponent.** For every field $F$, the dual matrix
multiplication exponent $\alpha(F)$ of the arithmetic-circuit model satisfies
$\alpha(F) \ge 0.31389$.

Source: C15b/LGU2018 Section 1.2, the fourth-power lower bound is weak. -/
public theorem leGallUrrutia2018Lower :
    ∀ (F : Type u) [Field F], ENNReal.ofReal ((31389 : ℝ) / 100000) ≤ dualCircuitExponent F := by
  intro F _
  have h : HasRectangularCircuitExponent F ((31389 : ℝ) / 100000) 2 :=
    circuit_admissible_of_common_field F (LeGallUrrutia.admissible (F := AlgebraicClosure F))
  apply le_dualCircuitExponent F (by norm_num)
  refine le_antisymm ?_ (two_le_rectangularCircuitExponent F _)
  simpa using rectangularCircuitExponent_le_of_admissible F h

end

end Cslib.Complexity.Algebraic.DualMatrixMultiplicationBoundsWanted
