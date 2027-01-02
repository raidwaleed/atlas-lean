/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.EwensFreezeMerge
public import MathlibExt.Probability.MarkovChain.StrongLumpability
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.HittingTime

/-!
# The seed-bank coalescent

The active subset of a marked partition specifies the blocks eligible to merge. Here a
frozen block is dormant rather than permanently frozen: it can become active again.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Domains.Biology.PopulationGenetics.Coalescent.ActiveDormant

open EwensFreezeMerge

variable {k : ℕ} {c K : ℝ}

/-- The numbers of active and dormant blocks in a marked partition. -/
def counts (s : State k) : ℕ × ℕ := (#s.active, #(frozen k s))

/-- Reactivate one dormant block without changing the partition or the other marks. -/
def wake (s : State k) (B : frozen k s) : State k where
  partition := s.partition
  active := insert B.val s.active
  active_subset := insert_subset (mem_sdiff.mp B.property).1 s.active_subset

/-- **Seed-bank generator.** On partitions of $k$ labels with a subset of blocks marked
active, each unordered active pair merges into one active block at rate $1$, each active
block goes dormant at rate $c$, and each dormant block wakes at rate $cK$. No other
changes occur. For $c,K>0$ the relative seed-bank size is $1/K$. The diagonal is the
negative total exit rate, including for $k=1$, when only a change of mark is possible.

Source: [J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, *A new coalescent
for seed-bank models* (§3, Definition 3.1 and Remark 3.3)][blath2016new] (not read; unverified).
The extension to $k=1$ is derived here. -/
def generator (k : ℕ) (c K : ℝ) : Matrix (State k) (State k) ℝ :=
  Matrix.of fun s t =>
    (if t ∈ univ.image (fun p => applyEvent k s (.inr p)) then 1 else 0) +
    (if t ∈ univ.image (fun B => applyEvent k s (.inl B)) then c else 0) +
    (if t ∈ univ.image (wake s) then c * K else 0) -
    (if s = t then (#s.active).choose 2 + c * #s.active + c * K * #(frozen k s) else 0)

private lemma counts_merge (s : State k) (p : s.active.powersetCard 2) :
    counts (applyEvent k s (.inr p)) = ((counts s).1 - 1, (counts s).2) := by
  refine Prod.ext ?_ ?_
  · have h := applyEvent_active_card k s (.inr p)
    change #(applyEvent k s (.inr p)).active = #s.active - 1
    omega
  · simp only [counts, applyEvent, merge_frozen]

private lemma counts_freeze (s : State k) (B : s.active) :
    counts (applyEvent k s (.inl B)) = ((counts s).1 - 1, (counts s).2 + 1) := by
  have hB : B.val ∉ frozen k s := fun h => (mem_sdiff.mp h).2 B.property
  refine Prod.ext (card_erase_of_mem B.property) ?_
  simp only [counts, applyEvent, freeze_frozen, card_insert_of_notMem hB]

private lemma counts_wake (s : State k) (B : frozen k s) :
    counts (wake s B) = ((counts s).1 + 1, (counts s).2 - 1) := by
  refine Prod.ext (card_insert_of_notMem (mem_sdiff.mp B.property).2) ?_
  change #(s.partition.parts \ insert B.val s.active) = #(frozen k s) - 1
  rw [sdiff_insert]
  exact card_erase_of_mem B.property

private lemma wake_injective (s : State k) : Function.Injective (wake s) := by
  intro B C h
  exact Subtype.ext ((insert_inj (mem_sdiff.mp B.property).2).mp (congrArg State.active h))

-- Summing over the image counts distinct successors, not a list of possibly repeated events.
private lemma sum_successors {E : Type} [Fintype E] (g : E → State k)
    (hg : Function.Injective g) (a : ℕ × ℕ) (ha : ∀ e, counts (g e) = a)
    (r : ℝ) (f : ℕ × ℕ → ℝ) :
    ∑ t, (if t ∈ univ.image g then r else 0) * f (counts t) =
      r * Fintype.card E * f a := by
  simp only [ite_mul, zero_mul, sum_ite_mem, univ_inter, sum_image hg.injOn, ha, sum_const,
    card_univ, nsmul_eq_mul]
  ring

-- Applying the marked generator to a function of the counts gives the three count jumps.
private lemma generator_counts (s : State k) (f : ℕ × ℕ → ℝ) :
    (generator k c K *ᵥ fun t => f (counts t)) s =
      let n := (counts s).1
      let m := (counts s).2
      (n.choose 2 : ℝ) * (f (n - 1, m) - f (n, m)) +
      c * n * (f (n - 1, m + 1) - f (n, m)) + c * K * m * (f (n + 1, m - 1) - f (n, m)) := by
  simp only [mulVec_apply_eq_sum, generator, of_apply, sub_mul, add_mul, sum_sub_distrib,
    sum_add_distrib]
  rw [sum_successors (fun p => applyEvent k s (.inr p))
      ((applyEvent_injective k s).comp Sum.inr_injective) _ (counts_merge s) 1 f,
    sum_successors (fun B => applyEvent k s (.inl B))
      ((applyEvent_injective k s).comp Sum.inl_injective) _ (counts_freeze s) c f,
    sum_successors (wake s) (wake_injective s) _ (counts_wake s) (c * K) f]
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte, counts, Fintype.card_coe,
    card_powersetCard]
  ring

/-- With positive switching parameters the marked generator is a rate matrix. -/
theorem isRateMatrix_generator (k : ℕ) (hc : 0 < c) (hK : 0 < K) :
    IsRateMatrix (generator k c K) := by
  refine ⟨fun s t hst => ?_, fun s => ?_⟩
  · simp only [generator, of_apply, hst, ↓reduceIte, sub_zero]
    split_ifs <;> positivity
  · simpa [mulVec_apply_eq_sum] using generator_counts (c := c) (K := K) s (fun _ => 1)

/-- The marked state space carries the discrete sigma algebra. -/
scoped instance instMeasurableSpaceState (k : ℕ) : MeasurableSpace (State k) := ⊤

/-- Every set of marked partitions is measurable. -/
scoped instance instDiscreteMeasurableSpaceState (k : ℕ) : DiscreteMeasurableSpace (State k) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- **Seed-bank coalescent.** The path law on marked partitions started at $s$ with positive
switching parameters $c,K$. This uses `ctmcPathMeasure` with the point mass at $s$ and the
seed-bank generator, including the two-state switching chain for one label.

Source: [J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, *A new coalescent
for seed-bank models* (§3, Definition 3.1)][blath2016new] (not read; unverified).
The one-label case is derived here. -/
def seedBank (hc : 0 < c) (hK : 0 < K) (s : State k) : Measure (ℝ≥0 → State k) :=
  ctmcPathMeasure (isRateMatrix_generator k hc hK) fun t => (PMF.pure s t).toReal

/-- **Block-counting generator.** From $(n,m)$ the rates to $(n-1,m)$, $(n-1,m+1)$ and
$(n+1,m-1)$ are $\binom n2$, $cn$ and $cKm$. Each rate multiplies the change in the
indicator of the target state, giving the negative total on the diagonal. The state space
consists of the pairs attained by marked partitions of $k$ labels.

Source: [J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, *A new coalescent
for seed-bank models* (§2, Definition 2.7)][blath2016new] (not read; unverified). -/
def countGenerator (k : ℕ) (c K : ℝ) :
    Matrix (Set.range (@counts k)) (Set.range (@counts k)) ℝ :=
  Matrix.of fun a b =>
    let n := a.val.1
    let m := a.val.2
    let f := fun p => if p = b.val then (1 : ℝ) else 0
    (n.choose 2 : ℝ) * (f (n - 1, m) - f (n, m)) +
    c * n * (f (n - 1, m + 1) - f (n, m)) + c * K * m * (f (n + 1, m - 1) - f (n, m))

private lemma sum_fiber (s : State k) (b : Set.range (@counts k)) :
    ∑ t with Set.rangeFactorization counts t = b, generator k c K s t =
      countGenerator k c K (Set.rangeFactorization counts s) b := by
  rw [sum_filter]
  refine Eq.trans ?_ (generator_counts (c := c) (K := K) s
    (fun p => if p = b.val then 1 else 0))
  rw [mulVec_apply_eq_sum]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : counts t = b.val <;> simp [Subtype.ext_iff, h]

/-- **Block-counting process.** For positive $c,K$, from any initial marked partition, the
active and dormant counts have the continuous-time Markov chain path law with generator
`countGenerator` and initial state the two starting counts. This includes one label.
The path-law identity is derived here using `StrongLumpability.map_ctmcPathMeasure`. -/
theorem counts_path_law (hc : 0 < c) (hK : 0 < K) (s : State k) :
    ∃ h : IsRateMatrix (countGenerator k c K),
      (seedBank hc hK s).map (fun x t => Set.rangeFactorization counts (x t)) =
        ctmcPathMeasure h fun b => (PMF.pure (Set.rangeFactorization counts s) b).toReal := by
  have hQ := isRateMatrix_generator k hc hK
  have h := StrongLumpability.isRateMatrix Set.rangeFactorization_surjective hQ sum_fiber
  refine ⟨h, ?_⟩
  simpa only [seedBank, PMF.pure_map] using
    StrongLumpability.map_ctmcPathMeasure hQ h sum_fiber (PMF.pure s)

/-- For $k \ge 1$ and $c,K>0$, from any marked partition of $k$ labels, the active and dormant
counts have the Markov chain path law with generator `countGenerator` started at those counts.
This specializes `counts_path_law`, whose proof also covers the empty sample. -/
theorem counts_path_law_of_pos (_hk : 1 ≤ k) (hc : 0 < c) (hK : 0 < K) (s : State k) :
    ∃ h : IsRateMatrix (countGenerator k c K),
      (seedBank hc hK s).map (fun x t => Set.rangeFactorization counts (x t)) =
        ctmcPathMeasure h fun b => (PMF.pure (Set.rangeFactorization counts s) b).toReal :=
  counts_path_law hc hK s

-- A nonnegative solution vanishing on the target gives the mean, not just an upper bound.
private lemma mean_eq {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) {A : Set S}
    (m : S → ℝ) (hm : ∀ i, 0 ≤ m i) (hz : ∀ i ∈ A, m i = 0)
    (heq : ∀ i ∉ A, (Q *ᵥ m) i = -1) (i : S) :
    ∫⁻ ω, ctmcHittingTime Q i A ω ∂ctmcInputMeasure hQ = ENNReal.ofReal (m i) := by
  let E (j : S) := (∫⁻ ω, ctmcHittingTime Q j A ω ∂ctmcInputMeasure hQ).toReal
  obtain ⟨hle, hzero, hback⟩ := hQ.ctmcHittingTime_backward hm heq
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle i)
  suffices E i = m i by rw [← this]; exact (ENNReal.ofReal_toReal hfin).symm
  refine le_antisymm ?_ ?_
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle i)).trans_eq
      (ENNReal.toReal_ofReal (hm i))
  by_contra! hlt
  -- At a positive maximum of w the generator is nonpositive, yet the equations give r > 0.
  let r := (m i - E i) / (m i + 1)
  have hr : 0 < r := div_pos (sub_pos.mpr hlt) (by linarith [hm i])
  let w := m - E - r • m
  have hi : w i = r := by
    change m i - E i - r * m i = r
    have h : r * (m i + 1) = m i - E i := div_mul_cancel₀ _ (by linarith [hm i])
    linarith
  obtain ⟨j, _, hj⟩ := univ.exists_max_image w ⟨i, mem_univ _⟩
  have hjA : j ∉ A := by
    intro h
    have hpos := hr.trans_le (hi ▸ hj i (mem_univ _))
    have ej : E j = 0 := hzero j h
    simp [w, hz j h, ej] at hpos
  have hmax : (Q *ᵥ w) j ≤ 0 := by
    rw [mulVec_apply_eq_sum]
    calc
      _ ≤ ∑ l, Q j l * w j := by
        refine sum_le_sum fun l hl => ?_
        by_cases he : j = l
        · exact le_of_eq (by rw [he])
        exact mul_le_mul_of_nonneg_left (hj l hl) (hQ.nonneg_of_ne he)
      _ = 0 := by rw [← sum_mul, hQ.sum_row, zero_mul]
  have he : (Q *ᵥ E) j = -1 := hback j hjA
  simp only [w, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    heq j hjA, he] at hmax
  linarith

private lemma counts_total (s : State k) :
    (counts s).1 + (counts s).2 = #s.partition.parts := by
  rw [add_comm]
  exact card_sdiff_add_card_eq_card s.active_subset

private lemma two_counts (s : State 2) (hs : #s.partition.parts ≠ 1) :
    counts s = (2, 0) ∨ counts s = (1, 1) ∨ counts s = (0, 2) := by
  have hpos := card_pos.mpr (s.partition.parts_nonempty univ_nonempty.ne_empty)
  have hle := s.partition.card_parts_le_card
  rw [card_fin] at hle
  have h := counts_total s
  simp only [Prod.ext_iff]
  omega

/-- **Mean time to the common ancestor of two seed-bank lineages.** For $c,K>0$ the
expected hitting time of a one-block partition is zero if already merged. Otherwise, for
two, one and zero active blocks respectively, the means are
$x=((1+K)/K)^2=1+(2K+1)/K^2$, $y=x+(2K+1)/(2cK^2)$ and $z=y+1/(2cK)$.
They satisfy $x=(1+2cy)/(1+2c)$, $y=(1+cz+cKx)/(c(1+K))$ and $z=1/(2cK)+y$.
In particular $x$ is independent of $c$. These identities are derived here for the marked
path process. -/
theorem two_lineage_mean (hc : 0 < c) (hK : 0 < K) :
    let x := ((1 + K) / K) ^ 2
    let y := x + (2 * K + 1) / (2 * c * K ^ 2)
    let z := y + 1 / (2 * c * K)
    (∀ s : State 2,
      ∫⁻ ω, ctmcHittingTime (generator 2 c K) s {t | #t.partition.parts = 1} ω
          ∂ctmcInputMeasure (isRateMatrix_generator 2 hc hK) =
        ENNReal.ofReal (if #s.partition.parts = 1 then 0 else
          if #s.active = 2 then x else if #s.active = 1 then y else z)) ∧
    x = (1 + 2 * c * y) / (1 + 2 * c) ∧
    y = (1 + c * z + c * K * x) / (c * (1 + K)) ∧
    z = 1 / (2 * c * K) + y ∧ x = 1 + (2 * K + 1) / K ^ 2 := by
  intro x y z
  have hx : x * (1 + 2 * c) = 1 + 2 * c * y := by
    dsimp [y, x]
    field_simp
    ring
  have hy : y * (c * (1 + K)) = 1 + c * z + c * K * x := by
    dsimp [z, y]
    field_simp
    ring
  have hz : 2 * c * K * (z - y) = 1 := by
    dsimp [z]
    rw [add_sub_cancel_left]
    field_simp
  refine ⟨?_, (eq_div_iff (by positivity)).mpr hx, (eq_div_iff (by positivity)).mpr hy,
    add_comm _ _, ?_⟩
  · let m (a : ℕ × ℕ) := if a.1 + a.2 = 1 then 0 else
      if a.1 = 2 then x else if a.1 = 1 then y else z
    have hm (s : State 2) : 0 ≤ m (counts s) := by
      dsimp [m, z, y, x]
      split_ifs <;> positivity
    have hzero (s : State 2) (hs : #s.partition.parts = 1) : m (counts s) = 0 := by
      simp only [m, counts_total, hs, ↓reduceIte]
    have hrow (s : State 2) (hs : #s.partition.parts ≠ 1) :
        (generator 2 c K *ᵥ fun t => m (counts t)) s = -1 := by
      rw [generator_counts]
      rcases two_counts s hs with h | h | h <;> norm_num [h, m, Nat.choose]
      · linarith
      · linarith
      · linarith
    intro s
    rw [← counts_total s]
    exact mean_eq (isRateMatrix_generator 2 hc hK) (A := {t | #t.partition.parts = 1})
      (fun t => m (counts t)) hm hzero hrow s
  · dsimp [x]
    field_simp
    ring

end Domains.Biology.PopulationGenetics.Coalescent.ActiveDormant
