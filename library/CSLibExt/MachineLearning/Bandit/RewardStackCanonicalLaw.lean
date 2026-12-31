/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.RewardStack
public import MathlibExt.Probability.Independence.AdaptiveDraws

/-!
# The reward-stack model has the canonical law

In the reward-stack model `rewardStackLaw ν π n` of a stochastic `k`-armed bandit `ν` played by a
policy `π`, the history `(A_1, X_1, …, A_n, X_n)` has the canonical law `canonicalLaw ν π n`
(Lattimore and Szepesvári, Section 4.6 and Exercise 4.4). A policy whose kernels are point masses,
`π.kernel t = Kernel.deterministic (f t) _` for measurable maps `f t` from the histories of `t`
rounds to the arms, is the source's deterministic policy; the statement holds for every policy, as
the policy's kernel reads the history and not the stacks.

## Main statements

* `map_stack_shift`: under the law of the stacks, the first entry of arm `a`'s stack is
  independent of the stacks with that entry removed, and the latter have the law of the stacks.
* `map_history_unused_rewardStackLaw`: under the reward-stack model of horizon `n`, the history
  and the unused entries of the stacks, those after the `pullCount i h` entries of arm `i` already
  read, are independent, the history has the canonical law and the unused entries have the law of
  the stacks.
* `map_snd_rewardStackLaw`: the history of the reward-stack model has the canonical law.

## Proof outline

By induction on the horizon. At round `n + 1`, the policy's kernel reads the history only, so
the arm is drawn independently of the unused entries given the history. Given the history and the
arm, the reward has the arm's law. By `map_stack_shift`, the remaining stacks are independent of
the history, the arm and the reward, with their original law. The stacks are a table
with one column per arm, so `map_stack_shift` is the table source `isDrawSource_table` read in the
column of an arm, and one round is its adaptive read `IsDrawSource.map_read`.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Section 4.6 (the reward-stack model) and Exercise 4.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ} (ν : StochasticBandit k) (π : Policy k)

private theorem measurable_first_stack_shift (a : Fin k) :
    Measurable (fun x : ℕ → Fin k → ℝ ↦
      (x 0 a, fun s i ↦ x (s + if a = i then 1 else 0) i)) := by
  fun_prop

private theorem measurable_snoc_stack_shift {n : ℕ} :
    Measurable (fun q : (History k n × Fin k) × (ℕ → Fin k → ℝ) ↦
      ((Fin.snoc q.1.1 (q.1.2, q.2 0 q.1.2) : History k (n + 1)),
        fun s i ↦ q.2 (s + if q.1.2 = i then 1 else 0) i)) :=
  measurable_read (Φ := fun (a : Fin k) (x : ℕ → Fin k → ℝ) ↦
      (x 0 a, fun s i ↦ x (s + if a = i then 1 else 0) i))
    measurable_first_stack_shift (c := fun p : History k n × Fin k ↦ p.2) measurable_snd
    (u := fun p : (History k n × Fin k) × ℝ ↦ (Fin.snoc p.1.1 (p.1.2, p.2) : History k (n + 1)))
    (History.measurable_snoc n)

/- Under the law of the stacks, the first entry of arm `a`'s stack is independent of the stacks
with that entry removed, which have the law of the stacks: the entry has the law `P_a` and the
shifted stacks the product law. The stacks are a table with one column per arm, and reading arm
`a` is reading its column, so this is `isDrawSource_table` after exchanging the two indices. -/
theorem map_stack_shift (a : Fin k) :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).map
        (fun x : ℕ → Fin k → ℝ ↦ (x 0 a, fun s i ↦ x (s + if a = i then 1 else 0) i)) =
      (ν.law a).prod (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) := by
  have hpair := measurable_first_stack_shift a
  have he : Measurable fun (T : Fin k × ℕ → ℝ) (s : ℕ) (i : Fin k) ↦ T (i, s) :=
    measurable_pi_iff.2 fun _ ↦ measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  have hmu : (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) =
      (Measure.infinitePi fun p : ℕ × Fin k ↦ ν.law p.2).map
        (MeasurableEquiv.curry ℕ (Fin k) ℝ) := by
    simpa only [Measure.infinitePi_eq_pi] using
      (Measure.infinitePi_map_curry fun (_ : ℕ) (i : Fin k) ↦ ν.law i).symm
  have hswap : (Measure.infinitePi fun p : Fin k × ℕ ↦ ν.law p.1).map
      (fun T (q : ℕ × Fin k) ↦ T (q.2, q.1)) = Measure.infinitePi fun q : ℕ × Fin k ↦ ν.law q.2 :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun p : Fin k × ℕ ↦ ν.law p.1)
      (f := fun q : ℕ × Fin k ↦ (q.2, q.1)) fun q q' h ↦ by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
  have hlaw : (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) =
      (Measure.infinitePi fun p : Fin k × ℕ ↦ ν.law p.1).map
        fun (T : Fin k × ℕ → ℝ) (s : ℕ) (i : Fin k) ↦ T (i, s) := by
    rw [hmu, ← hswap, Measure.map_map (g := ⇑(MeasurableEquiv.curry ℕ (Fin k) ℝ))
      (f := fun (T : Fin k × ℕ → ℝ) (q : ℕ × Fin k) ↦ T (q.2, q.1)) (MeasurableEquiv.measurable _)
      (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)]
    rfl
  have hs := isDrawSource_table ν.law
  have hcomp : (fun x : ℕ → Fin k → ℝ ↦ (x 0 a, fun s i ↦ x (s + if a = i then 1 else 0) i)) ∘
      (fun (T : Fin k × ℕ → ℝ) (s : ℕ) (i : Fin k) ↦ T (i, s)) =
      Prod.map id (fun (T : Fin k × ℕ → ℝ) (s : ℕ) (i : Fin k) ↦ T (i, s)) ∘
        fun T ↦ (T (a, 0), fun j ↦ T (j.1, j.2 + if j.1 = a then 1 else 0)) := by
    funext T
    refine Prod.ext rfl (funext fun s ↦ funext fun i ↦ ?_)
    by_cases h : a = i
    · subst h
      simp
    · simp [h, Ne.symm h]
  rw [hlaw, Measure.map_map hpair he, hcomp,
    ← Measure.map_map (measurable_id.prodMap he) (hs.1 a), hs.2 a,
    ← Measure.map_prod_map _ _ measurable_id he, Measure.map_id]

-- The stacks form a source of independent draws for the laws of the arms.
private theorem isDrawSource_stack :
    IsDrawSource (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) ν.law
      (fun a x ↦ (x 0 a, fun s i ↦ x (s + if a = i then 1 else 0) i)) :=
  ⟨measurable_first_stack_shift, map_stack_shift ν⟩

/- A composition-product with a kernel that reads only the second coordinate: if the second
coordinate `h` and a function `S` of both coordinates are independent with laws `ρ` and `Q`, then
the pair `(h, a)`, with `a` drawn from the kernel at `h`, is independent of `S`, with law
`ρ ⊗ₘ κ`. -/
private theorem map_compProd_prodMkLeft_eq_prod {X H A Y : Type*} [MeasurableSpace X]
    [MeasurableSpace H] [MeasurableSpace A] [MeasurableSpace Y] (μ : Measure (X × H))
    [IsProbabilityMeasure μ] (κ : Kernel H A) [IsMarkovKernel κ] {S : X × H → Y}
    (hS : Measurable S) (ρ : Measure H) [IsProbabilityMeasure ρ] (Q : Measure Y)
    [IsProbabilityMeasure Q] (h : μ.map (fun p ↦ (p.2, S p)) = ρ.prod Q) :
    (μ ⊗ₘ Kernel.prodMkLeft X κ).map (fun q ↦ ((q.1.2, q.2), S q.1)) = (ρ ⊗ₘ κ).prod Q := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  have hF : Measurable (fun q : (X × H) × A ↦ ((q.1.2, q.2), S q.1)) := by fun_prop
  have hg : Measurable (fun h0 : H ↦ (κ h0) (Prod.mk h0 ⁻¹' s)) :=
    Kernel.measurable_kernel_prodMk_left hs
  have hind : Measurable (t.indicator (1 : Y → ENNReal)) := measurable_const.indicator ht
  rw [Measure.map_apply hF (hs.prod ht), Measure.compProd_apply (hF (hs.prod ht))]
  calc _ = ∫⁻ p, κ p.2 (Prod.mk p.2 ⁻¹' s) * t.indicator 1 (S p) ∂μ := lintegral_congr fun p ↦ by
        rw [Kernel.prodMkLeft_apply]
        by_cases hp : S p ∈ t <;> simp [Set.preimage, hp]
    _ = ∫⁻ z, κ z.1 (Prod.mk z.1 ⁻¹' s) * t.indicator 1 z.2 ∂(μ.map fun p ↦ (p.2, S p)) :=
        (lintegral_map ((hg.comp measurable_fst).mul (hind.comp measurable_snd))
          (measurable_snd.prodMk hS)).symm
    _ = _ := by
        rw [h, lintegral_prod_mul hg.aemeasurable hind.aemeasurable, ← Measure.compProd_apply hs,
          lintegral_indicator_one ht]

/- One round, from the unused stacks: if the history of `n` rounds with the chosen arm has law
`ρ` and is independent of stacks with the law of the stacks, then appending the arm and the first
entry of its stack, and removing that entry from the stacks, gives a history of `n + 1` rounds
with law the image of `ρ ⊗ₘ ν.rewardKernel n`, independent of the remaining stacks, which have
the law of the stacks. This is `IsDrawSource.map_read` with the update `Fin.snoc`. -/
private theorem map_snoc_stack_shift_prod (n : ℕ) (ρ : Measure (History k n × Fin k))
    [IsProbabilityMeasure ρ] :
    (ρ.prod (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law)).map
        (fun q ↦ ((Fin.snoc q.1.1 (q.1.2, q.2 0 q.1.2) : History k (n + 1)),
          fun s i ↦ q.2 (s + if q.1.2 = i then 1 else 0) i)) =
      ((ρ ⊗ₘ ν.rewardKernel n).map
          fun p ↦ (Fin.snoc p.1.1 (p.1.2, p.2) : History k (n + 1))).prod
        (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) :=
  (isDrawSource_stack ν).map_read ρ measurable_snd
    (u := fun p : (History k n × Fin k) × ℝ ↦ (Fin.snoc p.1.1 (p.1.2, p.2) : History k (n + 1)))
    (History.measurable_snoc n)

private theorem measurable_history_unusedStack {n : ℕ} :
    Measurable (fun p : (ℕ → Fin k → ℝ) × History k n ↦
      (p.2, fun s i ↦ p.1 (s + pullCount i p.2) i)) :=
  measurable_snd.prodMk (.of_eval fun _ ↦ .of_eval fun i ↦ measurable_stack_apply.comp
    (measurable_fst.prodMk ((measurable_const.add
      ((measurable_pullCount i).comp measurable_snd)).prodMk measurable_const)))

/- **The unused rewards of the reward-stack model.** Fix a stochastic `k`-armed bandit
`ν = (P_1, …, P_k)`, a policy `π` and a horizon `n`. In the reward-stack model, after the `n`
rounds `(A_1, X_1, …, A_n, X_n)`, arm `i` has been pulled `T_i(n)` times, and its unused rewards
are the entries `X_{T_i(n)+1, i}, X_{T_i(n)+2, i}, …` of its stack. Then the history and the
unused rewards are independent, the history has the canonical law `ℙ_{ν,π}` and the unused
rewards have the law of the stacks, the product `⨂_{s ≥ 1} ⨂_{i=1}^k P_i`. In Lean, positions,
arms and rounds are counted from `0`: the unused stack of a stack `x` after a history `h` is
`fun s i ↦ x (s + pullCount i h) i`. -/
theorem map_history_unused_rewardStackLaw (n : ℕ) :
    (rewardStackLaw ν π n).map (fun p ↦ (p.2, fun s i ↦ p.1 (s + pullCount i p.2) i)) =
      (canonicalLaw ν π n).prod (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) := by
  induction n with
  | zero =>
    have hpc (i : Fin k) : pullCount i (default : History k 0) = 0 :=
      Nat.le_zero.1 (pullCount_le i _)
    rw [rewardStackLaw_zero, canonicalLaw_zero, Measure.dirac_prod,
      Measure.map_map measurable_history_unusedStack (by fun_prop)]
    simp only [Function.comp_def, hpc, add_zero]
  | succ n ih =>
    have hS : Measurable (fun p : (ℕ → Fin k → ℝ) × History k n ↦
        fun s i ↦ p.1 (s + pullCount i p.2) i) := measurable_snd.comp measurable_history_unusedStack
    have hT : Measurable (fun q : ((ℕ → Fin k → ℝ) × History k n) × Fin k ↦
        ((q.1.2, q.2), fun s i ↦ q.1.1 (s + pullCount i q.1.2) i)) :=
      (measurable_fst.snd.prodMk measurable_snd).prodMk (hS.comp measurable_fst)
    rw [rewardStackLaw_succ, Measure.map_map measurable_history_unusedStack (measurable_step n),
      canonicalLaw_succ, ← map_snoc_stack_shift_prod,
      ← map_compProd_prodMkLeft_eq_prod _ (π.kernel n) hS _ _ ih,
      Measure.map_map measurable_snoc_stack_shift hT]
    congr 1
    funext ⟨⟨x, h⟩, a⟩
    simp only [Function.comp_apply, pullCount_snoc, zero_add, add_right_comm, ← add_assoc]

/-- **Equality in law of the reward-stack and canonical bandit models** (Lattimore and
Szepesvári, Section 4.6 and Exercise 4.4). Fix a stochastic `k`-armed bandit
`ν = (P_1, …, P_k)`, a policy `π` and a horizon `n`. In the reward-stack model, where the rewards
of each arm are read in turn from a stack of independent rewards with the arm's law drawn before
the first round, the history `(A_1, X_1, …, A_n, X_n)` has the canonical law `ℙ_{ν,π}`. This
holds in particular for a deterministic policy, whose kernels are point masses
`π.kernel t = Kernel.deterministic (f t) _` at measurable functions `f t` of the history, the
source's model. -/
theorem map_snd_rewardStackLaw (n : ℕ) :
    (rewardStackLaw ν π n).map Prod.snd = canonicalLaw ν π n := by
  have h : Prod.snd = Prod.fst ∘ (fun p : (ℕ → Fin k → ℝ) × History k n ↦
      (p.2, fun s i ↦ p.1 (s + pullCount i p.2) i)) := rfl
  rw [h, ← Measure.map_map measurable_fst measurable_history_unusedStack,
    map_history_unused_rewardStackLaw]
  exact MeasureTheory.measurePreserving_fst.map_eq

end Cslib.MachineLearning.Bandit
