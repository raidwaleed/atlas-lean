/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.IdentificationCharacteristicTime
public import MathlibExt.InformationTheory.BinaryRelativeEntropy
import MathlibExt.InformationTheory.BinaryRelativeEntropyFundamental
import MathlibExt.InformationTheory.LogSum
import Mathlib.Tactic

/-!
# Lower bounds over a hypercube of bandits with informative arms

A method samples the arms of a bandit, in each round from the earlier choices and observations, and
stops at a stopping time $\tau$. For a finite set $J$ of $k$ coordinates, consider $2^k$ bandits
$\nu_c$ on $N$ arms, one for each $c \in \{0, 1\}^J$, and $k$ informative arms $\iota(z)$,
$z \in J$: changing the coordinate $z$ of $c$ changes the law of the arm $\iota(z)$ only, and its
relative entropy is at most $\kappa \ge 0$. If, with a pairwise disjoint family of events $E_c$
observable at $\tau$, every bandit $\nu_c$ has $P_c(E_c) \ge 1 - \delta$, then the expected numbers
$T_c = \sum_z \mathbb{E}_c[N_{\iota(z)}(\tau)]$ of samples of the informative arms satisfy
$\kappa \sum_c T_c \ge 2^k k ((1 - \delta) \log(k/\delta) - \log 2)$. The informative arms may
repeat: an arm shared by several coordinates is counted once for each of them in $T_c$. When the
informative arms are distinct, $T_c \le \mathbb{E}_c[\tau]$.

**Setting.** The bandits are `StochasticBandit N`, $N \ge 1$, the coordinates a finite nonempty type
$J$ with $k$ elements, and the method is one sampling policy, run on each bandit. The stopping time
is finite almost surely under every bandit, $0 < \delta < 1$, and the relative entropies are in
nats. The expectations are in $[0, \infty]$.

* `binaryRelativeEntropy_le_lintegral_mul_klDiv`: for two bandits whose laws differ at one arm $a$
  only and a stopping time finite almost surely under both, every event $E$ observable at $\tau$ has
  $d(P(E), P'(E)) \le \mathbb{E}[N_a(\tau)] \, D(\nu_a \Vert \nu'_a)$.
* `ofReal_le_sum_lintegral_mul`: the bound above on the sum of the expected numbers of samples of
  the informative arms.
* `ofReal_le_sum_lintegral_stop_mul`: for distinct informative arms, the same bound on
  $\kappa \sum_c \mathbb{E}_c[\tau]$.

**Reading.** With one coordinate ($k = 1$) and $\delta = 1/4$, the two bandits have
$\kappa \, (\mathbb{E}_0[\tau] + \mathbb{E}_1[\tau]) \ge 2 ((3/4) \log 4 - \log 2) = \log 2$
(tests).

## References

* E. Kaufmann, O. Cappé and A. Garivier, *On the Complexity of Best-Arm Identification in
  Multi-Armed Bandit Models*, Journal of Machine Learning Research 17 (2016), 1–42.
* M. G. Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample complexity of
  reinforcement learning with a generative model*, Machine Learning 91 (2013), 325–349.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Finset
open MathlibExt.InformationTheory (binaryRelativeEntropy binaryRelativeEntropy_eq_top_iff
  ofReal_mul_log_inv_le_binaryRelativeEntropy_add_log_two)
open scoped ENNReal

namespace Cslib.MachineLearning.Bandit

variable {N : ℕ} [NeZero N] {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

/-- **For a sampling policy on $N \ge 1$ arms, two stochastic bandits $\nu$ and $\nu'$ whose laws
agree at every arm other than $a$, and a stopping time $\tau$ of the observations that is finite
almost surely under both laws of the observations, every event $E$ observable at $\tau$ satisfies
$d(P_\nu(E), P_{\nu'}(E)) \le \mathbb{E}_\nu[N_a(\tau)] \, D(\nu_a \Vert \nu'_a)$, where $N_a(\tau)$
is the number of samples of $a$ before $\tau$, $d$ the binary relative entropy and $D$ the relative
entropy.** Both sides are in $[0, \infty]$, with $0 \cdot \infty = 0$.

Source: in substance, E. Kaufmann, O. Cappé and A. Garivier, *On the Complexity of Best-Arm
Identification in Multi-Armed Bandit Models*, Journal of Machine Learning Research 17 (2016), 1–42,
Lemma 1, for bandits that differ at one arm. -/
theorem binaryRelativeEntropy_le_lintegral_mul_klDiv (π : Policy N)
    {τ : Trajectory N → WithTop ℕ} (hτ : IsStoppingTime (observationFiltration N) τ)
    {ν ν' : StochasticBandit N} {a : Fin N} (hsame : ∀ b ≠ a, ν'.law b = ν.law b)
    (hfin : ∀ᵐ ω ∂trajectoryLaw ν π, τ ω ≠ ⊤) (hfin' : ∀ᵐ ω ∂trajectoryLaw ν' π, τ ω ≠ ⊤)
    {E : Set (Trajectory N)} (hE : MeasurableSet[hτ.measurableSpace] E) :
    binaryRelativeEntropy ⟨(trajectoryLaw ν π).real E, by simp⟩
      ⟨(trajectoryLaw ν' π).real E, by simp⟩ ≤
      (∫⁻ ω, stoppedPullCount τ a ω ∂trajectoryLaw ν π) * klDiv (ν.law a) (ν'.law a) := by
  refine (binaryRelativeEntropy_le_stoppedPullCount ν ν' π hτ hfin hfin' hE).trans_eq ?_
  rw [Finset.sum_eq_single a]
  · intro b _ hb
    rw [hsame b hb, klDiv_self, mul_zero]
  · simp

/-- **For a finite nonempty set $J$ of $k$ coordinates with decidable equality, $N \ge 1$ arms,
$0 < \delta < 1$ and $\kappa \ge 0$, let $\nu_c$, $c \in \{0, 1\}^J$, be stochastic bandits on the
$N$ arms and $\iota(z)$, $z \in J$, arms such that changing the coordinate $z$ of $c$ changes only
the law of the arm $\iota(z)$, with relative entropy at most $\kappa$ from the law under $\nu_c$ to
that under the changed bandit; let a sampling policy stop at a stopping time $\tau$ of the
observations, finite almost surely under every $\nu_c$, and let $E_c$ be pairwise disjoint events
observable at $\tau$ with $P_c(E_c) \ge 1 - \delta$. Then the expected numbers
$T_c = \sum_z \mathbb{E}_c[N_{\iota(z)}(\tau)]$ of samples of these arms before $\tau$ satisfy
$\kappa \sum_c T_c \ge 2^k k ((1 - \delta) \log(k/\delta) - \log 2)$.** The expectations are in
$[0, \infty]$, with $0 \cdot \infty = 0$, and $N_a(\tau)$ is the number of samples of the arm $a$
before $\tau$. The arms $\iota(z)$ may repeat; the sum $T_c$ then counts an arm once for each
coordinate it serves.

Source: derived here: each bandit is compared with the $k$ bandits that differ from it at one
coordinate, and the bounds are averaged over the $2^k$ bandits. In substance, the bound of this
order for generative models is in M. G. Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the
sample complexity of reinforcement learning with a generative model*, Machine Learning 91 (2013),
325–349, §4.2, with two alternatives instead of a hypercube. -/
theorem ofReal_le_sum_lintegral_mul {δ κ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hκ : 0 ≤ κ) (ν : (J → Bool) → StochasticBandit N) (ι : J → Fin N)
    (hsame : ∀ c z, ∀ b ≠ ι z, (ν (Function.update c z (!c z))).law b = (ν c).law b)
    (hkl : ∀ c z, klDiv ((ν c).law (ι z)) ((ν (Function.update c z (!c z))).law (ι z)) ≤
      ENNReal.ofReal κ)
    (π : Policy N) {τ : Trajectory N → WithTop ℕ} (hτ : IsStoppingTime (observationFiltration N) τ)
    (hfin : ∀ c, ∀ᵐ ω ∂trajectoryLaw (ν c) π, τ ω ≠ ⊤) (E : (J → Bool) → Set (Trajectory N))
    (hE : ∀ c, MeasurableSet[hτ.measurableSpace] (E c))
    (hdisj : ∀ c c', c ≠ c' → Disjoint (E c) (E c'))
    (hcorr : ∀ c, 1 - δ ≤ (trajectoryLaw (ν c) π).real (E c)) :
    ENNReal.ofReal (2 ^ Fintype.card J * Fintype.card J *
      ((1 - δ) * Real.log (Fintype.card J / δ) - Real.log 2)) ≤
      (∑ c, ∑ z, ∫⁻ ω, stoppedPullCount τ (ι z) ω ∂trajectoryLaw (ν c) π) * ENNReal.ofReal κ := by
  classical
  set P : (J → Bool) → Measure (Trajectory N) := fun c ↦ trajectoryLaw (ν c) π
  set fl : (J → Bool) → J → (J → Bool) := fun c z ↦ Function.update c z (!c z)
  have hEm' : ∀ c, MeasurableSet (E c) := fun c ↦ hτ.measurableSpace_le _ (hE c)
  -- the changed bandit differs exactly at the changed coordinate
  have hfl_ne : ∀ c z, fl c z ≠ c := fun c z h ↦ by
    have := congrFun h z
    simp [fl] at this
  have hfl_inj : ∀ c, Function.Injective (fl c) := fun c z z' h ↦ by
    by_contra hzz
    have := congrFun h z
    simp [fl, Function.update_of_ne hzz] at this
  have hfl_fl : ∀ c z, fl (fl c z) z = c := fun c z ↦ by
    simp [fl, Function.update_idem]
  -- for each bandit, the probability that exactly one coordinate is wrong, summed
  have hwrong : ∀ c, ∑ z, (P c).real (E (fl c z)) ≤ δ := by
    intro c
    rw [← measureReal_biUnion_finset (fun z _ z' _ hzz' ↦ hdisj _ _ fun h ↦ hzz' (hfl_inj c h))
      (fun z _ ↦ hEm' _)]
    have hsub : (⋃ z ∈ (Finset.univ : Finset (J)), E (fl c z)) ⊆ (E c)ᶜ := by
      intro ω hω
      simp only [Set.mem_iUnion] at hω
      obtain ⟨z, -, hz⟩ := hω
      exact Set.disjoint_left.1 (hdisj _ _ (hfl_ne c z)) hz
    calc (P c).real (⋃ z ∈ (Finset.univ : Finset (J)), E (fl c z)) ≤ (P c).real (E c)ᶜ :=
          measureReal_mono hsub
      _ = 1 - (P c).real (E c) := by rw [probReal_compl_eq_one_sub (hEm' c)]
      _ ≤ δ := by linarith [hcorr c]
  set b : (J → Bool) → J → ℝ := fun c z ↦ (P (fl c z)).real (E c) with hbdef
  have hbsum : ∑ c, ∑ z, b c z ≤ 2 ^ Fintype.card J * δ := by
    have hre : ∑ c, ∑ z, b c z = ∑ c, ∑ z, (P c).real (E (fl c z)) := by
      rw [Finset.sum_comm, Finset.sum_comm (f := fun c z ↦ (P c).real (E (fl c z)))]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      exact Fintype.sum_equiv (Function.Involutive.toPerm (fun c ↦ fl c z) (hfl_fl · z)) _ _
        fun c ↦ by
          change (P (fl c z)).real (E c) = (P (fl c z)).real (E (fl (fl c z) z))
          rw [hfl_fl]
    rw [hre]
    calc ∑ c, ∑ z, (P c).real (E (fl c z)) ≤ ∑ _c : J → Bool, δ :=
          Finset.sum_le_sum fun c _ ↦ hwrong c
      _ = 2 ^ Fintype.card J * δ := by simp [Finset.card_univ]
  have hble : ∀ c z, b c z ≤ δ := by
    intro c z
    calc b c z ≤ (P (fl c z)).real (E (fl c z))ᶜ :=
          measureReal_mono (Set.disjoint_left.1 (hdisj _ _ (hfl_ne c z).symm))
      _ = 1 - (P (fl c z)).real (E (fl c z)) := by rw [probReal_compl_eq_one_sub (hEm' _)]
      _ ≤ δ := by linarith [hcorr (fl c z)]
  -- the information bound for each bandit and coordinate
  set T : (J → Bool) → J → ℝ≥0∞ := fun c z ↦ ∫⁻ ω, stoppedPullCount τ (ι z) ω ∂P c
  have hinfo : ∀ c z, binaryRelativeEntropy ⟨(P c).real (E c), by simp⟩ ⟨b c z, by simp [b]⟩ ≤
      T c z * ENNReal.ofReal κ := fun c z ↦
    (binaryRelativeEntropy_le_lintegral_mul_klDiv π hτ (hsame c z) (hfin c) (hfin (fl c z))
      (hE c)).trans (mul_le_mul_right (hkl c z) _)
  by_cases h0 : ∃ c z, b c z = 0
  · -- an infinite expected count
    obtain ⟨c, z, hcz⟩ := h0
    have htop : T c z = ⊤ := by
      have h := hinfo c z
      have hkl' : binaryRelativeEntropy ⟨(P c).real (E c), by simp⟩ ⟨b c z, by simp [b]⟩ = ⊤ := by
        rw [binaryRelativeEntropy_eq_top_iff]
        left
        refine ⟨Subtype.ext hcz, fun he ↦ ?_⟩
        have := congrArg Subtype.val he
        simp only [Set.Icc.coe_zero] at this
        linarith [hcorr c]
      rw [hkl', top_le_iff] at h
      by_contra hT
      exact ENNReal.mul_ne_top hT ENNReal.ofReal_ne_top h
    have : ∑ c, ∑ z, T c z = ⊤ := by
      simp only [ENNReal.sum_eq_top]
      exact ⟨c, Finset.mem_univ c, z, Finset.mem_univ z, htop⟩
    change _ ≤ (∑ c, ∑ z, T c z) * _
    rw [this]
    rcases hκ.eq_or_lt with hκ0 | hκ0
    · -- with `κ = 0` the changed laws equal the original ones, so the probabilities agree
      exfalso
      have h := hinfo c z
      rw [← hκ0, ENNReal.ofReal_zero, mul_zero, nonpos_iff_eq_zero] at h
      have hkl' : binaryRelativeEntropy ⟨(P c).real (E c), by simp⟩ ⟨b c z, by simp [b]⟩ = ⊤ := by
        rw [binaryRelativeEntropy_eq_top_iff]
        left
        refine ⟨Subtype.ext hcz, fun he ↦ ?_⟩
        have := congrArg Subtype.val he
        simp only [Set.Icc.coe_zero] at this
        linarith [hcorr c]
      rw [hkl'] at h
      exact ENNReal.top_ne_zero h
    · rw [ENNReal.top_mul (by simpa using hκ0)]
      exact le_top
  · push Not at h0
    have hbpos : ∀ c z, 0 < b c z := fun c z ↦
      lt_of_le_of_ne measureReal_nonneg (Ne.symm (h0 c z))
    -- each term
    have hterm : ∀ c z, ENNReal.ofReal ((1 - δ) * Real.log (1 / b c z) - Real.log 2) ≤
        T c z * ENNReal.ofReal κ := by
      intro c z
      refine le_trans ?_ (hinfo c z)
      have hl : 0 ≤ Real.log (1 / b c z) := Real.log_nonneg (by
        rw [le_div_iff₀ (hbpos c z)]; linarith [hble c z])
      rw [ENNReal.ofReal_sub _ (Real.log_nonneg one_le_two), tsub_le_iff_right]
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hcorr c) hl)).trans
        (ofReal_mul_log_inv_le_binaryRelativeEntropy_add_log_two ⟨(P c).real (E c), by simp⟩
          ⟨b c z, by simp [b]⟩ fun h ↦ h0 c z (congrArg Subtype.val h))
    -- the sum of the real parts
    set k := Fintype.card J with hkdef
    have hk : (0 : ℝ) < k := by exact_mod_cast Fintype.card_pos
    have hS : 0 < ∑ c, ∑ z, b c z := Finset.sum_pos (fun c _ ↦ Finset.sum_pos
      (fun z _ ↦ hbpos c z) Finset.univ_nonempty) Finset.univ_nonempty
    have hlogS : Real.log (k / δ) ≤ Real.log (2 ^ k * k / ∑ c, ∑ z, b c z) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ hδ hS]
      calc (k : ℝ) * ∑ c, ∑ z, b c z ≤ k * (2 ^ k * δ) :=
            mul_le_mul_of_nonneg_left hbsum hk.le
        _ = 2 ^ k * k * δ := by ring
    have hjensen := Real.sum_mul_log_sum_div_sum_le_sum_mul_log_div univ (fun _ ↦ 1)
      (fun x : (J → Bool) × J ↦ b x.1 x.2) (fun _ _ ↦ zero_le_one)
      (fun x _ ↦ hbpos x.1 x.2)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_mul] at hjensen
    have hcard : (Fintype.card ((J → Bool) × J) : ℝ) = 2 ^ k * k := by
      simp [Fintype.card_prod, k]
    rw [hcard, Fintype.sum_prod_type, Fintype.sum_prod_type] at hjensen
    have hreal : 2 ^ Fintype.card J * Fintype.card J *
      ((1 - δ) * Real.log (Fintype.card J / δ) - Real.log 2) ≤
        ∑ c, ∑ z, ((1 - δ) * Real.log (1 / b c z) - Real.log 2) := by
      have e : ∑ c, ∑ z, ((1 - δ) * Real.log (1 / b c z) - Real.log 2) =
          (1 - δ) * ∑ c, ∑ z, Real.log (1 / b c z) - 2 ^ k * k * Real.log 2 := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
        push_cast
        ring
      rw [e]
      have h1δ : 0 ≤ 1 - δ := by linarith
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogS
        (by positivity : (0 : ℝ) ≤ 2 ^ k * k)) h1δ
      nlinarith
    -- in `ℝ≥0∞`
    change _ ≤ (∑ c, ∑ z, T c z) * _
    simp only [Finset.sum_mul]
    refine ((ENNReal.ofReal_le_ofReal hreal).trans (Finset.le_sum_of_subadditive _
      ENNReal.ofReal_zero.le (fun _ _ ↦ ENNReal.ofReal_add_le) _ _)).trans
      (Finset.sum_le_sum fun c _ ↦ (Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le
        (fun _ _ ↦ ENNReal.ofReal_add_le) _ _).trans (Finset.sum_le_sum fun z _ ↦ hterm c z))

/-- **For a finite nonempty set $J$ of $k$ coordinates with decidable equality, $N \ge 1$ arms,
$0 < \delta < 1$ and $\kappa \ge 0$, let $\nu_c$, $c \in \{0, 1\}^J$, be stochastic bandits on the
$N$ arms and $\iota(z)$, $z \in J$, distinct arms such that changing the coordinate $z$ of $c$
changes only the law of the arm $\iota(z)$, with relative entropy at most $\kappa$ from the law
under $\nu_c$ to that under the changed bandit; let a sampling policy stop at a stopping time $\tau$
of the observations, finite almost surely under every $\nu_c$, and let $E_c$ be pairwise disjoint
events observable at $\tau$ with $P_c(E_c) \ge 1 - \delta$. Then the expected stopping times satisfy
$\kappa \sum_c \mathbb{E}_c[\tau] \ge 2^k k ((1 - \delta) \log(k/\delta) - \log 2)$.** The
expectations are in $[0, \infty]$.

Source: derived here, as the bound on the informative arms. -/
theorem ofReal_le_sum_lintegral_stop_mul {δ κ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hκ : 0 ≤ κ) (ν : (J → Bool) → StochasticBandit N) {ι : J → Fin N}
    (hι : Function.Injective ι)
    (hsame : ∀ c z, ∀ b ≠ ι z, (ν (Function.update c z (!c z))).law b = (ν c).law b)
    (hkl : ∀ c z, klDiv ((ν c).law (ι z)) ((ν (Function.update c z (!c z))).law (ι z)) ≤
      ENNReal.ofReal κ)
    (π : Policy N) {τ : Trajectory N → WithTop ℕ} (hτ : IsStoppingTime (observationFiltration N) τ)
    (hfin : ∀ c, ∀ᵐ ω ∂trajectoryLaw (ν c) π, τ ω ≠ ⊤) (E : (J → Bool) → Set (Trajectory N))
    (hE : ∀ c, MeasurableSet[hτ.measurableSpace] (E c))
    (hdisj : ∀ c c', c ≠ c' → Disjoint (E c) (E c'))
    (hcorr : ∀ c, 1 - δ ≤ (trajectoryLaw (ν c) π).real (E c)) :
    ENNReal.ofReal (2 ^ Fintype.card J * Fintype.card J *
      ((1 - δ) * Real.log (Fintype.card J / δ) - Real.log 2)) ≤
      (∑ c, ∫⁻ ω, ENat.toENNReal (τ ω) ∂trajectoryLaw (ν c) π) * ENNReal.ofReal κ := by
  refine (ofReal_le_sum_lintegral_mul hδ hδ1 hκ ν ι hsame hkl π hτ hfin E hE hdisj hcorr).trans
    (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun c _ ↦ ?_) zero_le)
  rw [lintegral_eq_sum_stoppedPullCount _ π hτ (hfin c)]
  calc ∑ z, ∫⁻ ω, stoppedPullCount τ (ι z) ω ∂trajectoryLaw (ν c) π
      = ∑ a ∈ univ.map ⟨ι, hι⟩, ∫⁻ ω, stoppedPullCount τ a ω ∂trajectoryLaw (ν c) π := by
        rw [Finset.sum_map]
        rfl
    _ ≤ ∑ a, ∫⁻ ω, stoppedPullCount τ a ω ∂trajectoryLaw (ν c) π :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end Cslib.MachineLearning.Bandit
