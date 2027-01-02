/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.FixedSharePrior
import CSLibExt.MachineLearning.GraphicalModels.BayesianNetwork
import Mathlib.Tactic

/-!
# Fixed-Share weights are marginals of exponential weights on sequences

For $N \ge 1$ experts, Fixed-Share starts from $v_{i,0} = 1/N$ and,
after the losses $\ell_{i,t}$ of round $t$, multiplies by $e^{-\eta \ell_{i,t}}$, normalizes and
shares a fraction $\alpha$ uniformly: $v_{i,t+1} = (1 - \alpha) u_{i,t} + \alpha / N$ with
$u_{i,t} = v_{i,t} e^{-\eta \ell_{i,t}} / \sum_j v_{j,t} e^{-\eta \ell_{j,t}}$. Read each sequence
$a = (a_0, \dots, a_n)$ of experts as an expert that follows $a_t$ in round $t$, with the weight
$W_t(a) = \pi_\alpha(a) \exp(-\eta \sum_{r < t} \ell_{a_r, r})$ from the Fixed-Share Markov prior
$\pi_\alpha$. Then for $0 < \alpha \le 1$ and every round $t \le n$, $v_{i,t}$ is the total
normalized weight of the sequences that use $i$ in round $t$, and the two weighted means coincide.

**Setting.** The prior is `prior N α` of `FixedSharePrior`, on the sequences `Fin (n + 1) → Fin N`;
rounds are numbered from $0$ and the losses are any real numbers `L : ℕ → Fin N → ℝ`. The learning
rate $\eta$ is any real number.

* `seqLoss`, `seqWeight`, `fixedShareWeight`: the loss and the weight of a sequence before round
  $t$, and the Fixed-Share weights.
* `transition_pos`, `seqWeight_pos`: for $0 < \alpha \le 1$, the transition probabilities and the
  weights of the sequences are positive.
* `sum_fixedShareWeight_mul`: $\sum_i v_{i,t} F(i) = \sum_a W_t(a) F(a_t) / \sum_a W_t(a)$ for every
  $F$ and $t \le n$, the forward recursion.
* `fixedShareWeight_eq`, `sum_fixedShareWeight`, `fixedShareWeight_pos`: the marginal identity, and
  the weights are positive with sum $1$.
* `sum_fixedShareWeight_smul`: the two weighted-mean forecasts coincide, in any real vector space.

**Reading.** With two experts, $\alpha = 1/2$ and no loss, the weights stay at $1/2$ (tests).
-/

@[expose] public section

open Finset Real

namespace CSLibExt.MachineLearning.FixedSharePrior

variable {N : ℕ}

/-- **The loss of a sequence of experts before round $t$: for $N$ experts, losses $\ell_{i,r}$ of
expert $i$ in round $r$ and a sequence $a = (a_0, \dots, a_n)$ of experts, the sum
$\sum_{r < t} \ell_{a_r, r}$ of the losses along the sequence in the rounds $r < \min(t, n + 1)$.**

Source: in substance, J. Mourtada and O.-A. Maillard, *Efficient tracking of a growing number of
experts*, ALT 2017, PMLR 76, §5.1; introduced here, as notation. -/
def seqLoss (L : ℕ → Fin N → ℝ) {n : ℕ} (a : Fin (n + 1) → Fin N) (t : ℕ) : ℝ :=
  ∑ r : Fin (n + 1), if (r : ℕ) < t then L r (a r) else 0

/-- **The weight of a sequence of experts before round $t$: for $N$ experts, a share rate $\alpha$,
a learning rate $\eta$, losses $\ell_{i,r}$ and a sequence $a$ of $n + 1$ experts, the number
$W_t(a) = \pi_\alpha(a) \exp(-\eta \sum_{r < t} \ell_{a_r, r})$, with $\pi_\alpha$ the Fixed-Share
Markov prior.**

Source: in substance, J. Mourtada and O.-A. Maillard, *Efficient tracking of a growing number of
experts*, ALT 2017, PMLR 76, §5.1, the exponential weights on sequences. -/
noncomputable def seqWeight (α η : ℝ) (L : ℕ → Fin N → ℝ) {n : ℕ} (a : Fin (n + 1) → Fin N)
    (t : ℕ) : ℝ :=
  prior N α a * exp (-(η * seqLoss L a t))

/-- **The Fixed-Share weights: for $N$ experts, a share rate $\alpha$, a learning rate $\eta$ and
losses $\ell_{i,t}$, the weights $v_{i,0} = 1/N$ and
$v_{i,t+1} = (1 - \alpha) u_{i,t} + \alpha / N$, where
$u_{i,t} = v_{i,t} e^{-\eta \ell_{i,t}} / \sum_j v_{j,t} e^{-\eta \ell_{j,t}}$.** Rounds are
numbered from $0$: $v_{i,t}$ here is $v_{i,t+1}$ of the numbering from $1$. A quotient by $0$ is
read as $0$; for $N \ge 1$ and $0 < \alpha \le 1$ every denominator is positive.

Source: M. Herbster and M. K. Warmuth, *Tracking the best expert*, Machine Learning 32 (1998),
151–178; in substance, J. Mourtada and O.-A. Maillard, *Efficient tracking of a growing number of
experts*, ALT 2017, PMLR 76, §5.1, Algorithm 2. -/
noncomputable def fixedShareWeight (N : ℕ) (α η : ℝ) (L : ℕ → Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => fun _ => (N : ℝ)⁻¹
  | t + 1 => fun i =>
    (1 - α) * (fixedShareWeight N α η L t i * exp (-(η * L t i))) /
        ∑ j, fixedShareWeight N α η L t j * exp (-(η * L t j)) + α / N

/-! ### Sequences of one more expert -/

open Cslib.MachineLearning.GraphicalModels (sum_snoc)

-- The prior of a sequence with one more expert.
private theorem prior_snoc (α : ℝ) {n : ℕ} (a : Fin (n + 1) → Fin N) (j : Fin N) :
    prior N α (Fin.snoc a j : Fin (n + 2) → Fin N) =
      prior N α a * transition N α (a (Fin.last n)) j := by
  simp only [prior]
  rw [Fin.prod_univ_castSucc, mul_assoc]
  congr 2
  · refine Finset.prod_congr rfl fun t _ => ?_
    rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
  · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

-- The losses up to round `t ≤ n + 1` do not see the appended expert.
private theorem seqLoss_snoc (L : ℕ → Fin N → ℝ) {n : ℕ} (a : Fin (n + 1) → Fin N) (j : Fin N)
    {t : ℕ} (ht : t ≤ n + 1) :
    seqLoss L (Fin.snoc a j : Fin (n + 2) → Fin N) t = seqLoss L a t := by
  simp only [seqLoss]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last,
    show ¬ (n + 1 < t) by omega, ↓reduceIte, add_zero]

-- The losses of the first `t + 1` rounds.
private theorem seqLoss_succ (L : ℕ → Fin N → ℝ) {n : ℕ} (a : Fin (n + 1) → Fin N) {t : ℕ}
    (ht : t ≤ n) : seqLoss L a (t + 1) = seqLoss L a t + L t (a ⟨t, by omega⟩) := by
  simp only [seqLoss]
  rw [← Finset.sum_erase_add _ _ (mem_univ (⟨t, by omega⟩ : Fin (n + 1))),
    ← Finset.sum_erase_add _ _ (mem_univ (⟨t, by omega⟩ : Fin (n + 1)))]
  have h1 : ∀ r ∈ univ.erase (⟨t, by omega⟩ : Fin (n + 1)),
      (if (r : ℕ) < t + 1 then L r (a r) else 0) = (if (r : ℕ) < t then L r (a r) else 0) := by
    intro r hr
    have hr' : (r : ℕ) ≠ t := fun h => (Finset.ne_of_mem_erase hr) (Fin.ext h)
    split_ifs <;> first | rfl | omega
  rw [Finset.sum_congr rfl h1]
  simp

variable [NeZero N] {α : ℝ} (η : ℝ) (L : ℕ → Fin N → ℝ)

/-- **For $N \ge 1$ experts and $0 < \alpha \le 1$, every transition probability
$(1 - \alpha) [i = j] + \alpha / N$ of the Fixed-Share prior is positive.**

Source: derived here. -/
theorem transition_pos (h0 : 0 < α) (h1 : α ≤ 1) (i j : Fin N) :
    0 < transition N α i j := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  simp only [transition]
  have : 0 ≤ (1 - α) * (if i = j then 1 else 0) :=
    mul_nonneg (by linarith) (by split_ifs <;> norm_num)
  have : 0 < α / N := div_pos h0 hN
  linarith

/-- **For $N \ge 1$ experts, $0 < \alpha \le 1$, every learning rate $\eta$ and real losses, every
sequence of experts has a positive weight $W_t(a)$ before every round $t$.**

Source: derived here. -/
theorem seqWeight_pos (h0 : 0 < α) (h1 : α ≤ 1) {n : ℕ} (a : Fin (n + 1) → Fin N)
    (t : ℕ) : 0 < seqWeight α η L a t := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  exact mul_pos (mul_pos (inv_pos.2 hN) (Finset.prod_pos fun t _ => transition_pos h0 h1 _ _))
    (exp_pos _)

-- Extending the horizon does not change a weighted sum at a round `t ≤ n`.
private theorem sum_seqWeight_snoc {n t : ℕ} (ht : t ≤ n)
    (F : Fin N → ℝ) :
    ∑ b : Fin (n + 2) → Fin N, seqWeight α η L b t * F (b ⟨t, by omega⟩) =
      ∑ a : Fin (n + 1) → Fin N, seqWeight α η L a t * F (a ⟨t, by omega⟩) := by
  rw [sum_snoc]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hb : ∀ j, (Fin.snoc a j : Fin (n + 2) → Fin N) ⟨t, by omega⟩ = a ⟨t, by omega⟩ := by
    intro j
    have : (⟨t, by omega⟩ : Fin (n + 2)) = (⟨t, by omega⟩ : Fin (n + 1)).castSucc := rfl
    rw [this, Fin.snoc_castSucc]
  simp only [seqWeight, prior_snoc, seqLoss_snoc L a _ (by omega : t ≤ n + 1), hb]
  have hP := sum_transition_right α (a (Fin.last n))
  calc ∑ j, prior N α a * transition N α (a (Fin.last n)) j * exp (-(η * seqLoss L a t)) *
          F (a ⟨t, by omega⟩)
      = (∑ j, transition N α (a (Fin.last n)) j) *
          (prior N α a * exp (-(η * seqLoss L a t)) * F (a ⟨t, by omega⟩)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [hP, one_mul]

omit [NeZero N] in
-- The forward step: a weighted sum at the new last round `n + 1`.
private theorem sum_seqWeight_last {n : ℕ} (F : Fin N → ℝ) :
    ∑ b : Fin (n + 2) → Fin N, seqWeight α η L b (n + 1) * F (b ⟨n + 1, by omega⟩) =
      ∑ a : Fin (n + 1) → Fin N, seqWeight α η L a n * exp (-(η * L n (a ⟨n, by omega⟩))) *
        ∑ j, transition N α (a ⟨n, by omega⟩) j * F j := by
  rw [sum_snoc]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlast : (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := rfl
  have hn : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := rfl
  simp only [seqWeight, prior_snoc, hlast, Fin.snoc_last,
    seqLoss_snoc L a j (le_refl (n + 1)), seqLoss_succ L a (le_refl n), hn]
  rw [mul_add, neg_add, exp_add]
  ring

omit [NeZero N] in
-- The Fixed-Share update of normalized weights, as one transition of the prior.
private theorem fs_step (c F : Fin N → ℝ) (hC : 0 < ∑ i, c i) :
    ∑ i, ((1 - α) * c i / ∑ j, c j + α / N) * F i =
      (∑ i, c i * ∑ j, transition N α i j * F j) / ∑ i, c i := by
  have hP : ∀ i, ∑ j, transition N α i j * F j = (1 - α) * F i + α / N * ∑ j, F j := by
    intro i
    simp only [transition, add_mul, Finset.sum_add_distrib]
    congr 1
    · simp
    · rw [Finset.mul_sum]
  set C := ∑ j, c j with hCdef
  rw [eq_div_iff hC.ne', Finset.sum_mul]
  simp only [hP]
  have e1 : ∀ i, ((1 - α) * c i / C + α / N) * F i * C =
      (1 - α) * (c i * F i) + α / N * F i * C := by
    intro i
    field_simp
  have e2 : ∀ i, c i * ((1 - α) * F i + α / N * ∑ j, F j) =
      (1 - α) * (c i * F i) + (α / N * ∑ j, F j) * c i := fun i => by ring
  simp only [e1, e2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- **For $N \ge 1$ experts, $0 < \alpha \le 1$, every learning rate $\eta$, real losses
$\ell_{i,t}$, $n \ge t$ and $F$ on the experts, the Fixed-Share weights satisfy
$\sum_i v_{i,t} F(i) = \sum_a W_t(a) F(a_t) / \sum_a W_t(a)$, the sums over the sequences $a$ of
$n + 1$ experts.** So $v_t$ is the law of the expert $a_t$ used in round $t$ under the normalized
weights of the sequences.

Source: in substance, J. Mourtada and O.-A. Maillard, *Efficient tracking of a growing number of
experts*, ALT 2017, PMLR 76, §5.1, Lemma 4, and Appendix C, proof of Lemma 4 and Corollary 11, the
Fixed-Share instance. -/
theorem sum_fixedShareWeight_mul (h0 : 0 < α) (h1 : α ≤ 1) :
    ∀ (n t : ℕ) (ht : t ≤ n) (F : Fin N → ℝ),
      ∑ i, fixedShareWeight N α η L t i * F i =
        (∑ a : Fin (n + 1) → Fin N, seqWeight α η L a t * F (a ⟨t, by omega⟩)) /
          ∑ a : Fin (n + 1) → Fin N, seqWeight α η L a t
  | 0, t, ht, F => by
    obtain rfl : t = 0 := Nat.le_zero.1 ht
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have hw : ∀ a : Fin 1 → Fin N, seqWeight α η L a 0 = (N : ℝ)⁻¹ := fun a => by
      simp [seqWeight, prior, seqLoss]
    set e : (Fin 1 → Fin N) ≃ Fin N := Equiv.funUnique (Fin 1) (Fin N) with he
    simp only [hw]
    rw [← e.symm.sum_comp, ← e.symm.sum_comp]
    simp only [fixedShareWeight, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ∀ i : Fin N, (e.symm i) ⟨0, by omega⟩ = i := fun i => by simp [he]
    simp only [this]
    rw [← Finset.mul_sum, mul_div_assoc]
    field_simp
  | n + 1, t, ht, F => by
    rcases Nat.lt_or_ge t (n + 1) with hlt | hge
    · rw [sum_fixedShareWeight_mul h0 h1 n t (by omega) F]
      have h1' := sum_seqWeight_snoc η L (α := α) (n := n) (t := t) (by omega) F
      have h2' := sum_seqWeight_snoc η L (α := α) (n := n) (t := t) (by omega) fun _ => 1
      simp only [mul_one] at h2'
      rw [h1', h2']
    · obtain rfl : t = n + 1 := le_antisymm ht hge
      have hpos : ∀ a : Fin (n + 1) → Fin N, 0 < seqWeight α η L a n := fun a =>
        seqWeight_pos η L h0 h1 a n
      have hS : 0 < ∑ a : Fin (n + 1) → Fin N, seqWeight α η L a n :=
        Finset.sum_pos (fun a _ => hpos a) univ_nonempty
      -- the normalized weights of the previous round, multiplied by the exponential factors
      set c : Fin N → ℝ := fun i => fixedShareWeight N α η L n i * exp (-(η * L n i)) with hc
      have hc_eq : ∀ G : Fin N → ℝ, ∑ i, c i * G i =
          (∑ a : Fin (n + 1) → Fin N, seqWeight α η L a n * exp (-(η * L n (a ⟨n, by omega⟩))) *
            G (a ⟨n, by omega⟩)) / ∑ a : Fin (n + 1) → Fin N, seqWeight α η L a n := by
        intro G
        have := sum_fixedShareWeight_mul h0 h1 n n le_rfl fun i => exp (-(η * L n i)) * G i
        simp only [hc, ← mul_assoc] at this ⊢
        rw [this]
      have hnum := sum_seqWeight_last η L (α := α) (n := n) F
      have hden := sum_seqWeight_last η L (α := α) (n := n) (fun _ => 1)
      simp only [mul_one] at hden
      have hC : 0 < ∑ i, c i := by
        have := hc_eq fun _ => 1
        simp only [mul_one] at this
        rw [this]
        exact div_pos (Finset.sum_pos (fun a _ => mul_pos (hpos a) (exp_pos _)) univ_nonempty) hS
      have key : ∀ G : Fin N → ℝ, (∑ a : Fin (n + 1) → Fin N, seqWeight α η L a n *
          exp (-(η * L n (a ⟨n, by omega⟩))) * G (a ⟨n, by omega⟩)) =
          (∑ i, c i * G i) * ∑ a : Fin (n + 1) → Fin N, seqWeight α η L a n := by
        intro G
        rw [hc_eq G, div_mul_cancel₀ _ hS.ne']
      have k1 := key (fun i => ∑ j, transition N α i j * F j)
      have k2 := key (fun i => ∑ j, transition N α i j)
      simp only at k1 k2
      rw [hnum, hden, k1, k2, mul_div_mul_right _ _ hS.ne']
      simp only [sum_transition_right, mul_one]
      exact fs_step c F hC

/-- **For $N \ge 1$ experts, $0 < \alpha \le 1$, every learning rate $\eta$, real losses and rounds
$t \le n$, the Fixed-Share weight of expert $i$ in round $t$ is the total normalized weight of the
sequences of $n + 1$ experts that use $i$ in round $t$:
$v_{i,t} = \sum_{a : a_t = i} W_t(a) / \sum_a W_t(a)$.**

Source: in substance, J. Mourtada and O.-A. Maillard, *Efficient tracking of a growing number of
experts*, ALT 2017, PMLR 76, §5.1, Lemma 4, and Appendix C, Corollary 11. -/
theorem fixedShareWeight_eq (h0 : 0 < α) (h1 : α ≤ 1) {n t : ℕ} (ht : t ≤ n) (i : Fin N) :
    fixedShareWeight N α η L t i =
      (∑ a : Fin (n + 1) → Fin N with a ⟨t, by omega⟩ = i, seqWeight α η L a t) /
        ∑ a : Fin (n + 1) → Fin N, seqWeight α η L a t := by
  have h := sum_fixedShareWeight_mul η L h0 h1 n t ht fun j => if j = i then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true] at h
  rw [h, Finset.sum_filter]

/-- **For $N \ge 1$ experts, $0 < \alpha \le 1$, every learning rate $\eta$ and real losses, the
Fixed-Share weights of every round sum to $1$.**

Source: derived here. -/
theorem sum_fixedShareWeight (h0 : 0 < α) (h1 : α ≤ 1) (t : ℕ) :
    ∑ i, fixedShareWeight N α η L t i = 1 := by
  have h := sum_fixedShareWeight_mul η L h0 h1 t t le_rfl fun _ => 1
  simp only [mul_one] at h
  rw [h, div_self (Finset.sum_pos (fun a _ => seqWeight_pos η L h0 h1 a t)
    univ_nonempty).ne']

/-- **For $N \ge 1$ experts, $0 < \alpha \le 1$, every learning rate $\eta$ and real losses, every
Fixed-Share weight is positive.**

Source: derived here. -/
theorem fixedShareWeight_pos (h0 : 0 < α) (h1 : α ≤ 1) (t : ℕ) (i : Fin N) :
    0 < fixedShareWeight N α η L t i := by
  rw [fixedShareWeight_eq η L h0 h1 (le_refl t) i]
  refine div_pos (Finset.sum_pos (fun a _ => seqWeight_pos η L h0 h1 a t) ?_)
    (Finset.sum_pos (fun a _ => seqWeight_pos η L h0 h1 a t) univ_nonempty)
  exact ⟨fun _ => i, by simp⟩

/-- **For $N \ge 1$ experts with predictions $x_i$ in a real vector space, $0 < \alpha \le 1$, every
learning rate $\eta$, real losses and rounds $t \le n$, the Fixed-Share weighted mean equals the
weighted mean of the sequences: $\sum_i v_{i,t} x_i = \sum_a W_t(a) x_{a_t} / \sum_a W_t(a)$, the
sums over the sequences of $n + 1$ experts.**

Source: in substance, J. Mourtada and O.-A. Maillard, *Efficient tracking of a growing number of
experts*, ALT 2017, PMLR 76, §5.1 and Appendix C, Corollary 11. -/
theorem sum_fixedShareWeight_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (h0 : 0 < α)
    (h1 : α ≤ 1) {n t : ℕ} (ht : t ≤ n) (x : Fin N → E) :
    ∑ i, fixedShareWeight N α η L t i • x i =
      (∑ a : Fin (n + 1) → Fin N, seqWeight α η L a t)⁻¹ •
        ∑ a : Fin (n + 1) → Fin N, seqWeight α η L a t • x (a ⟨t, by omega⟩) := by
  rw [← Finset.sum_fiberwise (s := (univ : Finset (Fin (n + 1) → Fin N)))
    (g := fun a => a ⟨t, by omega⟩)
    (f := fun a => seqWeight α η L a t • x (a ⟨t, by omega⟩)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fixedShareWeight_eq η L h0 h1 ht i, div_eq_inv_mul, mul_smul, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [(Finset.mem_filter.1 ha).2]

end CSLibExt.MachineLearning.FixedSharePrior
