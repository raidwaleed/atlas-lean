/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Order.Zorn
import MathlibExt.Analysis.ODE.CauchyPeano
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import MathlibExt.Analysis.SobolevMorrey

/-!
# Global existence of solutions under a linear growth bound

`global_existence_of_linear_growth`: extension of solutions of `x' = f (t, x)` to all times, for a
continuous vector field `f` on `ℝ × ℝⁿ` whose Euclidean norm is at most `M + L * ‖x‖` on every time
window `[-T, T]`, with `M` and `L` depending on `T`; the solution is given on an open interval that
contains the initial time.

Zorn's lemma gives a maximal extension of the solution to an open interval. If the interval had a
finite right end point, then Grönwall's inequality would bound the solution near it, so the solution
would be Lipschitz there and have a limit. The theorem of Cauchy and Peano gives a solution from
this limit, which continues the extension beyond the end point, against maximality. Reversal of time
treats the left end point.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*][teschl2012ode], Section 2.6,
  Theorem 2.17, (2.66) (not read; unverified).
-/

@[expose] public section

set_option autoImplicit false

open Set

namespace WantedExt.Analysis.ODE.LinearGrowthGlobalExistenceWanted

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

-- A linear bound in the state on every time window `[-T, T]`.
private def LinearGrowth (f : ℝ × V → V) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ M L : ℝ, ∀ t ∈ Icc (-T) T, ∀ x : V, ‖f (t, x)‖ ≤ M + L * ‖x‖

-- Limit of a solution at the finite right end point; hypotheses in the statement.
private theorem exists_tendsto_left [CompleteSpace V] {f : ℝ × V → V} (hgrowth : LinearGrowth f)
    {t₀ b : ℝ} (hb : t₀ < b) {y : ℝ → V} (hy : ∀ t ∈ Ico t₀ b, HasDerivAt y (f (t, y t)) t) :
    ∃ l, Filter.Tendsto y (nhdsWithin b (Ioo t₀ b)) (nhds l) := by
  obtain ⟨M, L, hML⟩ := hgrowth (max |t₀| |b| + 1) (by positivity)
  have hwin {t : ℝ} (ht : t ∈ Icc t₀ b) : t ∈ Icc (-(max |t₀| |b| + 1)) (max |t₀| |b| + 1) := by
    have h₁ := neg_abs_le t₀
    have h₂ := le_abs_self b
    have h₃ := le_max_left |t₀| |b|
    have h₄ := le_max_right |t₀| |b|
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hbound {t : ℝ} (ht : t ∈ Icc t₀ b) (x : V) : ‖f (t, x)‖ ≤ |L| * ‖x‖ + |M| := by
    have h₁ := hML t (hwin ht) x
    have h₂ := mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg x)
    linarith [le_abs_self M]
  -- the solution is bounded by Grönwall's inequality
  have hcg : Continuous (gronwallBound ‖y t₀‖ |L| |M|) :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_gronwallBound _ _ _ x).continuousAt
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := b - t₀)).bddAbove_image hcg.continuousOn
  have hyC {t : ℝ} (ht : t ∈ Ico t₀ b) : ‖y t‖ ≤ C := by
    have h₁ := norm_le_gronwallBound_of_norm_deriv_right_le (a := t₀) (b := t)
      (fun s hs => (hy s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousAt.continuousWithinAt)
      (fun s hs => (hy s ⟨hs.1, hs.2.trans ht.2⟩).hasDerivWithinAt) le_rfl
      (fun s hs => hbound ⟨hs.1, (hs.2.trans ht.2).le⟩ _) t ⟨ht.1, le_rfl⟩
    exact h₁.trans (hC ⟨t - t₀, ⟨sub_nonneg.2 ht.1, sub_le_sub_right ht.2.le _⟩, rfl⟩)
  -- hence Lipschitz
  have hlip : LipschitzOnWith (Real.toNNReal (|L| * C + |M|)) y (Ioo t₀ b) := by
    refine (convex_Ioo t₀ b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht => (hy t ⟨ht.1.le, ht.2⟩).hasDerivWithinAt) fun t ht => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    refine le_trans ?_ (Real.le_coe_toNNReal _)
    refine (hbound ⟨ht.1.le, ht.2.le⟩ _).trans ?_
    gcongr
    exact hyC ⟨ht.1.le, ht.2⟩
  have : (nhdsWithin b (Ioo t₀ b)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo hb.ne]; exact ⟨hb.le, le_rfl⟩)
  have hC' : Cauchy (nhdsWithin b (Ioo t₀ b)) := cauchy_nhds.mono nhdsWithin_le_nhds
  exact CompleteSpace.complete (hC'.map_of_le hlip.uniformContinuousOn
    (Filter.le_principal_iff.2 self_mem_nhdsWithin))

-- A solution on an open interval.
private structure IsSolution (f : ℝ × V → V) (t₀ : ℝ) (J : Set ℝ) (y : ℝ → V) : Prop where
  isOpen : IsOpen J
  ordConnected : J.OrdConnected
  mem : t₀ ∈ J
  hasDerivAt : ∀ t ∈ J, HasDerivAt y (f (t, y t)) t

-- Continuation of a solution beyond a finite right end point; hypotheses in the statement.
private theorem exists_extension_right [FiniteDimensional ℝ V] {f : ℝ × V → V} (hf : Continuous f)
    (hgrowth : LinearGrowth f) {t₀ : ℝ} {J : Set ℝ} {y : ℝ → V} (h : IsSolution f t₀ J y)
    (hJ : BddAbove J) :
    ∃ (J' : Set ℝ) (y' : ℝ → V), IsSolution f t₀ J' y' ∧ J ⊆ J' ∧ EqOn y y' J ∧ ¬ J' ⊆ J := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  set b := sSup J with hbdef
  have hlub : IsLUB J b := isLUB_csSup ⟨t₀, h.mem⟩ hJ
  have hbJ : b ∉ J := fun hb => by
    obtain ⟨c, hc, hcJ⟩ := ((nhdsGT_neBot b).nonempty_of_mem
      (Filter.inter_mem (nhdsWithin_le_nhds (h.isOpen.mem_nhds hb)) self_mem_nhdsWithin))
    exact absurd (hlub.1 hc) (not_le.2 hcJ)
  have hlt {t : ℝ} (ht : t ∈ J) : t < b := lt_of_le_of_ne (hlub.1 ht) fun h' => hbJ (h' ▸ ht)
  have hIco : Ico t₀ b ⊆ J := fun t ht => by
    obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
    exact h.ordConnected.out h.mem hs ⟨ht.1, hts.le⟩
  have htb : t₀ < b := hlt h.mem
  obtain ⟨l, hl⟩ := exists_tendsto_left hgrowth htb fun t ht => h.hasDerivAt t (hIco ht)
  obtain ⟨ε, hε, z, hzb, hz⟩ :=
    MathlibExt.Analysis.ODE.CauchyPeanoWanted.cauchy_peano_exists f hf b l
  let y' : ℝ → V := fun t => if t < b then y t else z t
  have hy'lt {t : ℝ} (ht : t < b) : y' =ᶠ[nhds t] y := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact ite_eq_left hs
  have hy'b : y' b = l := by simp [y', hzb]
  have hmem {t : ℝ} (ht : t ∈ J ∪ Ioo t₀ (b + ε)) (htb' : t < b) : t ∈ J :=
    ht.elim id fun h' => hIco ⟨h'.1.le, htb'⟩
  refine ⟨J ∪ Ioo t₀ (b + ε), y', ⟨h.isOpen.union isOpen_Ioo, ⟨fun r hr s hs t ht => ?_⟩,
    .inl h.mem, fun t ht => ?_⟩, subset_union_left, fun t ht => ?_,
    fun h' => hbJ (h' (.inr ⟨htb, by linarith⟩))⟩
  · rcases lt_or_ge t b with htb' | htb'
    · rcases le_or_gt t₀ t with ht₀ | ht₀
      · exact .inl (hIco ⟨ht₀, htb'⟩)
      · have hrJ : r ∈ J := hr.elim id fun h' => absurd h'.1 (not_lt.2 (ht.1.trans ht₀.le))
        exact .inl (h.ordConnected.out hrJ h.mem ⟨ht.1, ht₀.le⟩)
    · have hs' : s ∈ Ioo t₀ (b + ε) :=
        hs.resolve_left fun h' => absurd (hlt h') (not_lt.2 (htb'.trans ht.2))
      exact .inr ⟨htb.trans_le htb', ht.2.trans_lt hs'.2⟩
  · rcases lt_trichotomy t b with ht' | rfl | ht'
    · rw [(hy'lt ht').eq_of_nhds]
      exact (h.hasDerivAt t (hmem ht ht')).congr_of_eventuallyEq (hy'lt ht')
    · -- the two one-sided derivatives at the end point
      have hleft : HasDerivWithinAt y' (f (b, y' b)) (Iic b) b := by
        have hs : Ioo t₀ b ∈ nhdsWithin b (Iio b) := Ioo_mem_nhdsLT htb
        have hd (s : ℝ) (hs : s ∈ Ioo t₀ b) : HasDerivAt y' (f (s, y s)) s :=
          (h.hasDerivAt s (hIco ⟨hs.1.le, hs.2⟩)).congr_of_eventuallyEq (hy'lt hs.2)
        have hle : nhdsWithin b (Iio b) = nhdsWithin b (Ioo t₀ b) :=
          (nhdsWithin_Ioo_eq_nhdsLT htb).symm
        refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo t₀ b)
          (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) ?_ hs ?_
        · rw [ContinuousWithinAt, hy'b]
          refine hl.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact (hy'lt hs.2).eq_of_nhds.symm
        · rw [hle, hy'b]
          have h₁ : Filter.Tendsto (fun s => f (s, y s)) (nhdsWithin b (Ioo t₀ b))
              (nhds (f (b, l))) :=
            (hf.tendsto (b, l)).comp
              ((Filter.tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hl)
          refine h₁.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact (hd s hs).deriv.symm
      have hright : HasDerivWithinAt y' (f (b, y' b)) (Ici b) b := by
        have h₁ := (hz b ⟨by linarith, by linarith⟩).hasDerivWithinAt (s := Ici b)
        rw [hzb] at h₁
        rw [hy'b]
        refine h₁.congr (fun s hs => ite_eq_right (not_lt.2 hs)) (by rw [hy'b, hzb])
      have h₁ := hleft.union hright
      rw [Iic_union_Ici] at h₁
      exact hasDerivWithinAt_univ.1 h₁
    · have hte : t < b + ε := (ht.resolve_left fun h' => absurd (hlt h') (not_lt.2 ht'.le)).2
      have h₁ : y' =ᶠ[nhds t] z := by
        filter_upwards [Ioi_mem_nhds ht'] with s hs
        exact ite_eq_right (not_lt.2 (le_of_lt hs))
      rw [h₁.eq_of_nhds]
      exact (hz t ⟨by linarith, hte⟩).congr_of_eventuallyEq h₁
  · exact ((hy'lt (hlt ht)).eq_of_nhds).symm

-- Reversal of time.
private theorem IsSolution.reverse {f : ℝ × V → V} {t₀ : ℝ} {J : Set ℝ} {y : ℝ → V}
    (h : IsSolution f t₀ J y) :
    IsSolution (fun p => -f (-p.1, p.2)) (-t₀) (Neg.neg ⁻¹' J) fun t => y (-t) where
  isOpen := h.isOpen.preimage continuous_neg
  ordConnected := ⟨fun r hr s hs t ht =>
    h.ordConnected.out hs hr ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩⟩
  mem := by simpa using h.mem
  hasDerivAt t ht := by
    have h₁ := (h.hasDerivAt (-t) ht).scomp t (hasDerivAt_neg t)
    rw [neg_one_smul] at h₁
    exact h₁

private theorem exists_extension_left [FiniteDimensional ℝ V] {f : ℝ × V → V} (hf : Continuous f)
    (hgrowth : LinearGrowth f) {t₀ : ℝ} {J : Set ℝ} {y : ℝ → V} (h : IsSolution f t₀ J y)
    (hJ : BddBelow J) :
    ∃ (J' : Set ℝ) (y' : ℝ → V), IsSolution f t₀ J' y' ∧ J ⊆ J' ∧ EqOn y y' J ∧ ¬ J' ⊆ J := by
  have hgrowth' : LinearGrowth fun p : ℝ × V => -f (-p.1, p.2) := fun T hT => by
    obtain ⟨M, L, hML⟩ := hgrowth T hT
    refine ⟨M, L, fun t ht x => ?_⟩
    rw [norm_neg]
    exact hML (-t) ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩ x
  obtain ⟨J', y', h', hsub, heq, hne⟩ := exists_extension_right (by fun_prop) hgrowth' h.reverse
    (by
      obtain ⟨c, hc⟩ := hJ
      exact ⟨-c, fun t ht => le_neg.1 (hc ht)⟩)
  have hr := h'.reverse
  simp only [neg_neg] at hr
  refine ⟨Neg.neg ⁻¹' J', fun t => y' (-t), hr, fun t ht => hsub (by simpa using ht),
    fun t ht => ?_, fun hsub' => hne fun t ht => hsub' (by simpa using ht)⟩
  have h₁ := heq (show -t ∈ Neg.neg ⁻¹' J by simpa using ht)
  simpa using h₁

end

/-- **Global existence of solutions under a linear growth bound.** Let $n$ be a natural number,
let $\mathbb{R}^n$ be the Euclidean space `E n` with its Euclidean norm $|\cdot|$, and let
$f : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ be continuous. Suppose that for every
$T > 0$ there are real numbers $M$ and $L$ (depending on $T$) with
$$|f(t, x)| \le M + L\,|x| \qquad \text{for all } t \in [-T, T] \text{ and } x \in \mathbb{R}^n.$$
Let $t_0 \in \mathbb{R}$ and $x_0 \in \mathbb{R}^n$, let $I \subseteq \mathbb{R}$ be an open
interval (open and order-connected, possibly unbounded) containing $t_0$, and let
$x : \mathbb{R} \to \mathbb{R}^n$ satisfy $x(t_0) = x_0$ and, at every $t \in I$, be
differentiable with $x'(t) = f(t, x(t))$. Then there is $y : \mathbb{R} \to \mathbb{R}^n$ with
$y(t_0) = x_0$, differentiable at every $t \in \mathbb{R}$ with $y'(t) = f(t, y(t))$, and equal to
$x$ on $I$: every solution of $\dot x = f(t, x)$, $x(t_0) = x_0$ on an open interval containing
$t_0$ is the restriction of a solution defined on all of $\mathbb{R}$. Values of $x$ outside $I$
play no role.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§2.6,
Theorem 2.17, (2.66))][teschl2012ode]. -/
theorem global_existence_of_linear_growth (n : ℕ) (f : ℝ × E n → E n)
    (hf : Continuous f)
    (hgrowth : ∀ T : ℝ, 0 < T → ∃ M L : ℝ, ∀ t ∈ Icc (-T) T, ∀ x : E n,
      ‖f (t, x)‖ ≤ M + L * ‖x‖)
    (t₀ : ℝ) (x₀ : E n) (I : Set ℝ) (hI : IsOpen I) (hIconn : I.OrdConnected) (ht₀ : t₀ ∈ I)
    (x : ℝ → E n) (hx₀ : x t₀ = x₀) (hx : ∀ t ∈ I, HasDerivAt x (f (t, x t)) t) :
    ∃ y : ℝ → E n, y t₀ = x₀ ∧ (∀ t : ℝ, HasDerivAt y (f (t, y t)) t) ∧ EqOn y x I := by
  classical
  -- a maximal solution among those that extend `x`, by Zorn's lemma
  let P := {p : Set ℝ × (ℝ → E n) // IsSolution f t₀ p.1 p.2 ∧ I ⊆ p.1 ∧ EqOn x p.2 I}
  let r : P → P → Prop := fun p q => p.1.1 ⊆ q.1.1 ∧ EqOn p.1.2 q.1.2 p.1.1
  have hbase : IsSolution f t₀ I x := ⟨hI, hIconn, ht₀, hx⟩
  obtain ⟨⟨⟨J, y⟩, hy, hIJ, hxy⟩, hmax⟩ := exists_maximal_of_chains_bounded (r := r)
    (fun c hc => by
      rcases c.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
      · exact ⟨⟨(I, x), hbase, subset_rfl, eqOn_refl _ _⟩, fun a ha => absurd ha (by simp)⟩
      let J := ⋃ p ∈ c, p.1.1
      let y : ℝ → E n := fun t => if h : ∃ p ∈ c, t ∈ p.1.1 then h.choose.1.2 t else 0
      have hJ {p : P} (hp : p ∈ c) : p.1.1 ⊆ J := subset_biUnion_of_mem (u := fun p : P => p.1.1) hp
      have hcomp {p q : P} (hp : p ∈ c) (hq : q ∈ c) {t : ℝ} (htp : t ∈ p.1.1) (htq : t ∈ q.1.1) :
          p.1.2 t = q.1.2 t := by
        rcases eq_or_ne p q with rfl | hpq
        · rfl
        · rcases hc hp hq hpq with h | h
          · exact h.2 htp
          · exact (h.2 htq).symm
      have hyp {p : P} (hp : p ∈ c) : EqOn p.1.2 y p.1.1 := fun t ht => by
        have h : ∃ p ∈ c, t ∈ p.1.1 := ⟨p, hp, ht⟩
        rw [show y t = h.choose.1.2 t from dite_eq_left h]
        exact hcomp hp h.choose_spec.1 ht h.choose_spec.2
      have hsol : IsSolution f t₀ J y := by
        refine ⟨isOpen_biUnion fun p _ => p.2.1.isOpen, ⟨fun u hu v hv t ht => ?_⟩,
          hJ hp₀ p₀.2.1.mem, fun t ht => ?_⟩
        · obtain ⟨p, hp, hup⟩ := mem_iUnion₂.1 hu
          obtain ⟨q, hq, hvq⟩ := mem_iUnion₂.1 hv
          rcases le_total t t₀ with h | h
          · exact hJ hp (p.2.1.ordConnected.out hup p.2.1.mem ⟨ht.1, h⟩)
          · exact hJ hq (q.2.1.ordConnected.out q.2.1.mem hvq ⟨h, ht.2⟩)
        · obtain ⟨p, hp, htp⟩ := mem_iUnion₂.1 ht
          have h₁ : y =ᶠ[nhds t] p.1.2 :=
            ((hyp hp).symm).eventuallyEq_of_mem (p.2.1.isOpen.mem_nhds htp)
          rw [h₁.eq_of_nhds]
          exact (p.2.1.hasDerivAt t htp).congr_of_eventuallyEq h₁
      exact ⟨⟨(J, y), hsol, p₀.2.2.1.trans (hJ hp₀), fun t ht =>
        (p₀.2.2.2 ht).trans (hyp hp₀ (p₀.2.2.1 ht))⟩, fun p hp => ⟨hJ hp, hyp hp⟩⟩)
    (fun {a b c} hab hbc => ⟨hab.1.trans hbc.1, fun t ht => (hab.2 ht).trans (hbc.2 (hab.1 ht))⟩)
  have hext {J' : Set ℝ} {y' : ℝ → E n} (h' : IsSolution f t₀ J' y') (hsub : J ⊆ J')
      (heq : EqOn y y' J) : J' ⊆ J :=
    (hmax ⟨(J', y'), h', hIJ.trans hsub, fun t ht => (hxy ht).trans (heq (hIJ ht))⟩
      ⟨hsub, heq⟩).1
  have habove : ¬ BddAbove J := fun h => by
    obtain ⟨J', y', h', hsub, heq, hne⟩ := exists_extension_right hf hgrowth hy h
    exact hne (hext h' hsub heq)
  have hbelow : ¬ BddBelow J := fun h => by
    obtain ⟨J', y', h', hsub, heq, hne⟩ := exists_extension_left hf hgrowth hy h
    exact hne (hext h' hsub heq)
  have huniv (t : ℝ) : t ∈ J := by
    obtain ⟨u, hu, htu⟩ := not_bddAbove_iff.1 habove t
    obtain ⟨v, hv, hvt⟩ := not_bddBelow_iff.1 hbelow t
    exact hy.ordConnected.out hv hu ⟨hvt.le, htu.le⟩
  exact ⟨y, (hxy ht₀).symm.trans hx₀, fun t => hy.hasDerivAt t (huniv t), hxy.symm⟩

end WantedExt.Analysis.ODE.LinearGrowthGlobalExistenceWanted
