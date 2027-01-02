/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.AlignmentMarginals
public import Domains.Biology.Phylogenetics.SpeciesPairSignal
import all Domains.Biology.Phylogenetics.GenealogyNormalization
import all Domains.Biology.Phylogenetics.MetalEdgeLengths
import Mathlib.MeasureTheory.Integral.Prod
import MathlibExt.Probability.Distributions.ExponentialMoments

/-!
**Finite sums through the genealogy sampler.** Conditional on each discrete topology,
branch lengths are nonnegative measurable functions of the exponential clocks. Integrals
at an intermediate population depend measurably on all previously sampled clocks. Bounded
likelihoods can therefore be summed before or after integrating.

Source: G. Dasarathy, R. Nowak and S. Roch, *Data requirement for phylogenetic inference from
multiple loci: a new distance method*, [arXiv:1404.7055][dasarathy2015metal], §2.
-/

public noncomputable section

open Finset MeasureTheory ProbabilityTheory
open Domains.Biology.Phylogenetics.StochasticFarris
open Domains.Biology.Phylogenetics.GenealogyNormalization
open Cslib.Bioinformatics.Phylogenetics (BranchLengthTree)
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent (SpeciesTree)

namespace Domains.Biology.Phylogenetics.GenealogyLinearity

private structure Time (Ω : Type) [MeasurableSpace Ω] where
  val : Ω → ℝ
  measurable : Measurable val
  nonneg : ∀ s, 0 ≤ val s

private def constT {Ω : Type} [MeasurableSpace Ω] (t : ℝ) (ht : 0 ≤ t) : Time Ω :=
  ⟨fun _ ↦ t, measurable_const, fun _ ↦ ht⟩

private def pullT {P Ω : Type} [MeasurableSpace Ω] [MeasurableSpace P] (t : Time Ω)
    (p : P → Ω) (hp : Measurable p) : Time P :=
  ⟨t.val ∘ p, t.measurable.comp hp, fun s ↦ t.nonneg (p s)⟩

private def addT {Ω : Type} [MeasurableSpace Ω] (a b : Time Ω) : Time Ω :=
  ⟨fun s ↦ a.val s + b.val s, a.measurable.add b.measurable,
    fun s ↦ add_nonneg (a.nonneg s) (b.nonneg s)⟩

private def scaleT {Ω : Type} [MeasurableSpace Ω] (r : ℝ) (hr : 0 ≤ r) (t : Time Ω) : Time Ω :=
  ⟨fun s ↦ r * t.val s, t.measurable.const_mul _, fun s ↦ mul_nonneg hr (t.nonneg s)⟩

private inductive Chart (Ω : Type) [MeasurableSpace Ω] (n : ℕ)
  | leaf (t : Time Ω) (i : Fin n)
  | join (t : Time Ω) (l r : Chart Ω n)

private def eval {Ω : Type} [MeasurableSpace Ω] {n : ℕ} : Chart Ω n → Ω → GeneTree n
  | .leaf t i, s => (t.val s, .leaf i)
  | .join t l r, s => (t.val s, .node (eval l s).1 (eval l s).2 (eval r s).1 (eval r s).2)

private def pull {Ω P : Type} [MeasurableSpace Ω] [MeasurableSpace P] {n : ℕ}
    (p : P → Ω) (hp : Measurable p) : Chart Ω n → Chart P n
  | .leaf t i => .leaf (pullT t p hp) i
  | .join t l r => .join (pullT t p hp) (pull p hp l) (pull p hp r)

private theorem eval_pull {Ω P : Type} [MeasurableSpace Ω] [MeasurableSpace P] {n : ℕ}
    (p : P → Ω) (hp : Measurable p) (g : Chart Ω n) (s : P) :
    eval (pull p hp g) s = eval g (p s) := by
  induction g with
  | leaf t i => rfl
  | join t l r hl hr => simp only [pull, eval, hl, hr, pullT, Function.comp_apply]

private def advance {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (u : Time Ω) : Chart Ω n → Chart Ω n
  | .leaf t i => .leaf (addT t u) i
  | .join t l r => .join (addT t u) l r

private theorem eval_advance {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (t : Time Ω) (g : Chart Ω n)
    (s : Ω) : eval (advance t g) s = (eval g s).elongate (t.val s) := by cases g <;> rfl

private def forest {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (l : List (Chart Ω n)) (s : Ω) :=
  l.map (fun g ↦ eval g s)

private def merge {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (l : List (Chart Ω n))
    (p : Fin l.length × Fin l.length) : List (Chart Ω n) :=
  Chart.join (constT 0 le_rfl) (l.get p.1) (l.get p.2) ::
    (l.zipIdx.filter (fun z ↦ z.2 != p.1.val && z.2 != p.2.val)).map Prod.fst

private theorem forest_merge {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (l : List (Chart Ω n))
    (s : Ω) (p : Fin l.length × Fin l.length) :
    forest (merge l p) s = coalesce (forest l s)
      (Fin.cast (List.length_map ..).symm p.1, Fin.cast (List.length_map ..).symm p.2) := by
  delta forest merge coalesce
  simp only [List.map_cons, eval, constT, List.get_eq_getElem, List.getElem_map, List.zipIdx_map,
    List.filter_map, List.map_map, Fin.val_cast]
  rfl

/-- **Bounded measurable test on gene genealogies.** A real test $F$ lies in $[a,b]$ and
is measurable on nonnegative branch lengths if, for every fixed labelled topology and every
measurably parametrized family $G(z)$ of nonnegative lengths on that topology, $F(G(z))$
is measurable and $a\le F(G(z))\le b$. Incoming root lengths are included.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2; regularity condition for integration of the observation likelihood. -/
def BoundedMeasurableTest {n : ℕ} (a b : ℝ) (F : GeneTree n → ℝ) : Prop :=
  ∀ (P : Type) [MeasurableSpace P] (C : Chart P n),
    Measurable (fun z ↦ F (eval C z)) ∧ ∀ z, F (eval C z) ∈ Set.Icc a b

private structure Relation {I P : Type} [Fintype I] [MeasurableSpace P] (a b : ℝ)
    (total : P → ℝ) (v : I → P → ℝ) : Prop where
  meas : ∀ i, Measurable (v i)
  bounds : ∀ i z, v i z ∈ Set.Icc a b
  sum_eq : ∀ z, total z = ∑ i, v i z

private theorem rel_congr {I P : Type} [Fintype I] [MeasurableSpace P] {a b : ℝ}
    {s s' : P → ℝ} {v v' : I → P → ℝ} (h : Relation a b s v)
    (hs : ∀ z, s z = s' z) (hv : ∀ i z, v i z = v' i z) : Relation a b s' v' :=
  (funext hs) ▸ (funext (fun i ↦ funext (hv i))) ▸ h

private theorem rel_ite {I P : Type} [Fintype I] [MeasurableSpace P] {a b : ℝ}
    {s s' : P → ℝ} {v v' : I → P → ℝ} (D : Set P) [DecidablePred (· ∈ D)] (hD : MeasurableSet D)
    (h : Relation a b s v) (h' : Relation a b s' v') :
    Relation a b (fun z ↦ if z ∈ D then s z else s' z)
      (fun i z ↦ if z ∈ D then v i z else v' i z) := by
  refine ⟨fun i ↦ Measurable.ite hD (h.meas i) (h'.meas i), fun i z ↦ ?_, fun z ↦ ?_⟩
  · split_ifs <;> first | exact h.bounds i z | exact h'.bounds i z
  · by_cases hz : z ∈ D <;> simp only [hz, ite_true, ite_false, h.sum_eq, h'.sum_eq]

private theorem rel_avg {I P J : Type} [Fintype I] [MeasurableSpace P] {a b : ℝ}
    (T : Finset J) (hne : T.Nonempty) (s : J → P → ℝ) (v : J → I → P → ℝ)
    (hr : ∀ j ∈ T, Relation a b (s j) (v j)) :
    Relation a b (fun z ↦ (∑ j ∈ T, s j z) / T.card)
      (fun i z ↦ (∑ j ∈ T, v j i z) / T.card) := by
  have hpos : 0 < (T.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  constructor
  · intro i
    exact (Finset.measurable_fun_sum T (fun j hj ↦ (hr j hj).meas i)).div_const _
  · intro i z
    constructor
    · apply (le_div_iff₀ hpos).mpr
      simpa [mul_comm] using sum_le_sum (s := T) fun j hj ↦ ((hr j hj).bounds i z).1
    · apply (div_le_iff₀ hpos).mpr
      simpa [mul_comm] using sum_le_sum (s := T) fun j hj ↦ ((hr j hj).bounds i z).2
  · intro z
    rw [← sum_div, sum_congr rfl (fun j hj ↦ (hr j hj).sum_eq z), sum_comm]

private theorem rel_int {I P : Type} [Fintype I] [MeasurableSpace P] {a b : ℝ}
    {C : ℝ} (hC : 0 < C) (s : P × ℝ → ℝ) (v : I → P × ℝ → ℝ) (h : Relation a b s v) :
    Relation a b (fun z ↦ ∫ t, s (z, t) ∂expMeasure C)
      (fun i z ↦ ∫ t, v i (z, t) ∂expMeasure C) := by
  have hprob : IsProbabilityMeasure (expMeasure C) := isProbabilityMeasure_expMeasure hC
  have hi (i : I) (z : P) : Integrable (fun t ↦ v i (z, t)) (expMeasure C) :=
    Integrable.of_mem_Icc a b ((h.meas i).comp (measurable_const.prodMk measurable_id)).aemeasurable
      (ae_of_all _ fun t ↦ h.bounds i (z, t))
  constructor
  · intro i
    exact (StronglyMeasurable.integral_prod_right (f := fun z t ↦ v i (z, t))
      (h.meas i).stronglyMeasurable).measurable
  · intro i z
    have hlo := integral_mono (μ := expMeasure C) (integrable_const a) (hi i z)
      (fun t ↦ (h.bounds i (z, t)).1)
    have hhi := integral_mono (μ := expMeasure C) (hi i z) (integrable_const b)
      (fun t ↦ (h.bounds i (z, t)).2)
    simpa only [Set.mem_Icc, integral_const, probReal_univ, one_smul] using And.intro hlo hhi
  · intro z
    simp_rw [h.sum_eq, integral_finsetSum _ (fun i _ ↦ hi i z)]

private def Regular {A I : Type} [MeasurableSpace A] [Fintype I] {n : ℕ} (a b : ℝ)
    (F : A → List (GeneTree n) → ℝ) (V : I → A → List (GeneTree n) → ℝ) : Prop :=
  ∀ (P : Type) [MeasurableSpace P] (p : P → A), Measurable p → ∀ l : List (Chart P n),
    Relation a b (fun z ↦ F (p z) (forest l z)) (fun i z ↦ V i (p z) (forest l z))

private theorem forest_pull {A P : Type} [MeasurableSpace A] [MeasurableSpace P] {n : ℕ}
    (l : List (Chart A n)) (p : P → A) (hp : Measurable p) (z : P) :
    forest (l.map (pull p hp)) z = forest l (p z) := by
  simp only [forest, List.map_map, Function.comp_def, eval_pull]

private theorem forest_advance {P : Type} [MeasurableSpace P] {n : ℕ} (l : List (Chart P n))
    (u : Time P) (s : P) : forest (l.map (advance u)) s =
      (forest l s).map (GeneTree.elongate (u.val s)) := by
  simp only [forest, List.map_map, Function.comp_def, eval_advance]

private def avgRec {n : ℕ} (μ : ℝ) (fuel : ℕ) (F : List (GeneTree n) → ℝ)
    (H : Option ℝ) (l : List (GeneTree n)) : ℝ :=
  (∑ e ∈ rootPairs l.length, withinPopulation μ F fuel H (coalesce l e)) / (rootPairs l.length).card

private theorem avgChart {P : Type} [MeasurableSpace P] {n : ℕ} (l : List (Chart P n))
    (s : P) (μ : ℝ) (fuel : ℕ) (F : List (GeneTree n) → ℝ) (H : Option ℝ) :
    (∑ e ∈ rootPairs l.length, withinPopulation μ F fuel H (forest (merge l e) s)) /
      (rootPairs l.length).card = avgRec μ fuel F H (forest l s) := by
  have hlen : l.length = (forest l s).length := (List.length_map ..).symm
  delta avgRec
  congr 1
  · refine sum_equiv ((finCongr hlen).prodCongr (finCongr hlen)) ?_ ?_
    · intro e
      delta rootPairs
      simp only [mem_filter, mem_univ, true_and]
      rfl
    · intro e _
      rw [forest_merge]
      rfl
  · rw [hlen]

private def waitT {P : Type} [MeasurableSpace P] : Time (P × ℝ) :=
  ⟨fun u ↦ max u.2 0, measurable_snd.max measurable_const, fun _ ↦ le_max_right _ _⟩

private def restT {P : Type} [MeasurableSpace P] (u : Time P) : Time (P × ℝ) :=
  ⟨fun z ↦ max (u.val z.1 - waitT.val z) 0,
    ((u.measurable.comp measurable_fst).sub waitT.measurable).max measurable_const,
    fun _ ↦ le_max_right _ _⟩

private def endAt {P : Type} [MeasurableSpace P] (H : Option (Time P)) (z : P) := H.map (·.val z)

private def draw {n : ℕ} (μ : ℝ) (fuel : ℕ) (F : List (GeneTree n) → ℝ) (l : List (GeneTree n))
    (H : Option ℝ) (s : ℝ) : ℝ := match H with
  | none => avgRec μ fuel F none (l.map (GeneTree.elongate (μ * s)))
  | some t => if t ≤ s then F (l.map (GeneTree.elongate (μ * t)))
      else avgRec μ fuel F (some (t - s)) (l.map (GeneTree.elongate (μ * s)))

private theorem integrate_draw {n : ℕ} (μ : ℝ) (F : List (GeneTree n) → ℝ) (fuel : ℕ)
    (H : Option ℝ) (l : List (GeneTree n)) (hk : 2 ≤ l.length) :
    (∫ s, draw μ fuel F l H (max s 0) ∂expMeasure (l.length.choose 2 : ℝ)) =
      withinPopulation μ F (fuel + 1) H l := by
  rw [within_succ, ite_eq_right (by omega)]
  apply integral_congr_ae
  filter_upwards [ae_nonneg_gammaMeasure 1 (l.length.choose 2 : ℝ)] with t ht
  rw [max_eq_left ht]
  cases H <;> rfl

private theorem within_rel {A I : Type} [MeasurableSpace A] [Fintype I] {n : ℕ} {a b μ : ℝ}
    (hμ : 0 ≤ μ) (F : A → List (GeneTree n) → ℝ) (V : I → A → List (GeneTree n) → ℝ)
    (hobs : Regular a b F V) (fuel : ℕ) {P : Type} [MeasurableSpace P] (p : P → A)
    (hp : Measurable p) (l : List (Chart P n)) (H : Option (Time P)) :
    Relation a b (fun s ↦ withinPopulation μ (F (p s)) fuel (endAt H s) (forest l s))
      (fun i s ↦ withinPopulation μ (V i (p s)) fuel (endAt H s) (forest l s)) := by
  induction fuel generalizing P with
  | zero => exact hobs P p hp l
  | succ fuel ih =>
    by_cases hk : l.length ≤ 1
    · have hsmall (s : P) : (forest l s).length ≤ 1 := by simpa [forest] using hk
      cases H with
      | none => simpa only [within_succ, hsmall, ite_true, endAt, Option.map_none] using
          (show Relation a b (fun s ↦ withinPopulation μ (F (p s)) (fuel + 1) none (forest l s))
            (fun i s ↦ withinPopulation μ (V i (p s)) (fuel + 1) none (forest l s)) from by
              simpa only [within_succ, hsmall, ite_true] using hobs P p hp l)
      | some t =>
        simpa only [within_succ, hsmall, ite_true, endAt, Option.map_some, forest_advance, scaleT]
          using hobs P p hp (l.map (advance (scaleT μ hμ t)))
    · have hn : 2 ≤ l.length := by omega
      have ht : 0 < (l.length.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
      have hne : (rootPairs l.length).Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
        mem_filter.mpr ⟨mem_univ _, Nat.zero_lt_one⟩⟩
      have hmerges (K : Option (Time (P × ℝ))) : Relation a b (fun z : P × ℝ ↦
          avgRec μ fuel (F (p z.1)) (endAt K z) ((forest l z.1).map
            (GeneTree.elongate (μ * waitT.val z)))) (fun i (z : P × ℝ) ↦
          avgRec μ fuel (V i (p z.1)) (endAt K z) ((forest l z.1).map
            (GeneTree.elongate (μ * waitT.val z)))) := by
        generalize hL : (l.map (pull Prod.fst (measurable_fst (β := ℝ)))).map
          (advance (scaleT μ hμ waitT)) = L
        have heval (z : P × ℝ) : forest L z = (forest l z.1).map
            (GeneTree.elongate (μ * waitT.val z)) := by rw [← hL, forest_advance, forest_pull]; rfl
        have hlen : L.length = l.length := by rw [← hL]; simp
        have hne' : (rootPairs L.length).Nonempty := hlen.symm ▸ hne
        have hall := rel_avg (rootPairs L.length) hne' _ _ (fun e _ ↦
          ih (p ∘ Prod.fst) (hp.comp measurable_fst) (merge L e) K)
        exact rel_congr hall (fun z ↦ by rw [avgChart, heval]; rfl)
          (fun i z ↦ by rw [avgChart, heval]; rfl)
      have hdraw : Relation a b (fun z : P × ℝ ↦ draw μ fuel (F (p z.1)) (forest l z.1)
          (endAt H z.1) (waitT.val z)) (fun i (z : P × ℝ) ↦ draw μ fuel (V i (p z.1))
          (forest l z.1) (endAt H z.1) (waitT.val z)) := by
        cases H with
        | none => exact hmerges none
        | some u =>
          have hpre := hobs (P × ℝ) (p ∘ Prod.fst) (hp.comp measurable_fst)
            ((l.map (advance (scaleT μ hμ u))).map (pull Prod.fst measurable_fst))
          have hwhen := rel_ite (Set.ofPred (fun z : P × ℝ ↦ u.val z.1 ≤ waitT.val z))
            (measurableSet_le (u.measurable.comp measurable_fst) waitT.measurable)
            hpre (hmerges (some (restT u)))
          apply rel_congr hwhen
          all_goals intros
          all_goals simp only [Set.mem_ofPred_eq, draw, endAt, Option.map_some, forest_pull,
            forest_advance, scaleT, Function.comp_apply, restT]
          all_goals split_ifs with h
          all_goals first | rfl | rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
      have hr := rel_int ht _ _ hdraw
      have hfinal (z : P) (G : List (GeneTree n) → ℝ) :
          (∫ t, draw μ fuel G (forest l z) (endAt H z) (waitT.val (z, t))
            ∂expMeasure (l.length.choose 2 : ℝ)) =
            withinPopulation μ G (fuel + 1) (endAt H z) (forest l z) := by
        simpa only [forest, List.length_map, waitT] using
          integrate_draw μ G fuel (endAt H z) (forest l z) (by simpa [forest] using hn)
      exact rel_congr hr (fun z ↦ hfinal z (F (p z))) (fun i z ↦ hfinal z (V i (p z)))

private def Samples {I : Type} [Fintype I] (n : ℕ) (a b : ℝ)
    (law : (List (GeneTree n) → ℝ) → ℝ) : Prop :=
  ∀ {A : Type} [MeasurableSpace A] (F : A → List (GeneTree n) → ℝ)
    (V : I → A → List (GeneTree n) → ℝ), Regular a b F V →
      Relation a b (fun z ↦ law (F z)) (fun i z ↦ law (V i z))

private theorem compose_samples {n : ℕ} {I : Type} [Fintype I] {a b : ℝ}
    {L R : (List (GeneTree n) → ℝ) → ℝ} (hl : Samples (I := I) n a b L)
    (hr : Samples (I := I) n a b R) :
    Samples (I := I) n a b (fun f ↦ L (fun l ↦ R (fun r ↦ f (l ++ r)))) := by
  intro A _ F V hV
  apply hl
  intro P _ p hp l
  apply hr (fun z r ↦ F (p z) (forest l z ++ r)) (fun i z r ↦ V i (p z) (forest l z ++ r))
  intro Q _ q hq r
  have he (z : Q) : forest (l.map (pull q hq) ++ r) z = forest l (q z) ++ forest r z := by
    change (List.map _ (_ ++ _)) = _
    rw [List.map_append]
    exact congrArg (· ++ forest r z) (forest_pull l q hq z)
  simpa only [he, Function.comp_apply] using hV Q (p ∘ q) (hp.comp hq) (l.map (pull q hq) ++ r)

private theorem within_regular {n : ℕ} {I A : Type} [Fintype I] [MeasurableSpace A] {a b μ : ℝ}
    (hμ : 0 ≤ μ) {F : A → List (GeneTree n) → ℝ} {V : I → A → List (GeneTree n) → ℝ}
    (hV : Regular a b F V) (fuel : ℕ) (H : Option ℝ) (ht : ∀ t ∈ H, 0 ≤ t) :
    Regular a b (fun z l ↦ withinPopulation μ (F z) fuel H l)
      (fun i z l ↦ withinPopulation μ (V i z) fuel H l) := by
  intro P _ p hp l
  cases H with
  | none => exact within_rel hμ F V hV fuel p hp l none
  | some t => exact within_rel hμ F V hV fuel p hp l (some (constT t (ht t rfl)))

private theorem exit_samples {n : ℕ} {I : Type} [Fintype I] (a b : ℝ) (S : SpeciesPhylogeny n)
    (T : SpeciesTree n) (hT : MetalEdgeLengths.lowerBounds S 0 0 T) :
    Samples (I := I) n a b (S.exitExpectation T) := by
  induction T with
  | leaf i =>
    intro A _ F V hV
    exact hV A id measurable_id [Chart.leaf (constT _ (mul_nonneg hT.1 hT.2)) i]
  | node l r t hl hr =>
    obtain ⟨ht, hμ, hl', hr'⟩ := hT
    intro A _ F V hV
    exact compose_samples (hl hl') (hr hr') _ _
      (within_regular hμ hV n (some t) (fun _ he ↦ (Option.mem_some_iff.mp he) ▸ ht))

private theorem root_regular {n : ℕ} {I : Type} [Fintype I] {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (V : I → GeneTree n → ℝ) (hV : ∀ i, BoundedMeasurableTest a b (V i)) :
    Regular (A := Unit) a b (fun _ fs ↦ match fs with | [g] => ∑ i, V i g | _ => 0)
      (fun i _ fs ↦ match fs with | [g] => V i g | _ => 0) := by
  intro P _ p _ l
  cases l with
  | nil => exact ⟨fun _ ↦ measurable_const, fun _ _ ↦ ⟨ha, hb⟩, fun _ ↦ by simp [forest]⟩
  | cons g l =>
    cases l with
    | nil => exact ⟨fun i ↦ (hV i P g).1, fun i ↦ (hV i P g).2, fun _ ↦ rfl⟩
    | cons g' l => exact ⟨fun _ ↦ measurable_const, fun _ _ ↦ ⟨ha, hb⟩, fun _ ↦ by simp [forest]⟩

private theorem gene_rel {n : ℕ} {I : Type} [Fintype I] (S : SpeciesPhylogeny n)
    (hS : MetalEdgeLengths.boundedBelow S 0 0) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (V : I → GeneTree n → ℝ) (hV : ∀ i, BoundedMeasurableTest a b (V i)) :
    (∀ i, S.geneExpectation (V i) ∈ Set.Icc a b) ∧
      S.geneExpectation (fun g ↦ ∑ i, V i g) = ∑ i, S.geneExpectation (V i) := by
  obtain ⟨hμ, h⟩ := hS
  delta SpeciesPhylogeny.geneExpectation
  cases ht : S.tree with
  | leaf j => exact ⟨fun i ↦ (hV i Unit (Chart.leaf (constT 0 le_rfl) j)).2 (), rfl⟩
  | node l r t =>
    rw [ht] at h
    obtain ⟨hl, hr⟩ := h
    have hboth := compose_samples (exit_samples (I := I) a b S l hl) (exit_samples a b S r hr)
      _ _ (within_regular hμ (root_regular ha hb V hV) n none (by simp))
    exact ⟨fun i ↦ hboth.bounds i (), hboth.sum_eq ()⟩

/-- **Finite-sum linearity of the gene expectation.** With nonnegative durations and rates,
a finite family $F_i$ of measurable tests bounded between finite constants $a\le0\le b$
satisfies $\mathbb E_G[\sum_i F_i(G)]=\sum_i\mathbb E_G[F_i(G)]$. Each expectation lies
in the same interval. No independence of the tests on the same genealogy is required.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2; integration of the observation model, derived here. -/
theorem geneExpectation_sum {n : ℕ} {I : Type} [Fintype I] (S : SpeciesPhylogeny n)
    (hS : MetalEdgeLengths.boundedBelow S 0 0) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (V : I → GeneTree n → ℝ) (hV : ∀ i, BoundedMeasurableTest a b (V i)) :
    (∀ i, S.geneExpectation (V i) ∈ Set.Icc a b) ∧
      S.geneExpectation (fun g ↦ ∑ i, V i g) = ∑ i, S.geneExpectation (V i) :=
  gene_rel S hS ha hb V hV

end Domains.Biology.Phylogenetics.GenealogyLinearity
