/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **When coordinate overlaps fail to multiply for a whole block.** For two finite products of
strictly positive laws on finite alphabets, the common mass of the two block laws is at least the
product of their coordinatewise common masses. Equality holds exactly when at most one pair of
coordinate laws differs. In particular independent maximal couplings do not maximize whole-block
agreement if two different coordinates each have distinct marginals in the two laws.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23, pp. 37–38, asks about total variation of finite cube
laws. The strict product-overlap criterion is proved here. -/
theorem product_overlap_strictness {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (p q : I → X → ℝ) (pp : ∀ i x, 0 < p i x) (pq : ∀ i x, 0 < q i x)
    (wp : ∀ i, (∑ x, p i x) = 1) (wq : ∀ i, (∑ x, q i x) = 1) :
    let block := ∑ x : I → X,min (∏ i,p i (x i)) (∏ i,q i (x i))
    let coord := ∏ i,∑ x,min (p i x) (q i x)
    coord≤block ∧ (coord=block ↔ ∀ i j,p i≠q i → p j≠q j → i=j) := by
  classical
  intro block coord
  let a := fun (x : I → X) => ∏ i,min (p i (x i)) (q i (x i))
  let b := fun (x : I → X) => min (∏ i,p i (x i)) (∏ i,q i (x i))
  have prodEq : coord=∑ x,a x := Fintype.prod_sum ..
  have both x : a x≤b x := le_min
    (prod_le_prod₀ (fun i _ => (lt_min (pp ..) (pq ..)).le) (fun i _ => min_le_left ..))
    (prod_le_prod₀ (fun i _ => (lt_min (pp ..) (pq ..)).le) (fun i _ => min_le_right ..))
  have le i (ne : p i≠q i) : ∃ x,p i x<q i x := by
    by_contra! no; apply ne; funext x; apply le_antisymm _ (no x)
    by_contra! bad
    have h := sum_lt_sum (s := univ) (fun j _ => no j) ⟨x,mem_univ _,bad⟩
    linarith only [h,wp i,wq i]
  have gt i (ne : p i≠q i) : ∃ x,q i x<p i x := by
    by_contra! no; apply ne; funext x; apply le_antisymm (no x) _; by_contra! bad
    have h := sum_lt_sum (s := univ) (fun j _ => no j) ⟨x,mem_univ _,bad⟩
    linarith only [h,wp i,wq i]
  rw [prodEq]; change (∑ x,a x)≤∑ x,b x ∧ _
  refine ⟨sum_le_sum (fun x _ => both x),⟨?_,?_⟩⟩
  · intro eq i j di dj; by_contra ne
    obtain ⟨s,hs⟩ := gt i di; obtain ⟨t,ht⟩ := le j dj
    let x := Function.update (fun _ : I => s) j t
    have xi : x i=s := Function.update_of_ne ne ..; have xj : x j=t := Function.update_self ..
    have lo : a x<b x := by
      apply lt_min
      · apply prod_lt_prod₀ (fun k _ => lt_min (pp ..) (pq ..)) (fun k _ => min_le_left ..)
        exact ⟨i,mem_univ _,by rw [xi,min_eq_right hs.le]; exact hs⟩
      · apply prod_lt_prod₀ (fun k _ => lt_min (pp ..) (pq ..)) (fun k _ => min_le_right ..)
        exact ⟨j,mem_univ _,by rw [xj,min_eq_left ht.le]; exact ht⟩
    exact (sum_lt_sum (fun k _ => both k) ⟨x,mem_univ _,lo⟩).ne eq
  · intro unique; apply sum_congr rfl; intro x _
    by_cases all : ∀ i,p i (x i)≤q i (x i)
    · dsimp only [a,b]; simp only [min_eq_left (all _),min_eq_left (prod_le_prod₀
        (fun i _ => (pp ..).le) (fun i _ => all i))]
    · push Not at all; obtain ⟨i,hi⟩ := all
      have di : p i≠q i := fun e => hi.ne' (congrFun e _)
      have rev j : q j (x j)≤p j (x j) := by
        by_contra! less; have dj : p j≠q j := fun e => less.ne (congrFun e _)
        obtain rfl := unique i j di dj; exact hi.not_ge less.le
      dsimp only [a,b]; simp only [min_eq_right (rev _),min_eq_right (prod_le_prod₀
        (fun i _ => (pq ..).le) (fun i _ => rev i))]

open MeasureTheory

/-- **The common mass of two measures on a finite alphabet.** The common mass of $\mu$ and $\nu$ is
the total mass of $\mu\sqcap\nu$, the largest measure that is at most $\mu$ and at most $\nu$. On a
finite alphabet on which every singleton is measurable, it is the sum over all letters of the
smaller of the two masses.

Derived here. -/
theorem common_mass_eq_sum_min {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ ν : Measure X) :
    (μ ⊓ ν) Set.univ = ∑ x, min (μ {x}) (ν {x}) := by
  have atom x : (μ ⊓ ν) {x} = min (μ {x}) (ν {x}) := by
    refine le_antisymm (le_min (Measure.le_iff'.1 inf_le_left _)
      (Measure.le_iff'.1 inf_le_right _)) ?_
    rw [Measure.inf_apply (measurableSet_singleton x)]
    refine le_sInf ?_
    rintro _ ⟨t, rfl⟩
    by_cases h : x ∈ t
    · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h)]
      exact (min_le_left _ _).trans le_self_add
    · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 (Set.mem_compl h))]
      exact (min_le_right _ _).trans le_add_self
  rw [← coe_univ, ← sum_measure_singleton]
  exact sum_congr rfl fun x _ => atom x

/-- Two probability measures have a coupling that gives the diagonal at least their common mass. -/
private theorem exists_coupling_common_mass {Y : Type*} [MeasurableSpace Y] [MeasurableEq Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ γ : Measure (Y × Y), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
      (μ ⊓ ν) Set.univ ≤ γ {z | z.1 = z.2} := by
  obtain ⟨m, hm⟩ : ∃ m : Measure Y, m = μ ⊓ ν := ⟨_, rfl⟩
  rw [← hm]
  have lower : m ≤ μ := hm.trans_le inf_le_left
  have lower' : m ≤ ν := hm.trans_le inf_le_right
  have finite : IsFiniteMeasure m := isFiniteMeasure_of_le μ lower
  have dup : Measurable fun y : Y => (y, y) := measurable_id.prodMk measurable_id
  have diag : MeasurableSet {z : Y × Y | z.1 = z.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have keep : m Set.univ ≤ (m.map fun y => (y, y)) {z | z.1 = z.2} := by
    rw [Measure.map_apply dup diag]
    exact measure_mono fun y _ => rfl
  have first : (m.map fun y => (y, y)).map Prod.fst = m := by
    rw [Measure.map_map measurable_fst dup]
    exact Measure.map_id
  have second : (m.map fun y => (y, y)).map Prod.snd = m := by
    rw [Measure.map_map measurable_snd dup]
    exact Measure.map_id
  have small : m Set.univ ≤ 1 := (Measure.le_iff'.1 lower _).trans prob_le_one
  rcases small.eq_or_lt with one | less
  · exact ⟨m.map fun y => (y, y),
      first.trans (Measure.eq_of_le_of_measure_univ_eq lower (by rw [one, measure_univ])),
      second.trans (Measure.eq_of_le_of_measure_univ_eq lower' (by rw [one, measure_univ])), keep⟩
  · have pos : 1 - m Set.univ ≠ 0 := (tsub_pos_of_lt less).ne'
    have top : 1 - m Set.univ ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
    have rest : (μ - m) Set.univ = 1 - m Set.univ := by
      rw [Measure.sub_apply MeasurableSet.univ lower, measure_univ]
    have rest' : (ν - m) Set.univ = 1 - m Set.univ := by
      rw [Measure.sub_apply MeasurableSet.univ lower', measure_univ]
    refine ⟨(m.map fun y => (y, y)) + (1 - m Set.univ)⁻¹ • (μ - m).prod (ν - m), ?_, ?_, ?_⟩
    · rw [Measure.map_add _ _ measurable_fst, first,
        Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, rest', smul_smul,
        ENNReal.inv_mul_cancel pos top, one_smul, add_comm, Measure.sub_add_cancel_of_le lower]
    · rw [Measure.map_add _ _ measurable_snd, second,
        Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, rest, smul_smul,
        ENNReal.inv_mul_cancel pos top, one_smul, add_comm, Measure.sub_add_cancel_of_le lower']
    · exact keep.trans (Measure.le_iff'.1 (Measure.le_add_right le_rfl) _)

/-- **Coordinate overlaps bound the overlap of countable products from below.** Let $\mu_i$ and
$\nu_i$ be probability measures for every $i$ in a countable index set, on measurable spaces whose
diagonals are measurable. The common mass of two measures $\mu$ and $\nu$ is the total mass of
$\mu\sqcap\nu$, the largest measure that is at most $\mu$ and at most $\nu$. The common mass of the
two product measures is at least the product over all $i$ of the common masses of $\mu_i$ and
$\nu_i$.

Derived here. For finite alphabets, `common_mass_eq_sum_min` writes the common mass of $\mu_i$ and
$\nu_i$ as a sum. -/
theorem countable_product_overlap {I : Type*} [Countable I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableEq (X i)] (μ ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ∏' i, (μ i ⊓ ν i) Set.univ ≤
      (Measure.infinitePi μ ⊓ Measure.infinitePi ν) Set.univ := by
  choose γ left right keep using fun i => exists_coupling_common_mass (μ i) (ν i)
  have unit i : IsProbabilityMeasure (γ i) := by
    constructor
    rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst MeasurableSet.univ,
      left i, measure_univ]
  have diag i : MeasurableSet {z : X i × X i | z.1 = z.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have read : Measurable fun (w : ∀ i, X i × X i) i => (w i).1 :=
    Measurable.of_eval fun i => (measurable_pi_apply i).fst
  have read' : Measurable fun (w : ∀ i, X i × X i) i => (w i).2 :=
    Measurable.of_eval fun i => (measurable_pi_apply i).snd
  have law : (Measure.infinitePi γ).map (fun w i => (w i).1) = Measure.infinitePi μ := by
    rw [Measure.infinitePi_map_pi γ (f := fun i => Prod.fst) fun i => measurable_fst]
    exact congrArg Measure.infinitePi (funext left)
  have law' : (Measure.infinitePi γ).map (fun w i => (w i).2) = Measure.infinitePi ν := by
    rw [Measure.infinitePi_map_pi γ (f := fun i => Prod.snd) fun i => measurable_snd]
    exact congrArg Measure.infinitePi (funext right)
  let agree : Set (∀ i, X i × X i) := Set.univ.pi fun i => {z | z.1 = z.2}
  have event : MeasurableSet agree := MeasurableSet.univ_pi diag
  have same : ((Measure.infinitePi γ).restrict agree).map (fun w i => (w i).1) =
      ((Measure.infinitePi γ).restrict agree).map (fun w i => (w i).2) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem event] with w hw
    exact funext fun i => hw i (Set.mem_univ i)
  have common : ((Measure.infinitePi γ).restrict agree).map (fun w i => (w i).1) ≤
      Measure.infinitePi μ ⊓ Measure.infinitePi ν := by
    refine le_inf ?_ ?_
    · rw [← law]
      exact Measure.map_mono Measure.restrict_le_self read
    · rw [same, ← law']
      exact Measure.map_mono Measure.restrict_le_self read'
  calc ∏' i, (μ i ⊓ ν i) Set.univ
      ≤ ∏' i, γ i {z | z.1 = z.2} := by
        rw [ENNReal.tprod_eq_iInf_prod fun i => (keep i).trans prob_le_one,
          ENNReal.tprod_eq_iInf_prod fun i => prob_le_one]
        exact iInf_mono fun s => prod_le_prod fun i _ => keep i
    _ = Measure.infinitePi γ agree := (Measure.infinitePi_pi_univ γ diag).symm
    _ = ((Measure.infinitePi γ).restrict agree).map (fun w i => (w i).1) Set.univ := by
        rw [Measure.map_apply read MeasurableSet.univ, Set.preimage_univ,
          Measure.restrict_apply_univ]
    _ ≤ _ := Measure.le_iff'.1 common Set.univ

end MathlibExt.Probability
