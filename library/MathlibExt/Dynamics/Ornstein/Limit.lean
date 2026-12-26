/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ornstein.Prediction
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.Independence.InfinitePi

/-!
# A limiting coupling of the full shifts

Choose the origin uniformly in the middle third of each finite experiment. Every fixed
cylinder eventually has its exact marginal probability. A translated prediction error
has probability at most three times the budget, since the admissible starts form a subset
of all starts. Both assertions pass to a single weak limit because their events are clopen.
No stationarity of the finite couplings is assumed.
-/

noncomputable section

namespace MathlibExt.Dynamics.Ornstein

open MeasureTheory Filter Topology Finset _root_.InformationTheory
open scoped ENNReal

variable {I Ω A B : Type*} [Fintype I] [MeasurableSpace Ω]

private def empirical (w : Weights I) (X : I → Ω) : ProbabilityMeasure Ω :=
  ⟨Measure.sum (fun i => ENNReal.ofReal (w.w i) • Measure.dirac (X i)),
    HasSum.isProbabilityMeasure_sum_dirac w.nn (w.total ▸ hasSum_fintype w.w)⟩

private lemma empirical_real (w : Weights I) (X : I → Ω) (E : Set Ω) (hE : MeasurableSet E) :
    (empirical w X : Measure Ω).real E = w.avg fun i => bit (X i ∈ E) := by
  classical
  change ((Measure.sum (fun i => ENNReal.ofReal (w.w i) • Measure.dirac (X i))) E).toReal = _
  simp only [Measure.sum_apply _ hE, tsum_fintype, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hE]
  rw [ENNReal.toReal_sum]
  · refine sum_congr rfl fun i _ => ?_
    by_cases h : X i ∈ E <;> simp [h, ENNReal.toReal_ofReal (w.nn i)]
  · intro i _
    by_cases h : X i ∈ E <;> simp [h]

private def center {L : ℕ} (t : Fin L) (x : ℕ → A) (i : ℤ) :=
  x ((L : ℤ) + t.val + i).toNat

private def uniform (L : ℕ) (h : 0 < L) : Weights (Fin L) where
  w _ := (L : ℝ)⁻¹
  nn _ := by positivity
  total := by simp [h.ne']

private lemma avg_center (w : Weights I) (L : ℕ) (h : 0 < L) (F : I → Fin L → ℝ) :
    ((uniform L h).prod w).avg (fun z => F z.2 z.1) =
      w.avg (fun i => ∑ t, F i t) / L := by
  rw [Weights.avg_prod]
  simp only [Weights.avg, MathlibExt.Probability.FiniteProbability.expectation, uniform,
    div_eq_mul_inv, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun t _ => by ring

section Law

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

private lemma prefix_law (p : Measure A) [IsProbabilityMeasure p] {n : ℕ} {w : Weights I}
    {x : I → ℕ → A} (hx : Iid p.toPMF n w x) (o : ℤ) :
    (empirical w (fun i => cut n (x i)) : Measure (Fin n → A)) =
      (Measure.infinitePi fun _ : ℤ => p).map (fun x (j : Fin n) => x ((j : ℤ) - o)) := by
  classical
  rw [Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => p)
    (f := fun j : Fin n => (j : ℤ) - o) (fun _ _ h => Fin.ext (Int.ofNat_inj.mp
      (sub_left_inj.mp h))), Measure.infinitePi_eq_pi]
  apply Measure.ext_of_singleton
  intro a
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← measureReal_def, empirical_real _ _ _ (measurableSet_singleton a),
    Measure.pi_singleton, ENNReal.toReal_prod]
  exact hx.mass a

private lemma cylinder (p : Measure A) [IsProbabilityMeasure p] {L : ℕ} {w : Weights I}
    {x : I → ℕ → A} (hx : Iid p.toPMF (3 * L) w x) (t : Fin L) (s : Finset ℤ)
    (hs : ∀ i ∈ s, i.natAbs ≤ L) (V : ℤ → Set A) :
    w.avg (fun j => bit (center t (x j) ∈ Set.pi (s : Set ℤ) V)) =
      (Measure.infinitePi fun _ : ℤ => p).real (Set.pi (s : Set ℤ) V) := by
  let o : ℤ := L + (t.val : ℤ)
  have ho (i : ℤ) (hi : i ∈ s) : 0 ≤ o+i ∧ (o+i).toNat < 3*L := by
    have := hs i hi
    unfold o; omega
  let W := {u : Fin (3 * L) → A | ∀ (i : ℤ) (hi : i ∈ s), u ⟨(o+i).toNat, (ho i hi).2⟩ ∈ V i}
  have hm : MeasurableSet W := (Set.to_countable _).measurableSet
  have he := empirical_real w (fun j => cut (3 * L) (x j)) W hm
  rw [prefix_law p hx o, measureReal_def,
    Measure.map_apply (Measurable.of_eval fun _ => measurable_pi_apply _) hm] at he
  have hw : (fun (x : ℤ → A) (j : Fin (3 * L)) => x ((j : ℤ) - o)) ⁻¹' W =
      Set.pi (s : Set ℤ) V := by
    ext y
    change (∀ (i : ℤ) (hi : i ∈ s), y (↑(o+i).toNat - o) ∈ V i) ↔ _
    rw [Set.mem_pi]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [Int.toNat_of_nonneg (ho i hi).1, add_sub_cancel_left]
  rw [hw] at he
  exact he.symm

end Law

/-- Read a sliding rule at a specified integer output site. -/
@[expose] public def Rule.atSite (f : Rule A B) (i : ℤ) (x : ℤ → A) : B :=
  f.read fun j => x (i - f.delay + j)

private lemma error_bound (D : Table A B) (L : ℕ) (hL : 0 < L) (f : Rule A B)
    (i : ℤ) (hi : (i - f.delay).natAbs ≤ L) {b : ℝ} (hb : 0 < b)
    (hc : D.cost (3 * L) (f.test b hb) ≤ b * ↑(3 * L)) :
    ((uniform L hL).prod D.w).avg (fun z =>
      bit (f.atSite i (center z.1 (D.x z.2)) ≠ center z.1 (D.y z.2) i)) ≤ 3*b := by
  let e (t : Fin L) := ((L : ℤ) + t.val + (i - f.delay)).toNat
  rw [avg_center D.w L hL (fun u t => bit (f.atSite i (center t (D.x u)) ≠ center t (D.y u) i)),
    div_le_iff₀ (by positivity : (0 : ℝ) < L)]
  refine le_trans ?_ (hc.trans (by push_cast; exact le_of_eq (by ring)))
  refine D.w.mono fun u _ => sum_le_sum_of_injOn e ?_ ?_ ?_ (fun _ _ _ => bit_nn _)
  · intro t _ t' _ he
    unfold e at he
    exact Fin.ext (by omega)
  · intro t ht
    obtain ⟨t, -, rfl⟩ := mem_image.mp ht
    rw [mem_range]; unfold e; omega
  · intro t _
    have hx : f.atSite i (center t (D.x u)) = f.read (skip (e t) (D.x u)) := by
      unfold Rule.atSite
      refine congrArg f.read (funext fun j => congrArg (D.x u) ?_)
      unfold e; omega
    have hy : center t (D.y u) i = skip (e t) (D.y u) f.delay := by
      unfold center skip SymbolicDynamics.FullShift.shift e
      congr 1; omega
    rw [hx, hy]; exact le_rfl

section Topology

variable [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B]
  [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace B] [MeasurableSingletonClass B]

omit [DiscreteTopology B] [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSingletonClass A] [MeasurableSingletonClass B] in
public lemma Rule.continuous_atSite (f : Rule A B) (i : ℤ) : Continuous (f.atSite i) := by
  let X (x : ℤ → A) (j : Fin f.len) := x (i - f.delay + j.val)
  have hX : Continuous X := continuous_pi fun j => continuous_apply _
  let r (x : Set.range X) := f.atSite i x.property.choose
  have he : f.atSite i = r ∘ Set.rangeFactorization X := by
    funext x
    exact f.dep (congrArg id (Set.rangeFactorization X x).property.choose_spec.symm)
  rw [he]
  exact continuous_of_discreteTopology.comp hX.rangeFactorization

variable [TopologicalSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω] [T2Space Ω]
  [CompactSpace Ω] [TopologicalSpace.MetrizableSpace Ω]

-- A single limit simultaneously retains every clopen test, in both directions.
private lemma limit_events (P : ℕ → ProbabilityMeasure Ω) :
    ∃ μ : ProbabilityMeasure Ω, ∀ E : Set Ω, IsClopen E → ∀ c : ℝ,
      ((∀ᶠ i in atTop, (P i : Measure Ω).real E = c) → (μ : Measure Ω).real E = c) ∧
      ((∀ᶠ i in atTop, (P i : Measure Ω).real E ≤ c) → (μ : Measure Ω).real E ≤ c) := by
  obtain ⟨μ, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq P
  refine ⟨μ, fun E he c => ?_⟩
  have hl : Tendsto (fun i => (P (φ i) : Measure Ω).real E) atTop (𝓝 ((μ : Measure Ω).real E)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp
      (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hlim he)
  exact ⟨fun h => tendsto_nhds_unique hl
      (tendsto_nhds_of_eventually_eq (hφ.tendsto_atTop.eventually h)),
    fun h => le_of_tendsto hl (hφ.tendsto_atTop.eventually h)⟩

end Topology

section Pass

variable [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B]
  [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [TopologicalSpace Ω] [BorelSpace Ω]
  {L : ℕ → ℕ} {D : ℕ → Table A B} (hpos : ∀ i, 0 < L i)
  (Z : ∀ i, Fin (L i) × (D i).idx → Ω) (μ : ProbabilityMeasure Ω)
  (X : Ω → ℤ → A) (Y : Ω → ℤ → B)

private def Approximates : Prop := ∀ E : Set Ω, IsClopen E → ∀ c : ℝ,
    ((∀ᶠ i in atTop, ((uniform _ (hpos i)).prod (D i).w).avg
      (fun z => bit (Z i z ∈ E)) = c) → (μ : Measure Ω).real E = c) ∧
    ((∀ᶠ i in atTop, ((uniform _ (hpos i)).prod (D i).w).avg
      (fun z => bit (Z i z ∈ E)) ≤ c) → (μ : Measure Ω).real E ≤ c)

omit [TopologicalSpace B] [DiscreteTopology B] in
private lemma marginal (h : Approximates hpos Z μ) (ht : Tendsto L atTop atTop)
    (p : Measure A) [IsProbabilityMeasure p] (hX : Continuous X)
    (hx : ∀ i z, X (Z i z) = center z.1 ((D i).x z.2))
    (hlaw : ∀ i, Iid p.toPMF (3 * L i) (D i).w (D i).x) :
    MeasurePreserving X (μ : Measure Ω) (Measure.infinitePi fun _ : ℤ => p) := by
  refine ⟨hX.measurable, Measure.eq_infinitePi _ ?_⟩
  intro s V hV
  have hcl : IsClopen (Set.pi (s : Set ℤ) V) := by
    rw [show Set.pi (s : Set ℤ) V = ⋂ i ∈ s, (fun x : ℤ → A => x i) ⁻¹' V i by
      ext; simp [Set.mem_pi]]
    exact isClopen_biInter_finset fun i _ => (isClopen_discrete _).preimage (continuous_apply i)
  rw [Measure.map_apply hX.measurable hcl.isOpen.measurableSet,
    ← Measure.infinitePi_pi (fun _ : ℤ => p) (s := s) (t := V) (fun i _ => hV i)]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  refine (h _ (hcl.preimage hX) _).1 ?_
  have hs : ∀ᶠ j : ℕ in atTop, ∀ i ∈ s, i.natAbs ≤ L j :=
    (eventually_all_finset s).mpr fun i _ => ht.eventually (eventually_ge_atTop i.natAbs)
  filter_upwards [hs] with j hj
  rw [Weights.avg_prod]
  simp only [Set.mem_preimage, hx]
  exact ((uniform _ (hpos j)).congr (g := fun _ =>
    (Measure.infinitePi fun _ : ℤ => p).real (Set.pi (s : Set ℤ) V))
    fun t _ => cylinder p (hlaw j) t s hj V).trans
      (MathlibExt.Probability.FiniteProbability.expectation_const (uniform _ (hpos j)).total _)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [BorelSpace Ω] in
private lemma predict (h : Approximates hpos Z μ) (ht : Tendsto L atTop atTop)
    (hX : Continuous X) (hY : Continuous Y)
    (hx : ∀ i z, X (Z i z) = center z.1 ((D i).x z.2))
    (hy : ∀ i z, Y (Z i z) = center z.1 ((D i).y z.2))
    (f : Rule A B) {b : ℝ} (hb : 0 < b)
    (hc : ∀ᶠ j in atTop, (D j).cost (3 * L j) (f.test b hb) ≤ b * ↑(3 * L j)) (i : ℤ) :
    (μ : Measure Ω).real {z | f.atSite i (X z) ≠ Y z i} ≤ 3*b := by
  have hcl : IsClopen {z | f.atSite i (X z) ≠ Y z i} :=
    (isClopen_discrete {z : B × B | z.1 ≠ z.2}).preimage
      (((f.continuous_atSite i).comp hX).prodMk ((continuous_apply i).comp hY))
  refine (h _ hcl _).2 ?_
  filter_upwards [hc, ht.eventually (eventually_ge_atTop (i - f.delay).natAbs)] with j hj hi
  simp only [hx, hy]
  exact error_bound _ _ (hpos j) _ _ hi hb hj

end Pass

variable [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace B] [MeasurableSingletonClass B]

public theorem coupling (p : Measure A) [IsProbabilityMeasure p] (q : Measure B)
    [IsProbabilityMeasure q] (he : shannonEntropy p.toPMF = shannonEntropy q.toPMF)
    (hp : 0 < shannonEntropy p.toPMF) :
    ∃ (μ : ProbabilityMeasure ((ℤ → A) × (ℤ → B))) (f : ℕ → Rule A B) (g : ℕ → Rule B A),
      MeasurePreserving Prod.fst (μ : Measure ((ℤ → A) × (ℤ → B)))
        (Measure.infinitePi fun _ : ℤ => p) ∧
      MeasurePreserving Prod.snd (μ : Measure ((ℤ → A) × (ℤ → B)))
        (Measure.infinitePi fun _ : ℤ => q) ∧
      (∀ j i, (μ : Measure ((ℤ → A) × (ℤ → B))).real {z | (f j).atSite i z.1 ≠ z.2 i} ≤
        3 * (1/2 : ℝ)^j) ∧
      (∀ j i, (μ : Measure ((ℤ → A) × (ℤ → B))).real {z | (g j).atSite i z.2 ≠ z.1 i} ≤
        3 * (1/2 : ℝ)^j) := by
  let _ : TopologicalSpace A := ⊥
  let _ : TopologicalSpace B := ⊥
  let _ : DiscreteTopology A := ⟨rfl⟩
  let _ : DiscreteTopology B := ⟨rfl⟩
  obtain ⟨f, g, D, L, ht, hpos, hd, hc⟩ := predictors _ _ he hp
  let Z (i) (z : Fin (L i) × (D i).idx) :=
    (center z.1 ((D i).x z.2), center z.1 ((D i).y z.2))
  obtain ⟨μ, hμ⟩ := limit_events fun i => empirical ((uniform _ (hpos i)).prod (D i).w) (Z i)
  have h : Approximates hpos (D := D) Z μ := by
    intro E hE c
    have hh := hμ E hE c
    simp_rw [empirical_real _ _ E hE.isOpen.measurableSet] at hh
    exact hh
  have h' : Approximates hpos (D := fun i => (D i).swap) Z μ := h
  refine ⟨μ, f, g, marginal _ Z μ Prod.fst h ht p continuous_fst (fun _ _ => rfl)
    (fun i => (hd i).1), marginal (D := fun i => (D i).swap) _ Z μ Prod.snd h' ht q
    continuous_snd (fun _ _ => rfl) (fun i => (hd i).2), fun j => ?_, fun j => ?_⟩
  · exact predict _ Z μ Prod.fst Prod.snd h ht continuous_fst continuous_snd
      (fun _ _ => rfl) (fun _ _ => rfl) (f j) (by positivity) ((hc j).mono fun _ hi => hi.1)
  · exact predict (D := fun i => (D i).swap) _ Z μ Prod.snd Prod.fst h' ht
      continuous_snd continuous_fst
      (fun _ _ => rfl) (fun _ _ => rfl) (g j) (by positivity) ((hc j).mono fun _ hi => hi.2)

end MathlibExt.Dynamics.Ornstein
