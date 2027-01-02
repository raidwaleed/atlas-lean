/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Piecewise
import Mathlib.Topology.Sequences

/-!
# Maximal solutions of ordinary differential equations

This file proves global existence for continuous vector fields that are globally Lipschitz in the
state variable, and constructs maximal solutions for locally Lipschitz vector fields on open
subsets of spacetime.  The latter solutions eventually leave every compact subset at each finite
or infinite end of their interval of definition.
-/

@[expose] public section

open Filter Function Metric Set
open scoped NNReal Topology

/-- **Gluing solutions of an ODE.** Let $E$ be a real normed space, let
$v : \mathbb{R} \times E \to E$, let $I, J \subseteq \mathbb{R}$ be open, and let
$x, y : \mathbb{R} \to E$ satisfy $x'(t) = v(t, x(t))$ for every $t \in I$ and
$y'(t) = v(t, y(t))$ for every $t \in J$, with $x = y$ on $I \cap J$. Then there is
$z : \mathbb{R} \to E$ with $z = x$ on $I$, $z = y$ on $J$ and $z'(t) = v(t, z(t))$ for every
$t \in I \cup J$. -/
theorem hasDerivAt_piecewise_union_of_eqOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {x y : ℝ → E} {I J : Set ℝ}
    (hI : IsOpen I) (hJ : IsOpen J)
    (hx : ∀ t ∈ I, HasDerivAt x (v t (x t)) t)
    (hy : ∀ t ∈ J, HasDerivAt y (v t (y t)) t)
    (hxy : EqOn x y (I ∩ J)) :
    ∃ z : ℝ → E, EqOn z x I ∧ EqOn z y J ∧
      ∀ t ∈ I ∪ J, HasDerivAt z (v t (z t)) t := by
  classical
  refine ⟨I.piecewise x y, Set.piecewise_eqOn I x y, ?_, ?_⟩
  · intro t ht
    by_cases htI : t ∈ I
    · simp [Set.piecewise, htI, hxy ⟨htI, ht⟩]
    · simp [Set.piecewise, htI]
  intro t ht
  by_cases htI : t ∈ I
  · have heq : I.piecewise x y =ᶠ[𝓝 t] x := by
      filter_upwards [hI.mem_nhds htI] with u hu
      simp [Set.piecewise, hu]
    simpa [Set.piecewise, htI] using (hx t htI).congr_of_eventuallyEq heq
  · have htJ : t ∈ J := ht.resolve_left htI
    have heq : I.piecewise x y =ᶠ[𝓝 t] y := by
      filter_upwards [hJ.mem_nhds htJ] with u hu
      by_cases huI : u ∈ I
      · simp [Set.piecewise, huI, hxy ⟨huI, hu⟩]
      · simp [Set.piecewise, huI]
    simpa [Set.piecewise, htI] using (hy t htJ).congr_of_eventuallyEq heq

namespace MathlibExt.Analysis.ODE.MaximalSolutionWanted

private structure OdeMaximalSolutionOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set (ℝ × E)) (f : ℝ × E → E) (I : Set ℝ) (x : ℝ → E) : Prop where
  isOpen : IsOpen I
  ordConnected : I.OrdConnected
  graph_mem : ∀ t ∈ I, (t, x t) ∈ U
  hasDerivAt : ∀ t ∈ I, HasDerivAt x (f (t, x t)) t

private structure OdeMaximalCandidate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set (ℝ × E)) (f : ℝ × E → E) (t₀ : ℝ) (x₀ : E) where
  I : Set ℝ
  x : ℝ → E
  solution : OdeMaximalSolutionOn U f I x
  mem_domain : t₀ ∈ I
  initial : x t₀ = x₀

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (ℝ × E)} {f : ℝ × E → E}
  {I J : Set ℝ} {x y : ℝ → E} {t₀ : ℝ} {x₀ : E}

/-- `f` is locally Lipschitz in the state variable on `U`, uniformly in time: every point of `U`
has a neighborhood `s` and a constant `C ≥ 0` such that
`dist (f (t, x)) (f (t, y)) ≤ C * dist x y` whenever `(t, x)` and `(t, y)` lie in `s ∩ U`. -/
private def OdeLocallyLipschitz (U : Set (ℝ × E)) (f : ℝ × E → E) : Prop :=
  ∀ p ∈ U, ∃ C : NNReal, ∃ s ∈ nhds p, ∀ t : ℝ, ∀ x y : E, (t, x) ∈ s ∩ U → (t, y) ∈ s ∩ U →
    dist (f (t, x)) (f (t, y)) ≤ C * dist x y

omit [NormedSpace ℝ E] in
private lemma odeLocallyLipschitz_uncurry {g : ℝ → E → E} {L : NNReal}
    (hlip : ∀ t, LipschitzWith L (g t)) : OdeLocallyLipschitz Set.univ (Function.uncurry g) :=
  fun _ _ ↦ ⟨L, Set.univ, univ_mem, fun t x y _ _ ↦ (hlip t).dist_le_mul x y⟩

private lemma odeMaximalLocalFlow [CompleteSpace E]
    (hU : IsOpen U) (hf : ContinuousOn f U) (hlip : OdeLocallyLipschitz U f)
    {p : ℝ × E} (hp : p ∈ U) :
    ∃ W ∈ nhds p, ∃ ε > 0, ∀ q ∈ W, ∃ x : ℝ → E, x q.1 = q.2 ∧
      ∀ t ∈ Ioo (q.1 - ε) (q.1 + ε),
        (t, x t) ∈ U ∧ HasDerivAt x (f (t, x t)) t := by
  obtain ⟨C, s, hs, hC⟩ := hlip p hp
  have hfp : ContinuousAt f p := hf.continuousAt (hU.mem_nhds hp)
  have hnorm : {q | ‖f q‖ < ‖f p‖ + 1} ∈ nhds p :=
    hfp.norm (Iio_mem_nhds (lt_add_one ‖f p‖))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem hs (hU.mem_nhds hp)) hnorm)
  let B : ℝ := ‖f p‖ + 1
  have hB : 0 < B := by positivity
  let ε : ℝ := min (δ / 8) (δ / (8 * B))
  have hε : 0 < ε := by simp [ε, hδ, hB]
  have hε8 : ε ≤ δ / 8 := min_le_left _ _
  refine ⟨ball p (δ / 8), ball_mem_nhds p (by positivity), ε, hε, ?_⟩
  intro q hq
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hq
  let a : NNReal := ⟨δ / 2, by positivity⟩
  let r : NNReal := ⟨δ / 4, by positivity⟩
  let L : NNReal := ⟨B, hB.le⟩
  have hbox (t : ℝ) (ht : t ∈ Icc (q.1 - ε) (q.1 + ε))
      (y : E) (hy : y ∈ closedBall p.2 a) : (t, y) ∈ (s ∩ U) ∩ {z | ‖f z‖ < B} := by
    apply hball
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    have htq : dist t q.1 ≤ ε := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    have hy' : dist y p.2 ≤ δ / 2 := hy
    exact ⟨by linarith [dist_triangle t q.1 p.1], by dsimp only; linarith⟩
  have hqball : q.2 ∈ closedBall p.2 r := by
    change dist q.2 p.2 ≤ δ / 4
    linarith
  let q₀ : Icc (q.1 - ε) (q.1 + ε) := ⟨q.1, by simp [hε.le]⟩
  have hPL : IsPicardLindelof (fun t y ↦ f (t, y)) q₀ p.2 a r L C := by
    refine IsPicardLindelof.mk ?_ ?_ ?_ ?_
    · exact fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦
        hC t x y (hbox t ht x hx).1 (hbox t ht y hy).1
    · exact fun y hy ↦ hf.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht ↦ (hbox t ht y hy).1.2)
    · exact fun t ht y hy ↦ le_of_lt (hbox t ht y hy).2
    · change B * max ((q.1 + ε) - q.1) (q.1 - (q.1 - ε)) ≤ δ / 2 - δ / 4
      rw [add_sub_cancel_left, sub_sub_cancel, max_self]
      have he : ε ≤ δ / (8 * B) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at he
      linarith
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL hqball
  refine ⟨α.compProj, ?_, fun t ht ↦ ⟨?_, ?_⟩⟩
  · change α.compProj (q₀ : ℝ) = q.2
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  · exact (hbox t (Ioo_subset_Icc_self ht) _
      (α.compProj_mem_closedBall hPL.mul_max_le)).1.2
  · apply HasDerivWithinAt.hasDerivAt ?_ (Icc_mem_nhds ht.1 ht.2)
    apply (ODE.hasDerivWithinAt_picard_Icc q₀.2 hPL.continuousOn_uncurry
      α.continuous_compProj.continuousOn
      (fun _ _ ↦ α.compProj_mem_closedBall hPL.mul_max_le) q.2
      (Ioo_subset_Icc_self ht)).congr_of_mem _ (Ioo_subset_Icc_self ht)
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

private lemma odeMaximalLocalUnique (hlip : OdeLocallyLipschitz U f)
    (hx : OdeMaximalSolutionOn U f I x) (hy : OdeMaximalSolutionOn U f J y)
    {t : ℝ} (htI : t ∈ I) (htJ : t ∈ J) (heq : x t = y t) :
    x =ᶠ[nhds t] y := by
  obtain ⟨C, s, hs, hC⟩ := hlip (t, x t) (hx.graph_mem t htI)
  have hev {K : Set ℝ} {z : ℝ → E} (hz : OdeMaximalSolutionOn U f K z) (htK : t ∈ K)
      (he : x t = z t) : ∀ᶠ u in nhds t, HasDerivAt z (f (u, z u)) u ∧ (u, z u) ∈ s ∩ U := by
    rw [he] at hs
    filter_upwards [hz.isOpen.mem_nhds htK,
      (continuousAt_id.prodMk (hz.hasDerivAt t htK).continuousAt) hs] with u hu hus
    exact ⟨hz.hasDerivAt u hu, hus, hz.graph_mem u hu⟩
  exact ODE_solution_unique_of_eventually (K := C) (v := fun u z ↦ f (u, z))
    (s := fun u ↦ {z | (u, z) ∈ s ∩ U})
    (Filter.Eventually.of_forall fun u ↦ LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦
      hC u a b ha hb) (hev hx htI rfl) (hev hy htJ heq) heq

private lemma odeMaximalUniqueOn (hlip : OdeLocallyLipschitz U f)
    (hx : OdeMaximalSolutionOn U f I x) (hy : OdeMaximalSolutionOn U f J y)
    {t : ℝ} (htI : t ∈ I) (htJ : t ∈ J) (heq : x t = y t) :
    EqOn x y (I ∩ J) := by
  have hxc : ContinuousOn x (I ∩ J) := fun u hu ↦
    (hx.hasDerivAt u hu.1).continuousAt.continuousWithinAt
  have hyc : ContinuousOn y (I ∩ J) := fun u hu ↦
    (hy.hasDerivAt u hu.2).continuousAt.continuousWithinAt
  let A : Set ↥(I ∩ J) := {u | x u = y u}
  have hAclosed : IsClosed A := isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hxc)
    (continuousOn_iff_continuous_domRestrict.mp hyc)
  have hAopen : IsOpen A := isOpen_iff_mem_nhds.mpr fun u hu ↦
    continuousAt_subtype_val (odeMaximalLocalUnique hlip hx hy u.property.1 u.property.2 hu)
  let _ : PreconnectedSpace ↥(I ∩ J) :=
    Subtype.preconnectedSpace (hx.ordConnected.inter hy.ordConnected).isPreconnected
  have hA := IsClopen.eq_univ ⟨hAclosed, hAopen⟩ ⟨⟨t, htI, htJ⟩, heq⟩
  exact fun u hu ↦ (hA ▸ Set.mem_univ _ : (⟨u, hu⟩ : ↥(I ∩ J)) ∈ A)

private lemma odeMaximalSolutionOnGlue (hlip : OdeLocallyLipschitz U f)
    (hx : OdeMaximalSolutionOn U f I x) (hy : OdeMaximalSolutionOn U f J y)
    {t : ℝ} (htI : t ∈ I) (htJ : t ∈ J) (heq : x t = y t) :
    ∃ z : ℝ → E, OdeMaximalSolutionOn U f (I ∪ J) z ∧
      EqOn z x I ∧ EqOn z y J := by
  have hxy := odeMaximalUniqueOn hlip hx hy htI htJ heq
  obtain ⟨z, hzx, hzy, hzderiv⟩ := hasDerivAt_piecewise_union_of_eqOn
    (v := fun u w ↦ f (u, w)) (x := x) (y := y) (I := I) (J := J)
    hx.isOpen hy.isOpen hx.hasDerivAt hy.hasDerivAt hxy
  refine ⟨z, ⟨hx.isOpen.union hy.isOpen, ?_, ?_, hzderiv⟩, hzx, hzy⟩
  · exact (IsPreconnected.union t htI htJ hx.ordConnected.isPreconnected
      hy.ordConnected.isPreconnected).ordConnected
  · rintro u (hu | hu)
    · simpa only [hzx hu] using hx.graph_mem u hu
    · simpa only [hzy hu] using hy.graph_mem u hu

private lemma odeMaximalGreatestCandidate [CompleteSpace E]
    (hU : IsOpen U) (hmem : (t₀, x₀) ∈ U) (hf : ContinuousOn f U)
    (hlip : OdeLocallyLipschitz U f) :
    ∃ m : OdeMaximalCandidate U f t₀ x₀, ∀ c : OdeMaximalCandidate U f t₀ x₀,
      c.I ⊆ m.I := by
  let C := OdeMaximalCandidate U f t₀ x₀
  obtain ⟨W, hW, ε, hε, hflow⟩ := odeMaximalLocalFlow hU hf hlip hmem
  obtain ⟨x', hx₀, hx'⟩ := hflow (t₀, x₀) (mem_of_mem_nhds hW)
  let c₀ : C := ⟨Ioo (t₀ - ε) (t₀ + ε), x', ⟨isOpen_Ioo, ordConnected_Ioo,
    fun t ht ↦ (hx' t ht).1, fun t ht ↦ (hx' t ht).2⟩, by simp [hε], hx₀⟩
  let I : Set ℝ := ⋃ c : C, c.I
  have : Nonempty C := ⟨c₀⟩
  choose! pick pick_mem using fun t (ht : t ∈ I) ↦ Set.mem_iUnion.mp ht
  let x : ℝ → E := fun t ↦ (pick t).x t
  have hsubset (c : C) : c.I ⊆ I := Set.subset_iUnion (fun c : C ↦ c.I) c
  have hxeq (c : C) : EqOn x c.x c.I := fun t ht ↦
    (odeMaximalUniqueOn hlip c.solution (pick t).solution c.mem_domain (pick t).mem_domain
      (c.initial.trans (pick t).initial.symm) ⟨ht, pick_mem t (hsubset c ht)⟩).symm
  refine ⟨⟨I, x, ⟨isOpen_iUnion fun c ↦ c.solution.isOpen, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩,
    hsubset c₀ c₀.mem_domain, (hxeq c₀ c₀.mem_domain).trans c₀.initial⟩, hsubset⟩
  · exact (isPreconnected_iUnion ⟨t₀, Set.mem_iInter.2 fun c : C ↦ c.mem_domain⟩
      fun c : C ↦ c.solution.ordConnected.isPreconnected).ordConnected
  · obtain ⟨c, htc⟩ := Set.mem_iUnion.mp ht
    rw [hxeq c htc]
    exact c.solution.graph_mem t htc
  · obtain ⟨c, htc⟩ := Set.mem_iUnion.mp ht
    simpa only [hxeq c htc] using (c.solution.hasDerivAt t htc).congr_of_eventuallyEq
      ((hxeq c).eventuallyEq_of_mem (c.solution.isOpen.mem_nhds htc))

/-- Let `E` be a real Banach space and `U ⊆ ℝ × E` be open. Assume `f` is continuous on `U` and
every point of `U` has a neighborhood `s` and a constant `C ≥ 0` such that
`dist (f (t, x)) (f (t, y)) ≤ C * dist x y` whenever `(t, x)` and `(t, y)` lie in `s ∩ U`.
Let `m` be a solution candidate for the initial data `(t₀, x₀)` whose interval contains every
candidate interval for the same equation and initial data. If every `u n` lies in `m.I`, `u n`
tends to `b`, and `(u n, m.x (u n))` tends to `p ∈ U`, then `Ioo (b - δ) (b + δ) ⊆ m.I` for
some `δ > 0`. -/
private lemma odeMaximalClusterExtend [CompleteSpace E]
    (hU : IsOpen U) (hf : ContinuousOn f U) (hlip : OdeLocallyLipschitz U f)
    (m : OdeMaximalCandidate U f t₀ x₀)
    (hmax : ∀ c : OdeMaximalCandidate U f t₀ x₀, c.I ⊆ m.I)
    {b : ℝ} {u : ℕ → ℝ} {p : ℝ × E}
    (hu : ∀ n, u n ∈ m.I) (hut : Tendsto u atTop (nhds b))
    (hgraph : Tendsto (fun n ↦ (u n, m.x (u n))) atTop (nhds p)) (hp : p ∈ U) :
    ∃ δ > 0, Ioo (b - δ) (b + δ) ⊆ m.I := by
  obtain ⟨W, hW, ε, hε, hflow⟩ := odeMaximalLocalFlow hU hf hlip hp
  obtain ⟨n, hnW, hn⟩ := ((hgraph.eventually_mem hW).and
    (hut.eventually_mem (Ioo_mem_nhds (a := b - ε / 2) (b := b + ε / 2)
      (by linarith) (by linarith)))).exists
  obtain ⟨z, hz₀, hz⟩ := hflow (u n, m.x (u n)) hnW
  let J := Ioo (u n - ε) (u n + ε)
  have hzsol : OdeMaximalSolutionOn U f J z :=
    ⟨isOpen_Ioo, ordConnected_Ioo, fun t ht ↦ (hz t ht).1, fun t ht ↦ (hz t ht).2⟩
  obtain ⟨w, hw, hwm, -⟩ := odeMaximalSolutionOnGlue hlip m.solution hzsol
    (hu n) (by simp [J, hε]) hz₀.symm
  refine ⟨ε / 2, by positivity, fun t ht ↦
    hmax ⟨m.I ∪ J, w, hw, .inl m.mem_domain, (hwm m.mem_domain).trans m.initial⟩ (.inr ?_)⟩
  change u n - ε < t ∧ t < u n + ε
  constructor <;> linarith [ht.1, ht.2, hn.1, hn.2]

/-- Let `E` be a real Banach space and `U ⊆ ℝ × E` be open. Assume `f` is continuous on `U` and
locally Lipschitz in the state variable on `U`, uniformly in time. Let `m` be a solution candidate
for the initial data `(t₀, x₀)` whose interval contains every candidate interval for the same
equation and initial data. Then, for every compact `K ⊆ U`, the times `t ∈ m.I` with
`(t, m.x t) ∈ K` form a compact set. -/
private lemma odeMaximalIsCompactTimes [CompleteSpace E]
    (hU : IsOpen U) (hf : ContinuousOn f U) (hlip : OdeLocallyLipschitz U f)
    (m : OdeMaximalCandidate U f t₀ x₀)
    (hmax : ∀ c : OdeMaximalCandidate U f t₀ x₀, c.I ⊆ m.I)
    {K : Set (ℝ × E)} (hK : IsCompact K) (hKU : K ⊆ U) :
    IsCompact {t | t ∈ m.I ∧ (t, m.x t) ∈ K} := by
  refine IsSeqCompact.isCompact fun u hu ↦ ?_
  obtain ⟨p, hpK, φ, hφ, hp⟩ := hK.tendsto_subseq fun n ↦ (hu n).2
  have hb : Tendsto (u ∘ φ) atTop (nhds p.1) := (continuous_fst.tendsto p).comp hp
  obtain ⟨δ, hδ, hsub⟩ := odeMaximalClusterExtend hU hf hlip m hmax
    (fun n ↦ (hu (φ n)).1) hb hp (hKU hpK)
  have hbI : p.1 ∈ m.I := hsub ⟨by linarith, by linarith⟩
  have hx := (m.solution.hasDerivAt _ hbI).continuousAt.tendsto.comp hb
  have hpeq : p = (p.1, m.x p.1) := tendsto_nhds_unique hp (hb.prodMk_nhds hx)
  exact ⟨p.1, ⟨hbI, by rwa [← hpeq]⟩, φ, hφ, hb⟩

private lemma odeMaximalGlobalNotBddAbove [CompleteSpace E]
    {f : ℝ → E → E} {L : NNReal}
    (hfcont : Continuous (Function.uncurry f)) (hlip : ∀ t, LipschitzWith L (f t))
    (m : OdeMaximalCandidate Set.univ (Function.uncurry f) t₀ x₀)
    (hmax : ∀ c : OdeMaximalCandidate Set.univ (Function.uncurry f) t₀ x₀,
      c.I ⊆ m.I) :
    ¬BddAbove m.I := by
  intro hbounded
  let b := sSup m.I
  have hb : ∀ t ∈ m.I, t < b := fun t ht ↦ by
    obtain ⟨u, htu, hu⟩ := (m.solution.isOpen.eventually_mem ht).exists_gt
    exact htu.trans_le (le_csSup hbounded hu)
  have ht₀b : t₀ < b := hb _ m.mem_domain
  have hIco : Ico t₀ b ⊆ m.I := by
    intro t ht
    obtain ⟨u, hu, htu⟩ := exists_lt_of_lt_csSup (Set.nonempty_of_mem m.mem_domain) ht.2
    exact m.solution.ordConnected.out m.mem_domain hu ⟨ht.1, htu.le⟩
  have hfzero : Continuous (fun t : ℝ ↦ ‖f t (0 : E)‖) :=
    (hfcont.comp (continuous_id.prodMk continuous_const)).norm
  obtain ⟨M, hM⟩ := (isCompact_Icc.image hfzero).bddAbove
  have hbound : ∀ t ∈ Ico t₀ b, ∀ y, ‖f t y‖ ≤ (L : ℝ) * ‖y‖ + M := fun t ht y ↦
    (norm_le_norm_sub_add (f t y) (f t 0)).trans (add_le_add
      (by simpa only [dist_eq_norm, sub_zero] using (hlip t).dist_le_mul y 0)
      (hM ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩))
  have hMnonneg : 0 ≤ M := (norm_nonneg _).trans (hM ⟨t₀, ⟨le_rfl, ht₀b.le⟩, rfl⟩)
  let B := gronwallBound ‖x₀‖ (L : ℝ) M (b - t₀)
  have hstate : ∀ t ∈ Ico t₀ b, ‖m.x t‖ ≤ B := by
    intro t ht
    have hseg : ∀ u ∈ Icc t₀ t, u ∈ Ico t₀ b := fun u hu ↦ ⟨hu.1, hu.2.trans_lt ht.2⟩
    have hgronwall := norm_le_gronwallBound_of_norm_deriv_right_le
      (δ := ‖x₀‖) (K := (L : ℝ)) (ε := M)
      (fun u hu ↦ (m.solution.hasDerivAt u
        (hIco (hseg u hu))).continuousAt.continuousWithinAt)
      (fun u hu ↦ (m.solution.hasDerivAt u
        (hIco (hseg u ⟨hu.1, hu.2.le⟩))).hasDerivWithinAt)
      (by simp [m.initial]) (fun u hu ↦ hbound u (hseg u ⟨hu.1, hu.2.le⟩) _) t ⟨ht.1, le_rfl⟩
    exact hgronwall.trans
      (gronwallBound_mono (norm_nonneg _) hMnonneg L.2 (sub_le_sub_right ht.2.le t₀))
  have hBnonneg : 0 ≤ B := (norm_nonneg _).trans (hstate t₀ ⟨le_rfl, ht₀b⟩)
  have hxlip : LipschitzOnWith ⟨(L : ℝ) * B + M, by positivity⟩ m.x (Ico t₀ b) := by
    refine (convex_Ico t₀ b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht ↦ (m.solution.hasDerivAt t (hIco ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have h : ‖f t (m.x t)‖ ≤ L * B + M := (hbound t ht _).trans (by gcongr; exact hstate t ht)
    exact h
  obtain ⟨u, -, hu, hut⟩ := exists_seq_strictMono_tendsto' ht₀b
  have hu' : ∀ n, u n ∈ Ico t₀ b := fun n ↦ ⟨(hu n).1.le, (hu n).2⟩
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
    (hxlip.cauchySeq_comp hut.cauchySeq fun _ ⟨n, hn⟩ ↦ hn ▸ hu' n)
  obtain ⟨δ, hδ, hsub⟩ := odeMaximalClusterExtend isOpen_univ hfcont.continuousOn
    (odeLocallyLipschitz_uncurry hlip) m hmax (fun n ↦ hIco (hu' n)) hut
    (hut.prodMk_nhds hy) trivial
  exact (hb b (hsub ⟨by linarith, by linarith⟩)).false

end

/-- **Global existence and uniqueness for globally Lipschitz ODEs.** Let $E$ be a real Banach
space, let $f : \mathbb{R} \times E \to E$ be continuous, and let $L \ge 0$ be such that
$f(t, \cdot)$ is $L$-Lipschitz for every $t \in \mathbb{R}$. Then for every $t_0 \in \mathbb{R}$
and $x_0 \in E$ there is exactly one function $x : \mathbb{R} \to E$ with $x(t_0) = x_0$ and
$x'(t) = f(t, x(t))$ for every $t \in \mathbb{R}$.

Proof: local Picard--Lindelöf solutions are continued using the Gronwall bound of Teschl's
Theorem 2.17 and the extension criterion of Lemma 2.14.  Time reversal supplies the
negative-time solution, and global Gronwall uniqueness identifies every solution with the glued
one.

Proves `Wanted` entry `ode_global_exists_of_global_lipschitz`.

Sources: `Mathlib/docs/undergrad.yaml`, section `Multivariable calculus` /
`Differential equations`, entry `maximal solutions` (unmapped);
G. Teschl, Ordinary Differential Equations and Dynamical Systems, Section 2.2;
stable ref https://en.wikipedia.org/wiki/Picard%E2%80%93Lindel%C3%B6f_theorem.
-/
theorem ode_global_exists_of_global_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (L : NNReal)
    (hfcont : Continuous (Function.uncurry f))
    (hlip : ∀ t, LipschitzWith L (f t)) :
    ∃! x : ℝ → E, x t₀ = x₀ ∧ ∀ t, HasDerivAt x (f t (x t)) t := by
  have hlocal := odeLocallyLipschitz_uncurry hlip
  obtain ⟨m, hmax⟩ := odeMaximalGreatestCandidate (t₀ := t₀) (x₀ := x₀)
    isOpen_univ trivial hfcont.continuousOn hlocal
  have hmUnbounded := odeMaximalGlobalNotBddAbove hfcont hlip m hmax
  let g : ℝ → E → E := fun t x ↦ -f (-t) x
  have hgcont : Continuous (Function.uncurry g) := by
    change Continuous (fun p : ℝ × E ↦ -f (-p.1) p.2)
    fun_prop
  have hglip : ∀ t, LipschitzWith L (g t) := fun t ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [g, dist_neg_neg] using (hlip (-t)).dist_le_mul x y
  obtain ⟨mr, hmaxr⟩ := odeMaximalGreatestCandidate (t₀ := -t₀) (x₀ := x₀)
    isOpen_univ trivial hgcont.continuousOn (odeLocallyLipschitz_uncurry hglip)
  have hmrUnbounded := odeMaximalGlobalNotBddAbove hgcont hglip mr hmaxr
  let J : Set ℝ := {t | -t ∈ mr.I}
  have hJord : J.OrdConnected := ⟨fun a ha b hb t ht ↦
    mr.solution.ordConnected.out hb ha ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩⟩
  have hysol : OdeMaximalSolutionOn Set.univ (Function.uncurry f) J fun t ↦ mr.x (-t) := {
    isOpen := mr.solution.isOpen.preimage continuous_id.neg
    ordConnected := hJord
    graph_mem := fun _ _ ↦ trivial
    hasDerivAt := fun t ht ↦ by
      have h := (mr.solution.hasDerivAt (-t) ht).scomp t (hasDerivAt_neg t)
      simpa only [g, Function.comp_def, Function.uncurry_apply_pair, neg_neg, neg_smul,
        one_smul] using h }
  obtain ⟨z, hzsol, hzm, -⟩ := odeMaximalSolutionOnGlue hlocal m.solution hysol
    m.mem_domain mr.mem_domain (m.initial.trans mr.initial.symm)
  have hall : ∀ t : ℝ, t ∈ m.I ∪ J := by
    intro t
    rcases le_total t₀ t with ht | ht
    · obtain ⟨u, hu, htu⟩ := not_bddAbove_iff.mp hmUnbounded t
      exact Or.inl (m.solution.ordConnected.out m.mem_domain hu ⟨ht, htu.le⟩)
    · obtain ⟨u, hu, htu⟩ := not_bddAbove_iff.mp hmrUnbounded (-t)
      exact Or.inr (mr.solution.ordConnected.out mr.mem_domain hu ⟨neg_le_neg ht, htu.le⟩)
  have hzinitial : z t₀ = x₀ := (hzm m.mem_domain).trans m.initial
  have hzderiv : ∀ t, HasDerivAt z (f t (z t)) t := fun t ↦ hzsol.hasDerivAt t (hall t)
  exact ⟨z, ⟨hzinitial, hzderiv⟩, fun w hw ↦
    ODE_solution_unique_univ (K := L) (v := f) (s := fun _ ↦ Set.univ)
      (fun t ↦ (hlip t).lipschitzOnWith) (fun t ↦ ⟨hw.2 t, trivial⟩)
      (fun t ↦ ⟨hzderiv t, trivial⟩) (hw.1.trans hzinitial.symm)⟩

/-- **Solutions of locally Lipschitz ODEs that leave every compact set.** Let $E$ be a real
Banach space, let $U \subseteq \mathbb{R} \times E$ be open, let $(t_0, x_0) \in U$, and let
$f : \mathbb{R} \times E \to E$ be continuous on $U$ and locally Lipschitz in the state variable,
uniformly in time: every $p \in U$ has a neighbourhood $N$ and a constant $C \ge 0$ such that
$\|f(t, u) - f(t, w)\| \le C \|u - w\|$ whenever $(t, u)$ and $(t, w)$ lie in $N \cap U$. Then
there are an open interval $I$ (possibly unbounded) containing $t_0$ and a function
$x : \mathbb{R} \to E$ with $x(t_0) = x_0$ such that $(t, x(t)) \in U$ and
$x'(t) = f(t, x(t))$ for every $t \in I$, and such that for every compact $K \subseteq U$ there
are $c_1, c_2 \in I$ with $(t, x(t)) \notin K$ for every $t \in I$ with $t \ge c_1$ and for
every $t \in I$ with $t \le c_2$.

Proof: local Picard--Lindelöf solutions are glued by uniqueness into Teschl's maximal solution
(Theorem 2.13).  A compactly recurrent finite endpoint extends by Lemma 2.14, giving the two exit
statements of Corollaries 2.15--2.16.

Proves `Wanted` entry `ode_maximal_solution_exit_compact`.

Sources: `Mathlib/docs/undergrad.yaml`, section `Multivariable calculus` /
`Differential equations`, entries `maximal solutions` and
`exit theorem of a compact subspace` (unmapped);
G. Teschl, Ordinary Differential Equations and Dynamical Systems,
Section 2.4.
-/
theorem ode_maximal_solution_exit_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (U : Set (ℝ × E)) (f : ℝ × E → E) (t₀ : ℝ) (x₀ : E)
    (hU : IsOpen U) (hmem : (t₀, x₀) ∈ U)
    (hf : ContinuousOn f U)
    (hlip : ∀ p ∈ U, ∃ C : NNReal, ∃ s ∈ nhds p,
      ∀ t : ℝ, ∀ x y : E, (t, x) ∈ s ∩ U → (t, y) ∈ s ∩ U →
        dist (f (t, x)) (f (t, y)) ≤ C * dist x y) :
    ∃ I : Set ℝ, ∃ x : ℝ → E, x t₀ = x₀ ∧ IsOpen I ∧ t₀ ∈ I ∧
      (∀ t₁ ∈ I, ∀ t₂ ∈ I, Set.Icc t₁ t₂ ⊆ I) ∧
      (∀ t ∈ I, (t, x t) ∈ U ∧ HasDerivAt x (f (t, x t)) t) ∧
      ∀ K : Set (ℝ × E), IsCompact K → K ⊆ U →
        (∃ c ∈ I, ∀ t ∈ I, c ≤ t → (t, x t) ∉ K) ∧
        ∃ c ∈ I, ∀ t ∈ I, t ≤ c → (t, x t) ∉ K := by
  obtain ⟨m, hmax⟩ := odeMaximalGreatestCandidate hU hmem hf hlip
  refine ⟨m.I, m.x, m.initial, m.solution.isOpen, m.mem_domain,
    fun t₁ ht₁ t₂ ht₂ ↦ m.solution.ordConnected.out ht₁ ht₂,
    fun t ht ↦ ⟨m.solution.graph_mem t ht, m.solution.hasDerivAt t ht⟩, fun K hK hKU ↦ ?_⟩
  have hT := odeMaximalIsCompactTimes hU hf hlip m hmax hK hKU
  rcases Set.eq_empty_or_nonempty {t | t ∈ m.I ∧ (t, m.x t) ∈ K} with h | h
  · have hempty : ∀ t ∈ m.I, (t, m.x t) ∉ K := fun t ht htK ↦
      Set.eq_empty_iff_forall_notMem.mp h t ⟨ht, htK⟩
    exact ⟨⟨t₀, m.mem_domain, fun t ht _ ↦ hempty t ht⟩,
      t₀, m.mem_domain, fun t ht _ ↦ hempty t ht⟩
  · obtain ⟨a, ha, haK⟩ := hT.exists_isGreatest h
    obtain ⟨b, hb, hbK⟩ := hT.exists_isLeast h
    obtain ⟨c, hac, hc⟩ := (m.solution.isOpen.eventually_mem ha.1).exists_gt
    obtain ⟨d, hdb, hd⟩ := (m.solution.isOpen.eventually_mem hb.1).exists_lt
    exact ⟨⟨c, hc, fun t ht hct htK ↦ (hac.trans_le hct).not_ge (haK ⟨ht, htK⟩)⟩,
      d, hd, fun t ht htd htK ↦ (htd.trans_lt hdb).not_ge (hbK ⟨ht, htK⟩)⟩

end MathlibExt.Analysis.ODE.MaximalSolutionWanted
