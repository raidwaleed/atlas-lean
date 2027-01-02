/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.ConditionalMutualInformation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ZMod.Defs
import MathlibExt.Combinatorics.SimpleGraph.Brooks
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Prod
import MathlibExt.InformationTheory.ConditionalEntropy
import MathlibExt.InformationTheory.InformationMeasures

/-!
# Independent pairs with cycles as supports give torus grids

Throughout: all sets of values are finite. The support graph of a pair `(X₁, X₂)` has the pairs of
values of positive probability as vertices, and two of them are adjacent if they differ in exactly
one coordinate; the graph of a quadruple is defined in the same way.

* `HasCycleExtension p`: the pair with the law `p` has a common extension with a fair bit `U` that
  is independent of each of the two variables, such that any two of `X₁`, `X₂`, `U` determine the
  third one. This is written as equalities of entropies.
* `quadrupleGraph P`: the graph of a quadruple `((X₁, X₂), (Y₁, Y₂))` with the law `P`.
* `torusGrid m n`: the grid on `ℤ / m ℤ × ℤ / n ℤ`.
* `quadrupleGraph_component_iso_torusGrid`: if the pairs `(X₁, X₂)` and `(Y₁, Y₂)` are independent
  and both have such an extension, then every connected component of the graph of the quadruple is
  isomorphic to `torusGrid (2 a) (2 b)` for some `a, b ≥ 2`.

For the proof, the bit `U` is a function of the pair. For a value of `X₁` of positive probability,
each value of the bit occurs with exactly one value of `X₂`, and the same holds with `X₁` and `X₂`
exchanged. So in the graph of a pair every vertex has two neighbours, and adjacent vertices have
different bits: the components are cycles of even length at least `4`. The graph of the quadruple is
the box product of the two graphs, and its components are the products of their components.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace InformationTheory

/-- For a law `q` on a finite set and a map `f` to a finite set, if the image of `q` under `f` has
the same Shannon entropy as `q`, then `f` is injective on the points of positive mass. -/
private theorem injOn_of_shannonEntropy_map_eq {S T : Type*} [Fintype S] [Fintype T] (q : PMF S)
    (f : S → T) (h : shannonEntropy (q.map f) = shannonEntropy q) {s s' : S} (hs : q s ≠ 0)
    (hs' : q s' ≠ 0) (hf : f s = f s') : s = s' := by
  classical
  set r := q.map f with hr
  have hrt (t : T) : (r t).toReal = ∑ s with f s = t, (q s).toReal := by
    rw [← ENNReal.toReal_sum fun s _ => q.apply_ne_top s, hr, PMF.map_apply, tsum_fintype,
      Finset.sum_filter]
    simp only [eq_comm]
  have hsum : ∑ t, Real.negMulLog (r t).toReal =
      ∑ s, (q s).toReal * -Real.log (r (f s)).toReal := by
    rw [← Finset.sum_fiberwise (s := univ) (g := f)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Real.negMulLog, hrt t, neg_mul, ← mul_neg, Finset.sum_mul, ← hrt t]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [(Finset.mem_filter.mp hs).2]
  have hle (s : S) : (q s).toReal ≤ (r (f s)).toReal := by
    rw [hrt]
    exact Finset.single_le_sum (f := fun s => (q s).toReal) (fun _ _ => ENNReal.toReal_nonneg)
      (Finset.mem_filter.mpr ⟨mem_univ s, rfl⟩)
  have hterm (s : S) : (q s).toReal * -Real.log (r (f s)).toReal ≤ Real.negMulLog (q s).toReal := by
    rw [Real.negMulLog, neg_mul, ← mul_neg]
    rcases (ENNReal.toReal_nonneg (a := q s)).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log h0 (hle s))) h0.le
  have heq : ∑ s, (q s).toReal * -Real.log (r (f s)).toReal = ∑ s, Real.negMulLog (q s).toReal := by
    rw [← hsum]
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    simpa only [shannonEntropy, div_left_inj₀ hlog] using h
  have hall := (Finset.sum_eq_sum_iff_of_le fun s _ => hterm s).mp heq
  have hpos {s : S} (h : q s ≠ 0) : 0 < (q s).toReal := ENNReal.toReal_pos h (q.apply_ne_top s)
  have hmass : (r (f s)).toReal = (q s).toReal := by
    have h1 := hall s (mem_univ s)
    rw [Real.negMulLog, neg_mul, ← mul_neg] at h1
    have h2 := neg_injective (mul_left_cancel₀ (hpos hs).ne' h1)
    exact Real.log_injOn_pos ((hpos hs).trans_le (hle s)) (hpos hs) h2
  by_contra hne
  have h3 : (q s).toReal + (q s').toReal ≤ (r (f s)).toReal := by
    rw [hrt, ← Finset.sum_pair (f := fun s => (q s).toReal) hne]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => ENNReal.toReal_nonneg
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    · rw [Finset.mem_singleton.mp hx]
      simp [hf]
  linarith [hpos hs']

/-- For a law `q` on a product of two finite sets, if the Shannon entropy of `q` is the sum of those
of its marginals, then `q` is the product of its marginals. -/
private theorem apply_eq_mul_of_shannonEntropy_eq {S T : Type*} [Fintype S] [Fintype T]
    (q : PMF (S × T))
    (h : shannonEntropy q = shannonEntropy (q.map Prod.fst) + shannonEntropy (q.map Prod.snd))
    (s : S) (t : T) : q (s, t) = (q.map Prod.fst) s * (q.map Prod.snd) t := by
  have h1 : finiteMutualInformation q = 0 := by
    rw [finiteMutualInformation_eq, h, sub_self]
  let : MeasurableSpace S := ⊤
  let : MeasurableSpace T := ⊤
  have : MeasurableSingletonClass S := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have : MeasurableSingletonClass T := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hac : q.toMeasure ≪ (q.map Prod.fst).toMeasure.prod (q.map Prod.snd).toMeasure := by
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [PMF.toMeasure_apply_eq_zero_iff _ hA, Set.disjoint_left]
    intro w hw hwA
    have h2 := measure_mono_null (Set.singleton_subset_iff.mpr hwA) h0
    rw [← Set.singleton_prod_singleton (a := w.1) (b := w.2), Measure.prod_prod,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_eq_zero] at h2
    rcases h2 with h2 | h2
    · exact hw (le_antisymm (h2 ▸ le_map_apply q Prod.fst w) zero_le)
    · exact hw (le_antisymm (h2 ▸ le_map_apply q Prod.snd w) zero_le)
  rw [finiteMutualInformation_eq_toReal_klDiv_div_log_two, div_eq_zero_iff,
    or_iff_left (Real.log_pos one_lt_two).ne', ENNReal.toReal_eq_zero_iff,
    or_iff_left (klDiv_ne_top hac Integrable.of_finite), klDiv_eq_zero_iff] at h1
  have h3 := congrArg (fun μ : Measure (S × T) => μ {(s, t)}) h1
  rwa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h3

/-- **Extension of a pair by a fair bit that any two variables determine.** Let `p` be the law of a
pair `(A, B)` of random variables with finite sets of values, and write `H` for the Shannon entropy
in bits. The predicate says that there is a joint law `q` of `(A, B, U)` in which `(A, B)` has the
law `p`, the variable `U` takes the values `true` and `false` with probability `1 / 2` each, and

* `H(A, U) = H(A) + H(U)` and `H(B, U) = H(B) + H(U)`;
* `H(A, B, U) = H(A, U) = H(B, U) = H(A, B)`.

Source: C. T. Li, *The undecidability of conditional affine information inequalities and conditional
independence implication with a binary constraint*, IEEE Transactions on Information Theory 68
(2022), 7685–7701, Section IV-A (not read; unverified). -/
@[expose] def HasCycleExtension {A B : Type*} [Fintype A] [Fintype B] (p : PMF (A × B)) : Prop :=
  ∃ q : PMF ((A × B) × Bool), q.map Prod.fst = p ∧ (∀ u, (q.map Prod.snd) u = 2⁻¹) ∧
    shannonEntropy (q.map fun w => (w.1.1, w.2)) =
      shannonEntropy (p.map Prod.fst) + shannonEntropy (q.map Prod.snd) ∧
    shannonEntropy (q.map fun w => (w.1.2, w.2)) =
      shannonEntropy (p.map Prod.snd) + shannonEntropy (q.map Prod.snd) ∧
    shannonEntropy q = shannonEntropy (q.map fun w => (w.1.1, w.2)) ∧
    shannonEntropy (q.map fun w => (w.1.1, w.2)) = shannonEntropy (q.map fun w => (w.1.2, w.2)) ∧
    shannonEntropy (q.map fun w => (w.1.2, w.2)) = shannonEntropy p

/-- If the law `p` on a product of finite sets satisfies `HasCycleExtension`, then the pairs of
positive mass can be colored with two colors such that for every such pair `(a, b)` and every color
there is exactly one pair of positive mass of this color with first entry `a`, and exactly one with
second entry `b`. -/
private theorem HasCycleExtension.exists_coloring {A B : Type*} [Fintype A] [Fintype B]
    {p : PMF (A × B)} (hp : HasCycleExtension p) :
    ∃ χ : A × B → Bool,
      (∀ a b, p (a, b) ≠ 0 → ∀ u, ∃! b', p (a, b') ≠ 0 ∧ χ (a, b') = u) ∧
      ∀ a b, p (a, b) ≠ 0 → ∀ u, ∃! a', p (a', b) ≠ 0 ∧ χ (a', b) = u := by
  classical
  obtain ⟨q, hq, hu, h1, h2, h3, h4, h5⟩ := hp
  -- the three pairs determine the triple
  have i1 {w w' : (A × B) × Bool} (hw : q w ≠ 0) (hw' : q w' ≠ 0) (ha : w.1.1 = w'.1.1)
      (hc : w.2 = w'.2) : w = w' :=
    injOn_of_shannonEntropy_map_eq q (fun w => (w.1.1, w.2)) h3.symm hw hw' (Prod.ext ha hc)
  have i2 {w w' : (A × B) × Bool} (hw : q w ≠ 0) (hw' : q w' ≠ 0) (hb : w.1.2 = w'.1.2)
      (hc : w.2 = w'.2) : w = w' :=
    injOn_of_shannonEntropy_map_eq q (fun w => (w.1.2, w.2)) (h4.symm.trans h3.symm) hw hw'
      (Prod.ext hb hc)
  have i3 {w w' : (A × B) × Bool} (hw : q w ≠ 0) (hw' : q w' ≠ 0) (hab : w.1 = w'.1) : w = w' :=
    injOn_of_shannonEntropy_map_eq q Prod.fst (by rw [hq, ← h5, ← h4, h3]) hw hw' hab
  have hsupp (e : A × B) : p e ≠ 0 ↔ ∃ u, q (e, u) ≠ 0 := by
    rw [← hq, ← PMF.mem_support_iff, PMF.mem_support_map_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, hw⟩
    · rintro ⟨u, hu⟩
      exact ⟨(e, u), hu, rfl⟩
  -- the first letter is independent of the color, and so is the second
  have m1 : (q.map fun w => (w.1.1, w.2)).map Prod.fst = p.map Prod.fst := by
    rw [← hq, PMF.map_comp, PMF.map_comp]
    rfl
  have m1' : (q.map fun w => (w.1.1, w.2)).map Prod.snd = q.map Prod.snd := by
    rw [PMF.map_comp]
    rfl
  have m2 : (q.map fun w => (w.1.2, w.2)).map Prod.fst = p.map Prod.snd := by
    rw [← hq, PMF.map_comp, PMF.map_comp]
    rfl
  have m2' : (q.map fun w => (w.1.2, w.2)).map Prod.snd = q.map Prod.snd := by
    rw [PMF.map_comp]
    rfl
  have hhalf : (2 : ℝ≥0∞)⁻¹ ≠ 0 := by simp
  have e1 (a : A) (b : B) (hab : p (a, b) ≠ 0) (u : Bool) : ∃ b', q ((a, b'), u) ≠ 0 := by
    have h := apply_eq_mul_of_shannonEntropy_eq (q.map fun w => (w.1.1, w.2))
      (by rw [m1, m1']; exact h1) a u
    rw [m1, m1', hu] at h
    have h0 : (p.map Prod.fst) a ≠ 0 := fun h0 =>
      hab (le_antisymm (h0 ▸ le_map_apply p Prod.fst (a, b)) zero_le)
    have h' : (q.map fun w => (w.1.1, w.2)) (a, u) ≠ 0 := by
      rw [h]
      exact mul_ne_zero h0 hhalf
    obtain ⟨⟨⟨a', b'⟩, u'⟩, hw, hwe⟩ :=
      (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr h')
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hwe
    exact ⟨b', hw⟩
  have e2 (a : A) (b : B) (hab : p (a, b) ≠ 0) (u : Bool) : ∃ a', q ((a', b), u) ≠ 0 := by
    have h := apply_eq_mul_of_shannonEntropy_eq (q.map fun w => (w.1.2, w.2))
      (by rw [m2, m2']; exact h2) b u
    rw [m2, m2', hu] at h
    have h0 : (p.map Prod.snd) b ≠ 0 := fun h0 =>
      hab (le_antisymm (h0 ▸ le_map_apply p Prod.snd (a, b)) zero_le)
    have h' : (q.map fun w => (w.1.2, w.2)) (b, u) ≠ 0 := by
      rw [h]
      exact mul_ne_zero h0 hhalf
    obtain ⟨⟨⟨a', b'⟩, u'⟩, hw, hwe⟩ :=
      (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr h')
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hwe
    exact ⟨a', hw⟩
  let χ : A × B → Bool := fun e => decide (q (e, true) ≠ 0)
  have hχ (e : A × B) (he : p e ≠ 0) (u : Bool) : χ e = u ↔ q (e, u) ≠ 0 := by
    obtain ⟨v, hv⟩ := (hsupp e).mp he
    have key (u' : Bool) (h : q (e, u') ≠ 0) : u' = v := congrArg Prod.snd (i3 h hv rfl)
    have hχv : χ e = v := by
      cases v with
      | true => exact decide_eq_true hv
      | false => exact decide_eq_false fun h => absurd (key true h) (by decide)
    rw [hχv]
    exact ⟨fun h => h ▸ hv, fun h => (key u h).symm⟩
  refine ⟨χ, fun a b hab u => ?_, fun a b hab u => ?_⟩
  · obtain ⟨b', hb'⟩ := e1 a b hab u
    have hp' : p (a, b') ≠ 0 := (hsupp _).mpr ⟨u, hb'⟩
    refine ⟨b', ⟨hp', (hχ _ hp' u).mpr hb'⟩, fun c hc => ?_⟩
    exact congrArg (fun w : (A × B) × Bool => w.1.2) (i1 ((hχ _ hc.1 u).mp hc.2) hb' rfl rfl)
  · obtain ⟨a', ha'⟩ := e2 a b hab u
    have hp' : p (a', b) ≠ 0 := (hsupp _).mpr ⟨u, ha'⟩
    refine ⟨a', ⟨hp', (hχ _ hp' u).mpr ha'⟩, fun c hc => ?_⟩
    exact congrArg (fun w : (A × B) × Bool => w.1.1) (i2 ((hχ _ hc.1 u).mp hc.2) ha' rfl rfl)

/-! ### Graphs -/

open SimpleGraph

section Graphs

variable {A B : Type*}

/-- The graph on the pairs of positive mass under `p` in which two pairs are adjacent if they differ
in exactly one entry. -/
private def pairGraph (p : PMF (A × B)) : SimpleGraph {e : A × B // p e ≠ 0} where
  Adj e f := (e.1.1 = f.1.1 ∧ e.1.2 ≠ f.1.2) ∨ (e.1.1 ≠ f.1.1 ∧ e.1.2 = f.1.2)
  symm.symm _ _ h := h.imp (fun h => ⟨h.1.symm, h.2.symm⟩) fun h => ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.elim (fun h => h.2 rfl) fun h => h.1 rfl

/-- If the law `p` on a product of finite sets satisfies `HasCycleExtension`, then every connected
component of its graph is a cycle of length `2 m` for some `m ≥ 2`. -/
private theorem pairGraph_component [Fintype A] [Fintype B] {p : PMF (A × B)}
    (hp : HasCycleExtension p) (c : (pairGraph p).ConnectedComponent) :
    ∃ m, 2 ≤ m ∧ Nonempty (c.toSimpleGraph ≃g cycleGraph (2 * m)) := by
  classical
  obtain ⟨χ, h1, h2⟩ := hp.exists_coloring
  -- adjacent vertices have different colors
  have hcol {e f : {e : A × B // p e ≠ 0}} (h : (pairGraph p).Adj e f) : χ e.1 ≠ χ f.1 := by
    obtain ⟨⟨a, b⟩, he⟩ := e
    obtain ⟨⟨a', b'⟩, hf⟩ := f
    intro hc
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · obtain rfl : a = a' := h
      exact h' ((h1 a b he (χ (a, b))).unique ⟨he, rfl⟩ ⟨hf, hc.symm⟩)
    · obtain rfl : b = b' := h'
      exact h ((h2 a b he (χ (a, b))).unique ⟨he, rfl⟩ ⟨hf, hc.symm⟩)
  have hdeg (v : c.supp) : c.toSimpleGraph.degree v = 2 := by
    obtain ⟨⟨⟨a, b⟩, he⟩, hv⟩ := v
    obtain ⟨b', ⟨hb', hb'c⟩, hb'u⟩ := h1 a b he (!χ (a, b))
    obtain ⟨a', ⟨ha', ha'c⟩, ha'u⟩ := h2 a b he (!χ (a, b))
    have hbb : b ≠ b' := by
      rintro rfl
      exact absurd hb'c (by simp)
    have haa : a ≠ a' := by
      rintro rfl
      exact absurd ha'c (by simp)
    have adj1 : (pairGraph p).Adj ⟨(a, b), he⟩ ⟨(a, b'), hb'⟩ := Or.inl ⟨rfl, hbb⟩
    have adj2 : (pairGraph p).Adj ⟨(a, b), he⟩ ⟨(a', b), ha'⟩ := Or.inr ⟨haa, rfl⟩
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_two]
    refine ⟨⟨⟨(a, b'), hb'⟩, (c.mem_supp_congr_adj adj1).mp hv⟩,
      ⟨⟨(a', b), ha'⟩, (c.mem_supp_congr_adj adj2).mp hv⟩, ?_, ?_⟩
    · intro h
      exact haa (congrArg (fun v : c.supp => v.1.1.1) h)
    · ext ⟨⟨⟨x, y⟩, hf⟩, hw⟩
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        have h' : (pairGraph p).Adj ⟨(a, b), he⟩ ⟨(x, y), hf⟩ := h
        have hne : χ (x, y) = !χ (a, b) := by
          have := hcol h'
          revert this
          simp only
          cases χ (a, b) <;> cases χ (x, y) <;> simp
        rcases h' with ⟨h, -⟩ | ⟨-, h⟩
        · obtain rfl : a = x := h
          obtain rfl := hb'u y ⟨hf, hne⟩
          exact Or.inl rfl
        · obtain rfl : b = y := h
          obtain rfl := ha'u x ⟨hf, hne⟩
          exact Or.inr rfl
      · rintro (h | h)
        · rw [h]
          exact adj1
        · rw [h]
          exact adj2
  have hconn : c.toSimpleGraph.Connected := c.connected_toSimpleGraph
  obtain ⟨φ⟩ :=
    MathlibExt.Combinatorics.SimpleGraph.BrooksWanted.nonempty_iso_cycleGraph_of_two_regular
      c.toSimpleGraph hconn hdeg
  set n := Fintype.card c.supp
  obtain ⟨v⟩ := hconn.nonempty
  have hn : 2 < n := by
    have h := degree_lt_card_verts (G := c.toSimpleGraph) v
    rwa [hdeg v] at h
  have heven : Even n := by
    by_contra hodd
    have hc : (cycleGraph n).Colorable 2 := by
      have h : (cycleGraph n).Coloring Bool :=
        Coloring.mk (fun i => χ (φ.symm i).1.1) fun {i j} hij =>
          hcol (show (pairGraph p).Adj (φ.symm i).1 (φ.symm j).1 from
            φ.symm.map_adj_iff.mpr hij)
      simpa using h.colorable
    have h3 := chromaticNumber_cycleGraph_of_odd n hn.le (Nat.not_even_iff_odd.mp hodd)
    have h4 := hc.chromaticNumber_le
    rw [h3] at h4
    exact absurd h4 (by decide)
  obtain ⟨m, hm⟩ := heven
  have hm' : n = 2 * m := by omega
  refine ⟨m, by omega, ?_⟩
  rw [← hm']
  exact ⟨φ⟩

/-- If a graph `Q` is isomorphic to the box product of `G` and `H`, then every connected component
of `Q` is isomorphic to the box product of a component of `G` and a component of `H`. -/
private theorem component_boxProd {U V W : Type*} {Q : SimpleGraph W} {G : SimpleGraph U}
    {H : SimpleGraph V} (φ : Q ≃g G □ H) (c : Q.ConnectedComponent) :
    ∃ (d : G.ConnectedComponent) (e : H.ConnectedComponent),
      Nonempty (c.toSimpleGraph ≃g d.toSimpleGraph □ e.toSimpleGraph) := by
  classical
  obtain ⟨w₀, rfl⟩ := c.exists_rep
  set d := G.connectedComponentMk (φ w₀).1 with hd
  set e := H.connectedComponentMk (φ w₀).2 with he
  have key (w : W) : w ∈ (Q.connectedComponentMk w₀).supp ↔
      (φ w).1 ∈ d.supp ∧ (φ w).2 ∈ e.supp := by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.mem_supp_iff,
      ConnectedComponent.mem_supp_iff, hd, he, ConnectedComponent.eq, ConnectedComponent.eq,
      ConnectedComponent.eq, ← φ.reachable_iff]
    constructor
    · rintro ⟨p⟩
      exact ⟨⟨p.ofBoxProdLeft⟩, ⟨p.ofBoxProdRight⟩⟩
    · rintro ⟨⟨p⟩, ⟨q⟩⟩
      exact ⟨(p.boxProdLeft H (φ w).2).append (q.boxProdRight G (φ w₀).1)⟩
  refine ⟨d, e, ⟨{
    toFun := fun w => (⟨(φ w.1).1, ((key w.1).mp w.2).1⟩, ⟨(φ w.1).2, ((key w.1).mp w.2).2⟩)
    invFun := fun v => ⟨φ.symm (v.1.1, v.2.1), (key _).mpr (by
      rw [φ.apply_symm_apply]
      exact ⟨v.1.2, v.2.2⟩)⟩
    left_inv := fun w => Subtype.ext (by simp)
    right_inv := fun v => by simp
    map_rel_iff' := ?_ }⟩⟩
  intro w w'
  have h : (G □ H).Adj (φ w.1) (φ w'.1) ↔ Q.Adj w.1 w'.1 := φ.map_adj_iff
  rw [boxProd_adj] at h
  change _ ↔ Q.Adj w.1 w'.1
  rw [← h, boxProd_adj]
  exact or_congr (and_congr Iff.rfl Subtype.ext_iff) (and_congr Iff.rfl Subtype.ext_iff)

/-- **Torus grid.** The graph on `ℤ / m ℤ × ℤ / n ℤ` in which two distinct vertices are adjacent if
they agree in one coordinate and differ by `1` or `-1` in the other one. -/
@[expose] def torusGrid (m n : ℕ) : SimpleGraph (ZMod m × ZMod n) where
  Adj v w := v ≠ w ∧ ((v.1 = w.1 ∧ (w.2 = v.2 + 1 ∨ w.2 = v.2 - 1)) ∨
    (v.2 = w.2 ∧ (w.1 = v.1 + 1 ∨ w.1 = v.1 - 1)))
  symm.symm v w h := by
    refine ⟨h.1.symm, h.2.imp (fun h => ⟨h.1.symm, ?_⟩) fun h => ⟨h.1.symm, ?_⟩⟩
    · rcases h.2 with h | h
      · exact Or.inr (by rw [h, add_sub_cancel_right])
      · exact Or.inl (by rw [h, sub_add_cancel])
    · rcases h.2 with h | h
      · exact Or.inr (by rw [h, add_sub_cancel_right])
      · exact Or.inl (by rw [h, sub_add_cancel])
  loopless.irrefl _ h := h.1 rfl

/-- For natural numbers `m` and `n`, the box product of the cycle graphs on `m + 2` and `n + 2`
vertices is isomorphic to the torus grid on `ℤ / (m + 2) ℤ × ℤ / (n + 2) ℤ`. -/
private theorem nonempty_iso_torusGrid (m n : ℕ) :
    Nonempty (cycleGraph (m + 2) □ cycleGraph (n + 2) ≃g torusGrid (m + 2) (n + 2)) := by
  have h (k : ℕ) (x y : Fin (k + 2)) : (cycleGraph (k + 2)).Adj x y ↔
      (y = x + 1 ∨ y = x - 1) := by
    rw [cycleGraph_adj, or_comm]
    refine or_congr ?_ ?_
    · rw [sub_eq_iff_eq_add, add_comm (1 : Fin (k + 2)) x]
    · rw [eq_comm (a := y), sub_eq_iff_eq_add, sub_eq_iff_eq_add, add_comm (1 : Fin (k + 2)) y]
  refine ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := fun {v w} => ?_ }⟩
  change (torusGrid (m + 2) (n + 2)).Adj v w ↔ _
  rw [boxProd_adj]
  have hne : (cycleGraph (m + 2) □ cycleGraph (n + 2)).Adj v w → v ≠ w := fun h => h.ne
  rw [boxProd_adj] at hne
  rw [h, h] at hne ⊢
  constructor
  · rintro ⟨-, h | h⟩
    · exact Or.inr ⟨h.2, h.1⟩
    · exact Or.inl ⟨h.2, h.1⟩
  · intro h
    exact ⟨hne h, h.elim (fun h => Or.inr ⟨h.2, h.1⟩) fun h => Or.inl ⟨h.2, h.1⟩⟩

/-- **Graph of a quadruple.** Let `P` be the law of a quadruple `((X₁, X₂), (Y₁, Y₂))` of discrete
random variables. The vertices are the quadruples of values of positive probability, and two of them
are adjacent if they differ in exactly one of the four coordinates. -/
@[expose] def quadrupleGraph {X₁ X₂ Y₁ Y₂ : Type*} (P : PMF ((X₁ × X₂) × (Y₁ × Y₂))) :
    SimpleGraph {w : (X₁ × X₂) × (Y₁ × Y₂) // P w ≠ 0} where
  Adj v w :=
    (v.1.1.1 ≠ w.1.1.1 ∧ v.1.1.2 = w.1.1.2 ∧ v.1.2.1 = w.1.2.1 ∧ v.1.2.2 = w.1.2.2) ∨
    (v.1.1.1 = w.1.1.1 ∧ v.1.1.2 ≠ w.1.1.2 ∧ v.1.2.1 = w.1.2.1 ∧ v.1.2.2 = w.1.2.2) ∨
    (v.1.1.1 = w.1.1.1 ∧ v.1.1.2 = w.1.1.2 ∧ v.1.2.1 ≠ w.1.2.1 ∧ v.1.2.2 = w.1.2.2) ∨
    (v.1.1.1 = w.1.1.1 ∧ v.1.1.2 = w.1.1.2 ∧ v.1.2.1 = w.1.2.1 ∧ v.1.2.2 ≠ w.1.2.2)
  symm.symm v w h := by grind
  loopless.irrefl v h := by grind

/-- **Independent pairs with cycles as supports give torus grids.** Let `X₁`, `X₂`, `Y₁`, `Y₂` be
random variables with finite sets of values and joint law `P`, such that the pairs `(X₁, X₂)` and
`(Y₁, Y₂)` are independent, and each of the two pairs has an extension by a fair bit in the sense of
`HasCycleExtension`. Connect two quadruples of values of positive probability if they differ in
exactly one coordinate. Then every connected component of this graph is isomorphic to the grid on
`ℤ / (2 a) ℤ × ℤ / (2 b) ℤ` for some natural numbers `a, b ≥ 2`, in which neighbours agree in one
coordinate and differ by `1` or `-1` in the other one.

The four variables need not be uniform on their supports; the case in which each of them is uniform
is included.

Source: C. T. Li, *The undecidability of conditional affine information inequalities and conditional
independence implication with a binary constraint*, IEEE Transactions on Information Theory 68
(2022), 7685–7701, Sections IV-A and IV-D (not read; unverified). The proof is derived here. -/
theorem quadrupleGraph_component_iso_torusGrid {X₁ X₂ Y₁ Y₂ : Type*} [Fintype X₁] [Fintype X₂]
    [Fintype Y₁] [Fintype Y₂] (P : PMF ((X₁ × X₂) × (Y₁ × Y₂)))
    (hind : ∀ x y, P (x, y) = (P.map Prod.fst) x * (P.map Prod.snd) y)
    (hX : HasCycleExtension (P.map Prod.fst)) (hY : HasCycleExtension (P.map Prod.snd))
    (c : (quadrupleGraph P).ConnectedComponent) :
    ∃ a b, 2 ≤ a ∧ 2 ≤ b ∧ Nonempty (c.toSimpleGraph ≃g torusGrid (2 * a) (2 * b)) := by
  classical
  have hne (w : (X₁ × X₂) × (Y₁ × Y₂)) :
      P w ≠ 0 ↔ (P.map Prod.fst) w.1 ≠ 0 ∧ (P.map Prod.snd) w.2 ≠ 0 := by
    rw [show P w = P (w.1, w.2) from rfl, hind, mul_ne_zero_iff]
  let φ : quadrupleGraph P ≃g pairGraph (P.map Prod.fst) □ pairGraph (P.map Prod.snd) := {
    toFun := fun w => (⟨w.1.1, ((hne w.1).mp w.2).1⟩, ⟨w.1.2, ((hne w.1).mp w.2).2⟩)
    invFun := fun v => ⟨(v.1.1, v.2.1), (hne _).mpr ⟨v.1.2, v.2.2⟩⟩
    left_inv := fun w => rfl
    right_inv := fun v => rfl
    map_rel_iff' := fun {v w} => by
      obtain ⟨⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩, hv⟩ := v
      obtain ⟨⟨⟨x₁', x₂'⟩, ⟨y₁', y₂'⟩⟩, hw⟩ := w
      simp only [Equiv.coe_fn_mk, boxProd_adj, pairGraph, quadrupleGraph, Subtype.mk.injEq,
        Prod.mk.injEq]
      tauto }
  obtain ⟨d, e, ⟨ψ⟩⟩ := component_boxProd φ c
  obtain ⟨a, ha, ⟨f⟩⟩ := pairGraph_component hX d
  obtain ⟨b, hb, ⟨g⟩⟩ := pairGraph_component hY e
  obtain ⟨m, hm⟩ : ∃ m, 2 * a = m + 2 := ⟨2 * a - 2, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, 2 * b = n + 2 := ⟨2 * b - 2, by omega⟩
  refine ⟨a, b, ha, hb, ?_⟩
  rw [hm] at f ⊢
  rw [hn] at g ⊢
  obtain ⟨t⟩ := nonempty_iso_torusGrid m n
  let fg : d.toSimpleGraph □ e.toSimpleGraph ≃g cycleGraph (m + 2) □ cycleGraph (n + 2) := {
    toEquiv := f.toEquiv.prodCongr g.toEquiv
    map_rel_iff' := fun {v w} => by
      simp only [boxProd_adj, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
      exact or_congr (and_congr f.map_adj_iff g.toEquiv.injective.eq_iff)
        (and_congr g.map_adj_iff f.toEquiv.injective.eq_iff) }
  exact ⟨(ψ.trans fg).trans t⟩

end Graphs

end InformationTheory
