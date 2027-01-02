/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumMinimumMetricKSpanningTreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin

/-!
# MAXIMUM MINIMUM METRIC K-SPANNING TREE belongs to NP

The certificate orders the chosen vertices and gives each position a charge. The first charge
is zero; each other charge bounds below the length of every edge from an earlier position to
that position or a later one. Prim's greedy order realizes charges whose sum is the length of
a spanning tree. Conversely, at each threshold the cuts with larger charges split the order
into blocks. In any connected graph each block except the first supplies a distinct edge above
the threshold: take a step towards the root from a closest vertex in the block.

The verifier checks that the matrix has as many rows as the instance has vertices and that the
certificate has as many positions as there are vertices to choose. Its loops run over matrix rows
and certificate positions, never up to a number given only in binary. They check the metric
axioms, that the chosen vertices are distinct, and the bounds on the charges. The sum of the
charges is compared with the bound of the instance. A yes-instance whose encoding has length `N`
has an accepted certificate of encoded length at most `9 (N + 1) ^ 2`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumMinimumMetricKSpanningTree

open MetaMathlibExt BitstringEncoding Finset
open Cslib.Complexity.PolynomialEncoding FrameLoop

section Cuts

variable {V : Type} [Fintype V] {k : ℕ} [NeZero k]

-- Truncating both sums at successive heights turns the comparison into a counting problem.
omit [Fintype V] [NeZero k] in
private theorem compareCharges (w : Fin k → ℕ) (E : Finset (Sym2 V)) (d : Sym2 V → ℕ)
    (h : ∀ t, #{j | t < w j} ≤ #{e ∈ E | t < d e}) : (∑ j, w j) ≤ ∑ e ∈ E, d e := by
  have step {α : Type} (s : Finset α) (f : α → ℕ) (t : ℕ) :
      ∑ a ∈ s, min (f a) (t + 1) = (∑ a ∈ s, min (f a) t) + #{a ∈ s | t < f a} := by
    rw [card_filter, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by split <;> omega
  have bound (t : ℕ) : (∑ j, min (w j) t) ≤ ∑ e ∈ E, min (d e) t := by
    induction t with
    | zero => simp
    | succ t ih => rw [step, step]; exact Nat.add_le_add ih (h t)
  refine le_trans (le_of_eq ?_) ((bound (univ.sup w)).trans (sum_le_sum fun _ _ => min_le_left _ _))
  exact sum_congr rfl fun j hj => (min_eq_left (le_sup hj)).symm

open Classical in
private theorem cut_bound (f : Fin k ≃ V) (d : Sym2 V → ℕ) (w : Fin k → ℕ) (hz : w 0 = 0)
    (cut : ∀ a j b, a < j → j ≤ b → w j ≤ d s(f a, f b))
    (G : SimpleGraph V) (hG : G.Connected) : (∑ j, w j) ≤ ∑ e ∈ G.edgeFinset, d e := by
  classical
  apply compareCharges
  intro t
  let H := univ.filter fun j => t < w j
  let block (j a : Fin k) := j ≤ a ∧ ∀ l ∈ H, l ≤ a → l ≤ j
  let r := f 0
  have pick (j : H) : ∃ a : Fin k, ∃ p : V, block j a ∧ G.Adj (f a) p ∧
      G.dist r p < G.dist r (f a) ∧ t < d s(f a, p) := by
    obtain ⟨a, ha, hmin⟩ := (univ.filter (block j)).exists_min_image (fun a => G.dist r (f a))
      ⟨j, mem_filter.mpr ⟨mem_univ _, le_rfl, fun _ _ hl => hl⟩⟩
    have hb := (mem_filter.mp ha).2
    have hj := (mem_filter.mp j.property).2
    have hne : f a ≠ r := by
      intro he
      have ha0 : a = 0 := f.injective he
      have hj0 : j.val = 0 := le_antisymm (ha0 ▸ hb.1) (Fin.zero_le _)
      rw [hj0, hz] at hj
      omega
    obtain ⟨p, hp, hd⟩ := SimpleGraph.exists_parent hG hne
    refine ⟨a, p, hb, hp, by omega, ?_⟩
    obtain ⟨b, rfl⟩ := f.surjective p
    by_cases hbj : b < j.val
    · rw [Sym2.eq_swap]
      exact hj.trans_le (cut b j a hbj hb.1)
    have hn : ¬ block j b := fun h => by
      have := hmin b (mem_filter.mpr ⟨mem_univ _, h⟩)
      omega
    obtain ⟨l, hl, hlb, hlj⟩ := not_forall.mp (fun h => hn ⟨le_of_not_gt hbj, h⟩) |>.imp
      (fun l h => by simpa only [not_forall, Classical.not_imp] using h)
    have hal : a < l := lt_of_not_ge fun h => hlj (hb.2 l hl h)
    exact (mem_filter.mp hl).2.trans_le (cut a l b hal hlb)
  choose a p ha hp hd hw using pick
  let send (j : H) : ↥(G.edgeFinset.filter fun e => t < d e) :=
    ⟨s(f (a j), p j), mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (hp j), hw j⟩⟩
  have inj : Function.Injective send := by
    intro i j he
    rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with ⟨he, -⟩ | ⟨he, he'⟩
    · have hij := f.injective he
      exact Subtype.ext (le_antisymm ((ha j).2 i i.property (hij ▸ (ha i).1))
        ((ha i).2 j j.property (hij.symm ▸ (ha j).1)))
    · have h₁ := hd i
      rw [he, he'] at h₁
      exact absurd h₁ (not_lt_of_ge (hd j).le)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective send inj

-- Build a prefix of the greedy order. Each earlier minimum is still a lower bound for
-- edges to every vertex outside the prefix that preceded that minimum.
private theorem greedyOrder (d : Sym2 V → ℕ) (hc : Fintype.card V = k) :
    ∃ f : Fin k ≃ V, ∀ j : Fin k, j ≠ 0 → ∃ p < j, ∀ a b, a < j → j ≤ b →
      d s(f p, f j) ≤ d s(f a, f b) := by
  classical
  have h (m : ℕ) (hm : m ≤ k) : ∃ f : Fin k → V,
      (∀ a b, a.val < m → b.val < m → f a = f b → a = b) ∧
      ∀ j : Fin k, j.val < m → j ≠ 0 → ∃ p < j, ∀ a, a < j → ∀ v : V,
        (∀ i, i < j → f i ≠ v) → d s(f p, f j) ≤ d s(f a, v) := by
    induction m with
    | zero =>
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp (hc.symm ▸ NeZero.pos k : 0 < Fintype.card V)
      exact ⟨fun _ => v, by simp, by simp⟩
    | succ m ih =>
      obtain ⟨f, hi, hcut⟩ := ih (by omega)
      let j : Fin k := ⟨m, hm⟩
      let R := univ \ (Iio j).image f
      have hr : R.Nonempty := by
        apply sdiff_nonempty.mpr
        intro hs
        have hle := (card_le_card hs).trans card_image_le
        rw [card_univ, hc, Fin.card_Iio] at hle
        exact (not_le.mpr j.isLt) hle
      have chooseNext : ∃ v ∈ R, j ≠ 0 → ∃ p < j, ∀ a, a < j → ∀ b ∈ R,
          d s(f p, v) ≤ d s(f a, b) := by
        by_cases hz : j = 0
        · exact ⟨hr.choose, hr.choose_spec, fun h => (h hz).elim⟩
        have hp : (Iio j).Nonempty :=
          ⟨0, mem_Iio.mpr (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hz))⟩
        obtain ⟨⟨p, v⟩, hv, hmin⟩ := ((Iio j) ×ˢ R).exists_min_image
          (fun z => d s(f z.1, z.2)) (hp.product hr)
        obtain ⟨h₁, h₂⟩ := mem_product.mp hv
        exact ⟨v, h₂, fun _ => ⟨p, mem_Iio.mp h₁, fun a ha b hb =>
          hmin (a, b) (mem_product.mpr ⟨mem_Iio.mpr ha, hb⟩)⟩⟩
      obtain ⟨v, hv, hmin⟩ := chooseNext
      let g (i : Fin k) := if i < j then f i else v
      have old (i : Fin k) (h : i < j) : g i = f i := ite_eq_left h
      have fresh (i : Fin k) (h : i < j) : f i ≠ v := fun e =>
        (mem_sdiff.mp hv).2 (mem_image.mpr ⟨i, mem_Iio.mpr h, e⟩)
      refine ⟨g, ?_, ?_⟩
      · intro a b ha hb he
        unfold g at he
        split_ifs at he with h₁ h₂ h₂
        · exact hi _ _ h₁ h₂ he
        · exact (fresh _ h₁ he).elim
        · exact (fresh _ h₂ he.symm).elim
        · simp only [Fin.lt_def, j] at h₁ h₂
          omega
      · intro l hl hn
        have hlj : l ≤ j := Nat.le_of_lt_succ hl
        rcases hlj.eq_or_lt with rfl | hlt
        · obtain ⟨p, hp, h⟩ := hmin hn
          refine ⟨p, hp, fun a ha b hb => ?_⟩
          rw [old p hp, old a ha, show g j = v from ite_eq_right (lt_irrefl _)]
          apply h a ha b
          simp only [R, mem_sdiff, mem_univ, true_and, mem_image, mem_Iio, not_exists, not_and]
          exact fun i hi => old i hi ▸ hb i hi
        · obtain ⟨p, hp, h⟩ := hcut l hlt hn
          refine ⟨p, hp, fun a ha b hb => ?_⟩
          rw [old p (hp.trans hlt), old l hlt, old a (ha.trans hlt)]
          exact h a ha b fun i hi => old i (hi.trans hlt) ▸ hb i hi
  obtain ⟨f, hf, hcut⟩ := h k le_rfl
  have hinj : Function.Injective f := fun a b => hf a b a.isLt b.isLt
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by simp [hc]⟩), fun j hj => ?_⟩
  obtain ⟨p, hp, hmin⟩ := hcut j j.isLt hj
  exact ⟨p, hp, fun a b ha hb => hmin a ha (f b) fun i hi he =>
    (ne_of_lt (hi.trans_le hb)) (hinj he)⟩

open Classical in
private theorem greedyCharges (d : Sym2 V → ℕ) (hc : Fintype.card V = k) (K : ℕ)
    (h : ∀ T : SimpleGraph V, T.IsTree → K ≤ ∑ e ∈ T.edgeFinset, d e) :
    ∃ (f : Fin k ≃ V) (w : Fin k → ℕ), w 0 = 0 ∧ K ≤ ∑ j, w j ∧
      ∀ a j b, a < j → j ≤ b → w j ≤ d s(f a, f b) := by
  classical
  obtain ⟨f, hf⟩ := greedyOrder d hc
  have hp (j : Fin k) : ∃ p : Fin k, j ≠ 0 → p < j ∧ ∀ a b, a < j → j ≤ b →
      d s(f p, f j) ≤ d s(f a, f b) := by
    by_cases hj : j = 0
    · exact ⟨0, fun hn => (hn hj).elim⟩
    obtain ⟨p, h₁, h₂⟩ := hf j hj
    exact ⟨p, fun _ => ⟨h₁, h₂⟩⟩
  choose p hp using hp
  let e (j : Fin k) := s(f (p j), f j)
  let w (j : Fin k) := if j = 0 then 0 else d (e j)
  let E := (univ.erase 0).image e
  let G := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  have path (j : Fin k) : G.Reachable (f 0) (f j) := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      by_cases hj : j = 0
      · subst j; exact .refl _
      have hadj : G.Adj (f (p j)) (f j) := (SimpleGraph.fromEdgeSet_adj _).mpr
        ⟨mem_image.mpr ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩, rfl⟩,
          f.injective.ne (hp j hj).1.ne⟩
      exact (ih _ (hp j hj).1).trans hadj.reachable
  have : Nonempty V := ⟨f 0⟩
  have conn : G.Connected := by
    constructor
    intro a b
    obtain ⟨i, rfl⟩ := f.surjective a
    obtain ⟨j, rfl⟩ := f.surjective b
    exact (path i).symm.trans (path j)
  obtain ⟨T, ht, hT⟩ := conn.exists_isTree_le
  have sub : T.edgeFinset ⊆ E := by
    intro z hz
    have he := SimpleGraph.mem_edgeFinset.mp (SimpleGraph.edgeFinset_mono ht hz)
    unfold G at he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at he
    exact he.1
  refine ⟨f, w, by simp [w], ?_, fun a j b ha hb => ?_⟩
  · calc K ≤ ∑ z ∈ E, d z := (h T hT).trans (sum_le_sum_of_subset sub)
         _ ≤ ∑ j ∈ univ.erase 0, d (e j) := sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
         _ = ∑ j ∈ univ.erase 0, w j :=
           sum_congr rfl fun j hj => (ite_eq_right (mem_erase.mp hj).1).symm
         _ ≤ ∑ j, w j := sum_le_sum_of_subset (erase_subset _ _)
  · have hn : j ≠ 0 := ne_of_gt ((Fin.zero_le a).trans_lt ha)
    rw [show w j = d (e j) from ite_eq_right hn]
    exact (hp j hn).2 a b ha hb

end Cuts

private abbrev Inst := MaximumMinimumMetricKSpanningTreeInstance

-- The chosen vertices in order, each paired with the charge of its position.
private abbrev Cert := List (ℕ × ℕ)

private abbrev entry (c : Cert) (j : ℕ) : ℕ × ℕ := c.getD j (0, 0)

-- The number of vertices must be the number of matrix rows, so the bounds in `WellFormed` are
-- stated with the latter.
private abbrev Valid (i : Inst) (c : Cert) : Prop :=
  i.1 = i.2.1.length ∧ i.2.2.1 = c.length ∧ WellFormed (i.2.1.length, i.2) ∧
  (entry c 0).2 = 0 ∧ i.2.2.2 ≤ (c.map Prod.snd).sum ∧
  ∀ b < c.length, (entry c b).1 < i.2.1.length ∧ ∀ a < c.length,
    ((entry c a).1 = (entry c b).1 → a = b) ∧ ∀ j < c.length, a < j → j ≤ b →
      (entry c j).2 ≤ dist i (entry c a).1 (entry c b).1

/-! ### Correctness and certificate size -/

private theorem edge_eq {i : Inst} (hw : WellFormed i) (S : Finset (Fin i.1)) (a b : S) :
    edgeLength i S s(a, b) = dist i a.val b.val := by
  simp only [edgeLength, Sym2.lift_mk]
  exact min_eq_left (hw.2.2.2.2.1 _ a.val.isLt _ b.val.isLt).le

private theorem sound {i : Inst} {c : Cert} (h : Valid i c) :
    WellFormed i ∧ MaximumMinimumMetricKSpanningTreeFeasible i := by
  classical
  obtain ⟨n, M, k, K⟩ := i
  dsimp only [Valid] at h
  obtain ⟨rfl, rfl, hw, hz, hK, hc⟩ := h
  have : NeZero c.length := ⟨Nat.ne_of_gt hw.2.2.2.2.2.2.1⟩
  let f : Fin c.length ↪ Fin M.length := ⟨fun a => ⟨(entry c a).1, (hc a a.isLt).1⟩,
    fun a b h => Fin.ext (((hc b b.isLt).2 a a.isLt).1 (congrArg Fin.val h))⟩
  let e := (Equiv.subtypeUnivEquiv mem_univ).symm.trans (univ.equivMap f)
  have hs : (c.map Prod.snd).sum = ∑ j : Fin c.length, (entry c j).2 := by
    simp [entry, ← Fin.sum_univ_fun_getElem]
  refine ⟨hw, univ.map f, by simp, fun T hT => (hK.trans_eq hs).trans ?_⟩
  refine cut_bound e (edgeLength (M.length, M, c.length, K) (univ.map f))
    (fun j => (entry c j).2) hz (fun a j b ha hb => ?_) T hT.connected
  rw [edge_eq hw]
  exact ((hc b b.isLt).2 a a.isLt).2 j j.isLt ha hb

private theorem complete {i : Inst} (hw : WellFormed i)
    (hf : MaximumMinimumMetricKSpanningTreeFeasible i) :
    ∃ c : Cert, Valid i c ∧ (bitEncode c).length ≤ 9 * ((bitEncode i).length + 1) ^ 2 := by
  classical
  obtain ⟨n, M, k, K⟩ := i
  obtain rfl : M.length = n := hw.1
  obtain ⟨V, hV, htree⟩ := hf
  obtain ⟨hk, hkn⟩ : 1 ≤ k ∧ k ≤ M.length := hw.2.2.2.2.2.2
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  obtain ⟨f, w, hz, hsum, cut⟩ := greedyCharges (edgeLength _ V)
    ((Fintype.card_coe V).trans hV) K htree
  simp only [edge_eq hw] at cut
  let c : Cert := List.ofFn fun j => ((f j).val.val, w j)
  have len : c.length = k := List.length_ofFn
  have hc (j : Fin k) : entry c j = ((f j).val.val, w j) := by simp [entry, c]
  refine ⟨c, ⟨rfl, len.symm, hw, (congrArg Prod.snd (hc 0)).trans hz, ?_, ?_⟩, ?_⟩
  · simpa [c, List.map_ofFn, List.sum_ofFn] using hsum
  · rw [len]
    intro b hb
    lift b to Fin k using hb
    refine ⟨hc b ▸ (f b).val.isLt, fun a ha => ?_⟩
    lift a to Fin k using ha
    rw [hc a, hc b]
    refine ⟨fun h => congrArg Fin.val (f.injective (Subtype.ext (Fin.ext h))), fun j hj => ?_⟩
    lift j to Fin k using hj
    rw [hc j]
    exact cut a j b
  · have hM := PolyRaw.length_le_encode_list M
    have hN := (PolyRaw.length_encode_fst_le (M, k, K)).trans
      (PolyRaw.length_encode_snd_le (M.length, M, k, K))
    refine (PolyRaw.length_encode_list_le c (3 * (bitEncode M).length + 1) fun p hp => ?_).trans ?_
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
      have hv : (f j).val.val.size ≤ (f j).val.val := Nat.size_le.mpr Nat.lt_two_pow_self
      have := (f j).val.isLt
      have hs : (w j).size ≤ (bitEncode M).length := by
        by_cases hj : j = 0
        · simp [hj, hz]
        refine (Nat.size_le_size (cut 0 j j (Fin.pos_iff_ne_zero.mpr hj) le_rfl)).trans ?_
        rw [← BinaryNatEncoding.length_bitEncode]
        exact (PolyRaw.length_encode_getD_le _ _ _).trans (PolyRaw.length_encode_getD_le _ _ _)
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      dsimp only
      omega
    · rw [len]
      nlinarith

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

/-- **MAXIMUM MINIMUM METRIC K-SPANNING TREE belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem maximumMinimumMetricKSpanningTree_mem_NP :
    maximumMinimumMetricKSpanningTreeDec ∈ Cslib.Complexity.NP := by
  classical
  have ball (n : ℕ) (p : ℕ → Prop) [DecidablePred p] [Decidable (∀ a < n, p a)] :
      decide (∀ a < n, p a) = (List.range n).all fun a => decide (p a) := by
    rw [Bool.eq_iff_iff]
    simp
  have test : PolyRaw fun z : Inst × Cert => decide (Valid z.1 z.2) := by
    simp only [Valid, WellFormed, dist, entry, ↓ball, ↓List.decide_forall_mem, Bool.decide_and,
      decide_implies, dite_eq_ite, ne_eq, ite_not]
    fun_prop
  have hn := polyCanonical_nat
  have hn' := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ MaximumMinimumMetricKSpanningTreeFeasible i)
    (polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list (polyCanonical_list hn))
      (polyCanonical_prod hn hn)))
    (polyDecodable_prod hn' (polyDecodable_prod (polyDecodable_list (polyDecodable_list hn'))
      (polyDecodable_prod hn' hn')))
    (polyCanonical_list (polyCanonical_prod hn hn))
    (polyDecodable_list (polyDecodable_prod hn' hn')) (fun x => ?_) test
    (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.C 9 * (Polynomial.X + 1) ^ 2) ?_
  · unfold maximumMinimumMetricKSpanningTreeDec
    cases bitDecode (α := Inst) x <;> simp
  · rintro i ⟨hw, hf⟩
    obtain ⟨c, hc, hlen⟩ := complete hw hf
    exact ⟨c, decide_eq_true hc, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumMinimumMetricKSpanningTree
