/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# POLARITY OF (2K₂, C₅)-FREE GRAPHS belongs to NP

The typed verifier rejects repeated edges in either orientation, loops and out-of-range endpoints.
It rejects induced copies of `2K₂` and `C₅` by trying only edge endpoints as images of their
vertices: both patterns are fixed finite graphs without isolated vertices.

A list of natural numbers specifies the complete multipartite part `A` by its intersection with
`Fin n`; the remaining vertices form the cluster part. The list need not be duplicate-free.
For a yes-instance it suffices to list the edge endpoints in `A`: each isolated vertex can go
into the cluster part as a component of its own. Thus the verifier need not enumerate `Fin n`
from the binary vertex count. It checks two local conditions on the partition:

* for every edge `uv` with both ends listed and every listed `w`, the edge list links `w` to
  `u` or to `v`. This gives transitivity of non-adjacency on `A`;
* for every two edges `ab` and `bd` with `a ≠ d` and `a, b, d ∉ A`, the pair `ad` is an edge. By
  induction on walks, every two distinct vertices in one component of the rest are then adjacent.

Credit for the original bit-level verifier:
The identity coloring check, edge lookup and raw verifier construction adapt the corresponding
steps of `CSLibExt.Complexity.NPComplete.AllKSimplicialRecognitionMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFree

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Edges := List (ℕ × ℕ)

private def Valid (n : ℕ) (es : Edges) : Prop :=
  es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es

/-! ## The certificate conditions -/

-- `u` and `v` are listed as an edge, in either orientation.
private def Linked (es : Edges) (u v : ℕ) : Prop := (u, v) ∈ es ∨ (v, u) ∈ es

-- An edge inside the multipartite part sees every vertex of that part from one of its ends.
private def Multipartite (es : Edges) (as : List ℕ) (e : ℕ × ℕ) : Prop :=
  e.1 ∈ as → e.2 ∈ as → ∀ w ∈ as, Linked es e.1 w ∨ Linked es e.2 w

-- Two edges `ab` and `cd` with `b = c` and all three vertices outside the multipartite part
-- close a triangle unless `a = d`.
private def Shortcut (es : Edges) (as : List ℕ) (a b c d : ℕ) : Prop :=
  b = c → a ≠ d → a ∉ as → b ∉ as → d ∉ as → Linked es a d

private def Cluster (es : Edges) (as : List ℕ) (e f : ℕ × ℕ) : Prop :=
  Shortcut es as e.1 e.2 f.1 f.2 ∧ Shortcut es as e.2 e.1 f.1 f.2 ∧
    Shortcut es as e.1 e.2 f.2 f.1 ∧ Shortcut es as e.2 e.1 f.2 f.1

private def Rules (es : Edges) (as : List ℕ) : Prop :=
  (∀ e ∈ es, Multipartite es as e) ∧ ∀ e ∈ es, ∀ f ∈ es, Cluster es as e f

private theorem linked_comm {es : Edges} {u v : ℕ} : Linked es u v ↔ Linked es v u := Or.comm

private theorem linked_of_cluster {es : Edges} {as : List ℕ}
    (h : ∀ e ∈ es, ∀ f ∈ es, Cluster es as e f) {a b d : ℕ} (hab : Linked es a b)
    (hbd : Linked es b d) (had : a ≠ d) (ha : a ∉ as) (hb : b ∉ as) (hd : d ∉ as) :
    Linked es a d := by
  rcases hab with hab | hab <;> rcases hbd with hbd | hbd
  · exact (h _ hab _ hbd).1 rfl had ha hb hd
  · exact (h _ hab _ hbd).2.2.1 rfl had ha hb hd
  · exact (h _ hab _ hbd).2.1 rfl had ha hb hd
  · exact (h _ hab _ hbd).2.2.2 rfl had ha hb hd

private theorem adj_iff {n : ℕ} {es : Edges} (hw : Valid n es)
    (u v : Fin n) : (Graph (n, es)).Adj u v ↔ Linked es u v := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, Linked]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  rcases h with h | h <;> exact (hw.2 _ h).2.2.1 rfl

/-! ## Soundness and completeness -/

-- The listed vertices form the multipartite part; all other vertices, the cluster part.
private theorem polar_of_rules {n : ℕ} {es : Edges} {as : List ℕ}
    (hw : Valid n es) (h : Rules es as) : PolarityTwoKTwoCFiveFreeFeasible (n, es) := by
  refine ⟨{v | v.val ∈ as}, ⟨fun a b c hab hbc hac => ?_⟩, ?_⟩
  · have hm : Linked es a.1 b.1 ∨ Linked es c.1 b.1 := by
      rcases (adj_iff hw a.1 c.1).mp (SimpleGraph.induce_adj.mp hac) with he | he
      · exact h.1 _ he a.2 c.2 _ b.2
      · exact (h.1 _ he c.2 a.2 _ b.2).symm
    rcases hm with hm | hm
    · exact hab (SimpleGraph.induce_adj.mpr ((adj_iff hw a.1 b.1).mpr hm))
    · exact hbc (SimpleGraph.induce_adj.mpr ((adj_iff hw b.1 c.1).mpr (linked_comm.mp hm)))
  · intro u v hne hr
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact (hne rfl).elim
    | @tail a b _ hab ih =>
      by_cases ha : u = a
      · subst ha
        exact hab
      · have hua := (adj_iff hw u.1 a.1).mp (SimpleGraph.induce_adj.mp (ih ha))
        have hab' := (adj_iff hw a.1 b.1).mp (SimpleGraph.induce_adj.mp hab)
        refine SimpleGraph.induce_adj.mpr ((adj_iff hw u.1 b.1).mpr ?_)
        exact linked_of_cluster h.2 hua hab' (fun he => hne (Subtype.ext (Fin.ext he))) u.2 a.2
          b.2

-- For completeness, list each edge endpoint that belongs to the multipartite part.
private theorem rules_of_polar {n : ℕ} {es : Edges} (hw : Valid n es)
    (hp : PolarityTwoKTwoCFiveFreeFeasible (n, es)) :
    ∃ as : List ℕ, Rules es as ∧ as.length ≤ 2 * es.length ∧ ∀ a ∈ as, a < n := by
  classical
  obtain ⟨S, hS, hC⟩ := hp
  let ends : List ℕ := es.flatMap fun e => [e.1, e.2]
  have lt {v : ℕ} (hv : v ∈ ends) : v < n := by
    obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact (hw.2 e he).1
    · exact (hw.2 e he).2.1
  have fst {e : ℕ × ℕ} (he : e ∈ es) : e.1 ∈ ends := List.mem_flatMap.mpr ⟨e, he, by simp⟩
  have snd {e : ℕ × ℕ} (he : e ∈ es) : e.2 ∈ ends := List.mem_flatMap.mpr ⟨e, he, by simp⟩
  let as := ends.filter fun v => decide (∃ h : v < n, (⟨v, h⟩ : Fin n) ∈ S)
  have mem {v : ℕ} (hv : v ∈ ends) : v ∈ as ↔ (⟨v, lt hv⟩ : Fin n) ∈ S := by
    simp only [as, List.mem_filter, hv, true_and, decide_eq_true_eq]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨lt hv, h⟩⟩
  have key {a b d : ℕ} (ha : a ∈ ends) (hb : b ∈ ends) (hd : d ∈ ends) (hab : Linked es a b)
      (hbd : Linked es b d) (had : a ≠ d) (ha' : a ∉ as) (hb' : b ∉ as) (hd' : d ∉ as) :
      Linked es a d := by
    let x : ↥(Sᶜ) := ⟨⟨a, lt ha⟩, fun h => ha' ((mem ha).mpr h)⟩
    let y : ↥(Sᶜ) := ⟨⟨b, lt hb⟩, fun h => hb' ((mem hb).mpr h)⟩
    let z : ↥(Sᶜ) := ⟨⟨d, lt hd⟩, fun h => hd' ((mem hd).mpr h)⟩
    have hxy : ((Graph (n, es)).induce Sᶜ).Adj x y :=
      SimpleGraph.induce_adj.mpr ((adj_iff hw x.1 y.1).mpr hab)
    have hyz : ((Graph (n, es)).induce Sᶜ).Adj y z :=
      SimpleGraph.induce_adj.mpr ((adj_iff hw y.1 z.1).mpr hbd)
    have hxz : x ≠ z := fun h => had (congrArg (fun t : ↥(Sᶜ) => t.1.val) h)
    exact (adj_iff hw x.1 z.1).mp
      (SimpleGraph.induce_adj.mp (hC x z hxz (hxy.reachable.trans hyz.reachable)))
  refine ⟨as, ⟨?_, ?_⟩, ?_, fun a ha => lt (List.mem_filter.mp ha).1⟩
  · intro e he h₁ h₂ w hw'
    have hwe := (List.mem_filter.mp hw').1
    by_contra hc
    rw [not_or] at hc
    let x : ↥S := ⟨⟨e.1, lt (fst he)⟩, (mem (fst he)).mp h₁⟩
    let y : ↥S := ⟨⟨w, lt hwe⟩, (mem hwe).mp hw'⟩
    let z : ↥S := ⟨⟨e.2, lt (snd he)⟩, (mem (snd he)).mp h₂⟩
    have hxy : ¬ ((Graph (n, es)).induce S).Adj x y :=
      fun h => hc.1 ((adj_iff hw x.1 y.1).mp (SimpleGraph.induce_adj.mp h))
    have hyz : ¬ ((Graph (n, es)).induce S).Adj y z :=
      fun h => hc.2 (linked_comm.mp ((adj_iff hw y.1 z.1).mp (SimpleGraph.induce_adj.mp h)))
    exact @IsTrans.trans _ _ hS x y z hxy hyz
      (SimpleGraph.induce_adj.mpr ((adj_iff hw x.1 z.1).mpr (Or.inl he)))
  · intro e he f hf
    refine ⟨fun hbc had ha hb hd => ?_, fun hbc had ha hb hd => ?_,
      fun hbc had ha hb hd => ?_, fun hbc had ha hb hd => ?_⟩
    · exact key (fst he) (snd he) (snd hf) (Or.inl he) (Or.inl (by rw [hbc]; exact hf)) had ha hb
        hd
    · exact key (snd he) (fst he) (snd hf) (Or.inr he) (Or.inl (by rw [hbc]; exact hf)) had ha hb
        hd
    · exact key (fst he) (snd he) (fst hf) (Or.inl he) (Or.inr (by rw [hbc]; exact hf)) had ha hb
        hd
    · exact key (snd he) (fst he) (fst hf) (Or.inr he) (Or.inr (by rw [hbc]; exact hf)) had ha hb
        hd
  · refine (List.length_filter_le _ _).trans ?_
    simp [ends, List.length_flatMap, Nat.mul_comm]

/-! ## Checking the edge list and the partition -/

private instance instDecidableShortcut (es : Edges) (as : List ℕ) (a b c d : ℕ) :
    Decidable (Shortcut es as a b c d) := by
  unfold Shortcut Linked
  infer_instance

private instance instDecidableRules (n : ℕ) (es : Edges) (as : List ℕ) :
    Decidable (Valid n es ∧ Rules es as) := by
  unfold Valid Rules Multipartite Cluster Linked
  infer_instance

private theorem polyRules : PolyRaw fun q : PolarityTwoKTwoCFiveFreeInstance × List ℕ =>
    decide (Valid q.1.1 q.1.2 ∧ Rules q.1.2 q.2) := by
  have imp (p q : Prop) [Decidable p] [Decidable q] [Decidable (p → q)] :
      decide (p → q) = (!decide p || decide q) := by
    simp [imp_iff_not_or]
  unfold Valid Rules Multipartite Cluster Linked
  simp only [← List.dedup_eq_self, ne_eq, ↓List.decide_forall_mem, Bool.decide_and,
    Bool.decide_or, imp]
  unfold Shortcut Linked
  simp only [ne_eq, Bool.decide_or, imp]
  fun_prop

/-! ## Induced copies of fixed patterns without isolated vertices -/

-- With no isolated vertices, each image in an induced embedding is an edge endpoint.
-- The number of nested searches depends only on the fixed finite pattern, not the input.
private theorem polyInduced {α : Type} [Finite α] (H : SimpleGraph α)
    (hH : ∀ a, ∃ b, H.Adj a b) :
    ∃ t : PolarityTwoKTwoCFiveFreeInstance → Bool, PolyRaw t ∧
      ∀ i, t i = true ↔ H.IsIndContained (Graph i) := by
  classical
  let _ := Fintype.ofFinite α
  let fits (i : PolarityTwoKTwoCFiveFreeInstance) (f : α → ℕ) (a b : α) :=
    f a < i.1 ∧ (f a = f b ↔ a = b) ∧ ((f a ≠ f b ∧ Linked i.2 (f a) (f b)) ↔ H.Adj a b)
  -- Vary the images on `s`, keeping the values of `g` elsewhere.
  let extend (s : Finset α) (i : PolarityTwoKTwoCFiveFreeInstance) (g : α → ℕ) :=
    ∃ f, (∀ a ∉ s, f a = g a) ∧ ∀ a b, fits i f a b
  have search (s : Finset α) {X : Type} [BitstringEncoding X]
      (i : X → PolarityTwoKTwoCFiveFreeInstance) (hi : PolyRaw i)
      (g : X → α → ℕ) (hg : ∀ a, PolyRaw fun x => g x a) :
      PolyRaw fun x => decide (extend s (i x) (g x)) := by
    induction s using Finset.induction_on generalizing X with
    | empty =>
      have hp (p : α × α) : PolyRaw fun x => decide (fits (i x) (g x) p.1 p.2) := by
        have ha := hg p.1
        have hb := hg p.2
        unfold fits Linked
        simp only [ne_eq, Bool.decide_and, Bool.decide_iff_dist, beq_eq_decide, Bool.decide_or,
          decide_not]
        fun_prop
      have hm := PolyRaw.map_const (Finset.univ : Finset (α × α)).toList
        (f := fun p x => decide (fits (i x) (g x) p.1 p.2)) (fun p _ => hp p)
      refine (PolyRaw.all_comp (p := fun _ b => b) hm PolyRaw.snd).congr fun x => ?_
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true, List.forall_mem_map, Finset.mem_toList,
        Finset.mem_univ, true_implies, decide_eq_true_eq, Prod.forall, extend]
      exact ⟨fun h => ⟨g x, fun _ _ => rfl, h⟩,
        fun ⟨f, hf, h⟩ => (show f = g x from funext fun a => hf a (Finset.notMem_empty a)) ▸ h⟩
    | @insert a s _ ih =>
      let ends := fun x => (i x).2.flatMap fun e => [e.1, e.2]
      have he : PolyRaw ends := by unfold ends; fun_prop
      let next (x : X) (v : ℕ) (b : α) := if b = a then v else g x b
      have hn (b : α) : PolyRaw fun q : X × ℕ => next q.1 q.2 b := by
        have hb := hg b
        unfold next
        fun_prop
      refine (PolyRaw.any_comp (p := fun x v => decide (extend s (i x) (next x v))) he
        (ih (fun q : X × ℕ => i q.1) (PolyRaw.fst.comp hi) (fun q => next q.1 q.2) hn)).congr
          fun x => ?_
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, decide_eq_true_eq, extend, Finset.mem_insert,
        not_or]
      constructor
      · rintro ⟨v, -, f, hf, h⟩
        exact ⟨f, fun b hb => (hf b hb.2).trans (ite_eq_right hb.1), h⟩
      · rintro ⟨f, hf, h⟩
        obtain ⟨b, hab⟩ := hH a
        refine ⟨f a, ?_, f, fun c hc => ?_, h⟩
        · rcases ((h a b).2.2.mpr hab).2 with he | he
          · exact List.mem_flatMap.mpr ⟨_, he, by simp⟩
          · exact List.mem_flatMap.mpr ⟨_, he, by simp⟩
        · by_cases hca : c = a
          · simp [next, hca]
          · exact (hf c ⟨hca, hc⟩).trans (ite_eq_right hca).symm
  refine ⟨_, search Finset.univ id PolyRaw.id (fun _ _ => 0) (fun _ => PolyRaw.const 0),
    fun i => ?_⟩
  simp only [decide_eq_true_eq, extend, Finset.mem_univ, not_true_eq_false, false_implies,
    implies_true, true_and, id_eq]
  constructor
  · rintro ⟨f, h⟩
    let e : α → Fin i.1 := fun a => ⟨f a, (h a a).1⟩
    refine ⟨⟨⟨e, fun a b hab => (h a b).2.1.mp (congrArg Fin.val hab)⟩, fun {a b} => ?_⟩⟩
    change (Graph i).Adj (e a) (e b) ↔ H.Adj a b
    simpa only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq,
      Fin.ext_iff, e, Linked] using (h a b).2.2
  · rintro ⟨e⟩
    refine ⟨fun a => (e a).val, fun a b => ⟨(e a).isLt, Fin.val_inj.trans e.injective.eq_iff,
      ?_⟩⟩
    simpa only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq,
      Fin.ext_iff, Linked] using e.map_adj_iff (v := a) (w := b)

/-! ## Membership in NP -/

private theorem twoKTwo_adj (a : Fin 2 ⊕ Fin 2) :
    ∃ b, (SimpleGraph.pathGraph 2 ⊕g SimpleGraph.pathGraph 2).Adj a b := by
  have h (u : Fin 2) : ∃ v, (SimpleGraph.pathGraph 2).Adj u v := by
    refine ⟨1 - u, SimpleGraph.pathGraph_adj.mpr ?_⟩
    revert u
    decide
  rcases a with u | u
  · obtain ⟨v, hv⟩ := h u
    exact ⟨Sum.inl v, SimpleGraph.sum_adj_inl.mpr hv⟩
  · obtain ⟨v, hv⟩ := h u
    exact ⟨Sum.inr v, SimpleGraph.sum_adj_inr.mpr hv⟩

private theorem pentagon_adj (i : Fin 5) : ∃ j, (SimpleGraph.cycleGraph 5).Adj i j := by
  refine ⟨i + 1, SimpleGraph.cycleGraph_adj.mpr (Or.inr ?_)⟩
  revert i
  decide

/-- **POLARITY OF (2K₂, C₅)-FREE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem polarityTwoKTwoCFiveFree_mem_NP :
    polarityTwoKTwoCFiveFreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨t₁, ht₁, h₁⟩ := polyInduced (SimpleGraph.pathGraph 2 ⊕g SimpleGraph.pathGraph 2)
    twoKTwo_adj
  obtain ⟨t₂, ht₂, h₂⟩ := polyInduced (SimpleGraph.cycleGraph 5) pentagon_adj
  let V (q : PolarityTwoKTwoCFiveFreeInstance × List ℕ) :=
    decide (Valid q.1.1 q.1.2 ∧ Rules q.1.2 q.2) && !t₁ q.1 && !t₂ q.1
  have hv : PolyRaw V :=
    (polyRules.and_comp (PolyRaw.fst.comp ht₁).not_comp).and_comp (PolyRaw.fst.comp ht₂).not_comp
  have spec (i : PolarityTwoKTwoCFiveFreeInstance) (as : List ℕ) :
      V (i, as) = true ↔ WellFormed i ∧ Rules i.2 as := by
    simp only [V, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, h₁, h₂,
      decide_eq_true_eq]
    exact ⟨fun ⟨⟨⟨he, hr⟩, h⟩, h'⟩ => ⟨⟨he, h, h'⟩, hr⟩,
      fun ⟨⟨he, h, h'⟩, hr⟩ => ⟨⟨⟨he, hr⟩, h⟩, h'⟩⟩
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := PolarityTwoKTwoCFiveFreeInstance) (β := List ℕ)
    (polyCanonical_prod cn (polyCanonical_list (polyCanonical_prod cn cn)))
    (polyDecodable_prod dn (polyDecodable_list (polyDecodable_prod dn dn)))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ PolarityTwoKTwoCFiveFreeFeasible i) (fun x => ?_) hv
    (fun i as h => ?_) (2 * Polynomial.X * (2 * Polynomial.X + 1)) fun i h => ?_
  · cases hx : bitDecode (α := PolarityTwoKTwoCFiveFreeInstance) x <;>
      simp [polarityTwoKTwoCFiveFreeDec, hx]
  · obtain ⟨hw, hr⟩ := (spec i as).mp h
    exact ⟨hw, polar_of_rules hw.1 hr⟩
  · obtain ⟨as, hr, hlen, hlt⟩ := rules_of_polar h.1.1 h.2
    refine ⟨as, (spec i as).mpr ⟨h.1, hr⟩, ?_⟩
    have he := (PolyRaw.length_le_encode_list i.2).trans (PolyRaw.length_encode_snd_le i)
    have hb := PolyRaw.length_encode_list_le as (bitEncode i).length fun a ha =>
      (PolyRaw.length_encode_nat_mono (hlt a ha).le).trans (PolyRaw.length_encode_fst_le i)
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_one]
    exact hb.trans (Nat.mul_le_mul_right _ (hlen.trans (Nat.mul_le_mul_left 2 he)))

end MetaMathlibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFree
