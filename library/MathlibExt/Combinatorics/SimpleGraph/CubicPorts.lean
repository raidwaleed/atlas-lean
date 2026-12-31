/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
import MathlibExt.Combinatorics.SimpleGraph.ThreePorts
import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.SmallDrawing
import MathlibExt.GraphTheory.HamiltonCyclePacking.Basic
import MathlibExt.GraphTheory.PlanarQueueNumber.SegmentMotion
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# A four-regular expansion of a cubic graph

One port represents each edge, shared by its ends. The three incidences at a vertex form a
private triangle. Each incident port joins the two corners other than its own. A cycle can
therefore visit an unused port by a detour inside one of its two endpoint triangles.
-/

namespace SimpleGraph

variable {V E : Type*}

/-- **Triangle and port expansion.** Given a map `p` from the two ends of each label in `E`
to `V`, make one port per label and one corner per end. Distinct corners over the same vertex
are adjacent. A port joins a corner if its label differs from the corner's label and one of
its ends lies over the same vertex. There are no edges between ports. -/
@[expose] public def portExpansion (p : E × Bool → V) : SimpleGraph (E ⊕ E × Bool) :=
  fromRel fun i j => match i, j with
    | .inl e, .inr d => e ≠ d.1 ∧ (p (e, false) = p d ∨ p (e, true) = p d)
    | .inr d, .inr f => p d = p f
    | _, _ => False

namespace PortExpansion

open Sum

private abbrev flipEnd (i : E × Bool) := (i.1, !i.2)

private structure Model (G : SimpleGraph V) (p : E × Bool → V) where
  adj : ∀ i, G.Adj (p i) (p (flipEnd i))
  onto : ∀ ⦃v w⦄, G.Adj v w → ∃ i, p i = v ∧ p (flipEnd i) = w
  inj : ∀ ⦃i j⦄, p i = p j → p (flipEnd i) = p (flipEnd j) → i = j
  star : V → Finset (E × Bool)
  mem : ∀ {i v}, i ∈ star v ↔ p i = v
  three : ∀ v, (star v).card = 3

variable {G : SimpleGraph V} {p : E × Bool → V} (M : Model G p)
  {i j k : E × Bool} {e : E} {v w : V}

private theorem flip_flip (i : E × Bool) : flipEnd (flipEnd i) = i := by simp [flipEnd]

private theorem ends_ne (M : Model G p) (e : E) : p (e, false) ≠ p (e, true) :=
  (M.adj (e, false)).ne

private theorem Model.same (M : Model G p) (h : p i = p j) (e : i.1 = j.1) : i = j := by
  obtain ⟨i, b⟩ := i
  obtain ⟨j, c⟩ := j
  change i = j at e
  subst j
  cases b <;> cases c <;> first | rfl | exact (ends_ne M i h).elim | exact (ends_ne M i h.symm).elim

private theorem corner_adj : (portExpansion p).Adj (inr i) (inr j) ↔ i ≠ j ∧ p i = p j := by
  rw [portExpansion, fromRel_adj]
  simp [eq_comm]

private theorem spoke_adj_raw : (portExpansion p).Adj (inl e) (inr j) ↔
    e ≠ j.1 ∧ (p (e, false) = p j ∨ p (e, true) = p j) := by
  simp [portExpansion, fromRel_adj]

private theorem no_port (e f : E) : ¬(portExpansion p).Adj (inl e) (inl f) := by
  simp [portExpansion, fromRel_adj]

private theorem Model.spoke (M : Model G p) : (portExpansion p).Adj (inl e) (inr j) ↔
    ∃ i, i.1 = e ∧ p i = p j ∧ i ≠ j := by
  rw [spoke_adj_raw]
  constructor
  · rintro ⟨h, h' | h'⟩
    · exact ⟨(e, false), rfl, h', fun eq => h (congrArg Prod.fst eq)⟩
    · exact ⟨(e, true), rfl, h', fun eq => h (congrArg Prod.fst eq)⟩
  · rintro ⟨⟨i, b⟩, rfl, eq, ne⟩
    refine ⟨fun h => ne (M.same eq h), ?_⟩
    cases b
    · exact Or.inl eq
    · exact Or.inr eq

private theorem Model.at_port (M : Model G p) (i : E × Bool) :
    (portExpansion p).Adj (inl i.1) (inr j) ↔
      (p i = p j ∧ i ≠ j) ∨ (p (flipEnd i) = p j ∧ flipEnd i ≠ j) := by
  rw [M.spoke]
  constructor
  · rintro ⟨⟨e, b⟩, he, eq, ne⟩
    obtain ⟨f, c⟩ := i
    change e = f at he
    subst f
    cases b <;> cases c <;> first | exact Or.inl ⟨eq, ne⟩ | exact Or.inr ⟨eq, ne⟩
  · rintro (⟨h, ne⟩ | ⟨h, ne⟩)
    · exact ⟨i, rfl, h, ne⟩
    · exact ⟨flipEnd i, rfl, h, ne⟩

private theorem Model.others (M : Model G p) (i : E × Bool) :
    ∃ j k : E × Bool, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ p j = p i ∧ p k = p i ∧
      ∀ x, p x = p i → x = i ∨ x = j ∨ x = k := by
  classical
  have hi : i ∈ M.star (p i) := M.mem.mpr rfl
  have ht : ((M.star (p i)).erase i).card = 2 := by
    rw [Finset.card_erase_of_mem hi, M.three]
  obtain ⟨j, k, jk, he⟩ := Finset.card_eq_two.mp ht
  have hj := Finset.mem_erase.mp (show j ∈ (M.star (p i)).erase i by simp [he])
  have hk := Finset.mem_erase.mp (show k ∈ (M.star (p i)).erase i by simp [he])
  refine ⟨j, k, hj.1.symm, hk.1.symm, jk, M.mem.mp hj.2, M.mem.mp hk.2, fun x hx => ?_⟩
  by_cases h : x = i
  · exact Or.inl h
  · have h' := Finset.mem_erase.mpr ⟨h, M.mem.mpr hx⟩
    rw [he] at h'
    exact Or.inr (by simpa using h')

open Classical in
private theorem Model.regular (M : Model G p) [Fintype E] :
    (portExpansion p).IsRegularOfDegree 4 := by
  intro a
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_four]
  rcases a with e | i
  · obtain ⟨x, y, ex, ey, xy, hx, hy, hl⟩ := M.others (e, false)
    obtain ⟨z, w, ez, ew, zw, hz, hw, hr⟩ := M.others (e, true)
    have ne := ends_ne M e
    refine ⟨inr x, inr y, inr z, inr w, inr_injective.ne xy, ?_, ?_, ?_, ?_,
      inr_injective.ne zw, ?_⟩
    all_goals try solve | simp only [ne_eq, inr.injEq]; grind
    ext a
    rw [mem_neighborFinset]
    rcases a with f | i
    · simp [no_port]
    · rw [M.at_port (e, false)]
      simp only [flipEnd, Bool.not_false, Finset.mem_insert, Finset.mem_singleton, inr.injEq]
      grind
  · obtain ⟨j, k, ij, ik, jk, hj, hk, h⟩ := M.others i
    have ne : j.1 ≠ k.1 := fun e => jk (M.same (hj.trans hk.symm) e)
    refine ⟨inr j, inr k, inl j.1, inl k.1, ?_, by simp, by simp, by simp, by simp, ?_, ?_⟩
    · simpa using jk
    · simpa using ne
    ext a
    rw [mem_neighborFinset]
    rcases a with e | l
    · rw [adj_comm, M.spoke]
      simp only [Finset.mem_insert, Finset.mem_singleton, inl.injEq, reduceCtorEq, false_or]
      constructor
      · rintro ⟨d, rfl, hd, hne⟩
        rcases h d hd with hd | hd | hd <;> simp_all
      · rintro (rfl | rfl)
        · exact ⟨j, rfl, hj, ij.symm⟩
        · exact ⟨k, rfl, hk, ik.symm⟩
    · simp only [corner_adj, Finset.mem_insert, Finset.mem_singleton, inr.injEq, reduceCtorEq]
      grind

noncomputable section Drawing

open PlanarGrid Topology Filter
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung renaming ori' → turn
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung (segment_comm)

private theorem general_drawing [Finite V] (h : G.IsPlanar) :
    ∃ f : V → Point, General f ∧ Clear f G := by
  let _ := Fintype.ofFinite V
  obtain ⟨_, _, _, hg, hc⟩ := small_drawing h
  exact ⟨_, hg, hc⟩

private theorem planar_of_separate [Finite V] {p : V → Point} (h : Separate p G)
    (many : ∀ a b : V, a ≠ b → ∃ c, a ≠ c ∧ b ≠ c) : G.IsPlanar := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  let x (a : V) : ℝ := (e a).val
  have hx : Function.Injective x := fun _ _ he => e.injective (Fin.ext (Nat.cast_injective he))
  let q (a : V) : Point := (x a, (x a)^2)
  have hq : ∀ ⦃a b c : V⦄, a ≠ b → a ≠ c → b ≠ c → turn (q a) (q b) (q c) ≠ 0 := by
    intro a b c ab ac bc
    rw [show turn (q a) (q b) (q c) = (x b - x a) * (x c - x a) * (x c - x b) by
      simp only [q, turn]; ring]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hx.ne ab.symm))
      (sub_ne_zero.mpr (hx.ne ac.symm))) (sub_ne_zero.mpr (hx.ne bc.symm))
  let f (t : ℝ) (a : V) := mix (p a) (q a) t
  have cf (a : V) : Continuous fun t => f t a := by unfold f mix ray; fun_prop
  have hs : Separate (f 0) G := by simpa [f, mix, ray] using h
  obtain ⟨t, ht, sep⟩ := ((general_near p q many hq).and
    ((hs.stable f cf).filter_mono nhdsWithin_le_nhds)).exists
  exact Or.inr ⟨f t, ht.inj, fun _ _ ha => ht.inj.ne ha.ne, sep.clear ht⟩

-- The segment pair may have collapsed to a point at time zero.
private theorem apart_near {a b c d : ℝ → Point} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d)
    (h : Disjoint (Segment (a 0) (b 0)) (Segment (c 0) (d 0))) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Disjoint (Segment (a t) (b t)) (Segment (c t) (d t)) := by
  have closed := PlanarQueueNumber.Geometry.closed_segment_contact ha hb hc hd
  have hn : ¬ (Segment (a 0) (b 0) ∩ Segment (c 0) (d 0)).Nonempty :=
    fun ⟨_, i, j⟩ => Set.disjoint_left.mp h i j
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [closed.isOpen_compl.mem_nhds hn] with t ht
  exact Set.disjoint_left.mpr fun z i j => ht ⟨z, i, j⟩

variable {f : V → Point}

private def port (f : V → Point) (p : E × Bool → V) (e : E) :=
  mix (f (p (e, false))) (f (p (e, true))) (1 / 2)

private theorem port_eq (f : V → Point) (p : E × Bool → V) (i : E × Bool) :
    port f p i.1 = mix (f (p i)) (f (p (flipEnd i))) (1 / 2) := by
  rcases i with ⟨e, _ | _⟩
  · rfl
  · unfold port
    rw [mix_swap]
    norm_num [flipEnd]

private theorem Model.directions (M : Model G p) (hg : General f)
    (h : p i = p j) (ne : i ≠ j) :
    det2 (port f p i.1 - f (p i)) (port f p j.1 - f (p j)) ≠ 0 := by
  have he : p (flipEnd i) ≠ p (flipEnd j) := fun e => ne (M.inj h e)
  have hj : p i ≠ p (flipEnd j) := h ▸ (M.adj j).ne
  have ht := hg.pos (M.adj i).ne hj he
  rw [port_eq f p i, port_eq f p j, ← h]
  simp only [mix, ray, add_sub_cancel_left, det2, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
  unfold turn at ht
  intro eq
  apply ht
  linear_combination 4 * eq

private theorem half {a b z : Point} (hz : z ∈ Segment a (mix a b (1 / 2))) (hab : a ≠ b) :
    z ∈ Segment a b ∧ z ≠ b := by
  obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := segment_iff.mp hz
  have eq : mix a (mix a b (1 / 2)) t = mix a b (t / 2) := by
    simp [mix, ray, smul_smul, div_eq_mul_inv]
  rw [eq]
  refine ⟨segment_iff.mpr ⟨t / 2, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
  intro he
  have hz : (t / 2 - 1) • (b - a) = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact (eq_sub_iff_add_eq'.mpr he)
  rcases smul_eq_zero.mp hz with h | h
  · linarith
  · exact hab (sub_eq_zero.mp h).symm

private theorem Model.halves (M : Model G p) (hg : General f) (hc : Clear f G)
    (hv : p i ≠ p j) (ne : i.1 ≠ j.1) :
    Disjoint (Segment (port f p i.1) (f (p i))) (Segment (port f p j.1) (f (p j))) := by
  rw [port_eq f p i, port_eq f p j, segment_comm _ (f (p i)), segment_comm _ (f (p j))]
  refine Set.disjoint_left.mpr fun z hi hj => ?_
  obtain ⟨hi, ei⟩ := half hi (hg.inj.ne (M.adj i).ne)
  obtain ⟨hj, ej⟩ := half hj (hg.inj.ne (M.adj j).ne)
  have hpair : ({p i, p (flipEnd i)} : Set V) ≠ {p j, p (flipEnd j)} := by
    intro e
    rcases Set.pair_eq_pair_iff.mp e with h | h
    · exact hv h.1
    · have he : i = flipEnd j := M.inj h.1 (by rw [flip_flip]; exact h.2)
      exact ne (show i.1 = (flipEnd j).1 from congrArg Prod.fst he)
  obtain ⟨u, v⟩ := hc (M.adj i) (M.adj j) hpair ⟨hi, hj⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at u v
  exact hv (hg.inj ((u.resolve_right ei).symm.trans (v.resolve_right ej)))

private def Local (p : E × Bool → V) (r : E → Point) (q : E × Bool → Point) : Prop :=
  ∀ i j k, p i = p j → p i = p k → i ≠ j → i ≠ k → j ≠ k →
    Disjoint (Segment (r i.1) (q j)) (Segment (q i) (q k)) ∧
    Disjoint (Segment (r i.1) (q j)) (Segment (r j.1) (q i)) ∧
    Disjoint (Segment (r i.1) (q j)) (Segment (r j.1) (q k))

private theorem shift {a b c d : Point} (o : Point)
    (h : Disjoint (Segment (a - o) (b - o)) (Segment (c - o) (d - o))) :
    Disjoint (Segment a b) (Segment c d) := by
  have sub {z x y : Point} (hz : z ∈ Segment x y) : z - o ∈ Segment (x - o) (y - o) := by
    obtain ⟨t, ht, rfl⟩ := segment_iff.mp hz
    refine segment_iff.mpr ⟨t, ht, ?_⟩
    simp only [mix, ray, sub_sub_sub_cancel_right, add_sub_right_comm]
  exact Set.disjoint_left.mpr fun _ i j => Set.disjoint_left.mp h (sub i) (sub j)

private theorem Model.draw [Finite V] (M : Model G p) (hg : General f) :
    ∃ q : ℝ → E × Bool → Point, (∀ i, Continuous fun t => q t i) ∧
      (∀ i, q 0 i = f (p i)) ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), Local p (port f p) (q t) := by
  have dir (v : V) (i) (hi : i ∈ M.star v) (j) (hj : j ∈ M.star v) (ne : i ≠ j) :
      det2 (port f p i.1 - f v) (port f p j.1 - f v) ≠ 0 := by
    have h := M.directions hg ((M.mem.mp hi).trans (M.mem.mp hj).symm) ne
    rwa [M.mem.mp hi, M.mem.mp hj] at h
  choose u hu using fun v => ThreePorts.small_triangle (M.star v) (M.three v)
    (fun i => port f p i.1 - f v) (dir v)
  let q (t : ℝ) (i : E × Bool) := f (p i) + t • u (p i) i
  refine ⟨q, fun i => by unfold q; fun_prop, fun i => by simp [q], ?_⟩
  filter_upwards [eventually_all.mpr hu] with t ht
  intro i j k ij ik a b c
  have h := ht (p i) i (M.mem.mpr rfl) j (M.mem.mpr ij.symm) k (M.mem.mpr ik.symm) a b c
  refine ⟨shift (f (p i)) ?_, shift (f (p i)) ?_, shift (f (p i)) ?_⟩
  · simpa only [q, ← ij, ← ik, add_sub_cancel_left] using h.1
  · simpa only [q, ← ij, add_sub_cancel_left] using h.2.1
  · simpa only [q, ← ij, ← ik, add_sub_cancel_left] using h.2.2

variable {r : E → Point} {q : E × Bool → Point} {l : E × Bool}

private theorem Model.third (M : Model G p) (h : p i = p j) (ne : i ≠ j) :
    ∃ k, p i = p k ∧ i ≠ k ∧ j ≠ k ∧ ∀ x, p i = p x → x = i ∨ x = j ∨ x = k := by
  obtain ⟨a, b, ia, ib, ab, pa, pb, all⟩ := M.others i
  rcases all j h.symm with e | rfl | rfl
  · exact (ne e.symm).elim
  · exact ⟨b, pb.symm, ib, ab, fun x he => all x he.symm⟩
  · exact ⟨a, pa.symm, ia, ab.symm, fun x he => by specialize all x he.symm; tauto⟩

private theorem Model.local_spokes (M : Model G p) (h : Local p r q)
    (ij : p i = p j) (ik : p i = p k) (kl : p k = p l)
    (a : i ≠ j) (b : k ≠ l) (c : i ≠ k) (d : j ≠ l) :
    Disjoint (Segment (r i.1) (q j)) (Segment (r k.1) (q l)) := by
  obtain ⟨u, iu, e, g, all⟩ := M.third ij a
  have hk := all k ik
  have hl := all l (ik.trans kl)
  rcases hk.resolve_left c.symm with eq | eq
  · subst k
    have ht := h i j u ij iu a e g
    rcases hl with eq | eq | eq
    · rw [eq]; exact ht.2.1
    · exact (d eq.symm).elim
    · rw [eq]; exact ht.2.2
  · subst k
    have eq : l = i := by grind
    subst l
    exact (h u i j iu.symm (iu.symm.trans ij) e.symm g.symm a).2.2.symm

private theorem Model.local_edge (M : Model G p) (h : Local p r q)
    (ij : p i = p j) (ik : p i = p k) (kl : p k = p l)
    (a : i ≠ j) (b : k ≠ l) (c : j ≠ k) (d : j ≠ l) :
    Disjoint (Segment (r i.1) (q j)) (Segment (q k) (q l)) := by
  obtain ⟨u, iu, e, g, all⟩ := M.third ij a
  have hk := all k ik
  have hl := all l (ik.trans kl)
  have eq : k = i ∧ l = u ∨ k = u ∧ l = i := by grind
  rcases eq with ⟨hk, hl⟩ | ⟨hk, hl⟩
  · rw [hk, hl]; exact (h i j u ij iu a e g).1
  · rw [hk, hl, segment_comm (q u)]; exact (h i j u ij iu a e g).1

private theorem at_center {z a : Point} (h : z ∈ Segment a a) : z = a := by
  obtain ⟨t, _, rfl⟩ := segment_iff.mp h
  simp [mix, ray]

private theorem Model.shrink [Finite E] (M : Model G p) (hg : General f) (hc : Clear f G)
    (u : ℝ → E × Bool → Point) (cu : ∀ i, Continuous fun t => u t i)
    (u0 : ∀ i, u 0 i = f (p i)) (hu : ∀ᶠ t in 𝓝[>] (0 : ℝ), Local p (port f p) (u t)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Separate (Sum.elim (port f p) (u t)) (portExpansion p) := by
  let d (t : ℝ) := Sum.elim (port f p) (u t)
  let miss (x y z w : E ⊕ E × Bool) := ∀ᶠ t in 𝓝[>] (0 : ℝ),
    Disjoint (Segment (d t x) (d t y)) (Segment (d t z) (d t w))
  have turn₁ {x y z w} (h : miss x y z w) : miss y x z w := by
    filter_upwards [h] with t ht
    rwa [segment_comm (d t y) (d t x)]
  have turn₂ {x y z w} (h : miss x y z w) : miss x y w z := by
    filter_upwards [h] with t ht
    rwa [segment_comm (d t w) (d t z)]
  have swap {x y z w} (h : miss x y z w) : miss z w x y := h.mono fun _ ht => ht.symm
  have sp {e j k l} (h : (portExpansion p).Adj (inl e) (inr j))
      (g : (portExpansion p).Adj (inr k) (inr l)) (jk : j ≠ k) (jl : j ≠ l) :
      miss (inl e) (inr j) (inr k) (inr l) := by
    obtain ⟨i, rfl, ij, a⟩ := M.spoke.mp h
    obtain ⟨b, kl⟩ := corner_adj.mp g
    by_cases ik : p i = p k
    · exact hu.mono fun _ ht => M.local_edge ht ij ik kl a b jk jl
    refine apart_near (a := fun _ => port f p i.1) continuous_const (cu j) (cu k) (cu l) ?_
    simp only [d, Sum.elim_inr, u0]
    rw [← ij, ← kl, port_eq f p i, segment_comm _ (f (p i))]
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨hz, hn⟩ := half hz (hg.inj.ne (M.adj i).ne)
    rw [at_center hz'] at hz hn
    exact (hg.endpoint (M.adj i).ne hz).elim (Ne.symm ik) (fun hk => hn (congrArg f hk))
  have ss {e j g l} (h : (portExpansion p).Adj (inl e) (inr j))
      (h' : (portExpansion p).Adj (inl g) (inr l)) (eg : e ≠ g) (jl : j ≠ l) :
      miss (inl e) (inr j) (inl g) (inr l) := by
    obtain ⟨i, rfl, ij, a⟩ := M.spoke.mp h
    obtain ⟨k, rfl, kl, b⟩ := M.spoke.mp h'
    by_cases ik : p i = p k
    · exact hu.mono fun _ ht => M.local_spokes ht ij ik kl a b (ne_of_apply_ne _ eg) jl
    refine apart_near (a := fun _ => port f p i.1) (c := fun _ => port f p k.1)
      continuous_const (cu j) continuous_const (cu l) ?_
    simp only [d, Sum.elim_inr, u0, ← ij, ← kl]
    exact M.halves hg hc ik eg
  have tt {i j k l} (h : (portExpansion p).Adj (inr i) (inr j))
      (h' : (portExpansion p).Adj (inr k) (inr l)) (ik : i ≠ k) (il : i ≠ l)
      (jk : j ≠ k) (jl : j ≠ l) : miss (inr i) (inr j) (inr k) (inr l) := by
    obtain ⟨a, ij⟩ := corner_adj.mp h
    obtain ⟨b, kl⟩ := corner_adj.mp h'
    have ne : p i ≠ p k := by
      intro eq
      obtain ⟨x, _, _, _, all⟩ := M.third ij a
      have hk := all k eq
      have hl := all l (eq.trans kl)
      grind
    refine apart_near (cu i) (cu j) (cu k) (cu l) ?_
    simp only [d, Sum.elim_inr, u0, ← ij, ← kl]
    exact Set.disjoint_left.mpr fun _ h g => hg.inj.ne ne ((at_center h).symm.trans (at_center g))
  unfold Separate
  refine eventually_all.mpr fun x => eventually_all.mpr fun y => eventually_all.mpr fun z =>
    eventually_all.mpr fun w => eventually_all.mpr fun h => eventually_all.mpr fun g =>
    eventually_all.mpr fun xz => eventually_all.mpr fun xw => eventually_all.mpr fun yz =>
    eventually_all.mpr fun yw => ?_
  suffices hm : miss x y z w from hm.mono fun _ ht => Set.disjoint_left.mp ht
  cases x <;> cases y <;> cases z <;> cases w <;>
    simp only [ne_eq, inr.injEq, inl.injEq, no_port] at h g xz xw yz yw
  · exact ss h g xz yw
  · exact turn₂ (ss h g.symm xw yz)
  · exact sp h g yz yw
  · exact turn₁ (ss h.symm g yz xw)
  · exact turn₁ (turn₂ (ss h.symm g.symm yw xz))
  · exact turn₁ (sp h.symm g xz xw)
  · exact swap (sp g h (Ne.symm xw) (Ne.symm yw))
  · exact swap (turn₁ (sp g.symm h (Ne.symm xz) (Ne.symm yz)))
  · exact tt h g xz xw yz yw

private theorem Model.planar [Finite V] [Finite E] (M : Model G p) (hg : G.IsPlanar) :
    (portExpansion p).IsPlanar := by
  obtain ⟨f, h, hc⟩ := general_drawing hg
  obtain ⟨q, cq, hq, hu⟩ := M.draw h
  obtain ⟨t, ht⟩ := (M.shrink h hc q cq hq hu).exists
  apply planar_of_separate ht
  intro a b _
  have : Nonempty E := by cases a with
    | inl e => exact ⟨e⟩
    | inr i => exact ⟨i.1⟩
  obtain ⟨e⟩ := this
  by_cases he : a ≠ inl e ∧ b ≠ inl e
  · exact ⟨_, he⟩
  by_cases hf : a ≠ inr (e, false) ∧ b ≠ inr (e, false)
  · exact ⟨_, hf⟩
  exact ⟨inr (e, true), by grind⟩

end Drawing

open Classical in
private theorem model [Fintype V] [Finite E] [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 3)
    (adj : ∀ i, G.Adj (p i) (p (flipEnd i)))
    (onto : ∀ ⦃v w⦄, G.Adj v w → ∃ i, p i = v ∧ p (flipEnd i) = w)
    (inj : ∀ ⦃i j⦄, p i = p j → p (flipEnd i) = p (flipEnd j) → i = j) :
    Nonempty (Model G p) := by
  let _ := Fintype.ofFinite E
  let s (v : V) := Finset.univ.filter fun i => p i = v
  have mem {v i} : i ∈ s v ↔ p i = v := by simp [s]
  refine ⟨⟨adj, onto, inj, s, mem, fun v => ?_⟩⟩
  rw [← reg v, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun i _ => p (flipEnd i)) (fun i hi => ?_)
    (fun i hi j hj h => inj ((mem.mp hi).trans (mem.mp hj).symm) h) ?_
  · rw [mem_neighborFinset, ← mem.mp hi]
    exact adj i
  · intro w hw
    obtain ⟨i, hi, he⟩ := onto ((mem_neighborFinset _ _ _).mp hw)
    exact ⟨i, mem.mpr hi, he⟩

open Classical in
/-- **Planar four-regular expansion.** Suppose `p : E × Bool → V` lists the oriented edges
of a finite cubic planar graph `G` bijectively, with the reverse orientation given by
flipping the Boolean coordinate. Its triangle and port expansion is planar and four-regular. -/
public theorem regular_planar [Fintype V] [Fintype E] [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 3) (planar : G.IsPlanar) (adj : ∀ i, G.Adj (p i) (p (i.1, !i.2)))
    (onto : ∀ ⦃v w⦄, G.Adj v w → ∃ i, p i = v ∧ p (i.1, !i.2) = w)
    (inj : ∀ ⦃i j⦄, p i = p j → p (i.1, !i.2) = p (j.1, !j.2) → i = j) :
    (portExpansion p).IsRegularOfDegree 4 ∧ (portExpansion p).IsPlanar := by
  obtain ⟨M⟩ := model reg adj onto inj
  exact ⟨M.regular, M.planar planar⟩

section Cycles

-- Give the two neighbors explicitly; this also avoids choosing a decidability instance.
private def Two (C : SimpleGraph V) :=
  ∀ v, ∃ a b : V, a ≠ b ∧ ∀ w, C.Adj v w ↔ w = a ∨ w = b

private theorem two_iff (C : SimpleGraph V) : Two C ↔ ∀ v, (C.neighborSet v).ncard = 2 := by
  simp only [Two, Set.ncard_eq_two, Set.ext_iff, mem_neighborSet, Set.mem_insert_iff,
    Set.mem_singleton_iff]

private theorem factor [Fintype V] [DecidableEq V] (h : G.IsHamiltonian)
    (hn : 3 ≤ Fintype.card V) : ∃ C : SimpleGraph V, C ≤ G ∧ C.Connected ∧ Two C := by
  obtain ⟨v, w, hw⟩ := h (by omega)
  let C := w.toSubgraph.spanningCoe
  let incl : w.toSubgraph.coe →g C := ⟨Subtype.val, fun {_ _} h => h⟩
  have hi : Function.Surjective incl := fun x =>
    ⟨⟨x, w.mem_verts_toSubgraph.mpr (hw.mem_support x)⟩, rfl⟩
  refine ⟨C, w.toSubgraph.spanningCoe_le, w.toSubgraph_connected.coe.map incl hi,
    (two_iff _).mpr fun x => ?_⟩
  exact hw.isCycle.ncard_neighborSet_toSubgraph_eq_two (hw.mem_support x)

private theorem hamiltonian [Fintype V] [DecidableEq V] (hc : G.Connected) (ht : Two G) :
    G.IsHamiltonian :=
  MathlibExt.GraphTheory.HamiltonCyclePacking.isHamiltonian_of_connected hc ((two_iff G).mp ht)

private theorem lift_reach {W : Type*} {H : SimpleGraph W} (f : V → W)
    (hf : ∀ ⦃x y⦄, G.Adj x y → H.Reachable (f x) (f y)) (h : G.Reachable v w) :
    H.Reachable (f v) (f w) := by
  rw [reachable_iff_reflTransGen] at h ⊢
  exact Relation.ReflTransGen.lift' (r := G.Adj) (p := H.Adj) f
    (fun x y e => (H.reachable_iff_reflTransGen _ _).mp (hf e)) v w h

private theorem Model.corner (M : Model G p) (v : V) : ∃ i, p i = v := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp ((M.three v).symm ▸ (by decide : 0 < 3))
  exact ⟨i, M.mem.mp hi⟩

private theorem Model.fiber (M : Model G p) (v : V) :
    Set.InjOn Prod.fst (M.star v : Set (E × Bool)) := by
  intro i hi j hj e
  exact M.same ((M.mem.mp hi).trans (M.mem.mp hj).symm) e

private theorem flip_of_ne (h : i.1 = j.1) (ne : p i ≠ p j) : j = flipEnd i := by
  have hij : i ≠ j := ne_of_apply_ne _ ne
  rcases i with ⟨e, b⟩
  rcases j with ⟨g, c⟩
  change e = g at h
  subst g
  cases b <;> cases c <;> first | rfl | exact (hij rfl).elim

-- The two ends of the path through a port, contracted to their old vertices.
private def project (a b : E → V) := fromRel fun v w => ∃ e, a e = v ∧ b e = w

private def Across (a b : E → V) (v : V) (e : E) :=
  a e ≠ b e ∧ (a e = v ∨ b e = v)

private theorem project_adj {a b : E → V} {v w : V} :
    (project a b).Adj v w ↔ v ≠ w ∧ ∃ e, (a e = v ∧ b e = w) ∨ (b e = v ∧ a e = w) := by
  simp only [project, fromRel_adj]
  grind

private theorem project_reach (a b : E → V) (e : E) : (project a b).Reachable (a e) (b e) := by
  by_cases h : a e = b e
  · rw [h]
  exact (project_adj.mpr ⟨h, e, Or.inl ⟨rfl, rfl⟩⟩).reachable

variable {C : SimpleGraph (E ⊕ E × Bool)} {a b : E → E × Bool}

private def Passage (C : SimpleGraph (E ⊕ E × Bool)) (a b : E → E × Bool) : Prop :=
  ∀ e, a e ≠ b e ∧ ∀ x, C.Adj (inl e) x ↔ x = inr (a e) ∨ x = inr (b e)

private theorem passage (le : C ≤ portExpansion p) (ht : Two C) : ∃ a b, Passage C a b := by
  have h (e : E) : ∃ i j, i ≠ j ∧ ∀ x, C.Adj (inl e) x ↔ x = inr i ∨ x = inr j := by
    obtain ⟨x, y, ne, h⟩ := ht (inl e)
    cases x with
    | inl f => exact (no_port e f (le ((h _).mpr (.inl rfl)))).elim
    | inr i =>
      cases y with
      | inl f => exact (no_port e f (le ((h _).mpr (.inr rfl)))).elim
      | inr j => exact ⟨i, j, fun e => ne (congrArg inr e), h⟩
  choose a b h using h
  exact ⟨a, b, h⟩

private theorem Model.transition (M : Model G p) (le : C ≤ portExpansion p)
    (h : Passage C a b) (e : E) (ne : p (a e) ≠ p (b e)) :
    ∃ i, i.1 = e ∧ p i = p (a e) ∧ p (flipEnd i) = p (b e) := by
  obtain ⟨i, hi, ea, _⟩ := M.spoke.mp (le (((h e).2 _).mpr (.inl rfl)))
  obtain ⟨j, hj, eb, _⟩ := M.spoke.mp (le (((h e).2 _).mpr (.inr rfl)))
  have hj' := flip_of_ne (p := p) (hi.trans hj.symm) (by rwa [ea, eb])
  exact ⟨i, hi, ea, hj' ▸ eb⟩

private theorem Model.contract (M : Model G p) (le : C ≤ portExpansion p)
    (h : Passage C a b) (hc : C.Connected) :
    let D := project (p ∘ a) (p ∘ b)
    D ≤ G ∧ D.Connected := by
  let D := project (p ∘ a) (p ∘ b)
  have sub : D ≤ G := by
    intro v w hvw
    obtain ⟨ne, e, he⟩ := project_adj.mp hvw
    simp only [Function.comp_apply] at he
    obtain ⟨i, _, ha, hb⟩ := M.transition le h e (by grind)
    have hi := M.adj i
    rw [ha, hb] at hi
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hi
    · exact hi.symm
  let f := Sum.elim (p ∘ a) p
  have sp (e : E) (j : E × Bool) (ha : C.Adj (inl e) (inr j)) :
      D.Reachable (f (inl e)) (f (inr j)) := by
    rcases ((h e).2 _).mp ha with eq | eq
    · rw [eq]; exact .rfl
    · rw [eq]; exact project_reach _ _ e
  have step : ∀ ⦃x y⦄, C.Adj x y → D.Reachable (f x) (f y) := by
    rintro (e | i) (g | j) ha
    · exact (no_port _ _ (le ha)).elim
    · exact sp e j ha
    · exact (sp g i ha.symm).symm
    · change D.Reachable (p i) (p j)
      rw [(corner_adj.mp (le ha)).2]
  refine ⟨sub, (connected_iff _).mpr ⟨fun x y => ?_, hc.nonempty.map f⟩⟩
  obtain ⟨i, rfl⟩ := M.corner x
  obtain ⟨j, rfl⟩ := M.corner y
  exact lift_reach f step (hc (inr i) (inr j))

-- Keep just the cycle edges with a corner above v. The odd vertices are exactly
-- the ports at which the cycle changes owner to or from v.
private def portion (p : E × Bool → V) (C : SimpleGraph (E ⊕ E × Bool)) (v : V) :=
  fromRel fun x y => C.Adj x y ∧ ∃ i, x = inr i ∧ p i = v

private theorem portion_corner (le : C ≤ portExpansion p) (v : V) (i : E × Bool)
    (x : E ⊕ E × Bool) :
    (portion p C v).Adj (inr i) x ↔ C.Adj (inr i) x ∧ p i = v := by
  rw [portion, fromRel_adj]
  constructor
  · rintro ⟨_, ⟨h, j, e, hj⟩ | ⟨h, j, rfl, hj⟩⟩
    · exact ⟨h, inr.inj e ▸ hj⟩
    · exact ⟨h.symm, (corner_adj.mp (le h.symm)).2.trans hj⟩
  · rintro ⟨h, e⟩
    exact ⟨h.ne, Or.inl ⟨h, i, rfl, e⟩⟩

open Classical in
private theorem odd_port [Fintype E] (h : Passage C a b) (p : E × Bool → V) (v : V) (e : E) :
    Odd ((portion p C v).degree (inl e)) ↔ Across (p ∘ a) (p ∘ b) v e := by
  have adj (x) : (portion p C v).Adj (inl e) x ↔
      (x = inr (a e) ∧ p (a e) = v) ∨ (x = inr (b e) ∧ p (b e) = v) := by
    rw [portion, fromRel_adj, adj_comm (G := C) x, (h e).2]
    simp only [reduceCtorEq, false_and, exists_false, and_false, false_or]
    grind
  rw [← card_neighborFinset_eq_degree]
  have eq : (portion p C v).neighborFinset (inl e) =
      (if p (a e) = v then {inr (a e)} else ∅) ∪
      (if p (b e) = v then {inr (b e)} else ∅) := by
    ext x
    rw [mem_neighborFinset, adj]
    split_ifs <;> simp_all
  rw [eq]
  simp only [Across, Function.comp_apply]
  by_cases ha : p (a e) = v <;> by_cases hb : p (b e) = v <;>
    simp [ha, hb, (h e).1, Nat.odd_iff]
  grind

open Classical in
private theorem parity [Fintype E] (le : C ≤ portExpansion p) (h : Passage C a b) (ht : Two C)
    (v : V) : Even (Finset.univ.filter (Across (p ∘ a) (p ∘ b) v)).card := by
  let L := portion p C v
  let s := Finset.univ.filter (Across (p ∘ a) (p ∘ b) v)
  have eq : (Finset.univ.filter fun x => Odd (L.degree x)) = s.image inl := by
    ext x
    rcases x with e | i
    · simp [s, L, odd_port h p]
    have he : L.neighborSet (inr i) = if p i = v then C.neighborSet (inr i) else ∅ := by
      ext y
      rw [mem_neighborSet, portion_corner le]
      split <;> simp_all [mem_neighborSet]
    rw [Finset.mem_filter, ← ncard_neighborSet, he]
    split <;> simp [(two_iff _).mp ht, Nat.odd_iff]
  have hev := L.even_card_odd_degree_vertices
  rw [eq, Finset.card_image_of_injective _ inl_injective] at hev
  exact hev

open Classical in
private theorem Model.selected [Fintype V] (M : Model G p) {D : SimpleGraph V}
    (le : D ≤ G) (v : V) :
    ((M.star v).filter fun i => D.Adj v (p (flipEnd i))).card = D.degree v := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun i _ => p (flipEnd i))
    (fun i hi => (mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hi).2) ?_ ?_
  · intro i hi j hj eq
    exact M.inj ((M.mem.mp (Finset.mem_filter.mp hi).1).trans
      (M.mem.mp (Finset.mem_filter.mp hj).1).symm) eq
  · intro w hw
    have h := (mem_neighborFinset _ _ _).mp hw
    obtain ⟨i, hi, he⟩ := M.onto (le h)
    exact ⟨i, Finset.mem_filter.mpr ⟨M.mem.mpr hi, by rwa [he]⟩, he⟩

open Classical in
private theorem Model.crossings [Finite V] [Finite E] (M : Model G p)
    (le : C ≤ portExpansion p) (h : Passage C a b) (hc : C.Connected) (ht : Two C) :
    Two (project (p ∘ a) (p ∘ b)) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite E
  let D := project (p ∘ a) (p ∘ b)
  obtain ⟨sub, con⟩ := M.contract le h hc
  refine (two_iff D).mpr fun v => ?_
  let s := (M.star v).filter fun i => D.Adj v (p (flipEnd i))
  have eq : s.image Prod.fst = Finset.univ.filter (Across (p ∘ a) (p ∘ b) v) := by
    ext e
    simp only [s, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, M.mem,
      Across, Function.comp_apply]
    constructor
    · rintro ⟨i, ⟨rfl, hi⟩, rfl⟩
      obtain ⟨ne, f, he⟩ := project_adj.mp hi
      simp only [Function.comp_apply] at he
      obtain ⟨j, hj, ja, jb⟩ := M.transition le h f (by grind)
      have hf : i.1 = f := by
        rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · rw [M.inj (h₁.symm.trans ja.symm) (h₂.symm.trans jb.symm), hj]
        · have eq : i = flipEnd j := M.inj (h₁.symm.trans jb.symm)
            (by rw [flip_flip]; exact h₂.symm.trans ja.symm)
          exact (congrArg Prod.fst eq).trans hj
      rw [hf]
      grind
    · rintro ⟨ne, hv⟩
      obtain ⟨i, rfl, ia, ib⟩ := M.transition le h e ne
      rcases hv with rfl | rfl
      · refine ⟨i, ⟨ia, ?_⟩, rfl⟩
        rw [ib]
        exact project_adj.mpr ⟨ne, i.1, Or.inl ⟨rfl, rfl⟩⟩
      · refine ⟨flipEnd i, ⟨ib, ?_⟩, rfl⟩
        rw [flip_flip, ia]
        exact project_adj.mpr ⟨ne.symm, i.1, Or.inr ⟨rfl, rfl⟩⟩
  have hi : Set.InjOn Prod.fst (s : Set (E × Bool)) :=
    (M.fiber v).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hev := parity le h ht v
  rw [← eq, Finset.card_image_of_injOn hi, Nat.even_iff] at hev
  have hle : s.card ≤ 3 := (Finset.card_filter_le _ _).trans_eq (M.three v)
  obtain ⟨i, rfl⟩ := M.corner v
  have hp : 0 < D.degree (p i) := (con (p i) (p (flipEnd i))).degree_pos_left (M.adj i).ne
  have hs : s.card = D.degree (p i) := M.selected sub _
  rw [ncard_neighborSet]
  omega

private theorem Model.backward [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (M : Model G p) (h : (portExpansion p).IsHamiltonian) : G.IsHamiltonian := by
  have he : Nonempty E := h.nonempty.map (Sum.elim id Prod.fst)
  have hn : 3 ≤ Fintype.card (E ⊕ E × Bool) := by
    have := Fintype.card_pos (α := E)
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    omega
  obtain ⟨C, le, hc, ht⟩ := factor h hn
  obtain ⟨a, b, hab⟩ := passage le ht
  obtain ⟨sub, con⟩ := M.contract le hab hc
  exact (hamiltonian con (M.crossings le hab hc ht)).mono sub

-- At each old vertex name the two used incidences a,b in either order and the unused one c.
private structure Block (p : E × Bool → V) (D : SimpleGraph V) (v : V) where
  a : E × Bool
  b : E × Bool
  c : E × Bool
  ha : p a = v
  hb : p b = v
  hc : p c = v
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  all : ∀ i, p i = v → i = a ∨ i = b ∨ i = c
  used : ∀ i, p i = v → (D.Adj v (p (flipEnd i)) ↔ i = a ∨ i = b)

variable {D : SimpleGraph V}

private theorem Model.block [Finite V] (M : Model G p) (le : D ≤ G) (ht : Two D) (v : V) :
    Nonempty (Block p D v) := by
  classical
  let _ := Fintype.ofFinite V
  have h := M.selected le v
  rw [← ncard_neighborSet, (two_iff D).mp ht] at h
  obtain ⟨a, b, ab, eq⟩ := Finset.card_eq_two.mp h
  have ea : a ∈ (M.star v).filter fun i => D.Adj v (p (flipEnd i)) := by rw [eq]; simp
  have eb : b ∈ (M.star v).filter fun i => D.Adj v (p (flipEnd i)) := by rw [eq]; simp
  have ha := M.mem.mp (Finset.mem_filter.mp ea).1
  have hb := M.mem.mp (Finset.mem_filter.mp eb).1
  obtain ⟨c, h, ac, bc, all⟩ := M.third (ha.trans hb.symm) ab
  refine ⟨⟨a, b, c, ha, hb, h.symm.trans ha, ab, ac, bc,
    fun i hi => all i (ha.trans hi.symm), fun i hi => ?_⟩⟩
  have h' := Finset.ext_iff.mp eq i
  simpa [M.mem, hi] using h'

namespace Block

variable (B : Block p D v)

-- a, B, [c], A, C, b. The optional port c is inserted at its first end only.
private def arc (B : Block p D v) (x y : E ⊕ E × Bool) : Prop :=
  (x = inl B.a.1 ∧ y = inr B.b) ∨ (x = inl B.b.1 ∧ y = inr B.c) ∨
  (x = inr B.a ∧ y = inr B.c) ∨ (B.c.2 = true ∧ x = inr B.a ∧ y = inr B.b) ∨
  (B.c.2 = false ∧ x = inl B.c.1 ∧ (y = inr B.a ∨ y = inr B.b))

private def path (B : Block p D v) := fromRel B.arc

private theorem path_le (M : Model G p) (B : Block p D v) : B.path ≤ portExpansion p := by
  have sp {i j : E × Bool} (hi : p i = v) (hj : p j = v) (ne : i ≠ j) :
      (portExpansion p).Adj (inl i.1) (inr j) := M.spoke.mpr ⟨i, rfl, hi.trans hj.symm, ne⟩
  have sub {x y} (h : B.arc x y) : (portExpansion p).Adj x y := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, h | h⟩
    · exact sp B.ha B.hb B.ab
    · exact sp B.hb B.hc B.bc
    · exact corner_adj.mpr ⟨B.ac, B.ha.trans B.hc.symm⟩
    · exact corner_adj.mpr ⟨B.ab, B.ha.trans B.hb.symm⟩
    · rw [h]; exact sp B.hc B.ha B.ac.symm
    · rw [h]; exact sp B.hc B.hb B.bc.symm
  intro x y h
  rw [path, fromRel_adj] at h
  exact h.2.elim sub (fun k => (sub k).symm)

private theorem owner (B : Block p D v) {x} (h : B.path.Adj (inr i) x) : p i = v := by
  rw [path, fromRel_adj] at h
  have hp := h.2
  unfold arc at hp
  have ha := B.ha
  have hb := B.hb
  have hc := B.hc
  grind

private theorem pairs (B : Block p D v) (M : Model G p) (hi : p i = v) :
    ∃ x y, x ≠ y ∧ ∀ z, B.path.Adj (inr i) z ↔ z = x ∨ z = y := by
  have ab := B.ab
  have ac := B.ac
  have bc := B.bc
  rcases B.all i hi with h | h | h <;> subst i
  · cases he : B.c.2
    · refine ⟨inr B.c, inl B.c.1, by simp, fun z => ?_⟩
      rw [path, fromRel_adj]; unfold arc; grind
    · refine ⟨inr B.c, inr B.b, inr_injective.ne bc.symm, fun z => ?_⟩
      rw [path, fromRel_adj]; unfold arc; grind
  · cases he : B.c.2
    · have ne : B.a.1 ≠ B.c.1 := by
        intro eq
        exact ac (M.same (B.ha.trans B.hc.symm) eq)
      refine ⟨inl B.a.1, inl B.c.1, inl_injective.ne ne, fun z => ?_⟩
      rw [path, fromRel_adj]; unfold arc; grind
    · refine ⟨inl B.a.1, inr B.a, by simp, fun z => ?_⟩
      rw [path, fromRel_adj]; unfold arc; grind
  · refine ⟨inl B.b.1, inr B.a, by simp, fun z => ?_⟩
    rw [path, fromRel_adj]; unfold arc; grind

private theorem incident (B : Block p D v) {x} (h : B.path.Adj (inl e) x) :
    v = p (e, false) ∨ v = p (e, true) := by
  have hp {i : E × Bool} (hi : p i = v) (he : e = i.1) :
      v = p (e, false) ∨ v = p (e, true) := by
    rw [← hi, he]
    cases i with | mk g b => cases b <;> simp
  rw [path, fromRel_adj] at h
  have ha := hp B.ha
  have hb := hp B.hb
  have hc := hp B.hc
  unfold arc at h
  grind

private theorem single (B : Block p D v) (M : Model G p) (hi : p i = v)
    (he : D.Adj v (p (flipEnd i))) :
    ∃ j, p j = v ∧ ∀ x, B.path.Adj (inl i.1) x ↔ x = inr j := by
  have ab : B.a.1 ≠ B.b.1 := fun e => B.ab (M.same (B.ha.trans B.hb.symm) e)
  have ac : B.a.1 ≠ B.c.1 := fun e => B.ac (M.same (B.ha.trans B.hc.symm) e)
  have bc : B.b.1 ≠ B.c.1 := fun e => B.bc (M.same (B.hb.trans B.hc.symm) e)
  rcases (B.used i hi).mp he with h | h <;> subst i
  · refine ⟨B.b, B.hb, fun x => ?_⟩
    rw [path, fromRel_adj]; unfold arc; grind
  · refine ⟨B.c, B.hc, fun x => ?_⟩
    rw [path, fromRel_adj]; unfold arc; grind

private theorem detour (B : Block p D v) (M : Model G p) (hi : p i = v)
    (he : ¬ D.Adj v (p (flipEnd i))) (x) :
    B.path.Adj (inl i.1) x ↔ i.2 = false ∧ (x = inr B.a ∨ x = inr B.b) := by
  have h : i = B.c := (B.all i hi).resolve_left (fun e => he ((B.used i hi).mpr (.inl e)))
    |>.resolve_left (fun e => he ((B.used i hi).mpr (.inr e)))
  have ac : B.a.1 ≠ B.c.1 := fun e => B.ac (M.same (B.ha.trans B.hc.symm) e)
  have bc : B.b.1 ≠ B.c.1 := fun e => B.bc (M.same (B.hb.trans B.hc.symm) e)
  rw [h, path, fromRel_adj]; unfold arc; grind

private theorem within (B : Block p D v) (hi : p i = v) :
    B.path.Reachable (inr B.a) (inr i) := by
  have step {x y} (ne : x ≠ y) (h : B.arc x y) : B.path.Reachable x y := by
    apply Adj.reachable
    rw [path, fromRel_adj]
    exact ⟨ne, Or.inl h⟩
  rcases B.all i hi with h | h | h <;> rw [h]
  · cases he : B.c.2
    · have ha : B.path.Reachable (inl B.c.1) (inr B.a) :=
        step (by simp) (by unfold arc; grind)
      exact ha.symm.trans (step (by simp) (by unfold arc; grind))
    · exact step (inr_injective.ne B.ab) (by unfold arc; grind)
  · exact step (inr_injective.ne B.ac) (by unfold arc; grind)

private theorem out (B : Block p D v) (M : Model G p) (hi : p i = v)
    (he : D.Adj v (p (flipEnd i))) : B.path.Reachable (inr B.a) (inl i.1) := by
  obtain ⟨j, hj, h⟩ := B.single M hi he
  exact (B.within hj).trans (((h _).mpr rfl).symm.reachable)

end Block

variable (B : ∀ v, Block p D v)

private def tour (B : ∀ v, Block p D v) := ⨆ v, (B v).path

private theorem tour_port (e : E) (x : E ⊕ E × Bool) :
    (tour B).Adj (inl e) x ↔ (B (p (e, false))).path.Adj (inl e) x ∨
      (B (p (e, true))).path.Adj (inl e) x := by
  rw [tour, iSup_adj]
  constructor
  · rintro ⟨v, h⟩
    rcases (B v).incident h with he | he <;> subst v
    · exact Or.inl h
    · exact Or.inr h
  · exact fun h => h.elim (fun k => ⟨_, k⟩) (fun k => ⟨_, k⟩)

private theorem tour_two (M : Model G p) (B : ∀ v, Block p D v) : Two (tour B) := by
  rintro (e | i)
  · by_cases h : D.Adj (p (e, false)) (p (e, true))
    · obtain ⟨i, hi, fi⟩ := (B _).single M (i := (e, false)) rfl h
      obtain ⟨j, hj, fj⟩ := (B _).single M (i := (e, true)) rfl h.symm
      have ne : i ≠ j := fun eq => ends_ne M e (hi.symm.trans (eq ▸ hj))
      refine ⟨inr i, inr j, inr_injective.ne ne, fun x => ?_⟩
      exact (tour_port B e x).trans (or_congr (fi x) (fj x))
    · let b := B (p (e, false))
      refine ⟨inr b.a, inr b.b, inr_injective.ne b.ab, fun x => ?_⟩
      have f := b.detour M (i := (e, false)) rfl h x
      have g := (B _).detour M (i := (e, true)) rfl (fun a => h a.symm) x
      exact (tour_port B e x).trans (by simpa only [Bool.true_eq_false, false_and, true_and,
        or_false] using (or_congr f g))
  · obtain ⟨x, y, ne, h⟩ := (B (p i)).pairs M (i := i) rfl
    refine ⟨x, y, ne, fun z => ?_⟩
    rw [tour, iSup_adj, ← h]
    constructor
    · rintro ⟨v, hv⟩
      rw [(B v).owner hv]
      exact hv
    · exact fun k => ⟨_, k⟩

private theorem tour_connected (M : Model G p) (B : ∀ v, Block p D v) (hc : D.Connected)
    (le : D ≤ G) : (tour B).Connected := by
  let f (v) : E ⊕ E × Bool := inr (B v).a
  have sub (v) : (B v).path ≤ tour B := le_iSup (fun v => (B v).path) v
  have step : ∀ ⦃v w⦄, D.Adj v w → (tour B).Reachable (f v) (f w) := by
    intro v w h
    obtain ⟨i, hi, hj⟩ := M.onto (le h)
    have hv := ((B v).out M hi (by rwa [hj])).mono (sub v)
    have hw := ((B w).out M hj (by rw [flip_flip, hi]; exact h.symm)).mono (sub w)
    exact hv.trans hw.symm
  obtain ⟨v⟩ := hc.nonempty
  have corner (i : E × Bool) : (tour B).Reachable (f v) (inr i) :=
    (lift_reach f step (hc v (p i))).trans (((B (p i)).within (i := i) rfl).mono (sub _))
  refine (connected_iff_exists_forall_reachable _).mpr ⟨f v, ?_⟩
  rintro (e | i)
  · obtain ⟨x, _, _, h⟩ := tour_two M B (inl e)
    have hx := (h x).mpr (.inl rfl)
    rcases x with g | j
    · obtain ⟨w, hw⟩ := iSup_adj.mp hx
      exact (no_port _ _ ((B w).path_le M hw)).elim
    · exact (corner j).trans hx.symm.reachable
  · exact corner i

private theorem Model.forward [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : Model G p) (h : G.IsHamiltonian) : (portExpansion p).IsHamiltonian := by
  have hn : 3 ≤ Fintype.card V := by
    obtain ⟨v⟩ := h.nonempty
    obtain ⟨i, rfl⟩ := M.corner v
    obtain ⟨j, k, ij, ik, jk, hj, hk, _⟩ := M.others i
    have ne {x y : E × Bool} (a : p x = p y) (b : x ≠ y) :
        p (flipEnd x) ≠ p (flipEnd y) := fun e => b (M.inj a e)
    classical
    rw [← Finset.card_univ, Nat.succ_le_iff]
    exact Finset.two_lt_card_iff.mpr ⟨_, _, _, Finset.mem_univ _, Finset.mem_univ _,
      Finset.mem_univ _, ne hj.symm ij, ne hk.symm ik, ne (hj.trans hk.symm) jk⟩
  obtain ⟨D, le, hc, ht⟩ := factor h hn
  let B (v) := Classical.choice (M.block le ht v)
  have sub : tour B ≤ portExpansion p := iSup_le fun v => (B v).path_le M
  exact (hamiltonian (tour_connected M B hc le) (tour_two M B)).mono sub

/-- **Hamiltonicity under triangle and port expansion.** Suppose `p : E × Bool → V` lists
both orientations of the edges of a finite cubic graph `G` bijectively, with the reverse
orientation given by flipping the Boolean coordinate. The expansion is Hamiltonian if and
only if `G` is Hamiltonian. -/
public theorem hamiltonian_iff [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 3) (adj : ∀ i, G.Adj (p i) (p (i.1, !i.2)))
    (onto : ∀ ⦃v w⦄, G.Adj v w → ∃ i, p i = v ∧ p (i.1, !i.2) = w)
    (inj : ∀ ⦃i j⦄, p i = p j → p (i.1, !i.2) = p (j.1, !j.2) → i = j) :
    (portExpansion p).IsHamiltonian ↔ G.IsHamiltonian := by
  obtain ⟨M⟩ := model reg adj onto inj
  exact ⟨M.backward, M.forward⟩

end Cycles

end PortExpansion
end SimpleGraph
