/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueWidthDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.RankWidthCliqueWidth

/-!
# CLIQUE-WIDTH belongs to NP

The certificate records only the binary branching of an expression. Each row stands for a nonempty
induced subgraph and lists its vertices, each with a first and a final label. A row either has one
vertex, or it combines two other rows on disjoint vertex sets: its vertices and first labels are
the vertices and final labels of these two rows. There is no need to check the order of the rows,
since a row is longer than each of the two rows it combines. To combine two rows, each required
cross-edge must belong to a complete pair of distinct classes of first labels **in the whole
union**. Joining these classes therefore adds no unwanted edges, even within a child. The final
labels may then coarsen the classes.

`compress` proves that such rows suffice: traversing an expression backwards, a missing edge
must still be addable by a complete join, and relabelling cannot separate equal labels. Unary
operations thus cost no rows. The vertex count is binary, so even one row per vertex could be
exponential. We retain only edge endpoints and vertex zero; `add_isolates` adds the remaining
isolates back by disjoint union, without needing another label.

`polyRaw_check` proves that the check on decoded instances and certificates is polynomial-time. A
yes-instance whose canonical encoding has `L` bits has an accepted certificate of encoded length at
most `22 (2 L + 1)³` (`check_complete`, `short_bits`).
-/

@[expose] public section

open SimpleGraph

namespace MetaMathlibExt.Complexity.NPComplete.CliqueWidth

/-! ### Local checks on the rows -/

-- The entries of a row are a vertex, its first label and its final label.
local notation "Row" => List (ℕ × ℕ × ℕ)

-- The graph of an edge list on all natural numbers. `fromRel` symmetrises the list and drops loops.
private def Net (E : List (ℕ × ℕ)) : SimpleGraph ℕ := fromRel fun x y => (x, y) ∈ E

-- The vertices of a row with their final labels.
private def final (r : Row) := r.map fun a => (a.1, a.2.2)

-- `r` combines `p` and `q`: its first labels are their final labels, vertices with equal first
-- labels have equal final labels, and each edge between the disjoint vertex sets of `p` and `q`
-- belongs to a complete pair of distinct classes of first labels.
private def Merge (T : SimpleGraph ℕ) (r p q : Row) :=
  (r.map fun a => (a.1, a.2.1)) = final p ++ final q ∧
  (∀ a ∈ r, ∀ b ∈ r, a.2.1 = b.2.1 → a.2.2 = b.2.2) ∧
  ∀ a ∈ final p, ∀ b ∈ final q, a.1 ≠ b.1 ∧ (T.Adj a.1 b.1 → a.2 ≠ b.2 ∧
    ∀ x ∈ r, ∀ y ∈ r, x.2.1 = a.2 → y.2.1 = b.2 → T.Adj x.1 y.1)

private def Step (T : SimpleGraph ℕ) (n k : ℕ) (c : List Row) (r : Row) :=
  r ≠ [] ∧ (∀ a ∈ r, a.1 < n ∧ a.2.1 < k ∧ a.2.2 < k) ∧
    (r.length = 1 ∨ ∃ p ∈ c, ∃ q ∈ c, Merge T r p q)

private def Check (i : CliqueWidthInstance) (c : List Row) :=
  WellFormed i ∧ (∀ r ∈ c, Step (Net i.2.1) i.1 i.2.2 c r) ∧
  ∃ r ∈ c, ∀ e ∈ i.2.1, e.1 ∈ r.map Prod.fst ∧ e.2 ∈ r.map Prod.fst

/-! ### Soundness: construct a labelled induced subgraph for each row -/

-- Some expression for the subgraph of `T` on the vertices of `r` has the final labels of `r`.
private def Realizes (T : SimpleGraph ℕ) (k : ℕ) (r : Row) :=
  ∃ (V : Type) (f : V → ℕ) (l : V → Fin k), Function.Injective f ∧
    (∀ a, a ∈ final r ↔ ∃ v, (f v, (l v).val) = a) ∧ CWExpressible k V (T.comap f) l

private theorem realize_merge {T : SimpleGraph ℕ} {k : ℕ} {r p q : Row} (hk : ∀ a ∈ r, a.2.2 < k)
    (hm : Merge T r p q) (hp : Realizes T k p) (hq : Realizes T k q) : Realizes T k r := by
  classical
  obtain ⟨V, f, l, hf, hl, hp⟩ := hp
  obtain ⟨W, g, m, hg, hl', hq⟩ := hq
  obtain ⟨hin, hc, hj⟩ := hm
  simp only [hl, hl', forall_exists_index, forall_apply_eq_imp_iff] at hj
  let u := Sum.elim f g
  let t := Sum.elim l m
  have ht (a) : a ∈ r.map (fun a => (a.1, a.2.1)) ↔ ∃ x, (u x, (t x).val) = a := by
    rw [hin]
    simp [u, t, hl, hl', Sum.exists]
  have hr (x) : ∃ z : Fin k, (u x, (t x).val, z.val) ∈ r := by
    obtain ⟨⟨_, _, z⟩, hz, he⟩ := List.mem_map.mp ((ht _).mpr ⟨x, rfl⟩)
    cases he
    exact ⟨⟨z, hk _ hz⟩, hz⟩
  choose s hs using hr
  refine ⟨V ⊕ W, u, s, hf.sumElim hg fun v w => (hj v w).1, fun a => ⟨fun ha => ?_, ?_⟩, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    obtain ⟨x, hx⟩ := (ht _).mp (List.mem_map_of_mem hb)
    grind
  · rintro ⟨x, rfl⟩
    exact List.mem_map.mpr ⟨_, hs x, rfl⟩
  · let pairs := Finset.univ.filter fun ab : Fin k × Fin k =>
      ab.1 ≠ ab.2 ∧ ∀ x y, t x = ab.1 → t y = ab.2 → T.Adj (u x) (u y)
    have cross (v w) (e : T.Adj (f v) (g w)) : (l v, m w) ∈ pairs := by
      obtain ⟨hne, h⟩ := (hj v w).2 e
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne (congrArg Fin.val h),
        fun x y ex ey => h _ (hs x) _ (hs y) (congrArg Fin.val ex) (congrArg Fin.val ey)⟩
    refine HasRankWidthAtMost.coarsen (l := t) ?_ fun x y e =>
      Fin.ext (hc _ (hs x) _ (hs y) (congrArg Fin.val e))
    convert HasRankWidthAtMost.join_pairs (hp.union hq) pairs
      fun _ h => (Finset.mem_filter.mp h).2.1 using 1
    ext x y
    rw [sup_adj, fromRel_adj]
    constructor
    · intro h
      rcases x with v | w <;> rcases y with v' | w'
      exacts [.inl h, .inr ⟨h.ne, .inl (cross _ _ h)⟩, .inr ⟨h.ne, .inr (cross _ _ h.symm)⟩, .inl h]
    · rintro (h | ⟨_, h | h⟩)
      · cases x <;> cases y <;> first | exact h | simp at h
      · exact (Finset.mem_filter.mp h).2.2 _ _ rfl rfl
      · exact ((Finset.mem_filter.mp h).2.2 _ _ rfl rfl).symm

private theorem realize {T : SimpleGraph ℕ} {n k : ℕ} {c : List Row} (hc : ∀ r ∈ c, Step T n k c r)
    (r : Row) (hr : r ∈ c) : Realizes T k r := by
  induction hn : r.length using Nat.strong_induction_on generalizing r with
  | _ _ ih =>
    subst hn
    obtain ⟨-, hv, h | ⟨p, hp, q, hq, hm⟩⟩ := hc r hr
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h
      refine ⟨Unit, fun _ => a.1, fun _ => ⟨a.2.2, (hv a (by simp)).2.2⟩,
        Function.injective_of_subsingleton _, by simp [final, eq_comm], ?_⟩
      convert CWExpressible.vertex Unit _
      ext
      simp
    · have h₁ := congrArg List.length hm.1
      have h₂ := List.length_pos_iff.mpr (hc p hp).1
      have h₃ := List.length_pos_iff.mpr (hc q hq).1
      simp only [final, List.length_append, List.length_map] at h₁
      exact realize_merge (fun a ha => (hv a ha).2.2) hm (ih _ (by omega) p hp rfl)
        (ih _ (by omega) q hq rfl)

-- Every labelled graph of `CWExpressible` is isomorphic to one of `Generated`.
private theorem generated_of_cw {k : ℕ} {V : Type} {G : SimpleGraph V} {l : V → Fin k}
    (h : CWExpressible k V G l) :
    ∃ (W : Type) (H : SimpleGraph W) (m : W → Fin k) (e : V ≃ W), Generated k W H m ∧
      G = H.comap e ∧ l = m ∘ e := by
  induction h with
  | vertex V i => exact ⟨_, _, _, Equiv.ofUnique V Unit, .vertex i, by ext; simp, rfl⟩
  | union _ _ ih ih' =>
    obtain ⟨_, _, _, e, hg, rfl, rfl⟩ := ih
    obtain ⟨_, _, _, d, hh, rfl, rfl⟩ := ih'
    exact ⟨_, _, _, e.sumCongr d, .union hg hh, by ext (x | x) (y | y) <;> simp,
      by ext (x | x) <;> simp⟩
  | join i j hij _ ih =>
    obtain ⟨_, _, _, e, hg, rfl, rfl⟩ := ih
    exact ⟨_, _, _, e, .join i j hij hg, by ext; simp [fromRel_adj], rfl⟩
  | relabel i j _ ih =>
    obtain ⟨_, _, _, e, hg, rfl, rfl⟩ := ih
    exact ⟨_, _, _, e, .relabel i j hg, rfl, rfl⟩
  | iso d _ ih =>
    obtain ⟨_, _, _, e, hg, rfl, rfl⟩ := ih
    exact ⟨_, _, _, d.symm.trans e, hg, by rw [← comap_symm]; rfl, rfl⟩

-- Let `K` list the vertices of an expression for an induced subgraph of `T`, and let every edge of
-- `T` have its ends in `K`. Then the subgraph on `K` and all vertices below `n` has an expression
-- too: the new vertices are isolated, and all of them get the label `color`.
private theorem add_isolates {T : SimpleGraph ℕ} {k : ℕ} {K : List ℕ} (color : Fin k)
    (hT : ∀ v w, T.Adj v w → v ∈ K) {V : Type} {f : V → ℕ} {l : V → Fin k}
    (hf : Function.Injective f) (hK : ∀ x, (∃ v, f v = x) ↔ x ∈ K)
    (h : CWExpressible k V (T.comap f) l) (n : ℕ) :
    ∃ (W : Type) (g : W → ℕ) (m : W → Fin k), Function.Injective g ∧
      (∀ x, (∃ w, g w = x) ↔ x ∈ K ∨ x < n) ∧ CWExpressible k W (T.comap g) m := by
  induction n with
  | zero => exact ⟨V, f, l, hf, by simpa using hK, h⟩
  | succ n ih =>
    obtain ⟨W, g, m, hg, hs, hG⟩ := ih
    by_cases hv : ∃ w, g w = n
    · exact ⟨W, g, m, hg, by grind, hG⟩
    · have hn (w) : ¬ T.Adj n w := fun h => hv ((hs n).mpr (.inl (hT _ _ h)))
      refine ⟨W ⊕ Unit, Sum.elim g fun _ => n, Sum.elim m fun _ => color,
        hg.sumElim (Function.injective_of_subsingleton _) fun x _ h => hv ⟨x, h⟩, ?_, ?_⟩
      · simp only [Sum.exists, Sum.elim_inl, Sum.elim_inr, hs]
        grind
      · convert hG.union (.vertex Unit color)
        ext (x | x) (y | y) <;> simp [hn, T.adj_comm _ n]

private theorem check_sound {i : CliqueWidthInstance} {c : List Row} (h : Check i c) :
    WellFormed i ∧ CliqueWidthFeasible i := by
  obtain ⟨hw, hc, r, hr, he⟩ := h
  obtain ⟨V, f, l, hf, hl, hcw⟩ := realize hc r hr
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hc r hr).1
  have hK (x) : (∃ v, f v = x) ↔ x ∈ r.map Prod.fst := by
    rw [show r.map Prod.fst = (final r).map Prod.fst by simp [final]]
    simp [-Prod.exists, hl]
  obtain ⟨W, g, m, hg, hs, hG⟩ := add_isolates (T := Net i.2.1)
    ⟨a.2.2, ((hc r hr).2.1 a ha).2.2⟩
    (fun _ _ h => h.2.elim (fun h => (he _ h).1) fun h => (he _ h).2) hf hK hcw i.1
  have hb (x) : g x < i.1 := by
    rcases (hs _).mp ⟨x, rfl⟩ with h | h
    · obtain ⟨b, hb, e⟩ := List.mem_map.mp h
      exact e ▸ ((hc r hr).2.1 b hb).1
    · exact h
  let e := Equiv.ofBijective (fun x => (⟨g x, hb x⟩ : Fin i.1))
    ⟨fun x y h => hg (congrArg Fin.val h), fun x => ((hs x).mpr (.inr x.2)).imp fun _ => Fin.ext⟩
  obtain ⟨A, H, t, d, ht, hd, -⟩ := generated_of_cw (hG.iso e)
  refine ⟨hw, A, H, t, ht, ⟨?_⟩⟩
  convert Iso.comap d H
  rw [← hd, ← comap_symm]
  ext x y
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, Net, hg.eq_iff,
    show ∀ x, (e x).val = g x from fun _ => rfl]

/-! ### Completeness: compress the expression on a chosen set of vertices -/

-- `r` has distinct vertices and occurs in a list of fewer than `2 * r.length` checked rows, none of
-- them longer than `r`.
private def Short (T : SimpleGraph ℕ) (n k : ℕ) (r : Row) :=
  (r.map Prod.fst).Nodup ∧ ∃ c : List Row, r ∈ c ∧ c.length + 1 ≤ 2 * r.length ∧
    ∀ p ∈ c, p.length ≤ r.length ∧ Step T n k c p

private theorem Step.mono {T : SimpleGraph ℕ} {n k : ℕ} {p : Row} {c d : List Row}
    (h : Step T n k c p) (hcd : c ⊆ d) : Step T n k d p := by
  grind [Step]

private theorem Short.merge {T : SimpleGraph ℕ} {n k : ℕ} {p q r : Row} (hp : Short T n k p)
    (hq : Short T n k q) (hr : ∀ a ∈ r, a.1 < n ∧ a.2.1 < k ∧ a.2.2 < k) (hm : Merge T r p q) :
    Short T n k r := by
  obtain ⟨np, c, hc, hcl, hpc⟩ := hp
  obtain ⟨nq, d, hd, hdl, hqd⟩ := hq
  have hlen := congrArg List.length hm.1
  have hfst := congrArg (List.map Prod.fst) hm.1
  simp only [final, List.length_append, List.length_map, List.map_append, List.map_map,
    Function.comp_def] at hlen hfst
  have hct : c ⊆ r :: (c ++ d) := by grind
  have hdt : d ⊆ r :: (c ++ d) := by grind
  refine ⟨?_, r :: (c ++ d), List.mem_cons_self, by grind, fun u hu => ?_⟩
  · rw [hfst, List.nodup_append]
    refine ⟨np, nq, fun x hx y hy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    exact (hm.2.2 _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb)).1
  · rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨le_rfl, List.ne_nil_of_length_pos (by omega), hr, .inr ⟨p, hct hc, q, hdt hd, hm⟩⟩
    rcases List.mem_append.mp hu with h | h
    · exact ⟨(hpc _ h).1.trans (by omega), (hpc _ h).2.mono hct⟩
    · exact ⟨(hqd _ h).1.trans (by omega), (hqd _ h).2.mono hdt⟩

-- Edges still to be added come in complete pairs of distinct label classes.
private def Pending {V : Type} {k : ℕ} (T : SimpleGraph ℕ) (G : SimpleGraph V) (f : V → ℕ)
    (l : V → Fin k) :=
  ∀ x y, T.Adj (f x) (f y) → ¬ G.Adj x y → l x ≠ l y ∧
    ∀ a b, l a = l x → l b = l y → T.Adj (f a) (f b)

-- Let the injective map `f` place an expression for `G` below `n` as a subgraph of `T` whose
-- missing edges are pending, with some vertex in `K`. Restrict to the vertices in `K` and relabel
-- by any map `ρ` that keeps labels below `k`: the result is the final labels of a row as in
-- `Short`. Only a union with a vertex in `K` on both sides contributes a new row.
private theorem compress {T : SimpleGraph ℕ} {n k : ℕ} {V : Type} {G : SimpleGraph V}
    {l : V → Fin k} (h : Generated k V G l) (K : List ℕ) (f : V → ℕ) (hf : Function.Injective f)
    (hn : ∀ x, f x < n) (hG : ∀ x y, G.Adj x y → T.Adj (f x) (f y)) (hj : Pending T G f l)
    (ρ : ℕ → ℕ) (hρ : ∀ a < k, ρ a < k) (hK : ∃ x, f x ∈ K) :
    ∃ r, (∀ a, a ∈ final r ↔ ∃ x, f x ∈ K ∧ (f x, ρ (l x)) = a) ∧ Short T n k r := by
  induction h generalizing ρ with
  | vertex j =>
    obtain ⟨⟨⟩, hK⟩ := hK
    have h₁ := hn ()
    have h₂ := hρ j j.2
    exact ⟨[(f (), ρ j, ρ j)], fun a => ⟨fun h => ⟨(), hK, by simp_all [final]⟩,
      by simp +contextual [final, eq_comm]⟩, by simp, _, List.mem_singleton_self _, by simp,
      by simp_all [Step]⟩
  | @join V G l a b hab _ ih =>
    refine ih f hf hn (fun x y e => hG x y (.inl e)) (fun x y e hxy => ?_) ρ hρ hK
    by_cases he : (G ⊔ fromRel (fun u v => l u = a ∧ l v = b)).Adj x y
    · rw [sup_adj, fromRel_adj] at he
      obtain ⟨_, hu⟩ := he.resolve_left hxy
      refine ⟨by grind, fun u v eu ev => hG u v (.inr ⟨?_, by grind⟩)⟩
      rintro rfl
      grind
    · exact hj x y e he
  | @relabel V G l a b _ ih =>
    obtain ⟨r, hr, hs⟩ := ih f hf hn hG (fun x y e hxy => by
      obtain ⟨hne, h⟩ := hj x y e hxy
      exact ⟨fun eq => hne (by simp [eq]), fun u v eu ev => h u v (by simp [eu]) (by simp [ev])⟩)
      (fun c => ρ (if c = a then b else c)) (fun c hc => hρ _ (by split <;> simp [hc])) hK
    exact ⟨r, by simpa [apply_ite Fin.val, Fin.ext_iff] using hr, hs⟩
  | @union V W G H l m _ _ ihl ihr =>
    have left := ihl (f ∘ Sum.inl) (hf.comp Sum.inl_injective) (fun _ => hn _)
      (fun _ _ e => hG _ _ (by simpa using e)) fun x y e hxy =>
        (hj (.inl x) (.inl y) e (by simpa using hxy)).imp_right fun h u v => h (.inl u) (.inl v)
    have right := ihr (f ∘ Sum.inr) (hf.comp Sum.inr_injective) (fun _ => hn _)
      (fun _ _ e => hG _ _ (by simpa using e)) fun x y e hxy =>
        (hj (.inr x) (.inr y) e (by simpa using hxy)).imp_right fun h u v => h (.inr u) (.inr v)
    by_cases hl : ∃ x, f (.inl x) ∈ K
    · by_cases hr : ∃ y, f (.inr y) ∈ K
      · obtain ⟨p, hp, sp⟩ := left id (fun _ h => h) hl
        obtain ⟨q, hq, sq⟩ := right id (fun _ h => h) hr
        have hs (a) : a ∈ final p ++ final q ↔
            ∃ x, f x ∈ K ∧ (f x, (Sum.elim l m x).val) = a := by
          simp [hp, hq, Sum.exists]
        refine ⟨(final p ++ final q).map fun a => (a.1, a.2, ρ a.2), fun a => ?_, sp.merge sq ?_
          ⟨by simp [Function.comp_def], ?_, ?_⟩⟩
        · rw [final, List.map_map, List.mem_map]
          simp only [hs]
          grind
        · simp only [List.forall_mem_map, hs]
          rintro _ ⟨x, -, rfl⟩
          exact ⟨hn x, Fin.isLt _, hρ _ (Fin.isLt _)⟩
        · simp only [List.forall_mem_map]
          exact fun a _ b _ h => congrArg ρ h
        · simp only [List.forall_mem_map, hs, hp, hq]
          rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
          refine ⟨fun e => Sum.inl_ne_inr (hf e), fun e => ?_⟩
          obtain ⟨hne, h⟩ := hj (.inl x) (.inr y) e (by simp)
          refine ⟨fun e => hne (Fin.ext e), ?_⟩
          rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ ea eb
          exact h a b (Fin.ext ea) (Fin.ext eb)
      · obtain ⟨p, hp, sp⟩ := left ρ hρ hl
        exact ⟨p, by simpa [Sum.exists, not_exists.mp hr] using hp, sp⟩
    · obtain ⟨q, hq, sq⟩ := right ρ hρ (by simpa [Sum.exists, hl] using hK)
      exact ⟨q, by simpa [Sum.exists, not_exists.mp hl] using hq, sq⟩

private theorem check_complete {i : CliqueWidthInstance} (hw : WellFormed i)
    (h : CliqueWidthFeasible i) : ∃ c : List Row, Check i c ∧
      c.length ≤ 2 * (2 * i.2.1.length + 1) ∧ ∀ p ∈ c, p.length ≤ 2 * i.2.1.length + 1 := by
  obtain ⟨V, G, l, hG, ⟨e⟩⟩ := h
  have he (x y) : (Net i.2.1).Adj (e.symm x).val (e.symm y).val ↔ G.Adj x y := by
    rw [← e.symm.map_rel_iff]
    simp [Graph, Cslib.Complexity.Karp.edgeGraph, Net, Fin.ext_iff]
  let K := 0 :: (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd)
  obtain ⟨r, hr, hd, c, hrc, hcl, hc⟩ := compress hG K (fun x => (e.symm x).val)
    (Fin.val_injective.comp e.symm.injective) (fun x => (e.symm x).isLt) (fun x y => (he x y).mpr)
    (fun x y a b => (b ((he x y).mp a)).elim) id (fun _ h => h) ⟨e ⟨0, hw.1⟩, by simp [K]⟩
  have hk (x) : x ∈ r.map Prod.fst ↔ x < i.1 ∧ x ∈ K := by
    rw [show r.map Prod.fst = (final r).map Prod.fst by simp [final], List.mem_map]
    simp only [hr]
    exact ⟨by grind, fun ⟨hx, hm⟩ => ⟨_, ⟨e ⟨x, hx⟩, by simpa using hm, rfl⟩, by simp⟩⟩
  have hrl : r.length ≤ 2 * i.2.1.length + 1 := by
    simpa [K, two_mul] using hd.length_le_of_subset fun x hx => ((hk x).mp hx).2
  refine ⟨c, ⟨hw, fun p hp => (hc p hp).2, r, hrc, fun a ha => ?_⟩, by omega,
    fun p hp => (hc p hp).1.trans hrl⟩
  obtain ⟨h₁, h₂, -⟩ := hw.2.2 a ha
  exact ⟨(hk _).mpr ⟨h₁, by grind⟩, (hk _).mpr ⟨h₂, by grind⟩⟩

/-! ### The check is polynomial-time -/

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

open Classical in
private theorem polyRaw_check :
    PolyRaw fun z : CliqueWidthInstance × List Row => decide (Check z.1 z.2) := by
  simp only [Check, WellFormed, Step, Merge, Net, final, fromRel_adj, ne_eq, ← List.dedup_eq_self,
    ↓List.decide_forall_mem, ↓List.decide_exists_mem, Bool.decide_and, Bool.decide_or, decide_not,
    decide_implies, dite_eq_ite, Bool.ite_true_right]
  fun_prop

/-! ### A cubic bit bound and NP membership -/

-- An accepted certificate within the two length bounds of `check_complete` has a cubic bit length.
private theorem short_bits {i : CliqueWidthInstance} {c : List Row} (h : Check i c)
    (hc : c.length ≤ 2 * (2 * i.2.1.length + 1)) (hr : ∀ p ∈ c, p.length ≤ 2 * i.2.1.length + 1) :
    (bitEncode c).length ≤ 22 * (2 * (bitEncode i).length + 1) ^ 3 := by
  have hE := PolyRaw.length_le_encode_list i.2.1
  have hi := PolyRaw.length_encode_prod i
  rw [PolyRaw.length_encode_prod i.2, BinaryNatEncoding.length_bitEncode,
    BinaryNatEncoding.length_bitEncode] at hi
  generalize (bitEncode i).length = L at hi ⊢
  have row (p) (hp : p ∈ c) : (bitEncode p).length ≤ (2 * L + 1) * (2 * (5 * L + 2) + 1) := by
    refine (PolyRaw.length_encode_list_le _ (5 * L + 2) fun a ha => ?_).trans
      (Nat.mul_le_mul_right _ ((hr p hp).trans (by omega)))
    obtain ⟨h₁, h₂, h₃⟩ := (h.2.1 p hp).2.1 a ha
    have := Nat.size_le_size h₁.le
    have := Nat.size_le_size h₂.le
    have := Nat.size_le_size h₃.le
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have hc' : c.length ≤ 2 * (2 * L + 1) := by omega
  refine (PolyRaw.length_encode_list_le _ _ row).trans ((Nat.mul_le_mul_right _ hc').trans ?_)
  nlinarith [sq_nonneg L]

/-- **CLIQUE-WIDTH belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem cliqueWidth_mem_NP :
    cliqueWidthDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ CliqueWidthFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn))))
    (polyDecodable_list (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn))))
    (fun x => ?_) polyRaw_check (fun _ _ h => check_sound (of_decide_eq_true h))
    (22 * (2 * Polynomial.X + 1) ^ 3) fun i h => ?_
  · cases hx : bitDecode (α := CliqueWidthInstance) x <;> simp [cliqueWidthDec, hx]
  · obtain ⟨c, hcheck, hc, hr⟩ := check_complete h.1 h.2
    exact ⟨c, decide_eq_true hcheck, by simpa using short_bits hcheck hc hr⟩

end MetaMathlibExt.Complexity.NPComplete.CliqueWidth
