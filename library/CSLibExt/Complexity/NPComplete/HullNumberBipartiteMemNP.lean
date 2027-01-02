/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HullNumberBipartiteDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# HULL NUMBER on bipartite graphs belongs to NP

The vertex count is binary, so even listing a hull set can cost exponentially many bits.
Instead we list its complement, with the round in which each vertex is added by geodetic
closure. Such vertices cannot be isolated. A table of distances between reachable pairs of
non-isolated vertices certifies the shortest paths used in these rounds. It suffices to
check local inequalities and descent in the table; no shortest-path algorithm is needed in
the verifier. A two-colouring certificate also checks the edge list.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HullNumberBipartite

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open SimpleGraph
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)

private abbrev Pairs := List (ℕ × ℕ)
private abbrev Row := ℕ × ℕ × ℕ
private abbrev Table := List Row

/-! ## Checking distances -/

private def Joins (e : ℕ × ℕ) (x y : ℕ) : Prop :=
  (e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x)

-- A positive entry admits descent. Along any edge one can continue in the table
-- without decreasing the label by more than one.
private def Valid (n : ℕ) (E : Pairs) (D : Table) : Prop :=
  ∀ r ∈ D, r.1 < n ∧ r.2.1 < n ∧
    ((r.1 = r.2.1 ∧ r.2.2 = 0) ∨
      (¬ r.1 = r.2.1) ∧
      (∃ s ∈ D, s.2.1 = r.2.1 ∧ s.2.2 < r.2.2 ∧ ∃ e ∈ E, Joins e r.1 s.1) ∧
      ∀ e ∈ E, (e.1 = r.1 ∨ e.2 = r.1) → ∃ s ∈ D,
        s.2.1 = r.2.1 ∧ Joins e r.1 s.1 ∧ r.2.2 ≤ s.2.2 + 1)

variable {i : HullNumberBipartiteInstance} {D : Table}

private theorem joined_adj (hw : WellFormed i) {e : ℕ × ℕ} (he : e ∈ i.2.1)
    {x y : Fin i.1} (hj : Joins e x.val y.val) : (Graph i).Adj x y := by
  have hne := (hw.1.2 e he).2.2.1
  change x ≠ y ∧ ((x.val, y.val) ∈ i.2.1 ∨ (y.val, x.val) ∈ i.2.1)
  rcases hj with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨fun h => hne (a.trans ((congrArg Fin.val h).trans b.symm)),
      Or.inl (by rwa [← a, ← b, Prod.mk.eta])⟩
  · exact ⟨fun h => hne (a.trans ((congrArg Fin.val h.symm).trans b.symm)),
      Or.inr (by rwa [← a, ← b, Prod.mk.eta])⟩

private theorem table_walk (hw : WellFormed i) (h : Valid i.1 i.2.1 D)
    {x y : Fin i.1} {d : ℕ} (hr : (x.val, y.val, d) ∈ D) :
    ∃ p : (Graph i).Walk x y, p.length ≤ d := by
  induction d using Nat.strong_induction_on generalizing x with
  | ind d ih =>
    rcases (h _ hr).2.2 with ⟨hxy, _⟩ | ⟨_, ⟨s, hs, hy, hd, e, he, hj⟩, _⟩
    · have : x = y := Fin.ext hxy
      subst x
      exact ⟨.nil, Nat.zero_le _⟩
    · let z : Fin i.1 := ⟨s.1, (h s hs).1⟩
      have haz : (Graph i).Adj x z := joined_adj hw he hj
      dsimp at hy
      obtain ⟨p, hp⟩ := ih s.2.2 hd (x := z) (by change (s.1, y.val, s.2.2) ∈ D; rwa [← hy])
      exact ⟨.cons haz p, Nat.succ_le_of_lt (hp.trans_lt hd)⟩

private theorem table_lower (h : Valid i.1 i.2.1 D) {x y : Fin i.1} (p : (Graph i).Walk x y)
    {d : ℕ} (hr : (x.val, y.val, d) ∈ D) : d ≤ p.length := by
  induction p generalizing d with
  | nil =>
    rcases (h _ hr).2.2 with ⟨_, he⟩ | ⟨hne, _⟩
    · exact Nat.le_of_eq he
    · exact (hne rfl).elim
  | @cons x z y a p ih =>
    rcases (h _ hr).2.2 with ⟨_, he⟩ | ⟨_, _, hw⟩
    · exact (Nat.le_of_eq he).trans (Nat.zero_le _)
    have hh : ∃ e ∈ i.2.1, Joins e x.val z.val := by
      rcases a.2 with he | he
      · exact ⟨_, he, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, he, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨e, he, hj⟩ := hh
    obtain ⟨s, hs, hy, hz, hd⟩ := hw e he (hj.imp And.left And.right)
    have heq : s.1 = z.val := by unfold Joins at hj hz; dsimp at hz; grind
    dsimp at hy
    have hl := ih (d := s.2.2) (by rwa [← heq, ← hy])
    dsimp at hd
    rw [Walk.length_cons]
    omega

private theorem table_dist (hw : WellFormed i) (h : Valid i.1 i.2.1 D)
    {x y : Fin i.1} {d : ℕ} (hr : (x.val, y.val, d) ∈ D) :
    (Graph i).Reachable x y ∧ (Graph i).dist x y = d := by
  obtain ⟨p, hp⟩ := table_walk hw h hr
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  exact ⟨p.reachable, le_antisymm ((dist_le p).trans hp) (hq ▸ table_lower (i := i) h q hr)⟩

-- Only rows for the support are needed, even on a disconnected graph.
private noncomputable def active (i : HullNumberBipartiteInstance) : Finset (Fin i.1) := by
  classical
  exact (Graph i).support.toFinset

private theorem mem_active {x : Fin i.1} : x ∈ active i ↔ x ∈ (Graph i).support := by
  classical
  simp [active]

private theorem active_card (i : HullNumberBipartiteInstance) :
    (active i).card ≤ 2 * i.2.1.length := by
  let L := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  have hs : (active i).image Fin.val ⊆ L.toFinset := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy⟩ := mem_active.mp hx
    rw [List.mem_toFinset, List.mem_append]
    exact hy.2.imp (List.mem_map_of_mem (f := Prod.fst)) (List.mem_map_of_mem (f := Prod.snd))
  have hb := (Finset.card_le_card hs).trans L.toFinset_card_le
  simpa [Finset.card_image_of_injective _ Fin.val_injective, L, two_mul] using hb

private noncomputable def distances (i : HullNumberBipartiteInstance) : Table := by
  classical
  exact (((active i ×ˢ active i).filter fun p => (Graph i).Reachable p.1 p.2).toList.map
    fun p => (p.1.val, p.2.val, (Graph i).dist p.1 p.2))

private theorem distance_entry {x y : Fin i.1} (hx : x ∈ (Graph i).support)
    (hy : y ∈ (Graph i).support) (hxy : (Graph i).Reachable x y) :
    (x.val, y.val, (Graph i).dist x y) ∈ distances i := by
  classical
  exact List.mem_map.mpr ⟨(x, y), by simp [mem_active, hx, hy, hxy], rfl⟩

private theorem distance_cases {r : Row} (hr : r ∈ distances i) :
    ∃ x y : Fin i.1, y ∈ (Graph i).support ∧ (Graph i).Reachable x y ∧
      r = (x.val, y.val, (Graph i).dist x y) := by
  classical
  obtain ⟨⟨x, y⟩, hm, rfl⟩ := List.mem_map.mp hr
  simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_product, mem_active] at hm
  exact ⟨x, y, hm.1.2, hm.2, rfl⟩

private theorem distances_valid (hw : WellFormed i) : Valid i.1 i.2.1 (distances i) := by
  intro r hr
  obtain ⟨x, y, hy, hxy, rfl⟩ := distance_cases hr
  refine ⟨x.isLt, y.isLt, ?_⟩
  by_cases heq : x = y
  · subst x
    exact Or.inl ⟨rfl, dist_self⟩
  refine Or.inr ⟨fun h => heq (Fin.ext h), ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hxy.exists_walk_length_eq_dist
    cases p with
    | nil => exact (heq rfl).elim
    | @cons _ z _ a p =>
      refine ⟨_, distance_entry a.mem_support_right hy p.reachable, rfl, ?_, ?_⟩
      · rw [Walk.length_cons] at hp
        exact (dist_le p).trans_lt (Nat.lt_succ_self _ |>.trans_eq hp)
      · rcases a.2 with h | h
        · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩
  · intro e he hm
    have hgt : ∃ z : Fin i.1, Joins e x.val z.val := by
      obtain ⟨h₁, h₂, _⟩ := hw.1.2 e he
      rcases hm with h | h
      · exact ⟨⟨e.2, h₂⟩, Or.inl ⟨h, rfl⟩⟩
      · exact ⟨⟨e.1, h₁⟩, Or.inr ⟨rfl, h⟩⟩
    obtain ⟨z, hj⟩ := hgt
    have ha : (Graph i).Adj x z := joined_adj hw he hj
    refine ⟨_, distance_entry ha.mem_support_right hy (ha.symm.reachable.trans hxy), rfl, hj, ?_⟩
    have h := ha.reachable.dist_triangle_left y
    rw [dist_eq_one_iff_adj.mpr ha] at h
    dsimp
    omega

/-! ## A sparse derivation of the hull -/

-- Omitted vertices are seeds. All recorded occurrences of a non-seed used as
-- an endpoint must have strictly smaller round numbers.
private def Earlier (R : Pairs) (x t : ℕ) : Prop := ∀ r ∈ R, r.1 = x → r.2 < t

private def Derived (D : Table) (R : Pairs) : Prop :=
  ∀ r ∈ R, ∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ D,
    a.2.1 = r.1 ∧ b.1 = r.1 ∧ c.1 = a.1 ∧ c.2.1 = b.2.1 ∧ a.2.2 + b.2.2 = c.2.2 ∧
      Earlier R a.1 r.2 ∧ Earlier R b.2.1 r.2

private theorem derived_mem (hw : WellFormed i) (hd : Valid i.1 i.2.1 D) {R : Pairs}
    (hr : Derived D R) {C : Set (Fin i.1)} (hc : IsGeodeticallyConvex (Graph i) C)
    (hs : ∀ x : Fin i.1, x.val ∉ R.map Prod.fst → x ∈ C)
    {t : ℕ} {x : Fin i.1} (hx : (x.val, t) ∈ R) : x ∈ C := by
  induction t using Nat.strong_induction_on generalizing x with
  | ind t ih =>
    have prev (u : Fin i.1) (hu : Earlier R u.val t) : u ∈ C := by
      by_cases h : u.val ∈ R.map Prod.fst
      · obtain ⟨⟨v, k⟩, hv, hk⟩ := List.mem_map.mp h
        change v = u.val at hk
        subst v
        exact ih k (hu _ hv rfl) hv
      · exact hs u h
    obtain ⟨a, ha, b, hb, c, hcd, hax, hbx, hca, hcb, he, hu, hv⟩ := hr _ hx
    dsimp at hax hbx
    let u : Fin i.1 := ⟨a.1, (hd a ha).1⟩
    let v : Fin i.1 := ⟨b.2.1, (hd b hb).2.1⟩
    obtain ⟨hux, da⟩ := table_dist hw hd (x := u) (y := x) (d := a.2.2)
      (by change (a.1, x.val, a.2.2) ∈ D; rwa [← hax])
    obtain ⟨hxv, db⟩ := table_dist hw hd (x := x) (y := v) (d := b.2.2)
      (by change (x.val, b.2.1, b.2.2) ∈ D; rwa [← hbx])
    have dc := (table_dist hw hd (x := u) (y := v) (d := c.2.2)
      (by change (a.1, b.2.1, c.2.2) ∈ D; rwa [← hca, ← hcb])).2
    obtain ⟨p, hp⟩ := hux.exists_walk_length_eq_dist
    obtain ⟨q, hq⟩ := hxv.exists_walk_length_eq_dist
    exact hc u (prev u hu) v (prev v hv) (p.append q)
      (by rw [Walk.length_append, hp, hq, da, db, dc, he]) x
      ((p.mem_support_append_iff q).mpr (Or.inl p.end_mem_support))

private theorem ranks {S : Finset (Fin i.1)}
    (h : ∀ C : Set (Fin i.1), ↑S ⊆ C → IsGeodeticallyConvex (Graph i) C → C = Set.univ) :
    ∃ t : Fin i.1 → ℕ, ∀ x ∉ S, S.card ≤ t x ∧ t x < i.1 ∧
      ∃ u v : Fin i.1, (u ∈ S ∨ t u < t x) ∧ (v ∈ S ∨ t v < t x) ∧
        ∃ p : (Graph i).Walk u v, p.length = (Graph i).dist u v ∧ x ∈ p.support := by
  classical
  by_cases hc : IsGeodeticallyConvex (Graph i) ↑S
  · exact ⟨fun _ => 0, fun x hx => (hx (show x ∈ (↑S : Set _) by
      rw [h _ Set.Subset.rfl hc]; trivial)).elim⟩
  unfold IsGeodeticallyConvex at hc
  push Not at hc
  obtain ⟨u, hu, v, hv, p, hp, w, hw, hwS⟩ := hc
  change w ∉ S at hwS
  have hcard := Finset.card_lt_card (Finset.ssubset_insert hwS)
  have hb := Finset.card_le_univ (insert w S)
  rw [Fintype.card_fin] at hb
  obtain ⟨t, ht⟩ := ranks (S := insert w S)
    (fun C hs => h C ((Finset.coe_subset.mpr (Finset.subset_insert w S)).trans hs))
  let t' := fun y => if y = w then S.card else t y
  refine ⟨t', fun x hx => ?_⟩
  by_cases hxe : x = w
  · subst x
    exact ⟨by simp [t'], by simpa [t'] using hcard.trans_le hb, u, v, Or.inl hu,
      Or.inl hv, p, hp, hw⟩
  obtain ⟨hl, hg, a, b, ha, hb', q, hq, hxq⟩ := ht x (by simp [hx, hxe])
  have prev (y) (hy : y ∈ insert w S ∨ t y < t x) : y ∈ S ∨ t' y < t' x := by
    by_cases he : y = w
    · right; simpa [t', he, hxe] using hcard.trans_le hl
    · simpa [t', he, hxe] using hy
  exact ⟨by simpa [t', hxe] using hcard.le.trans hl, by simpa [t', hxe] using hg,
    a, b, prev a ha, prev b hb', q, hq, hxq⟩
termination_by i.1 - S.card
decreasing_by
  have := Fintype.card_fin i.1
  omega

-- One colour class, the non-seeds with their rounds, and the distance table.
private abbrev Cert := List ℕ × Pairs × Table

private def Check (i : HullNumberBipartiteInstance) (c : Cert) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
  (∀ e ∈ i.2.1, decide (e.1 ∈ c.1) ≠ decide (e.2 ∈ c.1)) ∧ 0 < i.2.2 ∧
  i.1 - c.2.1.length ≤ i.2.2 ∧ (c.2.1.map Prod.fst).Nodup ∧
  Valid i.1 i.2.1 c.2.2 ∧ Derived c.2.2 c.2.1

private theorem sound {c : Cert} (h : Check i c) :
    WellFormed i ∧ HullNumberBipartiteFeasible i := by
  classical
  obtain ⟨col, R, D⟩ := c
  obtain ⟨he, hc, hk, hb, hnd, hd, hr⟩ := h
  have coloring : (Graph i).Coloring Bool := Coloring.mk (fun x => decide (x.val ∈ col)) (by
    intro x y hxy
    exact hxy.2.elim (fun h => hc _ h) (fun h => (hc _ h).symm))
  have hw : WellFormed i := ⟨he, by simpa using coloring.colorable, hk⟩
  let M := Finset.univ.filter fun x : Fin i.1 => x.val ∈ R.map Prod.fst
  have him : (R.map Prod.fst).toFinset ⊆ M.image Fin.val := by
    intro a ha
    obtain ⟨r, hR, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    obtain ⟨a, ha, _, _, _, _, hax, _⟩ := hr r hR
    exact Finset.mem_image.mpr ⟨⟨r.1, hax ▸ (hd a ha).2.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_map_of_mem hR⟩, rfl⟩
  refine ⟨hw, Mᶜ, ?_, fun C hsub hconv => Set.eq_univ_of_forall fun x => ?_⟩
  · have hm := Finset.card_le_card him
    rw [Finset.card_image_of_injective _ Fin.val_injective, List.toFinset_card_of_nodup hnd,
      List.length_map] at hm
    rw [Finset.card_compl, Fintype.card_fin]
    exact (Nat.sub_le_sub_left hm _).trans hb
  · have seed (y : Fin i.1) (hy : y.val ∉ R.map Prod.fst) : y ∈ C :=
      hsub (Finset.mem_compl.mpr fun h => hy (Finset.mem_filter.mp h).2)
    by_cases hx : x.val ∈ R.map Prod.fst
    · obtain ⟨⟨a, t⟩, ht, ha⟩ := List.mem_map.mp hx
      change a = x.val at ha
      subst a
      exact derived_mem hw hd hr hconv seed ht
    · exact seed x hx

/-! ## Constructing and bounding the certificate -/

private theorem short_table {B : ℕ} (hn : i.1.size ≤ B) (he : i.2.1.length ≤ B) :
    (bitEncode (distances i)).length ≤ (2 * B) ^ 2 * (2 * (5 * B + 2) + 1) := by
  classical
  have hlen : (distances i).length ≤ (2 * B) ^ 2 := by
    unfold distances
    rw [List.length_map, Finset.length_toList]
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, ← sq]
    exact Nat.pow_le_pow_left ((active_card i).trans (Nat.mul_le_mul_left _ he)) _
  refine (length_bitEncode_list_le (m := 5 * B + 2) ?_).trans
    (Nat.mul_le_mul_right _ hlen)
  intro r hr
  obtain ⟨x, y, _, hxy, rfl⟩ := distance_cases hr
  obtain ⟨p, hp, hdist⟩ := hxy.exists_path_of_dist
  have hd := hp.length_lt
  rw [Fintype.card_fin, hdist] at hd
  have := (Nat.size_le_size hd.le).trans hn
  have := (Nat.size_le_size x.isLt.le).trans hn
  have := (Nat.size_le_size y.isLt.le).trans hn
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  omega

private theorem short_cert {A : Finset (Fin i.1)} (ha : A ⊆ active i) {R : Pairs}
    (hr : R.length ≤ (active i).card) (hb : ∀ r ∈ R, r.1 < i.1 ∧ r.2 < i.1) :
    (bitEncode (A.toList.map Fin.val, R, distances i)).length ≤
      100 * ((bitEncode i).length + 1) ^ 3 := by
  let B := (bitEncode i).length
  have ⟨hn, he⟩ : i.1.size ≤ B ∧ i.2.1.length ≤ B := by
    have := PolyRaw.length_le_encode_list i.2.1
    simp only [B, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have hsize := (active_card i).trans (Nat.mul_le_mul_left 2 he)
  have hcol : (bitEncode (A.toList.map Fin.val)).length ≤ 2 * B * (2 * B + 1) := by
    refine (length_bitEncode_list_le (m := B) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro c hm
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hm
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le_size x.isLt.le).trans hn
    · simpa using (Finset.card_le_card ha).trans hsize
  have hR : (bitEncode R).length ≤ 2 * B * (2 * (3 * B + 1) + 1) := by
    refine (length_bitEncode_list_le (m := 3 * B + 1) ?_).trans
      (Nat.mul_le_mul_right _ (hr.trans hsize))
    intro r hm
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := (Nat.size_le_size (hb r hm).1.le).trans hn
    have := (Nat.size_le_size (hb r hm).2.le).trans hn
    omega
  conv_lhs => simp only [length_bitEncode_prod]
  nlinarith only [short_table hn he, hcol, hR]

private theorem complete (hw : WellFormed i) (hf : HullNumberBipartiteFeasible i) :
    ∃ c : Cert, Check i c ∧ (bitEncode c).length ≤ 100 * ((bitEncode i).length + 1) ^ 3 := by
  classical
  let f : (Graph i).Coloring Bool := hw.2.1.toColoring (by decide)
  let A := (active i).filter fun v => f v
  have color (v : Fin i.1) (hv : v ∈ (Graph i).support) :
      decide (v.val ∈ A.toList.map Fin.val) = f v := by
    rw [Bool.eq_iff_iff]
    simp [A, Fin.val_inj, mem_active, hv]
  obtain ⟨S, hk, hS⟩ := hf
  obtain ⟨t, ht⟩ := ranks (i := i) hS
  let R : Pairs := Sᶜ.toList.map fun v => (v.val, t v)
  have hm (r) (hr : r ∈ R) : ∃ v ∉ S, r = (v.val, t v) := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    exact ⟨v, by simpa using hv, rfl⟩
  have hlen : R.length = Sᶜ.card := by simp [R]
  have hlt {u w : Fin i.1} (hw : w ∉ S) (hu : u ∈ S ∨ t u < t w) : u ≠ w := by
    rintro rfl
    exact hu.elim hw (lt_irrefl _)
  have hs : Sᶜ ⊆ active i := by
    intro w hw'
    have hwS := Finset.mem_compl.mp hw'
    obtain ⟨_, _, u, v, hu, _, p, _, hp⟩ := ht w hwS
    exact mem_active.mpr (mem_support_of_reachable (hlt hwS hu).symm
      (p.takeUntil w hp).reachable.symm)
  refine ⟨(A.toList.map Fin.val, R, distances i), ⟨hw.1, ?_, hw.2.2, ?_, ?_,
    distances_valid hw, ?_⟩, short_cert (Finset.filter_subset _ _)
      (hlen.trans_le (Finset.card_le_card hs)) ?_⟩
  · intro e he
    obtain ⟨hx, hy, _⟩ := hw.1.2 e he
    have h : (Graph i).Adj ⟨e.1, hx⟩ ⟨e.2, hy⟩ := joined_adj hw he (.inl ⟨rfl, rfl⟩)
    exact (color _ h.mem_support_left).trans_ne
      ((f.valid h).trans_eq (color _ h.mem_support_right).symm)
  · have hn := Finset.card_add_card_compl S
    rw [Fintype.card_fin] at hn
    dsimp only
    omega
  · simp only [R, List.map_map]
    exact Sᶜ.nodup_toList.map Fin.val_injective
  · intro r hr
    obtain ⟨w, hwS, rfl⟩ := hm r hr
    obtain ⟨_, _, u, v, hu, hv, p, hp, hw'⟩ := ht w hwS
    have hprev (z : Fin i.1) (hz : z ∈ S ∨ t z < t w) : Earlier R z.val (t w) := by
      intro s hsr he
      obtain ⟨y, hy, rfl⟩ := hm s hsr
      have : y = z := Fin.ext he
      subst y
      exact hz.resolve_left hy
    have huw := (p.takeUntil w hw').reachable
    have hwv := (p.dropUntil w hw').reachable
    have ha := mem_support_of_reachable (hlt hwS hu) huw
    have hbw := mem_active.mp (hs (Finset.mem_compl.mpr hwS))
    have hv' := mem_support_of_reachable (hlt hwS hv) hwv.symm
    refine ⟨_, distance_entry ha hbw huw, _, distance_entry hbw hv' hwv,
      _, distance_entry ha hv' p.reachable, rfl, rfl, rfl, rfl, ?_, hprev u hu, hprev v hv⟩
    dsimp only
    rw [← length_eq_dist_of_subwalk hp (p.isSubwalk_takeUntil hw'),
      ← length_eq_dist_of_subwalk hp (p.isSubwalk_dropUntil hw'), ← Walk.length_append,
      p.take_spec hw', hp]
  · intro r hr
    obtain ⟨v, hv, rfl⟩ := hm r hr
    exact ⟨v.isLt, (ht v hv).2.1⟩

/-! ## Polynomial-time verification -/

open Classical in
private theorem polyCheck :
    PolyRaw (fun q : HullNumberBipartiteInstance × Cert => decide (Check q.1 q.2)) := by
  simp only [Check, Valid, Joins, Derived, Earlier, ← List.dedup_eq_self, ne_eq, ← not_lt,
    List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, Bool.decide_or,
    decide_not, decide_implies, dite_eq_ite, ite_or]
  fun_prop

/-- **HULL NUMBER belongs to NP on bipartite graphs.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem hullNumberBipartite_mem_NP :
    hullNumberBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  have cl := polyCanonical_list cp
  have dl := polyDecodable_list dp
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ HullNumberBipartiteFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod cl cn))
    (polyDecodable_prod dn (polyDecodable_prod dl dn))
    (polyCanonical_prod (polyCanonical_list cn)
      (polyCanonical_prod cl (polyCanonical_list (polyCanonical_prod cn cp))))
    (polyDecodable_prod (polyDecodable_list dn)
      (polyDecodable_prod dl (polyDecodable_list (polyDecodable_prod dn dp))))
    (fun x => ?_) polyCheck (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.C 100 * (Polynomial.X + 1) ^ 3) (fun i h => ?_)
  · cases hx : bitDecode (α := HullNumberBipartiteInstance) x <;> simp [hullNumberBipartiteDec, hx]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.HullNumberBipartite
