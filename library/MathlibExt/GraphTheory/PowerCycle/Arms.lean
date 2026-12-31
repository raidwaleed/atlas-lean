/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PowerCycle.Forest

/-!
# Private arms at the ends of a switch

Search first with both endpoints allowed. The second search avoids the spine of the
first one. If the spine meets a first-level mark, remove that whole level and test the
closed neighborhood against the second level instead. Otherwise a second-level mark
on the spine is just another forbidden contact.
-/

@[expose] public section

-- Arm and exception sizes involve powers through 5000.
set_option exponentiation.threshold 5000

open Finset SimpleGraph

namespace MathlibExt.GraphTheory.PowerCycle

variable {V : Type*} {G : SimpleGraph V} {X Y C H A B R P U Z : Finset V}
  {a b v : V} {k y n D N : ℕ} {e : ℝ}

/-- A switch in `X` with disjoint rooted arms of size `y^1000` and radius at most
`4y^30`, meeting its cycle reservation only at their own roots. The reservation has
at most `y^10` vertices and the shorter route uses at most `y^10` edges. -/
structure Device (G : SimpleGraph V) (X : Finset V) (y : ℕ) where
  a : V
  b : V
  k : ℕ
  C : Finset V
  A : Finset V
  B : Finset V
  switch : Switch G C a b k
  cost : k ≤ y ^ 10
  small : C.card ≤ y ^ 10
  cycle : C ⊆ X
  left : A ⊆ X
  right : B ⊆ X
  first : Rooted G A a (4 * y ^ 30)
  last : Rooted G B b (4 * y ^ 30)
  sizeA : A.card = y ^ 1000
  sizeB : B.card = y ^ 1000
  dis : Disjoint A B
  meetA : ∀ u ∈ A, u ∈ C → u = a
  meetB : ∀ u ∈ B, u ∈ C → u = b

variable [DecidableEq V]

/-- Let `C ⊆ t.Y \ (t.E ∪ t.T)` be thin with constant `4` in that set, and let `P` be thin with
constant `n` in some `A ⊇ t.Y \ C`. Take `U ⊆ Y ⊆ t.Y` with `U ⊆ A` and `Y \ U ⊆ C ∪ P`, and a
nonempty `R ⊆ U` with `|R| (4 + n) ≤ 10`. If `Growth` holds in `Y` against marks
`E ⊆ t.E ∪ t.T` and `P` is disjoint from `E`, then `U` is a search from `R` in the pool `Y`
against `E`, with contacts counted for routes avoiding `t.E ∪ t.T`. -/
private theorem search_of_thin {E : Finset V} (t : Domain G X H y)
    (hc : C ⊆ t.Y \ (t.E ∪ t.T)) (ht : Thin G (t.Y \ (t.E ∪ t.T)) C 4) (hA : t.Y \ C ⊆ A)
    (hp : Thin G A P n) (hU : U ⊆ A) (hR : R ⊆ U) (hne : R.Nonempty)
    (hn : R.card * (4 + n) ≤ 10) (hUY : U ⊆ Y) (hY : Y ⊆ t.Y)
    (hg : Growth G Y E y) (he : E ⊆ t.E ∪ t.T) (hd : Disjoint P E) (out : Y \ U ⊆ C ∪ P) :
    Search G U R Y E (t.E ∪ t.T) y := by
  refine ⟨hUY, hR, hne, hg, he, Finset.disjoint_left.mpr fun z hz hze => ?_, ?_⟩
  · rcases mem_union.mp (out hz) with g | g
    · exact (mem_sdiff.mp (hc g)).2 (he hze)
    exact Finset.disjoint_left.mp hd g hze
  · intro i W clean
    choose F hF reachC using fun r => ht r (i + 1)
    choose K hK reachP using fun r => hp r (i + 1)
    refine ⟨R.biUnion fun r => F r ∪ K r, (card_biUnion_le_card_mul _ _ ((4 + n) * (i + 1 + 1))
      fun r _ => (card_union_le _ _).trans (by linarith [hF r, hK r])).trans (by nlinarith), ?_⟩
    intro x hx z hz adj
    obtain ⟨r, hr, p⟩ := clean x hx
    refine mem_biUnion.mpr ⟨r, hr, ?_⟩
    by_cases hzC : z ∈ C
    · exact mem_union_left _ (reachC r _ hzC ((p.mono
        (sdiff_subset_sdiff (hUY.trans hY) Subset.rfl) le_rfl).step adj (hc hzC)))
    exact mem_union_right _ (reachP r _ ((mem_union.mp (out hz)).resolve_left hzC)
      ((p.mono (sdiff_subset.trans hU) le_rfl).step adj
        (hA (mem_sdiff.mpr ⟨hY (mem_sdiff.mp hz).1, hzC⟩))))

/-- For `y ≥ 10000`, suppose `Y \ A` lies in `C ∪ P` with `|C| ≤ y^10` and `|P| ≤ 4y^1000`,
and `v` is reached from `a ∈ A` inside `A` in at most `y^30` steps. If `v` has at least `y^5000`
neighbors in `Y`, then `A` contains a rooted set at `a` of size `y^1000` and radius `y^30 + 1`. -/
private theorem star (h : Y \ A ⊆ C ∪ P) (hy : 10000 ≤ y) (hC : C.card ≤ y ^ 10)
    (hP : P.card ≤ 4 * y ^ 1000) (ha : a ∈ A) (hv : Reach G A a v (y ^ 30))
    (hd : y ^ 5000 ≤ (nbr G Y v).card) :
    ∃ B ⊆ A, B.card = y ^ 1000 ∧ Rooted G B a (y ^ 30 + 1) := by
  have sub : nbr G Y v ⊆ layer G A {a} (y ^ 30 + 1) ∪ (C ∪ P) := by
    intro z hz
    obtain ⟨hzY, adj⟩ := mem_nbr.mp hz
    by_cases hzA : z ∈ A
    · exact mem_union_left _ (mem_layer.mpr ⟨hzA, a, by simp, hv.step adj hzA⟩)
    exact mem_union_right _ (h (mem_sdiff.mpr ⟨hzY, hzA⟩))
  have ge := (hd.trans (card_le_card sub)).trans (card_union_le _ _)
  have loss := card_union_le C P
  have hp : 0 < y := by omega
  have := Nat.pow_le_pow_right hp (by decide : 10 ≤ 1000)
  have hb := Nat.mul_le_mul_left (y ^ 1000) (by omega : 21 ≤ y)
  rw [← pow_succ] at hb
  have hb' := hb.trans (Nat.pow_le_pow_right hp (by decide : 1001 ≤ 5000))
  obtain ⟨B, hB, e, p⟩ := (rooted_layer G ha (y ^ 30 + 1)).trim
    (show 0 < y ^ 1000 by positivity) (by omega)
  exact ⟨B, fun _ g => (mem_layer.mp (hB g)).1, e, p⟩

private theorem second_arm (t : Domain G X H y) (hy : 10000 ≤ y) (hn : X.card < 2 ^ (y ^ 2))
    (hs : Switch G C a b k) (hc : C ⊆ t.Y \ (t.E ∪ t.T)) (ht : Thin G (t.Y \ (t.E ∪ t.T)) C 4)
    (hsz : C.card ≤ y ^ 10) (eq : A = t.Y \ (C \ {a, b})) (hp : Thin G A P 2)
    (hb : b ∉ P) (hd : Disjoint P t.E ∨ Disjoint P t.T) (hP : P.card ≤ 4 * (y ^ 30 + 1)) :
    ∃ B ⊆ A, Rooted G B b (y ^ 30 + 1) ∧ B.card = y ^ 1000 ∧ Disjoint B P := by
  let K := t.Y \ ((C \ {b}) ∪ P)
  have root := mem_sdiff.mp (hc hs.right)
  have sub : K ⊆ A := eq ▸ sdiff_subset_sdiff Subset.rfl
    ((sdiff_subset_sdiff Subset.rfl (by simp)).trans subset_union_left)
  have dis : Disjoint K P := Finset.disjoint_left.mpr fun _ g h =>
    (mem_sdiff.mp g).2 (mem_union_right _ h)
  have one (Y E : Finset V) (hY : Y ⊆ t.Y) (hbY : b ∈ Y) (hg : Growth G Y E y)
      (he : E ⊆ t.E ∪ t.T) (hd : Disjoint P E) : Search G (K ∩ Y) {b} Y E (t.E ∪ t.T) y :=
    search_of_thin t hc ht (eq ▸ sdiff_subset_sdiff Subset.rfl sdiff_subset) hp
      (inter_subset_left.trans sub) (by simp [K, root.1, hb, hbY]) (by simp) (by simp)
      inter_subset_right hY hg he hd (by grind)
  -- Use the first pool whenever its marks are absent from the spine. A visible
  -- second-level mark on the spine is then charged as a contact, not deleted.
  obtain ⟨Y, E, search⟩ : ∃ Y E, Search G (K ∩ Y) {b} Y E (t.E ∪ t.T) y := by
    rcases hd with h | h
    · exact ⟨_, _, one t.Y t.E Subset.rfl root.1 t.first subset_union_left h⟩
    exact ⟨_, _, one (t.Y \ t.E) t.T sdiff_subset (by grind) t.second
      subset_union_right h⟩
  have root := singleton_subset_iff.mp search.roots
  have hU : K ∩ Y ⊆ K := inter_subset_left
  have hX := hU.trans (sdiff_subset.trans (t.sub.trans sdiff_subset))
  have pos : 0 < y := by omega
  by_cases clear : Disjoint (layer G (K ∩ Y) {b} (y ^ 30)) (t.E ∪ t.T)
  · have ge := search.large pos ((card_le_card hX).trans_lt hn) clear
    have low := (Nat.pow_le_pow_right pos (by decide : 1000 ≤ 2100)).trans ge.le
    obtain ⟨B, hB, sz, hr⟩ := (rooted_layer G root (y ^ 30)).trim (by positivity) low
    have k : B ⊆ K := fun _ g => hU (mem_layer.mp (hB g)).1
    exact ⟨B, k.trans sub, ⟨hr.1, fun u g => (hr.2 u g).mono Subset.rfl (by omega)⟩,
      sz, dis.mono_left k⟩
  · obtain ⟨z, hz, mark⟩ := Finset.not_disjoint_iff.mp clear
    obtain ⟨hzU, r, hr, route⟩ := mem_layer.mp hz
    obtain rfl := mem_singleton.mp hr
    have := Nat.pow_lt_pow_right (by omega : 1 < y) (by decide : 30 < 1000)
    obtain ⟨B, hB, sz, hr⟩ := star (by grind) hy hsz (hP.trans (by omega)) (hU root)
      (route.mono hU le_rfl) (t.marked z (sdiff_subset (hU hzU)) mark)
    exact ⟨B, hB.trans sub, hr, sz, dis.mono_left hB⟩

private theorem hit_arms (t : Domain G X H y) (hy : 10000 ≤ y) (hn : X.card < 2 ^ (y ^ 2))
    (hs : Switch G C a b k) (hc : C ⊆ t.Y \ (t.E ∪ t.T)) (ht : Thin G (t.Y \ (t.E ∪ t.T)) C 4)
    (hsz : C.card ≤ y ^ 10) (eq : A = t.Y \ (C \ {a, b})) (hv : v ∈ t.E ∪ t.T)
    (p : G.Walk a v) (hl : p.length ≤ y ^ 30)
    (sp : ∀ z ∈ p.support, z ∈ A ∧ (z ∈ t.E ∪ t.T → z = v))
    (opt : ∀ i, v ∈ layer G A {a, b} i → p.length ≤ i) :
    Separate G A a b (y ^ 1000) (3 * (y ^ 30 + 1)) := by
  let P := p.support.toFinset
  have hvA := (sp _ p.end_mem_support).1
  have stay (z) (hz : z ∈ p.support) := (sp z hz).1
  have hp : Thin G A P 2 := thin_path p stay fun i g =>
    opt i (mem_layer.mpr ⟨hvA, a, by simp, g⟩)
  have hb : b ∉ P := by
    intro g
    have h := List.mem_toFinset.mp g
    have bound := opt _ (mem_layer.mpr ⟨hvA, b, by simp,
      (show Reach G A b v (p.dropUntil b h).length from ⟨_, le_rfl,
        fun _ e => stay _ (p.support_dropUntil_subset_support h e)⟩)⟩)
    have len := congrArg Walk.length (p.take_spec h)
    rw [Walk.length_append] at len
    exact hs.ne (Walk.length_eq_zero_iff.mp (show (p.takeUntil b h).length = 0 by omega)).eq
  have hd : Disjoint P t.E ∨ Disjoint P t.T := by
    by_cases g : v ∈ t.E
    · right
      apply Finset.disjoint_left.mpr
      intro z hz hzt
      have h := (sp z (List.mem_toFinset.mp hz)).2 (mem_union_right _ hzt)
      exact Finset.disjoint_left.mp t.disjoint g (h ▸ hzt)
    left
    exact Finset.disjoint_left.mpr fun z hz hze =>
      g ((sp z (List.mem_toFinset.mp hz)).2 (mem_union_left _ hze) ▸ hze)
  have sz : P.card ≤ 4 * (y ^ 30 + 1) := by
    have hl' := p.support.toFinset_card_le
    rw [Walk.length_support] at hl'
    unfold P
    omega
  obtain ⟨B, sub, hr, size, dis⟩ := second_arm t hy hn hs hc ht hsz eq hp hb hd sz
  have f (z) (hz : z ∈ p.support) : z ∈ A \ B :=
    mem_sdiff.mpr ⟨stay z hz, Finset.disjoint_left.mp dis.symm (List.mem_toFinset.mpr hz)⟩
  obtain ⟨D, hD, sd, rd⟩ := star (P := B) (by grind) hy hsz (by omega) (f _ p.start_mem_support)
    ⟨p, hl, f⟩ (t.marked v (mem_sdiff.mp (eq ▸ hvA)).1 hv)
  exact ⟨D, hD.trans sdiff_subset, B, sub, sd, size,
    ⟨rd.1, fun u g => (rd.2 u g).mono Subset.rfl (by omega)⟩,
    ⟨hr.1, fun u g => (hr.2 u g).mono Subset.rfl (by omega)⟩,
    Finset.disjoint_left.mpr fun _ g => (mem_sdiff.mp (hD g)).2⟩

private theorem arms (t : Domain G X H y) (hy : 10000 ≤ y) (hn : X.card < 2 ^ (y ^ 2))
    (hs : Switch G C a b k) (hc : C ⊆ t.Y \ (t.E ∪ t.T)) (ht : Thin G (t.Y \ (t.E ∪ t.T)) C 4)
    (hsz : C.card ≤ y ^ 10) (eq : A = t.Y \ (C \ {a, b})) :
    Separate G A a b (y ^ 1000) (3 * (y ^ 30 + 1)) := by
  have hr : Search G A {a, b} t.Y t.E (t.E ∪ t.T) y :=
    search_of_thin t hc ht (eq ▸ sdiff_subset_sdiff Subset.rfl sdiff_subset) (P := ∅) (n := 0)
      (fun _ _ => ⟨∅, by simp⟩) Subset.rfl (by grind [hs.left, hs.right]) (by simp)
      (by have := card_le_two (a := a) (b := b); omega) (eq ▸ sdiff_subset) Subset.rfl t.first
      subset_union_left (by simp) (by grind)
  have pos : 0 < y := by omega
  have flip : ({a, b} : Finset V) = {b, a} := by ext; simp [or_comm]
  have eq' : A = t.Y \ (C \ {b, a}) := by rw [← flip, eq]
  by_cases h : Disjoint (layer G A {a, b} (y ^ 30)) (t.E ∪ t.T)
  · have sub := hr.sub.trans (t.sub.trans sdiff_subset)
    have big := hr.large pos ((card_le_card sub).trans_lt hn) h
    have hb : 8 * (y ^ 1000) ^ 2 ≤ y ^ 2100 := by
      rw [← pow_mul, mul_comm]
      apply (Nat.mul_le_mul_left _ (by omega : 8 ≤ y)).trans
      rw [← pow_succ]
      exact Nat.pow_le_pow_right pos (by decide)
    obtain ⟨x, z, orient, P, hP, hz, thin, sep⟩ :=
      protect_one hs.ne (by positivity) (hb.trans big.le)
    have hd : Disjoint P t.E := (h.mono_left hP).mono_right subset_union_left
    have size : P.card ≤ 4 * (y ^ 30 + 1) := by
      obtain ⟨F, hF, reachF⟩ := thin a (y ^ 30)
      obtain ⟨K, hK, reachK⟩ := thin b (y ^ 30)
      have := card_le_card (show P ⊆ F ∪ K from fun u g => by
        obtain ⟨-, r, hr, p⟩ := mem_layer.mp (hP g)
        rcases mem_insert.mp hr with rfl | hr
        · exact mem_union_left _ (reachF u g p)
        exact mem_union_right _ (reachK u g (mem_singleton.mp hr ▸ p)))
      have := card_union_le F K
      omega
    rcases orient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨B, hB, root, e, hd'⟩ := second_arm t hy hn hs hc ht hsz eq thin hz (.inl hd) size
      exact sep B hB root e hd'
    · obtain ⟨B, hB, root, e, hd'⟩ :=
        second_arm t hy hn hs.symm hc ht hsz eq' thin hz (.inl hd) size
      exact (sep B hB root e hd').symm
  · obtain ⟨r, hr', v, hv, p, hl, sp, opt⟩ := first_hit h
    rw [mem_insert, mem_singleton] at hr'
    rcases hr' with rfl | rfl
    · exact hit_arms t hy hn hs hc ht hsz eq hv p hl sp opt
    rw [flip] at opt
    exact (hit_arms t hy hn hs.symm hc ht hsz eq' hv p hl sp opt).symm

/-- For a minimum-order violation with a scale, deleting at most `y^2000` vertices
leaves a short switch with private arms on the remaining vertices. -/
theorem Minimal.device (h : Minimal G X N D e) (s : Scale N X.card D e)
    (hh : H.card ≤ s.y ^ 2000) : Nonempty (Device G (X \ H) s.y) := by
  obtain ⟨t⟩ := h.domain s hh
  obtain ⟨d, hd⟩ := h.colored
  have hX := t.sub.trans (sdiff_subset : X \ H ⊆ X)
  obtain ⟨C, hc, hs, ht, a, b, k, hk, sw⟩ := short_switch t.inhabited t.degree
    ((card_le_card (sdiff_subset.trans hX)).trans_lt s.log) d hd
  have hy := s.big
  have hp : 0 < s.y := by omega
  have small : 2 * s.y ^ 2 + 1 ≤ s.y ^ 10 := by
    have h₁ := Nat.one_le_pow 2 s.y hp
    have h₂ := Nat.mul_le_mul_left (s.y ^ 2) (by omega : 3 ≤ s.y)
    rw [← pow_succ] at h₂
    have := h₂.trans (Nat.pow_le_pow_right hp (by decide : 3 ≤ 10))
    omega
  obtain ⟨A, hA, B, hB, ea, eb, ha, hb, dis⟩ := arms t hy s.log sw hc ht (hs.trans small) rfl
  have radius : 3 * (s.y ^ 30 + 1) ≤ 4 * s.y ^ 30 := by
    have := Nat.le_self_pow (by decide : 30 ≠ 0) s.y
    omega
  refine ⟨⟨a, b, k, C, A, B, sw, by omega, hs.trans small, hc.trans (sdiff_subset.trans t.sub),
    hA.trans (sdiff_subset.trans t.sub), hB.trans (sdiff_subset.trans t.sub),
    ⟨ha.1, fun z g => (ha.2 z g).mono Subset.rfl radius⟩,
    ⟨hb.1, fun z g => (hb.2 z g).mono Subset.rfl radius⟩, ea, eb, dis, ?_, ?_⟩⟩
  · intro z hz hz'
    have ne : z ≠ b := fun e => Finset.disjoint_left.mp dis hz (e.symm ▸ hb.1)
    by_contra g
    exact (mem_sdiff.mp (hA hz)).2 (mem_sdiff.mpr ⟨hz', by simp [g, ne]⟩)
  · intro z hz hz'
    have ne : z ≠ a := fun e => Finset.disjoint_left.mp dis.symm hz (e.symm ▸ ha.1)
    by_contra g
    exact (mem_sdiff.mp (hB hz)).2 (mem_sdiff.mpr ⟨hz', by simp [g, ne]⟩)

end MathlibExt.GraphTheory.PowerCycle
