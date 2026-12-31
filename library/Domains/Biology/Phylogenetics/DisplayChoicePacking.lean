/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.TreeChildDisplayCounts
import Mathlib.Tactic.Linarith

/-!
**A lower bound by packing distinguishable switchings.** For each reticulation there is at most
one auxiliary choice to hold fixed to distinguish its two parent choices. Packing simultaneous
distinctions gives the numerical bound for every $k$. A minimizer can still realize its full
display set after one of the choices is fixed. Coupling two copies shows that an independently
observable reticulation forces strict inequality for $k\ge2$.

Source: derived here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Theorem)][atlasTreeChildDisplayCounts].
-/

public section

namespace Domains.Biology.Phylogenetics.DisplayChoicePacking

open Domains.Biology.Phylogenetics.TreeChildDisplayCounts

variable {I : Type*} (g : I → I) (p : I → Bool)

/-- **Local distinction between two choices.** On a finite set of positions $S$, two bit
assignments $x,y$ are locally separated if some $i,g(i)\in S$ satisfy
$x(g(i))=y(g(i))=p(i)$ and $x(i)\ne y(i)$. The map $g$ names the auxiliary position and $p$
its required value.

Source: defined here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Theorem)][atlasTreeChildDisplayCounts]. -/
private def LocallySeparated (S : Finset I) (x y : I → Bool) : Prop :=
  ∃ i ∈ S, g i ∈ S ∧ x (g i) = p i ∧ y (g i) = p i ∧ x i ≠ y i

private abbrev Clash := LocallySeparated g p

private abbrev Pinned {D : Type*} (S : Finset I) (f : D → I → Bool) :=
  S.Nonempty → ∃ i ∈ S, ∃ c : Bool, ∀ a, f a i = c

private abbrev Packs (S : Finset I) (n : ℕ) :=
  ∃ f : Fin n → I → Bool, Pinned S f ∧ ∀ a b, a ≠ b → Clash g p S (f a) (f b)

private theorem clash_transfer {S T : Finset I} {x y x' y' : I → Bool}
    (sub : S ⊆ T) (hx : ∀ i ∈ S, x' i = x i) (hy : ∀ i ∈ S, y' i = y i)
    (h : Clash g p S x y) : Clash g p T x' y' := by
  obtain ⟨i, hi, hg, a, b, diff⟩ := h
  exact ⟨i, sub hi, sub hg, (hx _ hg).trans a, (hy _ hg).trans b, by rwa [hx _ hi, hy _ hi]⟩

private theorem pack_type {D : Type*} [Fintype D] {S : Finset I} (f : D → I → Bool)
    (pin : Pinned S f) (sep : ∀ a b, a ≠ b → Clash g p S (f a) (f b)) :
    Packs g p S (Fintype.card D) := by
  refine ⟨fun i => f ((Fintype.equivFin D).symm i), ?_, ?_⟩
  · intro hs
    obtain ⟨v, hv, c, eq⟩ := pin hs
    exact ⟨v, hv, c, fun _ => eq _⟩
  · exact fun a b h => sep _ _ (fun he => h ((Fintype.equivFin D).symm.injective he))

private theorem pack_le {m n : ℕ} {S : Finset I} (h : Packs g p S n) (le : m ≤ n) :
    Packs g p S m := by
  obtain ⟨f, pin, hf⟩ := h
  refine ⟨fun x => f (Fin.castLE le x), ?_, fun a b h => hf _ _ (fun he => h (Fin.ext
    (congrArg (fun i : Fin n => i.val) he)))⟩
  intro hs
  obtain ⟨v, hv, c, eq⟩ := pin hs
  exact ⟨v, hv, c, fun _ => eq _⟩

private theorem pack_one (S : Finset I) : Packs g p S 1 :=
  ⟨fun _ _ => false, fun ⟨i, hi⟩ => ⟨i, hi, false, fun _ => rfl⟩,
    fun a b hn => (hn (Subsingleton.elim a b)).elim⟩

private theorem pack_lift {S T : Finset I} (sub : S ⊆ T) (hs : S.Nonempty) {m n : ℕ}
    (h : Packs g p S m)
    (extend : ∀ x : I → Bool, ∃ f : Fin n → I → Bool, (∀ a i, i ∈ S → f a i = x i) ∧
      ∀ a b, a ≠ b → Clash g p T (f a) (f b)) : Packs g p T (m * n) := by
  classical
  obtain ⟨h₀, pin, sep₀⟩ := h
  choose f eqs sep using extend
  rw [← Fintype.card_fin m, ← Fintype.card_fin n, ← Fintype.card_prod]
  apply pack_type g p (fun t : Fin m × Fin n => f (h₀ t.1) t.2)
  · obtain ⟨i, hi, c, eq⟩ := pin hs
    exact fun _ => ⟨i, sub hi, c, fun a => (eqs _ _ _ hi).trans (eq a.1)⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ hn
    by_cases he : i = j
    · subst j
      exact sep _ _ _ (fun h => hn (Prod.ext rfl h))
    · exact clash_transfer g p sub (eqs _ a) (eqs _ b) (sep₀ i j he)

private theorem pack_join {S T : Finset I} [DecidableEq I] {m n : ℕ} (ds : Disjoint S T)
    (sm : Packs g p S m) (tn : Packs g p T n) : Packs g p (S ∪ T) (m * n) := by
  by_cases hs : S.Nonempty
  · apply pack_lift g p Finset.subset_union_left hs sm
    obtain ⟨f, _, sep⟩ := tn
    intro x
    refine ⟨fun t i => if i ∈ T then f t i else x i, ?_, ?_⟩
    · intro t i hi
      simp [Finset.disjoint_left.mp ds hi]
    · intro a b h
      apply clash_transfer g p Finset.subset_union_right _ _ (sep a b h) <;>
        intro i hi <;> simp [hi]
  · have m1 : m ≤ 1 := by
      by_contra! hh
      obtain ⟨_, _, ht⟩ := sm
      obtain ⟨v, hv, _⟩ := ht ⟨0, by omega⟩ ⟨1, hh⟩ (by simp)
      exact hs ⟨v, hv⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.empty_union]
    exact pack_le g p tn (by simpa using Nat.mul_le_mul_right n m1)

private theorem pack_star {S L : Finset I} (sub : L ⊆ S) {v : I} (hv : v ∈ S) (out : v ∉ L)
    (d : Bool) (same : ∀ i ∈ L, g i = v ∧ p i = d) : Packs g p S (2 ^ L.card) := by
  classical
  have card : Fintype.card (L → Bool) = 2 ^ L.card := by simp
  rw [← card]
  apply pack_type g p (fun (bits : L → Bool) i => if h : i ∈ L then bits ⟨i, h⟩ else d)
    (fun _ => ⟨v, hv, d, fun _ => by simp [out]⟩)
  intro a b hn
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := Function.ne_iff.mp hn
  obtain ⟨hg, hp⟩ := same i i.property
  refine ⟨i, sub i.property, hg ▸ hv, ?_, ?_, ?_⟩
  · simp [hg, hp, out]
  · simp [hg, hp, out]
  · simpa only [dite_eq_ite, i.property, ↓reduceDIte] using hi

private theorem pack_chain {S : Finset I} {i j k : I} (mi : i ∈ S) (mj : j ∈ S) (mk : k ∈ S)
    (ij : g i = j) (jk : g j = k) (dij : i ≠ j) (djk : j ≠ k) (dik : i ≠ k) : Packs g p S 3 := by
  classical
  refine ⟨fun a z => if z = k then p j else if z = j then
    (if a = 2 then !(p i) else p i) else decide (a = 0),
    fun _ => ⟨k, mk, p j, fun _ => by simp⟩, ?_⟩
  intro a b diff
  by_cases h : a = 2 ∨ b = 2
  · refine ⟨j, mj, jk ▸ mk, by simp [jk], by simp [jk], ?_⟩
    fin_cases a <;> fin_cases b <;> simp_all
  · push Not at h
    refine ⟨i, mi, ij ▸ mj, by simp [ij, djk, h.1], by simp [ij, djk, h.2], ?_⟩
    fin_cases a <;> fin_cases b <;> simp_all

private abbrev Rich (S : Finset I) := Packs g p S (displayBound S.card)

private theorem rich_join [DecidableEq I] {S T : Finset I} (hd : Disjoint S T)
    (hS : Rich g p S) (hT : Rich g p T) : Rich g p (S ∪ T) := by
  apply pack_le g p (pack_join g p hd hS hT)
  rw [Finset.card_union_of_disjoint hd]
  exact displayBound_add_le_mul _ _

private theorem pair_twins {S U : Finset I} (sub : U ⊆ S) {i j v : I} (mi : i ∈ S) (mj : j ∈ S)
    (oi : i ∉ U) (oj : j ∉ U) (mv : v ∈ U) (gi : g i = v) (gj : g j = v) (opp : p i ≠ p j)
    (card : S.card = U.card + 2) (hU : Rich g p U) : Rich g p S := by
  classical
  apply pack_le g p (n := displayBound U.card * 2) _ (card ▸ displayBound_add_le_mul U.card 2)
  apply pack_lift g p sub ⟨v, mv⟩ hU
  intro x
  have vi : v ≠ i := fun he => oi (he ▸ mv)
  have vj : v ≠ j := fun he => oj (he ▸ mv)
  refine ⟨fun t z => if z = i ∨ z = j then decide (t = 0) else x z, ?_, ?_⟩
  · intro a w hw
    simp [show w ≠ i from fun he => oi (he ▸ hw), show w ≠ j from fun he => oj (he ▸ hw)]
  · intro a b diff
    have bits : decide (a = 0) ≠ decide (b = 0) := by fin_cases a <;> fin_cases b <;> simp_all
    by_cases hi : x v = p i
    · exact ⟨i, mi, gi ▸ sub mv, by simp [gi, vi, vj, hi], by simp [gi, vi, vj, hi],
        by simpa using bits⟩
    · have hj : x v = p j := by revert hi opp; cases x v <;> cases p i <;> cases p j <;> decide
      exact ⟨j, mj, gj ▸ sub mv, by simp [gj, vi, vj, hj], by simp [gj, vi, vj, hj],
        by simpa using bits⟩

private theorem bound_grow (a b : ℕ) : displayBound (a + b) ≤ displayBound a * 2 ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    calc
      _ ≤ displayBound (a + b) * displayBound 1 := displayBound_add_le_mul (a + b) 1
      _ ≤ _ := by rw [show displayBound 1 = 2 from rfl, pow_succ, ← Nat.mul_assoc]; gcongr

private theorem star_bound {l : ℕ} (hl : 1 ≤ l) : displayBound (l + 1) ≤ 2 ^ l := by
  obtain ⟨a, rfl⟩ : ∃ a, l = a + 1 := ⟨l - 1, by omega⟩
  simpa only [show a + 1 + 1 = 2 + a by omega, show displayBound 2 = 2 from rfl, pow_succ,
    mul_comm 2] using bound_grow 2 a

private theorem extra_star_bound {l : ℕ} (hl : 2 ≤ l) : displayBound (l + 2) ≤ 2 ^ l := by
  obtain ⟨a, rfl⟩ : ∃ a, l = a + 2 := ⟨l - 2, by omega⟩
  rw [show a + 2 + 2 = 4 + a by omega, pow_add, mul_comm (2 ^ a)]
  exact bound_grow 4 a

section Cells

variable [DecidableEq I]

private abbrev Leaves (H : Finset I) (v : I) := H.filter (fun i => g i = v)

private abbrev Cell (H U : Finset I) (v : I) : Finset I :=
  if g v ∈ U then insert (g v) (insert v (Leaves g H v)) else insert v (Leaves g H v)

variable {g} in
private theorem mem_cell {H U : Finset I} {v i : I} : i ∈ Cell g H U v ↔
    i = v ∨ (i ∈ H ∧ g i = v) ∨ (i ∈ U ∧ i = g v) := by
  by_cases h : g v ∈ U <;> simp only [Cell, h, ↓reduceIte, Leaves, Finset.mem_insert,
    Finset.mem_filter] <;> grind

private theorem rich_cell {K H U : Finset I} (kh : Disjoint K H) (ku : Disjoint K U)
    (hu : Disjoint H U) {v : I} (hv : v ∈ K) (hl : (Leaves g H v).Nonempty)
    (uniform : ∃ d, ∀ i ∈ Leaves g H v, p i = d) : Rich g p (Cell g H U v) := by
  obtain ⟨d, same⟩ := uniform
  have out : v ∉ Leaves g H v := fun h => Finset.disjoint_left.mp kh hv (Finset.mem_filter.mp h).1
  have sub : Leaves g H v ⊆ Cell g H U v := fun i hi =>
    (mem_cell (g := g)).mpr (Or.inr (Or.inl (Finset.mem_filter.mp hi)))
  have mv : v ∈ Cell g H U v := (mem_cell (g := g)).mpr (Or.inl rfl)
  have hStar := pack_star g p sub mv out d (fun i hi => ⟨(Finset.mem_filter.mp hi).2, same i hi⟩)
  by_cases more : g v ∈ U
  · have diff : g v ≠ v := fun he => Finset.disjoint_left.mp ku hv (he ▸ more)
    have gout : g v ∉ Leaves g H v := fun h => Finset.disjoint_left.mp hu (Finset.mem_filter.mp h).1
      more
    have card : (Cell g H U v).card = (Leaves g H v).card + 2 := by
      simp [Cell, more, diff, gout, out]
    by_cases one : (Leaves g H v).card = 1
    · obtain ⟨a, hin⟩ := hl
      have ga := (Finset.mem_filter.mp hin).2
      have ma := sub hin
      have neq : a ≠ v := fun he => out (he ▸ hin)
      have ne₂ : a ≠ g v := fun he => gout (he ▸ hin)
      have mg : g v ∈ Cell g H U v := (mem_cell (g := g)).mpr (.inr (.inr ⟨more, rfl⟩))
      change Packs g p _ (displayBound _)
      rw [card, one]
      exact pack_chain g p ma mv mg ga rfl neq diff.symm ne₂
    · apply pack_le g p hStar
      rw [card]
      exact extra_star_bound (by have pos := Finset.card_pos.mpr hl; omega)
  · apply pack_le g p hStar
    rw [show (Cell g H U v).card = (Leaves g H v).card + 1 by simp [Cell, more, out]]
    exact star_bound (Finset.card_pos.mpr hl)

private theorem rich_parts (K : Finset I) (part : I → Finset I)
    (each : ∀ v ∈ K, Rich g p (part v))
    (apart : ∀ v ∈ K, ∀ w ∈ K, v ≠ w → Disjoint (part v) (part w)) :
    Rich g p (K.biUnion part) := by
  induction K using Finset.induction_on with
  | empty => exact pack_one g p _
  | @insert v K hv ih =>
    rw [Finset.biUnion_insert]
    apply rich_join g p _ (each v (by simp))
      (ih (fun w h => each w (by simp [h]))
        (fun a ha b hb => apart a (by simp [ha]) b (by simp [hb])))
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨w, hw, hm⟩ := Finset.mem_biUnion.mp hj
    exact Finset.disjoint_left.mp
      (apart v (by simp) w (by simp [hw]) (fun he => hv (he ▸ hw))) hi hm

private theorem core_packing (K H U : Finset I) (kh : Disjoint K H) (ku : Disjoint K U)
    (hu : Disjoint H U) (heads : ∀ i ∈ H, g i ∈ K) (extras : ∀ i ∈ U, ∃ v ∈ K, g v = i)
    (injK : ∀ v ∈ K, ∀ w ∈ K, g v = g w → v = w) (non : ∀ v ∈ K, (Leaves g H v).Nonempty)
    (unif : ∀ v ∈ K, ∃ d, ∀ i ∈ Leaves g H v, p i = d) : Rich g p (K ∪ H ∪ U) := by
  have cov : K ∪ H ∪ U = K.biUnion (Cell g H U) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_biUnion, mem_cell]
    constructor
    · rintro ((hk | hh) | hu')
      · exact ⟨i, hk, Or.inl rfl⟩
      · exact ⟨g i, heads i hh, .inr (.inl ⟨hh, rfl⟩)⟩
      · obtain ⟨v, hv, he⟩ := extras i hu'
        exact ⟨v, hv, .inr (.inr ⟨hu', he.symm⟩)⟩
    · rintro ⟨v, hv, rfl | ⟨hh, _⟩ | ⟨hu', _⟩⟩
      · exact .inl (.inl hv)
      · exact .inl (.inr hh)
      · exact .inr hu'
  rw [cov]
  apply rich_parts g p _ _ (fun v hv => rich_cell g p kh ku hu hv (non v hv) (unif v hv))
  intro v hv w hw ne
  apply Finset.disjoint_left.mpr
  intro i h₁ h₂
  have hkh := Finset.disjoint_left.mp kh
  have hku := Finset.disjoint_left.mp ku
  have hhu := Finset.disjoint_left.mp hu
  rcases (mem_cell (g := g)).mp h₁ with h | h | h <;>
    rcases (mem_cell (g := g)).mp h₂ with j | j | j <;> grind

private theorem matching (B : Finset I) (nf : ∀ i ∈ B, g i ≠ i) :
    ∃ M ⊆ B, M.image g ⊆ B ∧ Disjoint M (M.image g) ∧
      ∀ v ∈ B \ (M ∪ M.image g), g v ∉ B \ (M ∪ M.image g) := by
  classical
  obtain ⟨M, hm, maxM⟩ := Finset.exists_max_image
    (B.powerset.filter fun M => M.image g ⊆ B ∧ Disjoint M (M.image g)) Finset.card
    (show _ from ⟨∅, by simp⟩)
  obtain ⟨sub, im, dis⟩ := Finset.mem_filter.mp hm
  refine ⟨M, Finset.mem_powerset.mp sub, im, dis, ?_⟩
  intro v hv hg
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hv hg
  have hmax := maxM (insert v M) (by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hv.1 (Finset.mem_powerset.mp sub)), ?_⟩
    rw [Finset.image_insert]
    exact ⟨Finset.insert_subset hg.1 im, Finset.disjoint_insert_left.mpr
      ⟨by simp [Ne.symm (nf v hv.1), hv.2.2], Finset.disjoint_insert_right.mpr ⟨hg.2.1, dis⟩⟩⟩)
  rw [Finset.card_insert_of_notMem hv.2.1] at hmax
  omega

private theorem perm_with_leaves (C L : Finset I) (dis : Disjoint C L) (mapL : L.image g ⊆ C)
    (back : ∀ w ∈ C, ∃ v ∈ C, g v = w) (inj : ∀ v ∈ C, ∀ w ∈ C, g v = g w → v = w)
    (nf : ∀ i ∈ C, g i ≠ i) (colors : ∀ v, ∃ d, ∀ i ∈ L, g i = v → p i = d) :
    Rich g p (C ∪ L) := by
  classical
  obtain ⟨M, hM, hG, disM, maximal⟩ := matching g (C \ L.image g)
    (fun i h => nf i (Finset.mem_sdiff.mp h).1)
  have so : M ⊆ C := fun _ hm => (Finset.mem_sdiff.mp (hM hm)).1
  have se : M.image g ⊆ C := fun _ hm => (Finset.mem_sdiff.mp (hG hm)).1
  have ce : L.image g ∪ M.image g ⊆ C := Finset.union_subset mapL se
  have disCL := Finset.disjoint_left.mp dis
  have disME := Finset.disjoint_left.mp disM
  have mk : Disjoint (L.image g ∪ M.image g) (L ∪ M) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    rcases Finset.mem_union.mp hj with h | h
    · exact disCL (ce hi) h
    · exact (Finset.mem_union.mp hi).elim (Finset.mem_sdiff.mp (hM h)).2 (disME h)
  have mu : Disjoint (M.image g ∪ L.image g) ((C \ L.image g) \ (M ∪ M.image g)) := by
    apply Finset.disjoint_left.mpr
    simp only [Finset.mem_union, Finset.mem_sdiff]
    grind
  rw [Finset.union_comm] at mu
  have du : Disjoint (L ∪ M) ((C \ L.image g) \ (M ∪ M.image g)) := by
    apply Finset.disjoint_left.mpr
    simp only [Finset.mem_union, Finset.mem_sdiff]
    grind
  have full : C ∪ L = (L.image g ∪ M.image g) ∪ (L ∪ M) ∪
      ((C \ L.image g) \ (M ∪ M.image g)) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff]
    grind
  rw [full]
  apply core_packing g p _ _ _ mk mu du
  · intro i h
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  · intro u hu
    obtain ⟨x, hx, he⟩ := back u (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1
    refine ⟨x, ?_, he⟩
    by_contra hn
    have xo : x ∉ M := fun h => (Finset.mem_sdiff.mp hu).2
      (Finset.mem_union_right _ (he ▸ Finset.mem_image_of_mem g h))
    have out : x ∈ (C \ L.image g) \ (M ∪ M.image g) := by
      simp only [Finset.mem_sdiff, Finset.mem_union] at hn ⊢
      exact ⟨⟨hx, fun h => hn (.inl h)⟩, fun h => h.elim xo (fun hh => hn (.inr hh))⟩
    exact maximal x out (he ▸ hu)
  · exact fun v hv w hw => inj v (ce hv) w (ce hw)
  · intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ha, rfl⟩⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ha, rfl⟩⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · obtain ⟨d, hd⟩ := colors v
      refine ⟨d, fun i hi => ?_⟩
      obtain ⟨hh, he⟩ := Finset.mem_filter.mp hi
      rcases Finset.mem_union.mp hh with hl | hm
      · exact hd i hl he
      · exact ((Finset.mem_sdiff.mp (hG (Finset.mem_image_of_mem g hm))).2 (he ▸ h)).elim
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      refine ⟨p a, fun i hi => ?_⟩
      obtain ⟨hh, he⟩ := Finset.mem_filter.mp hi
      rcases Finset.mem_union.mp hh with hl | hm
      · exact ((Finset.mem_sdiff.mp (hG (Finset.mem_image_of_mem g ha))).2
          (he ▸ Finset.mem_image_of_mem g hl)).elim
      · exact congrArg p (inj i (so hm) a (so ha) he)

end Cells

private theorem injective_on_core (C : Finset I) (maps : ∀ a ∈ C, g a ∈ C)
    (back : ∀ b ∈ C, ∃ a ∈ C, g a = b) : ∀ a ∈ C, ∀ b ∈ C, g a = g b → a = b := by
  have sur : Function.Surjective (fun a : C => (⟨g a, maps a a.property⟩ : C)) := by
    intro b
    obtain ⟨a, ha, eq⟩ := back b b.property
    exact ⟨⟨a, ha⟩, Subtype.ext eq⟩
  exact fun a ha b hb eq => congrArg Subtype.val
    ((Finite.injective_iff_surjective.mpr sur) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) (Subtype.ext eq))

private theorem all_pack (S : Finset I) (maps : ∀ i ∈ S, g i ∈ S) (nf : ∀ i ∈ S, g i ≠ i) :
    Rich g p S := by
  classical
  revert maps nf
  refine Finset.strongInductionOn (p := fun T : Finset I => (∀ i ∈ T, g i ∈ T) →
    (∀ i ∈ T, g i ≠ i) → Rich g p T) S ?_
  intro S ih maps nf
  set C := S.image g with hC
  set L := S \ C with hL
  have cs : C ⊆ S := Finset.image_subset_iff.mpr maps
  have gc {i : I} (hi : i ∈ S) : g i ∈ C := Finset.mem_image_of_mem g hi
  have lc : Disjoint C L := Finset.disjoint_sdiff
  have ls : L ⊆ S := Finset.sdiff_subset
  by_cases twins : ∃ i ∈ L, ∃ j ∈ L, g i = g j ∧ p i ≠ p j
  · obtain ⟨i, hi, j, hj, hg, hp⟩ := twins
    have dij : i ≠ j := fun h => hp (congrArg p h)
    have sub : {i, j} ⊆ S := Finset.insert_subset (ls hi) (Finset.singleton_subset_iff.mpr (ls hj))
    set U := S \ {i, j} with hU
    have keepC : C ⊆ U := by
      intro w hw
      apply Finset.mem_sdiff.mpr ⟨cs hw, ?_⟩
      intro h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact Finset.disjoint_left.mp lc hw hi
      · exact Finset.disjoint_left.mp lc ((Finset.mem_singleton.mp h) ▸ hw) hj
    have us : U ⊆ S := Finset.sdiff_subset
    have hu := ih U (Finset.sdiff_ssubset sub (by simp)) (fun _ h => keepC (gc (us h)))
      (fun w h => nf w (us h))
    apply pair_twins g p us (ls hi) (ls hj) (by simp [hU]) (by simp [hU]) (keepC (gc (ls hi)))
      rfl hg.symm hp _ hu
    simpa only [Finset.card_pair dij] using (Finset.card_sdiff_add_card_eq_card sub).symm
  have unif (v : I) : ∃ d, ∀ i ∈ L, g i = v → p i = d := by
    by_cases hh : ∃ w ∈ L, g w = v
    · obtain ⟨w, hw, he⟩ := hh
      exact ⟨p w, fun i hi hi' => not_ne_iff.mp
        (fun ne => twins ⟨i, hi, w, hw, hi'.trans he.symm, ne⟩)⟩
    · exact ⟨false, fun i hi h => (hh ⟨i, hi, h⟩).elim⟩
  by_cases back : ∀ v ∈ C, ∃ w ∈ C, g w = v
  · have ce : C ∪ L = S := by rw [Finset.union_comm, hL, Finset.sdiff_union_of_subset cs]
    rw [← ce]
    apply perm_with_leaves g p C L lc _ back (injective_on_core g C (fun _ h => gc (cs h)) back)
      (fun w h => nf w (cs h)) unif
    exact Finset.image_subset_iff.mpr fun _ h => gc (ls h)
  · push Not at back
    obtain ⟨v, hv, empty⟩ := back
    set J := Leaves g S v with hJ
    have jl : J ⊆ L := by
      intro i hi
      obtain ⟨hs, he⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_sdiff.mpr ⟨hs, fun hc => empty i hc he⟩
    have jn : J.Nonempty := by
      obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hv
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩⟩
    have vout : v ∉ J := fun h => Finset.disjoint_left.mp lc hv (jl h)
    set T := insert v J with hT
    set U := S \ T with hU
    have ts : T ⊆ S := Finset.insert_subset (cs hv) (jl.trans ls)
    have us : U ⊆ S := Finset.sdiff_subset
    have closed : ∀ w ∈ U, g w ∈ U := by
      intro w hw
      apply Finset.mem_sdiff.mpr ⟨maps _ (us hw), ?_⟩
      intro hmem
      rcases Finset.mem_insert.mp hmem with he | hj
      · exact (Finset.mem_sdiff.mp hw).2
          (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨us hw, he⟩))
      · exact Finset.disjoint_left.mp lc (gc (us hw)) (jl hj)
    have hu := ih U (Finset.sdiff_ssubset ts (Finset.insert_nonempty _ _)) closed
      (fun w h => nf w (us h))
    obtain ⟨d, hd⟩ := unif v
    have ht : Rich g p T := by
      apply pack_le g p (pack_star g p (Finset.subset_insert v J) (Finset.mem_insert_self v J)
        vout d (fun i hi => ⟨(Finset.mem_filter.mp hi).2,
          hd i (jl hi) (Finset.mem_filter.mp hi).2⟩))
      rw [hT, Finset.card_insert_of_notMem vout]
      exact star_bound (Finset.card_pos.mpr jn)
    exact (Finset.sdiff_union_of_subset ts) ▸ rich_join g p Finset.disjoint_sdiff.symm hu ht

open Domains.Biology.Phylogenetics.TreeOfBlobs

/-- **Lower bound on the number of distinct displayed trees.** In a finite rooted binary
triangle-free tree-child network without parallel arcs, let $k$ be the number of reticulations.
The number of leaf-labelled displays is at least $b(k)$, where $b(0)=1$, $b(1)=2$,
$b(2j+2)=2^{j+1}$ and $b(2j+3)=3\cdot 2^j$ for $j\ge0$. A display is counted once even if
several switchings realize it. This is the lower inequality, not the equality classification.

Source: [ATLAS, *Sharp lower bound on the number of trees displayed by a tree-child network*
(Theorem, lower inequality)][atlasTreeChildDisplayCounts], which credits [C. Semple and K. Wicke,
*A sharp lower bound for the number of phylogenetic trees displayed by a tree-child network*
(Theorem 1.1) (not read; unverified)][sempleWicke2026display]. The packing proof is derived here. -/
theorem displayedTree_lower_bound {X V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork X V E) (simple : Function.Injective fun e => (N.src e, N.tgt e))
    (tc : N.IsTreeChild) (nt : ∀ a, ∀ w : N.toGraph.toSimpleGraph.Walk a a,
      w.IsCycle → w.length ≠ 3) :
    displayBound (Nat.card N.Reticulation) ≤ (Set.range N.displayedClusters).ncard := by
  classical
  by_cases small : Nat.card N.Reticulation ≤ 2
  · exact displayBound_le_of_le_two N simple tc nt small
  have nontriv : Nontrivial N.Reticulation := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have instE : Fintype E := Fintype.ofFinite _
  have instR : Fintype N.Reticulation := Fintype.ofFinite _
  have bits (r : N.Reticulation) : {e // N.tgt e = r.val} ≃ Bool :=
    Fintype.equivOfCardEq
      (Nat.card_eq_fintype_card.symm.trans (r.property.trans Fintype.card_bool.symm))
  have H (r : N.Reticulation) : ∃ j : N.Reticulation, j ≠ r ∧ ∃ b : {e // N.tgt e = j.val},
      ∀ s t : N.Switching, s j = b → t j = b → s r ≠ t r →
        N.displayedClusters s ≠ N.displayedClusters t := by
    rcases ReticulationDisplayWitness.reticulation_single_guard N simple tc nt r with free | guard
    · obtain ⟨j, hj⟩ := exists_ne r
      exact ⟨j, hj, (bits j).symm false, fun s t _ _ => free s t⟩
    · exact guard
  choose aux diff arc vis using H
  have packed := all_pack aux (fun i => bits (aux i) (arc i)) Finset.univ (by simp)
    (fun i _ => diff i)
  rw [Rich, Finset.card_univ, ← Nat.card_eq_fintype_card] at packed
  obtain ⟨f, _, sep⟩ := packed
  obtain ⟨out, eval⟩ : ∃ out : Fin (displayBound (Nat.card N.Reticulation)) → N.Switching,
      ∀ u i, out u i = (bits i).symm (f u i) := ⟨fun u i => (bits i).symm (f u i), fun _ _ => rfl⟩
  have inj : Function.Injective (fun u => N.displayedClusters (out u)) := by
    intro u v eq
    by_contra ne
    obtain ⟨i, _, _, hu, hv, hne⟩ := sep u v ne
    apply vis i (out u) (out v) ?_ ?_ ?_ eq
    · exact (eval _ _).trans ((bits _).symm_apply_eq.mpr hu)
    · exact (eval _ _).trans ((bits _).symm_apply_eq.mpr hv)
    · exact fun he => hne ((bits i).symm.injective ((eval _ _).symm.trans (he.trans (eval _ _))))
  have card := Set.ncard_le_ncard (Set.range_subset_iff.mpr
    (show ∀ u, N.displayedClusters (out u) ∈ Set.range N.displayedClusters from
      fun u => Set.mem_range_self (out u))) (Set.finite_range _)
  simpa only [Set.ncard_range_of_injective inj, Nat.card_fin] using card

private abbrev Guarded {D : Type*} (F : (I → Bool) → D) :=
  ∀ i : I, ∃ j : I, j ≠ i ∧ ∃ c : Bool, ∀ x y : I → Bool,
    x j = c → y j = c → x i ≠ y i → F x ≠ F y

private theorem bool_bound [Fintype I] {D : Type*} (F : (I → Bool) → D) (H : Guarded F) :
    displayBound (Fintype.card I) ≤ (Set.range F).ncard := by
  classical
  choose g diff p sep using H
  obtain ⟨f, _, apart⟩ := all_pack g p Finset.univ (by simp) (fun i _ => diff i)
  have inj : Function.Injective (fun u => F (f u)) := by
    intro a b he
    by_contra ne
    obtain ⟨i, _, _, ha, hb, hi⟩ := apart a b ne
    exact sep i _ _ ha hb hi he
  calc
    _ = Nat.card (Fin (displayBound (Finset.univ : Finset I).card)) := by simp
    _ = (Set.range fun u => F (f u)).ncard := (Set.ncard_range_of_injective inj).symm
    _ ≤ _ := Set.ncard_le_ncard (Set.range_subset_iff.mpr fun u => Set.mem_range_self (f u))
      (Set.finite_range _)

private abbrev Coupled (r : I) := I ⊕ {i : I // i ≠ r}

private def secondIdx [DecidableEq I] (r i : I) : Coupled r :=
  if h : i = r then .inl i else .inr ⟨i, h⟩

private def secondBit [DecidableEq I] (r i : I) (b : Bool) := if i = r then !b else b

private theorem secondIdx_inj [DecidableEq I] (r : I) : Function.Injective (secondIdx r) := by
  intro i j he
  have readIdx (v : I) : Sum.elim id Subtype.val (secondIdx r v) = v := by
    by_cases h : v = r <;> simp [secondIdx, h]
  exact (readIdx i).symm.trans ((congrArg (Sum.elim id Subtype.val) he).trans (readIdx j))

private abbrev leftBits {r : I} (z : Coupled r → Bool) := fun i => z (.inl i)
private abbrev rightBits [DecidableEq I] (r : I) (z : Coupled r → Bool) :=
  fun i => secondBit r i (z (secondIdx r i))
private abbrev coupledOutput [DecidableEq I] {D : Type*} (r : I) (F : (I → Bool) → D)
    (z : Coupled r → Bool) := (F (leftBits z), F (rightBits r z))

private theorem coupled_guard [DecidableEq I] {D : Type*} (r : I) (F : (I → Bool) → D)
    (guard : Guarded F) : Guarded (coupledOutput r F) := by
  rintro (i | i)
  · obtain ⟨j, ne, c, sep⟩ := guard i
    exact ⟨.inl j, fun he => ne (Sum.inl.inj he), c, fun x y hx hy h he =>
      sep _ _ hx hy h (congrArg Prod.fst he)⟩
  · obtain ⟨j, ne, c, sep⟩ := guard i.val
    have own : secondIdx r i.val = .inr i := by simp [secondIdx, i.property]
    refine ⟨secondIdx r j, fun h => ne (secondIdx_inj r (h.trans own.symm)), secondBit r j c, ?_⟩
    intro x y hx hy hd he
    apply sep (rightBits r x) (rightBits r y) _ _ _ (congrArg Prod.snd he)
    · change secondBit r j (x (secondIdx r j)) = c
      rw [hx]
      by_cases hj : j = r <;> simp [secondBit, hj]
    · change secondBit r j (y (secondIdx r j)) = c
      rw [hy]
      by_cases hj : j = r <;> simp [secondBit, hj]
    · simpa only [rightBits, own, secondBit, i.property, ↓reduceIte] using hd

private theorem doubled_gap {k : ℕ} (hk : 2 ≤ k) :
    displayBound k ^ 2 < 2 * displayBound (2 * k - 1) := by
  by_cases h : k % 2 = 0
  · obtain ⟨d, rfl⟩ : ∃ d, k = 2 * d + 2 := ⟨(k - 2) / 2, by omega⟩
    rw [show 2 * (2 * d + 2) - 1 = 2 * (d + d) + 3 by omega, displayBound_even, displayBound_odd]
    simp only [pow_add, pow_one]
    nlinarith only [sq_pos_of_pos (Nat.two_pow_pos d)]
  · obtain ⟨d, rfl⟩ : ∃ d, k = 2 * d + 3 := ⟨(k - 3) / 2, by omega⟩
    rw [show 2 * (2 * d + 3) - 1 = 2 * (d + d + 1) + 3 by omega, displayBound_odd, displayBound_odd]
    simp only [pow_add, pow_one]
    nlinarith only [sq_pos_of_pos (Nat.two_pow_pos d)]

private abbrev Side {D : Type*} (F : (I → Bool) → D) (r : I) (b : Bool) :=
  F '' {x | x r = b}

private theorem strict_free [Fintype I] {D : Type*} (F : (I → Bool) → D) (guard : Guarded F)
    (r : I) (free : ∀ x y : I → Bool, x r ≠ y r → F x ≠ F y) (hk : 2 ≤ Fintype.card I) :
    displayBound (Fintype.card I) < (Set.range F).ncard := by
  classical
  have split : Set.range F = Side F r false ∪ Side F r true := by
    refine Set.Subset.antisymm ?_ (Set.union_subset (Set.image_subset_range ..)
      (Set.image_subset_range ..))
    rintro _ ⟨x, rfl⟩
    cases h : x r with
    | false => exact Or.inl ⟨x, h, rfl⟩
    | true => exact Or.inr ⟨x, h, rfl⟩
  have dis : Disjoint (Side F r false) (Side F r true) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    apply free x y _ he.symm
    change x r = false at hx
    change y r = true at hy
    rw [hx, hy]
    decide
  have contain : Set.range (coupledOutput r F) ⊆ (Side F r false ×ˢ Side F r true) ∪
      (Side F r true ×ˢ Side F r false) := by
    rintro _ ⟨z, rfl⟩
    have flip : rightBits r z r = !(z (.inl r)) := by simp [rightBits, secondBit, secondIdx]
    cases hz : z (.inl r) with
    | false => exact Or.inl ⟨⟨leftBits z, hz, rfl⟩, rightBits r z, by simp [flip, hz], rfl⟩
    | true => exact Or.inr ⟨⟨leftBits z, hz, rfl⟩, rightBits r z, by simp [flip, hz], rfl⟩
  have fin (b : Bool) : (Side F r b).Finite := (Set.toFinite _).image F
  have size : Fintype.card (Coupled r) = 2 * Fintype.card I - 1 := by
    change Fintype.card (I ⊕ {i : I // i ≠ r}) = _
    rw [Fintype.card_sum, Fintype.card_subtype_compl (fun i => i = r)]
    simp only [Fintype.card_subtype_eq]
    omega
  have low := bool_bound _ (coupled_guard r F guard)
  rw [size] at low
  have hi := (Set.ncard_le_ncard contain (((fin false).prod (fin true)).union
    ((fin true).prod (fin false)))).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_prod, Set.ncard_prod, mul_comm (Side F r true).ncard] at hi
  have gap := doubled_gap hk
  have sum := Set.ncard_union_eq dis (fin false) (fin true)
  rw [split, sum]
  by_contra! weak
  have sq := Nat.pow_le_pow_left weak 2
  have amgm := two_mul_le_add_sq (Side F r false).ncard (Side F r true).ncard
  nlinarith only [low, hi, gap, sq, amgm]

private abbrev decode {X V E : Type*} [Finite V] [Finite E] (N : RootedBinaryNetwork X V E)
    (bits : (r : N.Reticulation) → {e // N.tgt e = r.val} ≃ Bool) (x : N.Reticulation → Bool) :
    N.Switching := fun r => (bits r).symm (x r)

private theorem recoded {X V E : Type*} [Finite V] [Finite E] (N : RootedBinaryNetwork X V E)
    [Nontrivial N.Reticulation] (simple : Function.Injective fun e => (N.src e, N.tgt e))
    (tc : N.IsTreeChild) (nt : ∀ a, ∀ w : N.toGraph.toSimpleGraph.Walk a a,
      w.IsCycle → w.length ≠ 3) :
    ∃ f : (N.Reticulation → Bool) → N.Switching, Function.Surjective f ∧
      (∀ x y i, f x i = f y i ↔ x i = y i) ∧ Guarded (fun x => N.displayedClusters (f x)) := by
  classical
  have instE : Fintype E := Fintype.ofFinite _
  have bits (r : N.Reticulation) : {e // N.tgt e = r.val} ≃ Bool := Fintype.equivOfCardEq
    (Nat.card_eq_fintype_card.symm.trans (r.property.trans Fintype.card_bool.symm))
  have diff (x y : N.Reticulation → Bool) (i : N.Reticulation) (ne : x i ≠ y i) :
      decode N bits x i ≠ decode N bits y i := fun h => ne ((bits i).symm.injective h)
  refine ⟨decode N bits, ?_, fun _ _ i => (bits i).symm.injective.eq_iff, ?_⟩
  · exact fun s => ⟨fun i => bits i (s i), funext fun i => (bits i).symm_apply_apply _⟩
  · intro i
    rcases ReticulationDisplayWitness.reticulation_single_guard N simple tc nt i with free | guard
    · obtain ⟨j, hj⟩ := exists_ne i
      exact ⟨j, hj, false, fun x y _ _ h => free _ _ (diff x y i h)⟩
    · obtain ⟨j, hj, b, vis⟩ := guard
      exact ⟨j, hj, bits j b, fun x y hx hy h =>
        vis _ _ ((bits j).symm_apply_eq.mpr hx) ((bits j).symm_apply_eq.mpr hy) (diff x y i h)⟩

/-- **Strict bound for an observable parent choice.** Suppose $k\ge2$ and the displayed tree
always distinguishes the incoming choice at a specified reticulation of a simple triangle-free
tree-child network. The display count then strictly exceeds $b(k)$. In particular a minimizer
cannot have a reticulation with incomparable parents, whose choice is always observable.
Thus $s(r)\ne t(r)\Rightarrow T(s)\ne T(t)$ for all $s,t$ implies $|T|>b(k)$.

Source: derived here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Expansion)][atlasTreeChildDisplayCounts]. -/
theorem displayBound_lt_of_observable {X V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork X V E) (simple : Function.Injective fun e => (N.src e, N.tgt e))
    (tc : N.IsTreeChild) (nt : ∀ a, ∀ w : N.toGraph.toSimpleGraph.Walk a a,
      w.IsCycle → w.length ≠ 3) (hk : 2 ≤ Nat.card N.Reticulation) (r : N.Reticulation)
    (free : ∀ s t : N.Switching, s r ≠ t r → N.displayedClusters s ≠ N.displayedClusters t) :
    displayBound (Nat.card N.Reticulation) < (Set.range N.displayedClusters).ncard := by
  classical
  have instR : Fintype N.Reticulation := Fintype.ofFinite _
  have nontriv : Nontrivial N.Reticulation := Finite.one_lt_card_iff_nontrivial.mp hk
  obtain ⟨f, onto, diff, guard⟩ := recoded N simple tc nt
  have h := strict_free _ guard r (fun x y ne => free _ _ (fun he => ne ((diff x y r).mp he)))
    ((Nat.card_eq_fintype_card (α := N.Reticulation)) ▸ hk)
  simpa only [← Nat.card_eq_fintype_card, ← Function.comp_def, Set.range_comp,
    Set.range_eq_univ.mpr onto, Set.image_univ] using h

/-- **Strict bound when a reticulation is normal.** If the two parents of a reticulation are
incomparable by directed reachability in a simple triangle-free tree-child network with $k\ge2$
reticulations, then $|T|>b(k)$.

Source: [ATLAS, *Sharp lower bound on the number of trees displayed by a tree-child network*
(Expansion, normal reticulations)][atlasTreeChildDisplayCounts]; proof derived here. -/
theorem displayBound_lt_of_normal {X V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork X V E) (simple : Function.Injective fun e => (N.src e, N.tgt e))
    (tc : N.IsTreeChild) (nt : ∀ a, ∀ w : N.toGraph.toSimpleGraph.Walk a a,
      w.IsCycle → w.length ≠ 3) (hk : 2 ≤ Nat.card N.Reticulation) (r : N.Reticulation)
    (inc : ∀ e f : {a // N.tgt a = r.val}, e ≠ f →
      ¬ Relation.ReflTransGen N.toDigraph.Adj (N.src e.val) (N.src f.val)) :
    displayBound (Nat.card N.Reticulation) < (Set.range N.displayedClusters).ncard :=
  displayBound_lt_of_observable N simple tc nt hk r fun s t ne =>
    N.displayedClusters_ne_of_incomparable_parents tc s t r (inc _ _ ne) (inc _ _ ne.symm)

open Domains.Biology.Phylogenetics.DisplayCountDecomposition

/-- **A single parent-choice class attains the lower bound.** In a simple triangle-free
binary tree-child network with $k\ge2$, there is a reticulation $r$ and an incoming arc $e$
such that at least $b(k)$ distinct trees have a switching using $e$. This counts trees still
available with this one choice fixed, not just arbitrary displays of the network.
Writing $D_r(e)=\{T(s):s(r)=e\}$, the conclusion is $\exists r,e,\ |D_r(e)|\ge b(k)$.

Source: derived here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Expansion, parent choices)][atlasTreeChildDisplayCounts]. -/
theorem exists_large_parent_class {X V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork X V E) (simple : Function.Injective fun e => (N.src e, N.tgt e))
    (tc : N.IsTreeChild) (nt : ∀ a, ∀ w : N.toGraph.toSimpleGraph.Walk a a,
      w.IsCycle → w.length ≠ 3) (hk : 2 ≤ Nat.card N.Reticulation) :
    ∃ r : N.Reticulation, ∃ b : {e // N.tgt e = r.val},
      displayBound (Nat.card N.Reticulation) ≤ (displaysAt N r b).ncard := by
  classical
  have instR : Fintype N.Reticulation := Fintype.ofFinite _
  have nontriv : Nontrivial N.Reticulation := Finite.one_lt_card_iff_nontrivial.mp hk
  obtain ⟨f, _, coord, guard⟩ := recoded N simple tc nt
  choose g diff p vis using guard
  obtain ⟨words, pin, apart⟩ := all_pack g p Finset.univ (by simp) (fun i _ => diff i)
  obtain ⟨r, _, c, same⟩ := pin Finset.univ_nonempty
  refine ⟨r, f (fun _ => c) r, ?_⟩
  have inj : Function.Injective (fun u => N.displayedClusters (f (words u))) := by
    intro u v he
    by_contra hn
    obtain ⟨i, _, _, hu, hv, hd⟩ := apart u v hn
    exact vis i _ _ hu hv hd he
  calc
    _ = Nat.card (Fin (displayBound (Finset.univ : Finset N.Reticulation).card)) := by
      simp [Nat.card_eq_fintype_card]
    _ = (Set.range fun u => N.displayedClusters (f (words u))).ncard :=
      (Set.ncard_range_of_injective inj).symm
    _ ≤ _ := Set.ncard_le_ncard (t := displaysAt N r (f (fun _ => c) r))
      (Set.range_subset_iff.mpr fun u => ⟨f (words u), (coord _ _ r).mpr (same u), rfl⟩)
      ((Set.toFinite _).image _)

/-- **An extremal network has a redundant incoming arc.** If $k\ge2$ and $|T|=b(k)$ in a
simple triangle-free tree-child network, some reticulation has a single parent choice that
still realizes every displayed tree. Its other incoming arc is therefore non-essential.
Equivalently, $|T|=b(k)\Rightarrow\exists r,e,\ D_r(e)=T$.

Source: derived here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Expansion, non-essential arcs)][atlasTreeChildDisplayCounts]. -/
theorem exists_full_parent_class_of_eq {X V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork X V E) (simple : Function.Injective fun e => (N.src e, N.tgt e))
    (tc : N.IsTreeChild) (nt : ∀ a, ∀ w : N.toGraph.toSimpleGraph.Walk a a,
      w.IsCycle → w.length ≠ 3) (hk : 2 ≤ Nat.card N.Reticulation)
    (extremal : (Set.range N.displayedClusters).ncard = displayBound (Nat.card N.Reticulation)) :
    ∃ r : N.Reticulation, ∃ b : {e // N.tgt e = r.val},
      displaysAt N r b = Set.range N.displayedClusters := by
  obtain ⟨r, b, h⟩ := exists_large_parent_class N simple tc nt hk
  exact ⟨r, b, Set.eq_of_subset_of_ncard_le (Set.image_subset_range ..) (extremal ▸ h)
    (Set.finite_range _)⟩

end Domains.Biology.Phylogenetics.DisplayChoicePacking
