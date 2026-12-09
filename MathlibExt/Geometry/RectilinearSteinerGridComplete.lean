/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.RectilinearSteinerGrid

/-!
# Optimal rectilinear Steiner trees on a Hanan grid

Source: M. Hanan, *On Steiner's problem with rectilinear distance* (1966),
<https://doi.org/10.1137/0114025> (plane); T. L. Snyder, *On the exact location of Steiner
points in general dimension* (1992), <https://doi.org/10.1137/0221013> (dimension at least two).
See also S. A. Chowdhury et al., *Bioinformatics* 29 (2013), §2.3, Theorem 1 and Algorithm 1,
<https://doi.org/10.1093/bioinformatics/btt205>. In one dimension the sorted terminals already
span the interval between the extremes; in dimension zero there is just one point.
-/

namespace RectilinearSteiner

open Finset SimpleGraph

section Helpers

/-- 1D edge cost of an unordered pair under a coordinate assignment `x`. -/
private def coordEdgeWeight {α : Type*} (x : α → ℝ) : Sym2 α → ℝ :=
  Sym2.lift ⟨fun u v => |x u - x v|, fun _ _ => abs_sub_comm _ _⟩

private lemma coordEdgeWeight_mk {α : Type*} (x : α → ℝ) (u v : α) :
    coordEdgeWeight x s(u, v) = |x u - x v| := rfl

/-- Sliding a single level set `C = {v | x v = z}` to an adjacent value `w` (with no
other value of `x` strictly between `z` and `w`) changes the 1D total edge length by
an exact linear function of `w - z`. -/
private lemma slide_level_set_le {α : Type*} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (X : Finset ℝ) (hX : X.Nonempty)
    (T : Finset α) (x : α → ℝ) (hxT : ∀ t ∈ T, x t ∈ X)
    {z : ℝ} (hz_im : z ∈ univ.image x) (hz_notX : z ∉ X) :
    ∃ y : α → ℝ,
      (∀ t ∈ T, y t = x t) ∧
      (univ.image y \ X).card < (univ.image x \ X).card ∧
      ∑ e ∈ G.edgeFinset, coordEdgeWeight y e ≤ ∑ e ∈ G.edgeFinset, coordEdgeWeight x e := by
  classical
  let A : Finset ℝ := X ∪ univ.image x
  let below : Finset ℝ := A.filter (· < z)
  let above : Finset ℝ := A.filter (z < ·)
  -- Helper: sliding the level set `{v | x v = z}` to `w`
  let slide (w : ℝ) : α → ℝ := fun v => if x v = z then w else x v
  have hslide_T : ∀ w, ∀ t ∈ T, slide w t = x t := fun w t ht => by
    have hne : x t ≠ z := fun h => hz_notX (h ▸ hxT t ht)
    simp [slide, hne]
  have hslide_card : ∀ w ∈ A, w ≠ z →
      (univ.image (slide w) \ X).card < (univ.image x \ X).card := by
    intro w hwA hwz
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro r hr
      rw [mem_sdiff, mem_image] at hr
      obtain ⟨⟨v, -, rfl⟩, hrX⟩ := hr
      rw [mem_sdiff]
      refine ⟨?_, hrX⟩
      by_cases hv : x v = z
      · simp only [slide, hv, ↓reduceIte] at hrX ⊢
        rcases mem_union.mp hwA with hwX | hwim
        · exact absurd hwX hrX
        · exact hwim
      · simp only [slide, hv, ↓reduceIte]
        exact mem_image_of_mem x (mem_univ v)
    · intro heq
      have hz_in : z ∈ univ.image x \ X := mem_sdiff.mpr ⟨hz_im, hz_notX⟩
      rw [← heq, mem_sdiff, mem_image] at hz_in
      obtain ⟨⟨v, -, hv_eq⟩, -⟩ := hz_in
      by_cases hv : x v = z
      · simp only [slide, hv, ↓reduceIte] at hv_eq
        exact hwz hv_eq
      · simp only [slide, hv, ↓reduceIte] at hv_eq
  -- Partition incident edges to level set `z` into left (`< z`) and right (`> z`)
  let leftEdges : Finset (Sym2 α) :=
    G.edgeFinset.filter (Sym2.lift ⟨fun u v => (x u = z ∧ x v < z) ∨ (x v = z ∧ x u < z),
      fun _ _ => by simp [or_comm]⟩)
  let rightEdges : Finset (Sym2 α) :=
    G.edgeFinset.filter (Sym2.lift ⟨fun u v => (x u = z ∧ z < x v) ∨ (x v = z ∧ z < x u),
      fun _ _ => by simp [or_comm]⟩)
  -- Cost change when sliding to `w` with no `x v` strictly between `w` and `z`:
  -- Case 1: sliding left to `a < z` with `∀ v, x v < z → x v ≤ a`
  have hcost_left : ∀ a : ℝ, a < z → (∀ v : α, x v < z → x v ≤ a) →
      ∑ e ∈ G.edgeFinset, coordEdgeWeight (slide a) e =
        ∑ e ∈ G.edgeFinset, coordEdgeWeight x e +
          ((rightEdges.card : ℝ) - (leftEdges.card : ℝ)) * (z - a) := by
    intro a haz ha_max
    have hpt : ∀ e ∈ G.edgeFinset,
        coordEdgeWeight (slide a) e - coordEdgeWeight x e =
          (if e ∈ rightEdges then z - a else 0) - (if e ∈ leftEdges then z - a else 0) := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        simp only [coordEdgeWeight_mk, slide, leftEdges, rightEdges, mem_filter, he, true_and,
          Sym2.lift_mk]
        by_cases hu : x u = z <;> by_cases hv : x v = z
        · simp [hu, hv]
        · rcases lt_or_gt_of_ne hv with hvlt | hvgt
          · have hle : x v ≤ a := ha_max v hvlt
            have hnotgt : ¬ z < x v := not_lt.mpr hvlt.le
            simp only [hu, hv, ↓reduceIte, hvlt, hnotgt, and_true, false_and, or_false, and_false,
              or_self]
            rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_pos (sub_pos.mpr hvlt)]
            ring
          · have hnotlt : ¬ x v < z := not_lt.mpr hvgt.le
            simp only [hu, hv, ↓reduceIte, hvgt, hnotlt, and_true, false_and, or_false, and_false,
              or_self]
            rw [abs_of_neg (sub_neg.mpr (lt_trans haz hvgt)), abs_of_neg (sub_neg.mpr hvgt)]
            ring
        · rcases lt_or_gt_of_ne hu with hult | hugt
          · have hle : x u ≤ a := ha_max u hult
            have hnotgt : ¬ z < x u := not_lt.mpr hult.le
            simp only [hu, hv, ↓reduceIte, hult, hnotgt, and_true, false_and, false_or, and_false,
              or_self]
            rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_neg (sub_neg.mpr hult)]
            ring
          · have hnotlt : ¬ x u < z := not_lt.mpr hugt.le
            simp only [hu, hv, ↓reduceIte, hugt, hnotlt, and_true, false_and, false_or, and_false,
              or_self]
            rw [abs_of_pos (sub_pos.mpr (lt_trans haz hugt)), abs_of_pos (sub_pos.mpr hugt)]
            ring
        · simp [hu, hv]
    have hsum_diff : ∑ e ∈ G.edgeFinset, (coordEdgeWeight (slide a) e - coordEdgeWeight x e) =
        ((rightEdges.card : ℝ) - (leftEdges.card : ℝ)) * (z - a) := by
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr (filter_subset _ _),
        Finset.inter_eq_right.mpr (filter_subset _ _),
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      ring
    rw [Finset.sum_sub_distrib] at hsum_diff
    linarith
  -- Case 2: sliding right to `b > z` with `∀ v, z < x v → b ≤ x v`
  have hcost_right : ∀ b : ℝ, z < b → (∀ v : α, z < x v → b ≤ x v) →
      ∑ e ∈ G.edgeFinset, coordEdgeWeight (slide b) e =
        ∑ e ∈ G.edgeFinset, coordEdgeWeight x e +
          ((leftEdges.card : ℝ) - (rightEdges.card : ℝ)) * (b - z) := by
    intro b hzb hb_min
    have hpt : ∀ e ∈ G.edgeFinset,
        coordEdgeWeight (slide b) e - coordEdgeWeight x e =
          (if e ∈ leftEdges then b - z else 0) - (if e ∈ rightEdges then b - z else 0) := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        simp only [coordEdgeWeight_mk, slide, leftEdges, rightEdges, mem_filter, he, true_and,
          Sym2.lift_mk]
        by_cases hu : x u = z <;> by_cases hv : x v = z
        · simp [hu, hv]
        · rcases lt_or_gt_of_ne hv with hvlt | hvgt
          · have hnotgt : ¬ z < x v := not_lt.mpr hvlt.le
            simp only [hu, hv, ↓reduceIte, hvlt, hnotgt, and_true, false_and, or_false, and_false,
              or_self]
            rw [abs_of_pos (sub_pos.mpr (lt_trans hvlt hzb)), abs_of_pos (sub_pos.mpr hvlt)]
            ring
          · have hle : b ≤ x v := hb_min v hvgt
            have hnotlt : ¬ x v < z := not_lt.mpr hvgt.le
            simp only [hu, hv, ↓reduceIte, hvgt, hnotlt, and_true, false_and, or_false, and_false,
              or_self]
            rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_neg (sub_neg.mpr hvgt)]
            ring
        · rcases lt_or_gt_of_ne hu with hult | hugt
          · have hnotgt : ¬ z < x u := not_lt.mpr hult.le
            simp only [hu, hv, ↓reduceIte, hult, hnotgt, and_true, false_and, false_or, and_false,
              or_self]
            rw [abs_of_neg (sub_neg.mpr (lt_trans hult hzb)), abs_of_neg (sub_neg.mpr hult)]
            ring
          · have hle : b ≤ x u := hb_min u hugt
            have hnotlt : ¬ x u < z := not_lt.mpr hugt.le
            simp only [hu, hv, ↓reduceIte, hugt, hnotlt, and_true, false_and, false_or, and_false,
              or_self]
            rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_pos (sub_pos.mpr hugt)]
            ring
        · simp [hu, hv]
    have hsum_diff : ∑ e ∈ G.edgeFinset, (coordEdgeWeight (slide b) e - coordEdgeWeight x e) =
        ((leftEdges.card : ℝ) - (rightEdges.card : ℝ)) * (b - z) := by
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr (filter_subset _ _),
        Finset.inter_eq_right.mpr (filter_subset _ _),
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      ring
    rw [Finset.sum_sub_distrib] at hsum_diff
    linarith
  -- At least one of `below` or `above` is nonempty (since `X` is nonempty and `z ∉ X`)
  have hnonempty : below.Nonempty ∨ above.Nonempty := by
    obtain ⟨t₀, ht₀⟩ := hX
    have hne : t₀ ≠ z := fun h => hz_notX (h ▸ ht₀)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨t₀, mem_filter.mpr ⟨mem_union_left _ ht₀, hlt⟩⟩
    · exact Or.inr ⟨t₀, mem_filter.mpr ⟨mem_union_left _ ht₀, hgt⟩⟩
  -- Pick direction with nonpositive cost change
  by_cases hLR : rightEdges.card ≤ leftEdges.card
  · by_cases hbel : below.Nonempty
    · let a := below.max' hbel
      have ha_mem : a ∈ below := max'_mem below hbel
      have haA : a ∈ A := (mem_filter.mp ha_mem).1
      have haz : a < z := (mem_filter.mp ha_mem).2
      have ha_max : ∀ v : α, x v < z → x v ≤ a := fun v hv =>
        le_max' below (x v)
          (mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem x (mem_univ v)), hv⟩)
      refine ⟨slide a, hslide_T a, hslide_card a haA haz.ne, ?_⟩
      rw [hcost_left a haz ha_max]
      have hdiff : (rightEdges.card : ℝ) - (leftEdges.card : ℝ) ≤ 0 := by
        have : (rightEdges.card : ℝ) ≤ (leftEdges.card : ℝ) := by exact_mod_cast hLR
        linarith
      nlinarith
    · -- `below = ∅` forces `leftEdges = ∅`, hence `rightEdges = ∅`, so `above` is nonempty
      have hleft0 : leftEdges.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.inductionOn with
        | _ u v =>
          have hcond := (mem_filter.mp he).2
          simp only [Sym2.lift_mk] at hcond
          rcases hcond with ⟨-, hvlt⟩ | ⟨-, hult⟩
          · exact hbel ⟨x v, mem_filter.mpr
              ⟨mem_union_right _ (mem_image_of_mem x (mem_univ v)), hvlt⟩⟩
          · exact hbel ⟨x u, mem_filter.mpr
              ⟨mem_union_right _ (mem_image_of_mem x (mem_univ u)), hult⟩⟩
      have hright0 : rightEdges.card = 0 := by omega
      have hab : above.Nonempty := hnonempty.resolve_left hbel
      let b := above.min' hab
      have hb_mem : b ∈ above := min'_mem above hab
      have hbA : b ∈ A := (mem_filter.mp hb_mem).1
      have hzb : z < b := (mem_filter.mp hb_mem).2
      have hb_min : ∀ v : α, z < x v → b ≤ x v := fun v hv =>
        min'_le above (x v)
          (mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem x (mem_univ v)), hv⟩)
      refine ⟨slide b, hslide_T b, hslide_card b hbA hzb.ne', ?_⟩
      rw [hcost_right b hzb hb_min, hleft0, hright0]
      norm_num
  · have hRL : leftEdges.card ≤ rightEdges.card := by omega
    by_cases hab : above.Nonempty
    · let b := above.min' hab
      have hb_mem : b ∈ above := min'_mem above hab
      have hbA : b ∈ A := (mem_filter.mp hb_mem).1
      have hzb : z < b := (mem_filter.mp hb_mem).2
      have hb_min : ∀ v : α, z < x v → b ≤ x v := fun v hv =>
        min'_le above (x v)
          (mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem x (mem_univ v)), hv⟩)
      refine ⟨slide b, hslide_T b, hslide_card b hbA hzb.ne', ?_⟩
      rw [hcost_right b hzb hb_min]
      have hdiff : (leftEdges.card : ℝ) - (rightEdges.card : ℝ) ≤ 0 := by
        have : (leftEdges.card : ℝ) ≤ (rightEdges.card : ℝ) := by exact_mod_cast hRL
        linarith
      nlinarith
    · -- `above = ∅` forces `rightEdges = ∅`, contradicting `¬ rightEdges.card ≤ leftEdges.card`
      exfalso
      have hright0 : rightEdges.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.inductionOn with
        | _ u v =>
          have hcond := (mem_filter.mp he).2
          simp only [Sym2.lift_mk] at hcond
          rcases hcond with ⟨-, hvgt⟩ | ⟨-, hugt⟩
          · exact hab ⟨x v, mem_filter.mpr
              ⟨mem_union_right _ (mem_image_of_mem x (mem_univ v)), hvgt⟩⟩
          · exact hab ⟨x u, mem_filter.mpr
              ⟨mem_union_right _ (mem_image_of_mem x (mem_univ u)), hugt⟩⟩
      omega

/-- 1D snapping lemma: every coordinate assignment on a finite graph can be snapped into
a nonempty finite grid set `X` without moving vertices in `T` or increasing the 1D total
edge length. -/
private lemma snap_coord_to_grid {α : Type*} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (X : Finset ℝ) (hX : X.Nonempty)
    (T : Finset α) (x : α → ℝ) (hxT : ∀ t ∈ T, x t ∈ X) :
    ∃ y : α → ℝ,
      (∀ t ∈ T, y t = x t) ∧
      (∀ v : α, y v ∈ X) ∧
      ∑ e ∈ G.edgeFinset, coordEdgeWeight y e ≤ ∑ e ∈ G.edgeFinset, coordEdgeWeight x e := by
  classical
  suffices h : ∀ k : ℕ, ∀ x : α → ℝ, (∀ t ∈ T, x t ∈ X) →
      (univ.image x \ X).card = k →
      ∃ y : α → ℝ,
        (∀ t ∈ T, y t = x t) ∧
        (∀ v : α, y v ∈ X) ∧
        ∑ e ∈ G.edgeFinset, coordEdgeWeight y e ≤ ∑ e ∈ G.edgeFinset, coordEdgeWeight x e by
    exact h (univ.image x \ X).card x hxT rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x hxT hcard
    by_cases h0 : k = 0
    · subst h0
      have hemp : univ.image x \ X = ∅ := Finset.card_eq_zero.mp hcard
      refine ⟨x, fun _ _ => rfl, fun v => ?_, le_rfl⟩
      by_contra hnot
      have hmem : x v ∈ univ.image x \ X := mem_sdiff.mpr ⟨mem_image_of_mem x (mem_univ v), hnot⟩
      rw [hemp] at hmem
      exact notMem_empty _ hmem
    · have hne : (univ.image x \ X).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨z, hz⟩ := hne
      obtain ⟨hz_im, hz_notX⟩ := mem_sdiff.mp hz
      obtain ⟨x₁, hx₁T, hlt, hle₁⟩ := slide_level_set_le G X hX T x hxT hz_im hz_notX
      have hx₁T' : ∀ t ∈ T, x₁ t ∈ X := fun t ht => by rw [hx₁T t ht]; exact hxT t ht
      obtain ⟨y, hyT, hyX, hle₂⟩ := ih (univ.image x₁ \ X).card (by omega) x₁ hx₁T' rfl
      exact ⟨y, fun t ht => (hyT t ht).trans (hx₁T t ht), hyX, hle₂.trans hle₁⟩

end Helpers

/-- **Hanan–Snyder grid theorem, in exhaustive-subset form.** For a nonempty finite set of
terminals in real coordinate space with the ℓ¹ metric, taking the least MST length over every
subset of nonterminal grid intersections attains the minimum over *all* finite Steiner trees,
including those with arbitrary off-grid real coordinates. Terminals may be internal vertices.
Equivalently there exists a globally optimal tree all of whose vertices lie on the grid. -/
public theorem hananGrid_minimum {d : ℕ} (S : Finset (Fin d → ℝ)) (hS : S.Nonempty) :
    IsLeast (steinerCosts S) (exhaustiveLength S hS) := by
  classical
  obtain ⟨T₀, hT₀, G₀, hG₀, hcost₀⟩ := exists_exhaustive_tree S hS
  refine ⟨⟨S ∪ T₀, subset_union_left, mem_spanningCosts.mpr ⟨G₀, hG₀, hcost₀⟩⟩, ?_⟩
  rintro c ⟨V, hSV, hc⟩
  obtain ⟨G, hG, rfl⟩ := mem_spanningCosts.mp hc
  -- Snap each coordinate `i : Fin d` of `V` into `S.image (· i)` without moving `S`
  let T : Finset V := univ.filter (fun v : V => v.val ∈ S)
  have hsnap : ∀ i : Fin d, ∃ y : V → ℝ,
      (∀ t ∈ T, y t = t.val i) ∧
      (∀ v : V, y v ∈ S.image (fun p => p i)) ∧
      ∑ e ∈ G.edgeFinset, coordEdgeWeight y e ≤
        ∑ e ∈ G.edgeFinset, coordEdgeWeight (fun v : V => v.val i) e := by
    intro i
    exact snap_coord_to_grid G (S.image (fun p => p i)) (hS.image _) T (fun v : V => v.val i)
      fun t ht => mem_image_of_mem _ (mem_filter.mp ht).2
  choose y hyT hyX hy_le using hsnap
  -- Assemble the snapped map `f : V → Fin d → ℝ`
  let f : V → Fin d → ℝ := fun v i => y i v
  have hf_S : ∀ v : V, v.val ∈ S → f v = v.val := fun v hv => by
    ext i
    exact hyT i v (mem_filter.mpr ⟨mem_univ v, hv⟩)
  have hf_grid : ∀ v : V, f v ∈ hananGrid S := fun v =>
    mem_hananGrid.mpr fun i => by
      obtain ⟨p, hpS, hpi⟩ := mem_image.mp (hyX i v)
      exact ⟨p, hpS, hpi⟩
  let V' : Finset (Fin d → ℝ) := univ.image f
  have hSV' : S ⊆ V' := fun s hs => by
    have hmem : (⟨s, hSV hs⟩ : V) ∈ univ := mem_univ _
    have heq : f ⟨s, hSV hs⟩ = s := hf_S ⟨s, hSV hs⟩ hs
    exact heq ▸ mem_image_of_mem f hmem
  have hV'_grid : V' ⊆ hananGrid S := fun q hq => by
    obtain ⟨v, -, rfl⟩ := mem_image.mp hq
    exact hf_grid v
  let g : V → V' := fun v => ⟨f v, mem_image_of_mem f (mem_univ v)⟩
  -- Push `G` forward to a connected simple graph `G'` on `V'`
  obtain ⟨G', hG'_adj⟩ : ∃ G' : SimpleGraph V',
      ∀ a b : V', G'.Adj a b ↔ a ≠ b ∧ ∃ u v : V, g u = a ∧ g v = b ∧ G.Adj u v :=
    ⟨{ Adj := fun a b => a ≠ b ∧ ∃ u v : V, g u = a ∧ g v = b ∧ G.Adj u v
       symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, hadj⟩ => ⟨hne.symm, v, u, hv, hu, hadj.symm⟩⟩
       loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }, fun _ _ => Iff.rfl⟩
  have hreach : ∀ u v : V, G'.Reachable (g u) (g v) := fun u v => by
    obtain ⟨p⟩ := hG.1 u v
    induction p with
    | nil => exact Reachable.refl _
    | @cons x y z hxy _ ih =>
      by_cases hgx : g x = g y
      · rw [hgx]; exact ih
      · exact (Adj.reachable ((hG'_adj (g x) (g y)).mpr ⟨hgx, x, y, rfl, rfl, hxy⟩)).trans ih
  have hG'_conn : G'.Connected := by
    have : Nonempty V' := (hS.mono hSV').to_subtype
    refine Connected.mk fun a b => ?_
    obtain ⟨u, -, hu⟩ := mem_image.mp a.2
    obtain ⟨v, -, hv⟩ := mem_image.mp b.2
    have hgu : g u = a := Subtype.ext hu
    have hgv : g v = b := Subtype.ext hv
    rw [← hgu, ← hgv]
    exact hreach u v
  obtain ⟨T', hT'_le, hT'_tree⟩ := hG'_conn.exists_isTree_le
  -- Compare costs: `exhaustiveLength ≤ mstLength V' ≤ weight(T') ≤ weight(G') ≤ weight(G)`
  have hcand : V' \ S ∈ candidates S :=
    mem_powerset.mpr fun q hq =>
      mem_sdiff.mpr ⟨hV'_grid (mem_sdiff.mp hq).1, (mem_sdiff.mp hq).2⟩
  have hexh_le : exhaustiveLength S hS ≤ mstLength V' (hS.mono hSV') := by
    have h := exhaustiveLength_le hS hcand
    simpa only [union_sdiff_of_subset hSV'] using h
  have hmst_le : mstLength V' (hS.mono hSV') ≤ T'.edgeWeightSum (rectilinearWeight V') :=
    min'_le _ _ (mem_spanningCosts.mpr ⟨T', hT'_tree, rfl⟩)
  have hT'_le_G' : T'.edgeWeightSum (rectilinearWeight V') ≤
      G'.edgeWeightSum (rectilinearWeight V') := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono hT'_le he
    · intro e _ _
      induction e using Sym2.inductionOn with
      | _ a b => rw [rectilinearWeight_mk]; exact sum_nonneg fun _ _ => abs_nonneg _
  have hG'_le_snap : G'.edgeWeightSum (rectilinearWeight V') ≤
      ∑ e ∈ G.edgeFinset, ∑ i : Fin d, coordEdgeWeight (y i) e := by
    -- Every edge `e' ∈ G'.edgeFinset` has a preimage `e ∈ G.edgeFinset` with `Sym2.map g e = e'`
    have hpre : ∀ e' ∈ G'.edgeFinset,
        ∃ e ∈ G.edgeFinset, Sym2.map g e = e' := fun e' he' => by
      induction e' using Sym2.inductionOn with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at he'
        obtain ⟨-, u, v, hu, hv, hadj⟩ := (hG'_adj a b).mp he'
        refine ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
        simp [hu, hv]
    choose pre hpre_mem hpre_map using hpre
    calc G'.edgeWeightSum (rectilinearWeight V')
        = ∑ e' ∈ G'.edgeFinset.attach, rectilinearWeight V' e'.1 :=
          (Finset.sum_attach _ _).symm
      _ = ∑ e' ∈ G'.edgeFinset.attach,
            ∑ i : Fin d, coordEdgeWeight (y i) (pre e'.1 e'.2) := by
          refine Finset.sum_congr rfl fun ⟨e', he'⟩ _ => ?_
          dsimp only
          have hmap := hpre_map e' he'
          generalize pre e' he' = e at hmap
          induction e using Sym2.inductionOn with
          | _ u v =>
            rw [← hmap]
            change rectilinearWeight V' s(g u, g v) = _
            rw [rectilinearWeight_mk]
            rfl
      _ = ∑ e ∈ G'.edgeFinset.attach.image (fun x => pre x.1 x.2),
            ∑ i : Fin d, coordEdgeWeight (y i) e := by
          rw [Finset.sum_image]
          intro ⟨e₁, he₁⟩ _ ⟨e₂, he₂⟩ _ heq
          dsimp only at heq
          apply Subtype.ext
          have h1 := hpre_map e₁ he₁
          have h2 := hpre_map e₂ he₂
          rw [heq] at h1
          exact h1.symm.trans h2
      _ ≤ ∑ e ∈ G.edgeFinset, ∑ i : Fin d, coordEdgeWeight (y i) e := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro e he
            obtain ⟨⟨e', he'⟩, -, rfl⟩ := mem_image.mp he
            exact hpre_mem e' he'
          · intro e _ _
            induction e using Sym2.inductionOn with
            | _ u v => exact sum_nonneg fun _ _ => abs_nonneg _
  have hsnap_le_G : (∑ e ∈ G.edgeFinset, ∑ i : Fin d, coordEdgeWeight (y i) e) ≤
      G.edgeWeightSum (rectilinearWeight V) := by
    calc (∑ e ∈ G.edgeFinset, ∑ i : Fin d, coordEdgeWeight (y i) e)
        = ∑ i : Fin d, ∑ e ∈ G.edgeFinset, coordEdgeWeight (y i) e := Finset.sum_comm
      _ ≤ ∑ i : Fin d, ∑ e ∈ G.edgeFinset, coordEdgeWeight (fun v : V => v.val i) e :=
          Finset.sum_le_sum fun i _ => hy_le i
      _ = ∑ e ∈ G.edgeFinset, ∑ i : Fin d, coordEdgeWeight (fun v : V => v.val i) e :=
          Finset.sum_comm
      _ = G.edgeWeightSum (rectilinearWeight V) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          induction e using Sym2.inductionOn with
          | _ u v => rw [rectilinearWeight_mk]; rfl
  exact hexh_le.trans (hmst_le.trans (hT'_le_G'.trans (hG'_le_snap.trans hsnap_le_G)))

end RectilinearSteiner
