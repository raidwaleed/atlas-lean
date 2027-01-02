/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KurottoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Prod

/-!
# KUROTTO belongs to NP

A certificate lists the black cells, each with a pair of natural numbers, its root, and a natural
number, its rank. The verifier checks that the grid is well formed, that the listed cells are
distinct cells of the grid without circles, that adjacent listed cells have the same root, and that
every listed cell is its own root or is adjacent to a listed cell of smaller rank. Then two listed
cells lie in the same black component exactly when they have the same root. So the black cells
extending from a circle are the listed cells whose root is the root of a listed cell adjacent to
that circle, and the verifier compares their number with the label of every numbered circle.

For a feasible well-formed grid, the certificate built here takes one cell of every black component
as the root of that component, and the distance to the root inside the component as the rank.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Kurotto

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod size_le_self)

/-! ### The verifier -/

private abbrev Point := ℕ × ℕ
-- The black cells, each followed by its root and its rank.
private abbrev Certificate := List (Point × Point × ℕ)

private abbrev Near (p q : Point) : Prop :=
  (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ p.2 = q.2 ∨
  (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2) ∧ p.1 = q.1

private def value (i : KurottoInstance) (p : Point) :=
  (i.getD p.1 []).getD p.2 (false, false, 0)

-- The listed cells whose root is the root of a listed cell adjacent to `p`.
private def touching (b : Certificate) (p : Point) : Certificate :=
  b.filter fun e => b.any fun f => decide (Near p f.1 ∧ f.2.1 = e.2.1)

-- The listed cells are distinct, adjacent ones share their root, and each is its own root or is
-- adjacent to a listed cell of smaller rank.
private def Rooted (b : Certificate) : Prop :=
  (b.map Prod.fst).Nodup ∧ (∀ e ∈ b, ∀ f ∈ b, Near e.1 f.1 → e.2.1 = f.2.1) ∧
    ∀ e ∈ b, e.2.1 = e.1 ∨ ∃ f ∈ b, Near f.1 e.1 ∧ f.2.2 < e.2.2

-- Every listed cell is a cell of the grid without a circle.
private def White (i : KurottoInstance) (b : Certificate) : Prop :=
  ∀ e ∈ b, e.1.1 < rows i ∧ e.1.2 < cols i ∧ (value i e.1).1 = false

private def Check (i : KurottoInstance) (b : Certificate) : Prop :=
  WellFormed i ∧ Rooted b ∧ White i b ∧
    ∀ r ∈ List.range (rows i), ∀ c ∈ List.range (cols i), (value i (r, c)).1 = true →
      (value i (r, c)).2.1 = true → (touching b (r, c)).length = (value i (r, c)).2.2

private instance instDecidableCheck (i : KurottoInstance) (b : Certificate) :
    Decidable (Check i b) := by
  unfold Check WellFormed Rooted White
  infer_instance

private theorem polyCheck : PolyRaw fun q : KurottoInstance × Certificate =>
    decide (Check q.1 q.2) := by
  simp only [Check, WellFormed, Rooted, White, touching, Near, value, rows, cols,
    ← List.dedup_eq_self, imp_iff_not_or (a := (_ : Bool) = _), imp_iff_not_or (a := _ ∨ _),
    Bool.decide_and, Bool.decide_or, decide_not, List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

/-! ### Roots and components -/

-- Let `g` be injective, let adjacent vertices have the same root `r`, and let every vertex `v` have
-- root `g v` or be adjacent to a vertex of smaller rank `d`. Then the components are the classes of
-- vertices with the same root.
private theorem reachable_iff {V α : Type*} {H : SimpleGraph V} {g r : V → α} {d : V → ℕ}
    (hg : Function.Injective g) (hr : ∀ u v, H.Adj u v → r u = r v)
    (hd : ∀ v, r v = g v ∨ ∃ u, H.Adj u v ∧ d u < d v) {u v : V} :
    H.Reachable u v ↔ r u = r v := by
  have root (v : V) : ∃ w, g w = r v ∧ H.Reachable w v := by
    induction hn : d v using Nat.strong_induction_on generalizing v with
    | ind n ih =>
      obtain h | ⟨u, hu, hlt⟩ := hd v
      · exact ⟨v, h.symm, .rfl⟩
      · obtain ⟨w, hw, h⟩ := ih _ (hn ▸ hlt) u rfl
        exact ⟨w, hw.trans (hr u v hu), h.trans hu.reachable⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans (hr _ _ h)
  · obtain ⟨a, ha, hau⟩ := root u
    obtain ⟨c, hc, hcv⟩ := root v
    obtain rfl := hg (ha.trans (h.trans hc.symm))
    exact hau.symm.trans hcv

-- A vertex `v` from which `r` is reachable is `r` or is adjacent to a vertex closer to `r`.
private theorem exists_closer {V : Type*} {H : SimpleGraph V} {v r : V} (h : H.Reachable v r) :
    r = v ∨ ∃ u, H.Adj u v ∧ H.dist u r < H.dist v r := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  cases p with
  | nil => exact .inl rfl
  | cons hu p => exact .inr ⟨_, hu.symm, hp ▸ Nat.lt_succ_of_le (SimpleGraph.dist_le p)⟩

private def coord {i : KurottoInstance} (p : Cell i) : Point := (p.1.val, p.2.val)

private theorem coord_inj {i : KurottoInstance} : Function.Injective (coord (i := i)) := by
  intro a b h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

private theorem near_coord {i : KurottoInstance} {p q : Cell i} :
    Near (coord p) (coord q) ↔ (grid (rows i) (cols i)).Adj p q := by
  simp only [Near, coord, grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff]

-- The cells of the grid that a certificate lists.
private def black (i : KurottoInstance) (b : Certificate) : Set (Cell i) :=
  {c | coord c ∈ b.map Prod.fst}

-- If `Rooted b` and `White i b` hold, then `touching b (coord p)` has as many entries as there are
-- cells of `black i b` extending from `p`.
private theorem touching_length {i : KurottoInstance} {b : Certificate} (hb : Rooted b)
    (hw : White i b) (p : Cell i) :
    (touching b (coord p)).length = (extending i (black i b) p).ncard := by
  obtain ⟨hn, hr, hd⟩ := hb
  choose E hE hEc using fun v : black i b => List.mem_map.mp v.2
  have surj (e) (he : e ∈ b) : ∃ v, E v = e :=
    ⟨⟨(⟨_, (hw e he).1⟩, ⟨_, (hw e he).2.1⟩), List.mem_map.mpr ⟨e, he, rfl⟩⟩,
      List.inj_on_of_nodup_map hn (hE _) he (hEc _)⟩
  have hreach {u v : black i b} : ((grid (rows i) (cols i)).induce (black i b)).Reachable u v ↔
      (E u).2.1 = (E v).2.1 := by
    refine reachable_iff (g := coord ∘ Subtype.val) (d := fun v => (E v).2.2)
      (coord_inj.comp Subtype.val_injective) (fun u v h => hr _ (hE u) _ (hE v) ?_) fun v => ?_
    · rw [hEc, hEc]
      exact near_coord.mpr h
    · refine (hd _ (hE v)).imp (·.trans (hEc v)) fun ⟨f, hf, h, hlt⟩ => ?_
      obtain ⟨u, rfl⟩ := surj f hf
      rw [hEc, hEc] at h
      exact ⟨u, near_coord.mp h, hlt⟩
  have he : coord '' extending i (black i b) p =
      ((touching b (coord p)).map Prod.fst).toFinset := by
    ext q
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map, touching, List.mem_filter,
      List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨c, ⟨hc, r, hr, hrB, h⟩, rfl⟩
      exact ⟨_, ⟨hE ⟨c, hc⟩, _, hE ⟨r, hrB⟩, by rw [hEc]; exact near_coord.mpr hr, hreach.mp h⟩,
        hEc _⟩
    · rintro ⟨e, ⟨he, f, hf, h, hef⟩, rfl⟩
      obtain ⟨c, rfl⟩ := surj e he
      obtain ⟨r, rfl⟩ := surj f hf
      rw [hEc] at h
      exact ⟨c, ⟨c.2, r, near_coord.mp h, r.2, hreach.mpr hef⟩, (hEc c).symm⟩
  rw [← Set.ncard_image_of_injective _ coord_inj, he, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup ?_, List.length_map]
  exact hn.sublist (List.filter_sublist.map _)

/-! ### Soundness and completeness -/

private theorem sound {i : KurottoInstance} {b : Certificate} (h : Check i b) :
    WellFormed i ∧ KurottoFeasible i := by
  obtain ⟨hw, hb, hc, hn⟩ := h
  refine ⟨hw, black i b, fun p hp => ?_, fun p h₁ h₂ => ?_⟩
  · obtain ⟨e, he, hep⟩ := List.mem_map.mp hp
    have h := (hc e he).2.2
    rwa [hep] at h
  · exact (touching_length hb hc p).symm.trans
      (hn _ (List.mem_range.mpr p.1.isLt) _ (List.mem_range.mpr p.2.isLt) h₁ h₂)

private theorem area_le {i : KurottoInstance} (hw : WellFormed i) :
    rows i * cols i ≤ (bitEncode i).length := by
  have he : i.map List.length = i.map fun _ => cols i := List.map_congr_left hw.2.2.1
  have h := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h)
    (bitDecode_bitEncode i)
  rwa [he, List.map_const', List.sum_replicate_nat] at h

-- A feasible well-formed instance has an accepted certificate of the stated encoded length.
private theorem complete {i : KurottoInstance} (hw : WellFormed i) (hf : KurottoFeasible i) :
    ∃ b, Check i b ∧ (bitEncode b).length ≤
      (bitEncode i).length * (26 * (bitEncode i).length + 13) := by
  classical
  obtain ⟨B, hs, hn⟩ := hf
  let H := (grid (rows i) (cols i)).induce B
  let R (v : B) : B := (H.connectedComponentMk v).out
  have hR (v : B) : H.Reachable v (R v) :=
    (SimpleGraph.ConnectedComponent.exact (H.connectedComponentMk v).out_eq).symm
  let b : Certificate :=
    (Finset.univ : Finset B).toList.map fun v => (coord v.1, coord (R v).1, H.dist v (R v))
  have hB : black i b = B := by
    ext c
    simp only [black, b, Set.mem_ofPred_eq, List.map_map, List.mem_map, Function.comp_apply,
      Finset.mem_toList, Finset.mem_univ, true_and, coord_inj.eq_iff, Subtype.exists, exists_prop,
      exists_eq_right]
  have hb : Rooted b := by
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_map]
      exact (Finset.nodup_toList _).map (coord_inj.comp Subtype.val_injective)
    · simp only [b, List.forall_mem_map]
      intro u _ v _ h
      have h : H.Adj u v := near_coord.mp h
      simp only [R, SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h]
    · simp only [b, List.forall_mem_map]
      intro v _
      refine (exists_closer (hR v)).imp (congrArg fun u : B => coord u.1) fun ⟨u, h, hlt⟩ => ?_
      refine ⟨_, List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ u)),
        near_coord.mpr h, ?_⟩
      simpa only [R, SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h] using hlt
  have hc : White i b := by
    simp only [White, b, List.forall_mem_map]
    exact fun v _ => ⟨v.1.1.isLt, v.1.2.isLt, hs v.1 v.2⟩
  refine ⟨b, ⟨hw, hb, hc, fun r hr c hc' h₁ h₂ => ?_⟩, ?_⟩
  · have h := hn (⟨r, List.mem_range.mp hr⟩, ⟨c, List.mem_range.mp hc'⟩) h₁ h₂
    rw [← hB] at h
    exact (touching_length hb hc _).trans h
  · have ha := area_le hw
    have hrow : rows i ≤ rows i * cols i := Nat.le_mul_of_pos_right _ hw.2.1
    have hcol : cols i ≤ rows i * cols i := Nat.le_mul_of_pos_left _ hw.1
    have hcard : Fintype.card B ≤ rows i * cols i :=
      (set_fintype_card_le_univ B).trans_eq (by simp only [Fintype.card_prod, Fintype.card_fin])
    have hsize (c : Cell i) :
        4 * (coord c).1.size + 2 * (coord c).2.size ≤ 6 * (bitEncode i).length := by
      have := size_le_self c.1.val
      have := size_le_self c.2.val
      simp only [coord]
      omega
    refine (length_bitEncode_list_le (m := 13 * (bitEncode i).length + 6) ?_).trans
      (Nat.mul_le_mul ?_ (by omega))
    · simp only [b, List.forall_mem_map]
      intro v _
      obtain ⟨p, hp, hd⟩ := (hR v).exists_path_of_dist
      have := hp.length_lt
      have := size_le_self (H.dist v (R v))
      have := hsize v.1
      have := hsize (R v).1
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    · rw [List.length_map, Finset.length_toList]
      exact hcard.trans ha

/-- **KUROTTO belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem kurotto_mem_NP : kurottoDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw (α := KurottoInstance) (β := Certificate)
    (polyCanonical_list (polyCanonical_list
      (polyCanonical_prod polyCanonical_bool (polyCanonical_prod polyCanonical_bool cn))))
    (polyDecodable_list (polyDecodable_list
      (polyDecodable_prod polyDecodable_bool (polyDecodable_prod polyDecodable_bool dn))))
    (polyCanonical_list (polyCanonical_prod cp (polyCanonical_prod cp cn)))
    (polyDecodable_list (polyDecodable_prod dp (polyDecodable_prod dp dn)))
    (P := fun i => WellFormed i ∧ KurottoFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.X * (26 * Polynomial.X + 13)) fun i h => ?_
  · cases h : bitDecode (α := KurottoInstance) x <;> simp [kurottoDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.Kurotto
