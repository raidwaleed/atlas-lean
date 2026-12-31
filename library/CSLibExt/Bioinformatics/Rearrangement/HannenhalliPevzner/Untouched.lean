/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.CompFam
public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Reversal

/-!
# Components untouched by a reversal

A reversal of the entries `i..j` reflects the positions `2i+1..2j+2`. A gray edge *crosses* the
reflected interval when exactly one of its ends lies in it. A component with no crossing gray edge
is *untouched*: it is again a component after the reversal, with the same orientation, with the
reflected positions, and the separation among untouched components is the same (`sep_srev_iff`).
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

open Cslib.Bioinformatics.Rearrangement.SortingByReversals
open WantedExt.Biology.ComputationalBiology.HannenhalliPevznerWanted

variable {n : ℕ} {π : List ℤ}

/-- The gray edge `t` crosses the interval reflected by the reversal of the entries `i..j`. -/
def Crs (n : ℕ) (π : List ℤ) (i j t : ℕ) : Prop :=
  Cr (2 * i + 1) (2 * j + 2) (ep0 n π t) (ep1 n π t)

theorem inn_rv {a b p : ℕ} : rv a b p ∈ Set.Icc a b ↔ p ∈ Set.Icc a b := by
  unfold rv
  simp only [Set.mem_Icc]; split_ifs <;> omega

theorem cr_rv {a b p q : ℕ} : Cr a b (rv a b p) (rv a b q) ↔ Cr a b p q := by
  unfold Cr; rw [inn_rv, inn_rv]

theorem crs_srev {h : SValid n π} {i j : ℕ} (hij : i ≤ j) (hj : j < n) {t : ℕ} (ht : t ≤ n) :
    Crs n (srevBlock π i j) i j t ↔ Crs n π i j t := by
  unfold Crs
  rw [ep0_srev h i j hij hj ht, ep1_srev h i j hij hj ht, cr_rv]

/-- For two relations that differ only on pairs of crossing elements, if a component of one has no
crossing element, it is a component of the other. -/
theorem rtg_congr {α : Type*} (Q Q' : α → α → Prop) (c : α → Prop)
    (hQ : ∀ s t, s ≠ t → (Q' s t ↔ (Q s t ↔ ¬ (c s ∧ c t))))
    (hirr : ∀ s, ¬ Q s s) (hirr' : ∀ s, ¬ Q' s s) {t : α}
    (hnc : ∀ s, Relation.ReflTransGen Q t s → ¬ c s) (s : α) :
    Relation.ReflTransGen Q' t s ↔ Relation.ReflTransGen Q t s := by
  constructor
  · intro hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail s' s'' hs hs'' ih =>
      have hne : s' ≠ s'' := fun e => hirr' s' (e ▸ hs'')
      have h3 : ¬ (c s' ∧ c s'') := fun hc => hnc s' ih hc.1
      exact ih.tail (((hQ s' s'' hne).mp hs'').mpr h3)
  · intro hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail s' s'' hs hs'' ih =>
      have hne : s' ≠ s'' := fun e => hirr s' (e ▸ hs'')
      have h3 : ¬ (c s' ∧ c s'') := fun hc => hnc s' hs hc.1
      exact ih.tail ((hQ s' s'' hne).mpr ⟨fun _ => h3, fun _ => hs''⟩)

theorem overlap_irrefl (h : SValid n π) (s : Fin (n + 1)) : ¬ Overlap n π s s := by
  rw [overlap_iff h]
  intro hc
  unfold Ovl at hc
  simp only [Set.uIoo_eq_union, Set.mem_union, Set.mem_Ioo] at hc
  omega

private theorem points_eq_endpoints (K : Finset (Fin (n + 1))) :
    points n π K = K.biUnion fun s => {ep0 n π s, ep1 n π s} := by
  refine Finset.biUnion_congr rfl fun s _ => ?_
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, left_eq, right_eq]
  omega

theorem mem_points_iff (K : Finset (Fin (n + 1))) (x : ℕ) :
    x ∈ points n π K ↔ ∃ s ∈ K, x = ep0 n π s ∨ x = ep1 n π s := by
  simp only [points_eq_endpoints, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]

section Rev

variable (h : SValid n π) {i j : ℕ} (hij : i ≤ j) (hj : j < n)
include h hij hj

theorem valid_srev : SValid n (srevBlock π i j) :=
  srevBlock_valid n π i j h hij (by rw [SValid_length n π h]; exact hj)

/-- A component with no crossing gray edge is still a component after the reversal. -/
theorem component_srev (t : Fin (n + 1))
    (hu : ∀ s ∈ component n π t, ¬ Crs n π i j s) :
    component n (srevBlock π i j) t = component n π t := by
  ext s
  rw [mem_component, mem_component]
  exact rtg_congr _ _ (fun s : Fin (n + 1) => Crs n π i j s) (overlap_srev_iff h i j hij hj)
    (overlap_irrefl h) (overlap_irrefl (valid_srev h hij hj))
    (fun u hs => hu u (mem_component.mpr hs)) s

private theorem points_srev (K : Finset (Fin (n + 1))) :
    points n (srevBlock π i j) K = (points n π K).image (rv (2 * i + 1) (2 * j + 2)) := by
  rw [points_eq_endpoints, points_eq_endpoints, Finset.biUnion_image]
  refine Finset.biUnion_congr rfl fun s _ => ?_
  have hs := Nat.lt_succ_iff.mp s.2
  rw [ep0_srev h i j hij hj hs, ep1_srev h i j hij hj hs,
    Finset.image_insert, Finset.image_singleton]

/-- The reversal reflects the positions of a component. -/
theorem mem_points_srev (K : Finset (Fin (n + 1))) (x : ℕ) :
    x ∈ points n (srevBlock π i j) K ↔
      ∃ y ∈ points n π K, x = rv (2 * i + 1) (2 * j + 2) y := by
  rw [points_srev h hij hj, Finset.mem_image]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

/-- A gray edge that does not cross the reflected interval keeps its triviality. -/
theorem isNontrivial_srev_iff (t : Fin (n + 1)) (hnc : ¬ Crs n π i j t) :
    IsNontrivial n (srevBlock π i j) t ↔ IsNontrivial n π t := by
  have ht := Nat.lt_succ_iff.mp t.2
  unfold IsNontrivial
  rw [left_eq, right_eq, left_eq, right_eq, ep0_srev h i j hij hj ht, ep1_srev h i j hij hj ht]
  unfold Crs Cr at hnc
  simp only [Set.mem_Icc] at hnc
  unfold rv
  simp only [Nat.even_iff]
  split_ifs <;> omega

/-- A gray edge that does not cross the reflected interval keeps its orientation. -/
theorem isOriented_srev_of_not_crs (t : Fin (n + 1)) (hnc : ¬ Crs n π i j t) :
    IsOriented n (srevBlock π i j) t ↔ IsOriented n π t := by
  rw [isOriented_srev_iff h i j hij hj]
  have : ¬ Cr (2 * i + 1) (2 * j + 2) (ep0 n π t) (ep1 n π t) := hnc
  tauto

/-- The converse of `component_srev`: a component of the reversed permutation with no crossing gray
edge is a component of the original permutation. -/
theorem component_srev' (t : Fin (n + 1))
    (hu : ∀ s ∈ component n (srevBlock π i j) t, ¬ Crs n π i j s) :
    component n π t = component n (srevBlock π i j) t := by
  ext s
  rw [mem_component, mem_component]
  refine rtg_congr _ _ (fun s : Fin (n + 1) => Crs n π i j s) ?_
    (overlap_irrefl (valid_srev h hij hj)) (overlap_irrefl h)
    (fun u hs => hu u (mem_component.mpr hs)) s
  intro u v huv
  rw [overlap_srev_iff h i j hij hj u v huv]
  unfold Crs
  tauto

omit h hij hj in
theorem mem_unoriented {K : Finset (Fin (n + 1))} :
    K ∈ unorientedComponents n π ↔
      ∃ t, IsNontrivial n π t ∧ (∀ s ∈ component n π t, ¬ IsOriented n π s) ∧
        component n π t = K := by
  simp only [unorientedComponents, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, and_assoc]

/-- An unoriented component with no crossing gray edge is an unoriented component after the
reversal, and conversely. -/
theorem untouched_mem_iff {K : Finset (Fin (n + 1))} (hK : ∀ s ∈ K, ¬ Crs n π i j s) :
    K ∈ unorientedComponents n π ↔ K ∈ unorientedComponents n (srevBlock π i j) := by
  have hv := valid_srev h hij hj
  rw [mem_unoriented, mem_unoriented]
  constructor
  · rintro ⟨t, h1, h2, rfl⟩
    have hc := component_srev h hij hj t hK
    refine ⟨t, (isNontrivial_srev_iff h hij hj t (hK t (mem_self_component h t))).mpr h1, ?_, hc⟩
    intro s hs
    rw [hc] at hs
    exact fun ho => h2 s hs ((isOriented_srev_of_not_crs h hij hj s (hK s hs)).mp ho)
  · rintro ⟨t, h1, h2, rfl⟩
    have hc := component_srev' h hij hj t hK
    refine ⟨t, (isNontrivial_srev_iff h hij hj t (hK t (mem_self_component hv t))).mp h1, ?_, hc⟩
    intro s hs
    rw [hc] at hs
    exact fun ho => h2 s hs ((isOriented_srev_of_not_crs h hij hj s (hK s hs)).mpr ho)

end Rev

theorem chdF_mem_component (h : SValid n π) {t : Fin (n + 1)} {x : ℕ} (hx : x < 2 * n + 2)
    (hc : Conn (2 * n + 2) (gray n π) (ep0 n π t) x) : chdF n π x ∈ component n π t := by
  rw [mem_component_iff h]
  rcases pos_eq_ep h hx with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have : ep0 n π (chdF n π x) = x := by rw [chdF_val h hx]; exact e1.symm
    rw [this]; exact hc
  · have : ep0 n π (chdF n π x) = gray n π x := by rw [chdF_val h hx]; exact e2.symm
    rw [this]; exact Conn.partner' (matching_gray h) hx hc

/-- An untouched component lies entirely inside or entirely outside the reflected interval. -/
theorem inn_const_of_untouched (h : SValid n π) (i j : ℕ) {t : Fin (n + 1)}
    (hu : ∀ s ∈ component n π t, ¬ Crs n π i j s) :
    (∀ x ∈ points n π (component n π t), x ∈ Set.Icc (2 * i + 1) (2 * j + 2)) ∨
      (∀ x ∈ points n π (component n π t), x ∉ Set.Icc (2 * i + 1) (2 * j + 2)) := by
  have hG := matching_gray h
  have hq : ep0 n π t < 2 * n + 2 := ep0_lt h (by omega)
  have hstep : ∀ r s, Conn (2 * n + 2) (gray n π) (ep0 n π t) r → Adj (2 * n + 2) (gray n π) r s →
      (r ∈ Set.Icc (2 * i + 1) (2 * j + 2) ↔ s ∈ Set.Icc (2 * i + 1) (2 * j + 2)) := by
    intro r s hr hs
    obtain ⟨hrN, hsN, hs'⟩ := hs
    have c1 := chdF_mem_component h hrN hr
    have n1 := hu _ c1
    unfold Crs Cr at n1
    rw [chdF_val h hrN] at n1
    rcases hs' with rfl | hov
    · rcases pos_eq_ep h hrN with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2] <;>
        simp only [Set.mem_Icc] at n1 ⊢ <;> omega
    · have hs𝒰 : Conn (2 * n + 2) (gray n π) (ep0 n π t) s := hr.tail ⟨hrN, hsN, Or.inr hov⟩
      have c2 := chdF_mem_component h hsN hs𝒰
      have n2 := hu _ c2
      unfold Crs Cr at n2
      rw [chdF_val h hsN] at n2
      have hO := (covl_iff_overlap h hrN hsN).mp hov
      unfold Overlap at hO
      obtain ⟨-, -, hI⟩ := hO
      rw [left_eq, right_eq, left_eq, right_eq] at hI
      simp only [chdF_val h hrN, chdF_val h hsN] at hI
      have p1 := pos_eq_ep h hrN
      have p2 := pos_eq_ep h hsN
      simp only [Set.mem_Icc] at *
      omega
  have hconst (x : ℕ) hx :=
    const_of_conn (· ∈ Set.Icc (2 * i + 1) (2 * j + 2)) hstep
      ((mem_points_component_iff h t x).mp hx).2
  by_cases hqi : ep0 n π t ∈ Set.Icc (2 * i + 1) (2 * j + 2)
  · exact Or.inl fun x hx => (hconst x hx).mpr hqi
  · exact Or.inr fun x hx hxi => hqi ((hconst x hx).mp hxi)

theorem qq_iff_ovl {x y u1 u2 : ℕ} (h1 : x ≠ u1) (h2 : x ≠ u2) (h3 : y ≠ u1) (h4 : y ≠ u2) :
    ((u1 ∈ Set.uIoo x y ∧ Out x y u2) ∨ (u2 ∈ Set.uIoo x y ∧ Out x y u1)) ↔ Ovl x y u1 u2 := by
  unfold Out Ovl
  simp only [Set.uIoo_eq_union, Set.mem_union, Set.mem_Ioo]
  omega

/-- **Reflection preserves the separation of two positions by two positions on the same side of
the reflected interval.** -/
theorem q2_rv {a b x y u1 u2 : ℕ} (hab : a ≤ b) (h1 : x ≠ u1) (h2 : x ≠ u2) (h3 : y ≠ u1)
    (h4 : y ≠ u2) (hu : u1 ∈ Set.Icc a b ↔ u2 ∈ Set.Icc a b) :
    ((u1 ∈ Set.uIoo x y ∧ Out x y u2) ∨ (u2 ∈ Set.uIoo x y ∧ Out x y u1)) ↔
      ((rv a b u1 ∈ Set.uIoo (rv a b x) (rv a b y) ∧ Out (rv a b x) (rv a b y) (rv a b u2)) ∨
        (rv a b u2 ∈ Set.uIoo (rv a b x) (rv a b y) ∧ Out (rv a b x) (rv a b y) (rv a b u1))) := by
  have inj := rv_injective a b
  rw [qq_iff_ovl h1 h2 h3 h4, qq_iff_ovl (fun e => h1 (inj e)) (fun e => h2 (inj e))
    (fun e => h3 (inj e)) (fun e => h4 (inj e)), ovl_rv a b x y u1 u2 hab h1 h2 h3 h4]
  have h6 : ¬ Cr a b u1 u2 := fun hc => hc hu
  have h5 : ¬ (Cr a b x y ∧ Cr a b u1 u2) := fun hc => h6 hc.2
  exact ⟨fun hA => ⟨fun _ => h5, fun _ => hA⟩, fun hAP => hAP.mpr h5⟩

-- Reflection may swap the two arcs, so allow the witnesses in either order.
private theorem not_sg_iff_pair (U : Finset ℕ) (x y : ℕ) :
    ¬ Sg U x y ↔ ∃ u ∈ U, ∃ v ∈ U,
      (u ∈ Set.uIoo x y ∧ Out x y v) ∨ (v ∈ Set.uIoo x y ∧ Out x y u) := by
  rw [not_sg_iff]
  constructor
  · rintro ⟨⟨u, hu, hi⟩, ⟨v, hv, ho⟩⟩
    exact ⟨u, hu, v, hv, Or.inl ⟨hi, ho⟩⟩
  · rintro ⟨u, hu, v, hv, ⟨hi, ho⟩ | ⟨hi, ho⟩⟩
    · exact ⟨⟨u, hu, hi⟩, ⟨v, hv, ho⟩⟩
    · exact ⟨⟨v, hv, hi⟩, ⟨u, hu, ho⟩⟩

/-- Two positions outside `U` are separated by `U` exactly when their reflections are separated by
the reflection of `U`, when `U` lies entirely inside or entirely outside the reflected interval. -/
theorem not_sg_rv {a b : ℕ} {U : Finset ℕ} {x y : ℕ} (hab : a ≤ b) (hx : x ∉ U) (hy : y ∉ U)
    (hU : (∀ u ∈ U, u ∈ Set.Icc a b) ∨ (∀ u ∈ U, u ∉ Set.Icc a b)) :
    ¬ Sg (U.image (rv a b)) (rv a b x) (rv a b y) ↔ ¬ Sg U x y := by
  simp only [not_sg_iff_pair, Finset.exists_mem_image]
  refine exists_congr fun u => and_congr_right fun hu =>
    exists_congr fun v => and_congr_right fun hv => ?_
  have hs : u ∈ Set.Icc a b ↔ v ∈ Set.Icc a b := by
    rcases hU with h | h <;> simp [h u hu, h v hv]
  exact (q2_rv hab (ne_of_mem_of_not_mem hu hx).symm (ne_of_mem_of_not_mem hv hx).symm
    (ne_of_mem_of_not_mem hu hy).symm (ne_of_mem_of_not_mem hv hy).symm hs).symm

section Sep

variable (h : SValid n π) {i j : ℕ} (hij : i ≤ j) (hj : j < n)
include h hij hj

/-- **Separation among components is unchanged by a reversal when the separating component is
untouched.** -/
theorem sep_srev_iff {U V W : Finset (Fin (n + 1))} (hU : U ∈ compFam n π)
    (hV : V ∈ compFam n π) (hW : W ∈ compFam n π) (hu : ∀ s ∈ U, ¬ Crs n π i j s) :
    Sep (points n (srevBlock π i j)) U V W ↔ Sep (points n π) U V W := by
  have hN := ncFam_compFam h
  have hab : 2 * i + 1 ≤ 2 * j + 2 := by omega
  simp only [Sep, points_srev h hij hj, Finset.exists_mem_image]
  refine and_congr_right fun hUV => and_congr_right fun hUW =>
    exists_congr fun x => and_congr_right fun hx =>
    exists_congr fun y => and_congr_right fun hy => ?_
  refine not_sg_rv hab (mem_not_mem hN hU hV hUV hx) (mem_not_mem hN hU hW hUW hy) ?_
  obtain ⟨t, rfl⟩ := mem_compFam.mp hU
  exact inn_const_of_untouched h i j hu

end Sep

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
