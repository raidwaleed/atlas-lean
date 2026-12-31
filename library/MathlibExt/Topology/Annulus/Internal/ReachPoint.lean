/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.ReachPointStep
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
/-!
# Isometries over a point are reachable

Every isometry of hyperbolic modules with finite bases is reachable: the Euclidean algorithm moves
the images of the basis vectors of the first part to basis vectors, one at a time.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

variable {X : Type} [PseudoMetricSpace X] {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {A : Geo X M} {B : Geo X N} {ε : ℤ}
  [Fintype B.ι] [DecidableEq B.ι]

/-- The map that multiplies the coordinate `j` by `s` and adds `c k` times the old coordinate `j` to
every coordinate `k ∈ R`. Below, `s` is a sign and `j ∉ R`. -/
private noncomputable def finalMap (B : Geo X N) (j : B.ι) (R : Finset B.ι) (s : ℤ) (c : B.ι → ℤ) :
    N →ₗ[ℤ] N :=
  LinearMap.id + (s - 1) • B.unit j j + ∑ b ∈ R, c b • B.unit j b

omit [Fintype B.ι] in
private theorem repr_finalMap {j : B.ι} {R : Finset B.ι} (s : ℤ) (c : B.ι → ℤ) (v : N) (k : B.ι) :
    B.basis.repr (finalMap B j R s c v) k = B.basis.repr v k +
    (if k = j then (s - 1) * B.basis.repr v j else 0) +
      (if k ∈ R then c k * B.basis.repr v j else 0) := by
  simp only [finalMap, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, map_add, map_sum, map_zsmul, Finsupp.add_apply, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Geo.repr_unit, smul_eq_mul,
    mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]

omit [Fintype B.ι] [DecidableEq B.ι] in
private theorem finalMap_finalMap {j : B.ι} {R : Finset B.ι} (hj : j ∉ R) {s : ℤ} (hs : s * s = 1)
    (c : B.ι → ℤ) (v : N) :
    finalMap B j R s c (finalMap B j R s (fun b => -s * c b) v) = v := by
  classical
  refine B.basis.ext_elem fun k => ?_
  simp only [repr_finalMap, ↓reduceIte, ite_eq_right hj, add_zero]
  by_cases hkj : k = j
  · subst hkj
    simp only [↓reduceIte, ite_eq_right hj, add_zero]
    linear_combination (B.basis.repr v k) * hs
  · simp only [hkj, ↓reduceIte, add_zero]
    split_ifs <;> ring

omit [Fintype B.ι] [DecidableEq B.ι] in
private theorem finalMap_basis {j k : B.ι} {R : Finset B.ι} (s : ℤ) (c : B.ι → ℤ)
    (hk : k ≠ j) :
    finalMap B j R s c (B.basis k) = B.basis k := by
  classical
  refine B.basis.ext_elem fun k' => ?_
  rw [repr_finalMap]
  simp [Basis.repr_self, Finsupp.single_apply, Ne.symm hk]

variable {W : HIso (-ε) A B} {S : Finset A.ι} {σ : A.ι → B.ι} {a : A.ι}

-- The descent.
private theorem Good.exists_done (hε : ε * ε = 1) (ha : a ∉ S) : ∀ W : HIso (-ε) A B, Good W S σ →
    ∃ W' : HIso (-ε) A B, Good W' S σ ∧ EDone W' a (restCoords S σ) ∧ (Reach W' → Reach W) := by
  suffices H : ∀ m, ∀ W : HIso (-ε) A B, emeas W a (restCoords S σ) = m → Good W S σ →
      ∃ W' : HIso (-ε) A B, Good W' S σ ∧ EDone W' a (restCoords S σ) ∧ (Reach W' → Reach W) from
    fun W hW => H _ W rfl hW
  intro m
  induction m using wellFounded_lex4.induction with
  | _ m ih => ?_
  intro W hm hW
  by_cases hd : EDone W a (restCoords S σ)
  · exact ⟨W, hW, hd, id⟩
  · obtain ⟨G, hG, hR, hlt⟩ := hW.stepOK hε ha hd
    rw [hm] at hlt
    obtain ⟨W', h1, h2, h3⟩ := ih _ hlt (G.comp W) rfl (hW.comp G hG)
    exact ⟨W', h1, h2, fun h4 => hR (h3 h4)⟩

-- One more basis vector.
private theorem Good.extend [DecidableEq A.ι] (hε : ε * ε = 1) (h : Good W S σ) (ha : a ∉ S)
    (hd : EDone W a (restCoords S σ)) :
    ∃ (W' : HIso (-ε) A B) (j : B.ι), Good W' (insert a S) (Function.update σ a j) ∧
    (Reach W' → Reach W) := by
  classical
  obtain ⟨j, hj, hs, hP, hQ⟩ := hd
  set s := pco W a j with hsdef
  have hs1 : s * s = 1 := by rcases hs with h1 | h1 <;> rw [h1] <;> norm_num
  set R := S.image σ
  have hjR : j ∉ R := fun h1 => by
    obtain ⟨a', ha', h2⟩ := Finset.mem_image.1 h1
    exact ne_of_mem_restCoords hj ha' h2
  set c : B.ι → ℤ := fun b => -s * pco W a b
  set u := finalMap B j R s c
  set u' := finalMap B j R s (fun b => -s * c b)
  have hu1 : ∀ v, u (u' v) = v := fun v => finalMap_finalMap hjR hs1 c v
  have hu2 : ∀ v, u' (u v) = v := fun v => by
    have h1 := finalMap_finalMap (B := B) hjR hs1 (fun b => -s * c b) v
    have h2 : (fun b => -s * (-s * c b)) = c := funext fun b => by linear_combination (c b) * hs1
    rw [h2] at h1
    exact h1
  let G : HIso (-ε) B B := HIso.hmap (BHom.ofLin u) (BHom.ofLin u') hu1 hu2
  have hGf : ∀ x : N × N, G.f x = (u x.1, (BHom.ofLin (A := B) (B := B) u').star x.2) := fun x => by
    simp [G, HIso.hmap]
  have hfix : ∀ a' ∈ S, G.f (B.basis (σ a'), 0) = (B.basis (σ a'), 0) := fun a' ha' => by
    rw [hGf]
    simp only [BHom.map_zero]
    rw [finalMap_basis s c (ne_of_mem_restCoords hj ha')]
  -- the image of the new basis vector
  have hx2 : (W.f (A.basis a, 0)).2 = 0 := by
    refine B.basis.ext_elem fun k => ?_
    rw [map_zero, Finsupp.zero_apply]
    by_cases hk : k ∈ restCoords S σ
    · exact hQ k hk
    · simp only [restCoords, Finset.mem_filter, Finset.mem_univ, true_and, not_not,
        Finset.mem_image] at hk
      obtain ⟨a', ha', rfl⟩ := hk
      exact h.snd_eq_zero hε ha'
  have hx1 : u (W.f (A.basis a, 0)).1 = B.basis j := by
    refine B.basis.ext_elem fun k => ?_
    rw [repr_finalMap]
    change pco W a k + (if k = j then (s - 1) * pco W a j else 0) +
      (if k ∈ R then c k * pco W a j else 0) = _
    rw [Basis.repr_self, Finsupp.single_apply]
    by_cases hkj : k = j
    · subst hkj
      rw [ite_eq_left rfl, ite_eq_right hjR, ite_eq_left rfl]
      linear_combination hs1
    · rw [ite_eq_right hkj, ite_eq_right (Ne.symm hkj)]
      by_cases hkR : k ∈ R
      · rw [ite_eq_left hkR]
        simp only [c]
        linear_combination (-pco W a k) * hs1
      · rw [ite_eq_right hkR]
        have hk : k ∈ restCoords S σ := by
          simp only [restCoords, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hkR
        rw [hP k hk hkj]
        ring
  refine ⟨G.comp W, j, ⟨fun a₁ ha₁ a₂ ha₂ h12 => ?_, fun a' ha' => ?_⟩, fun h1 =>
    (reach_hmap_iff _ _ _ _).1 h1⟩
  · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha₁ ha₂
    rcases ha₁ with rfl | ha₁ <;> rcases ha₂ with rfl | ha₂
    · rfl
    · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact ha ha₂)] at h12
      exact absurd h12.symm (ne_of_mem_restCoords hj ha₂)
    · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact ha ha₁)] at h12
      exact absurd h12 (ne_of_mem_restCoords hj ha₁)
    · rw [Function.update_of_ne (by rintro rfl; exact ha ha₁), Function.update_of_ne
        (by rintro rfl; exact ha ha₂)] at h12
      exact h.inj ha₁ ha₂ h12
  · rcases Finset.mem_insert.1 ha' with rfl | ha₃
    · change G.f (W.f (A.basis a', 0)) = _
      rw [Function.update_self, hGf, hx1, hx2, BHom.map_zero]
    · change G.f (W.f (A.basis a', 0)) = _
      rw [Function.update_of_ne (by rintro rfl; exact ha ha₃), h.map a' ha₃, hfix a' ha₃]

omit [Fintype B.ι] [DecidableEq B.ι] in
-- With all basis vectors done, the isometry keeps the first lagrangian.
private theorem Good.reach_univ [Fintype A.ι] (hε : ε * ε = 1) (h : Good W Finset.univ σ) :
    Reach W := by
  have hf : ∀ v : M, (W.f (v, 0)).2 = 0 := fun v => by
    have h1 : ((v, 0) : M × M) = ∑ i, A.basis.repr v i • (A.basis i, (0 : M)) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        simp only [Prod.smul_fst]
        exact (A.basis.sum_repr v).symm
      · rw [Prod.snd_sum]
        simp
    rw [h1]
    change (W.f.toFun (∑ i, A.basis.repr v i • (A.basis i, (0 : M)))).2 = 0
    rw [map_sum, Prod.snd_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_zsmul]
    change (A.basis.repr v i • W.f (A.basis i, 0)).2 = 0
    rw [h.map i (Finset.mem_univ i)]
    simp
  have hg : ∀ w : N, (W.g (w, 0)).2 = 0 := fun w => by
    refine A.basis.ext_elem fun a => ?_
    have h1 := W.hb_g hε (w, 0) (A.basis a, 0)
    rw [h.map a (Finset.mem_univ a)] at h1
    simp only [hb, map_zero, LinearMap.zero_apply, mul_zero, sub_zero, Geo.dot_basis_right] at h1
    rw [h1, map_zero, Finsupp.zero_apply]
  exact ⟨N, _, B, 0, BHom.id B, realises_of_preserve W hf hg⟩

omit [Fintype B.ι] [DecidableEq B.ι] in
-- Isometries of hyperbolic modules over a point are reachable.
theorem reach_of_finite [Finite A.ι] [Finite B.ι] (hε : ε * ε = 1) (U : HIso (-ε) A B) :
    Reach U := by
  classical
  have := Fintype.ofFinite A.ι
  have := Fintype.ofFinite B.ι
  rcases isEmpty_or_nonempty A.ι with hA | ⟨⟨a₀⟩⟩
  · have hM : ∀ v : M, v = 0 := fun v => A.basis.ext_elem fun i => (IsEmpty.false i).elim
    refine ⟨N, _, B, 0, BHom.id B, realises_of_preserve U (fun v => ?_) fun w => hM _⟩
    rw [hM v]
    change (U.f.toFun 0).2 = 0
    rw [map_zero]
    rfl
  rcases isEmpty_or_nonempty B.ι with hB | ⟨⟨b₀⟩⟩
  · exfalso
    have hN : ∀ v : N, v = 0 := fun v => B.basis.ext_elem fun i => (IsEmpty.false i).elim
    have h1 := U.g_f (A.basis a₀, 0)
    have h2 : U.f (A.basis a₀, 0) = 0 := Prod.ext (hN _) (hN _)
    rw [h2] at h1
    change U.g.toFun 0 = _ at h1
    rw [map_zero] at h1
    exact A.basis.ne_zero a₀ (congrArg Prod.fst h1).symm
  suffices H : ∀ n, ∀ (W : HIso (-ε) A B) (S : Finset A.ι) (σ : A.ι → B.ι), Good W S σ →
      (Finset.univ \ S).card = n → Reach W from
    H _ U ∅ (fun _ => b₀) ⟨by simp, fun a ha => absurd ha (Finset.notMem_empty a)⟩ rfl
  intro n
  induction n with
  | zero =>
    intro W S σ hW hn
    have hS : S = Finset.univ := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hn
      exact Finset.eq_univ_of_forall fun a => hn (Finset.mem_univ a)
    subst hS
    exact hW.reach_univ hε
  | succ n ih =>
    intro W S σ hW hn
    obtain ⟨a, ha⟩ : ∃ a, a ∉ S := by
      by_contra! h1
      have : Finset.univ \ S = ∅ := Finset.sdiff_eq_empty_iff_subset.2 fun a _ => h1 a
      rw [this, Finset.card_empty] at hn
      exact Nat.succ_ne_zero n hn.symm
    obtain ⟨W', hW', hd, hR⟩ := Good.exists_done hε ha W hW
    obtain ⟨W'', j, hW'', hR'⟩ := hW'.extend hε ha hd
    refine hR (hR' (ih W'' _ _ hW'' ?_))
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_insert_of_notMem ha]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)] at hn
    have : S.card ≤ Finset.univ.card := Finset.card_le_univ S
    omega

end MathlibExt.Topology.Annulus.Internal
