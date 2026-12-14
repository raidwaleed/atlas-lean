/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Analytic.Binomial

/-!
# Exact counts of tree-child and normal networks with few reticulations

This module proves the exact exponential generating functions, explicit vertex-labelled and
leaf-labelled counts, and leaf-labelling symmetry theorems for binary phylogenetic tree-child
and normal networks with $k \in \{1, 2, 3\}$ reticulation vertices (Fuchs, Gittenberger, and
Mansouri, *Australasian Journal of Combinatorics* 81 (2021), 257–282; arXiv:2006.15784).
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open Digraph.SecondNeighborhood (outDegree outNeighborhood)

/-! ### Stage 1: Network structure, leaf-labelled counts, and label symmetries -/

section Stage1

private lemma inDegree_eq_card_filter {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) :
    inDegree G v = (Finset.univ.filter fun u => G.Adj u v).card := by
  unfold inDegree
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma outDegree_eq_card_filter {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) :
    outDegree G v = (Finset.univ.filter fun w => G.Adj v w).card := by
  unfold outDegree outNeighborhood
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext w
  simp

private lemma sum_inDegree_eq_sum_outDegree {V : Type*} [Fintype V] (G : Digraph V) :
    ∑ v : V, inDegree G v = ∑ v : V, outDegree G v := by
  classical
  simp_rw [inDegree_eq_card_filter, outDegree_eq_card_filter, Finset.card_filter]
  exact Finset.sum_comm

/-- **The number of vertices of a binary phylogenetic network** (Fuchs, Gittenberger and
Mansouri, Section 1). A finite network with $\ell$ leaves and $k$ reticulation vertices has
$2\ell + 2k - 1$ vertices.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1 (the degrees of the four kinds of vertex, which give this count). -/
theorem card_of_isNetwork {V : Type*} [Fintype V] {G : Digraph V} {r : V}
    (h : IsNetwork G r) :
    Fintype.card V + 1 = 2 * leafCount G + 2 * reticulationCount G := by
  classical
  obtain ⟨_, _, hr_in, hr_out, hdeg⟩ := h
  have hsum := sum_inDegree_eq_sum_outDegree G
  -- For every vertex `v`, `2 * 1[v is leaf] + 2 * 1[v is retic] + inDegree v = 1 + outDegree v`
  -- except at `r` where `0 + 0 + 0 = 1 + 2 - 3`... check:
  -- At `r`: `in = 0, out = 2, leaf = 0, ret = 0` -> `out - in + 2*leaf + 2*ret = 2`
  -- At leaf: `in = 1, out = 0, leaf = 1, ret = 0` -> `out - in + 2*leaf + 2*ret = 1`
  -- At tree: `in = 1, out = 2, leaf = 0, ret = 0` -> `out - in + 2*leaf + 2*ret = 1`
  -- At retic: `in = 2, out = 1, leaf = 0, ret = 1` -> `out - in + 2*leaf + 2*ret = 1`
  -- Sum over all `v`: `∑ out - ∑ in + 2*leafCount + 2*reticCount = card V + 1`!
  have hpt : ∀ v : V,
      outDegree G v + 2 * (if outDegree G v = 0 then 1 else 0) +
        2 * (if IsReticulation G v then 1 else 0) =
      inDegree G v + 1 + (if v = r then 1 else 0) := by
    intro v
    by_cases hv : v = r
    · subst hv
      simp [IsReticulation, hr_in, hr_out]
    · rcases hdeg v hv with ⟨hin, hout | hout⟩ | ⟨hin, hout⟩ <;>
        simp [IsReticulation, hv, hin, hout]
  have htot := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun v _ => hpt v
  have hleaf : (∑ v : V, if outDegree G v = 0 then 1 else 0) = leafCount G := by
    rw [← Finset.card_filter]; unfold leafCount
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hret : (∑ v : V, if IsReticulation G v then 1 else 0) = reticulationCount G := by
    rw [← Finset.card_filter]; unfold reticulationCount
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hr1 : (∑ v : V, if v = r then 1 else 0) = 1 := by simp
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one, hleaf, hret, hr1] at htot
  omega

/-- In a tree-child network, any graph automorphism fixing all leaves is the identity. -/
private lemma aut_eq_id_of_fix_leaves {V : Type*} [Finite V] {G : Digraph V} {r : V}
    (htc : IsTreeChild G r) (e : V ≃ V)
    (hadj : ∀ u v, G.Adj u v ↔ G.Adj (e u) (e v))
    (hleaves : ∀ v, outDegree G v = 0 → e v = v) :
    ∀ v, e v = v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hwf : WellFounded (fun w v => G.Adj v w) := by
    have hrev : ∀ u v, Relation.TransGen (fun a b => G.Adj b a) u v →
        Relation.TransGen G.Adj v u := by
      intro u v h
      induction h with
      | single h1 => exact Relation.TransGen.single h1
      | tail _ h1 ih => exact Relation.TransGen.head h1 ih
    have h1 : Digraph.IsAcyclic (⟨fun u v => G.Adj v u⟩ : Digraph V) :=
      fun v hv => htc.1.1 v (hrev v v hv)
    exact (Digraph.isAcyclic_iff_wellFounded (G := ⟨fun u v => G.Adj v u⟩)).mp h1
  intro v
  induction v using hwf.induction with
  | h v ih =>
    by_cases hout : outDegree G v = 0
    · exact hleaves v hout
    · obtain ⟨w, hvw, hw_nret⟩ := htc.2 v hout
      have hew : e w = w := ih w hvw
      have hevw : G.Adj (e v) w := by
        rw [← hew]
        exact (hadj v w).mp hvw
      have hwr : w ≠ r := by
        intro h
        subst h
        have hpos : 0 < inDegree G w := by
          rw [inDegree_eq_card_filter]
          exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩⟩
        have hrin : inDegree G w = 0 := htc.1.2.2.1
        omega
      have hin1 : inDegree G w = 1 := by
        rcases htc.1.2.2.2.2 w hwr with ⟨hin, _⟩ | ⟨hin, _⟩
        · exact hin
        · exact absurd hin hw_nret
      rw [inDegree_eq_card_filter] at hin1
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hin1
      have hv_mem : v ∈ Finset.univ.filter (fun x => G.Adj x w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩
      have hev_mem : e v ∈ Finset.univ.filter (fun x => G.Adj x w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hevw⟩
      rw [hu, Finset.mem_singleton] at hv_mem hev_mem
      exact hev_mem.trans hv_mem.symm

/-- `LeafLabelledIso` is an equivalence relation on `LeafLabelled m ℓ`. -/
private lemma leafLabelledIso_equivalence (m ℓ : ℕ) :
    Equivalence (@LeafLabelledIso m ℓ) where
  refl p := ⟨Equiv.refl _, rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩
  symm := fun ⟨e, hr, hl, ha⟩ =>
    ⟨e.symm, by rw [← hr, e.symm_apply_apply],
      fun i => by rw [← hl i, e.symm_apply_apply],
      fun u v => by
        have := ha (e.symm u) (e.symm v)
        simpa [e.apply_symm_apply] using this.symm⟩
  trans := fun ⟨e₁, hr₁, hl₁, ha₁⟩ ⟨e₂, hr₂, hl₂, ha₂⟩ =>
    ⟨e₁.trans e₂, by simp [hr₁, hr₂], fun i => by simp [hl₁, hl₂],
      fun u v => (ha₁ u v).trans (ha₂ (e₁ u) (e₁ v))⟩

private lemma finite_digraph (m : ℕ) : Finite (Digraph (Fin m)) :=
  Finite.of_injective (fun G : Digraph (Fin m) => G.Adj) fun G₁ G₂ h => by
    cases G₁; cases G₂; congr

private lemma finite_leafLabelled (m ℓ : ℕ) : Finite (LeafLabelled m ℓ) := by
  have : Finite (Digraph (Fin m)) := finite_digraph m
  unfold LeafLabelled
  infer_instance

/-- General double-counting relation between vertex-labelled and leaf-labelled counts for any
isomorphism-invariant subclass `P` of tree-child networks. -/
private lemma leafLabelledCount_eq_aux (P : ∀ {m : ℕ}, Digraph (Fin m) → Fin m → Prop)
    (hP_tc : ∀ {m} {G : Digraph (Fin m)} {r : Fin m}, P G r → IsTreeChild G r)
    (hP_iso : ∀ {m} {G₁ G₂ : Digraph (Fin m)} {r₁ r₂ : Fin m} (e : Fin m ≃ Fin m),
      e r₁ = r₂ → (∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v)) → P G₁ r₁ → P G₂ r₂)
    (k ℓ : ℕ) :
    let m := 2 * ℓ + 2 * k - 1
    (Nat.card (Quot fun p q : {x : LeafLabelled m ℓ //
        P x.val.1 x.val.2.1 ∧ reticulationCount x.val.1 = k} =>
        LeafLabelledIso p.val q.val) : ℚ) =
      (ℓ.factorial : ℚ) / (m.factorial : ℚ) *
        (Nat.card {p : Digraph (Fin m) × Fin m // P p.1 p.2 ∧ reticulationCount p.1 = k} : ℚ) := by
  classical
  intro m
  set X := {x : LeafLabelled m ℓ // P x.val.1 x.val.2.1 ∧ reticulationCount x.val.1 = k}
  set Y := {p : Digraph (Fin m) × Fin m // P p.1 p.2 ∧ reticulationCount p.1 = k}
  have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  suffices hnat : m.factorial *
      Nat.card (Quot fun p q : X => LeafLabelledIso p.val q.val) =
      ℓ.factorial * Nat.card Y by
    have hq : (m.factorial : ℚ) *
        (Nat.card (Quot fun p q : X => LeafLabelledIso p.val q.val) : ℚ) =
        (ℓ.factorial : ℚ) * (Nat.card Y : ℚ) := by exact_mod_cast hnat
    field_simp [hm_ne]
    linarith
  -- Step 1: `Nat.card X = ℓ! * Nat.card Y` by forgetting the leaf labelling `φ : Fin ℓ → Fin m`.
  have hX_eq_Y : Nat.card X = ℓ.factorial * Nat.card Y := by
    let π : X → Y := fun x => ⟨(x.val.val.1, x.val.val.2.1), x.2⟩
    have hfib : ∀ y : Y, Nat.card {x : X // π x = y} = ℓ.factorial := by
      intro y
      have hnet := (hP_tc y.2.1).1
      have hcard_m := card_of_isNetwork hnet
      rw [Fintype.card_fin, y.2.2] at hcard_m
      have hm_pos : 0 < m := Fin.pos y.1.2
      have hleaf : leafCount y.1.1 = ℓ := by omega
      have hleaf_card : Fintype.card {v : Fin m // outDegree y.1.1 v = 0} = ℓ := by
        rw [← Nat.card_eq_fintype_card]; exact hleaf
      let eqv : {x : X // π x = y} ≃ (Fin ℓ ≃ {v : Fin m // outDegree y.1.1 v = 0}) :=
        { toFun := fun ⟨⟨⟨⟨G, r, φ⟩, hinj, hsurj⟩, hP⟩, hπ⟩ =>
            have hG : G = y.1.1 := congr_arg (fun z : Y => z.1.1) hπ
            Equiv.ofBijective
              (fun i => ⟨φ i, by rw [← hG]; exact (hsurj (φ i)).mpr ⟨i, rfl⟩⟩)
              ⟨fun i j h => hinj (congr_arg Subtype.val h),
               fun ⟨v, hv⟩ => by
                 rw [← hG] at hv
                 obtain ⟨i, hi⟩ := (hsurj v).mp hv
                 exact ⟨i, Subtype.ext hi⟩⟩
          invFun := fun e =>
            ⟨⟨⟨(y.1.1, y.1.2, fun i => (e i).1),
              fun i j h => e.injective (Subtype.ext h),
              fun v => ⟨fun hv => ⟨e.symm ⟨v, hv⟩, by simp⟩,
                fun ⟨i, hi⟩ => hi ▸ (e i).2⟩⟩, y.2⟩, rfl⟩
          left_inv := fun ⟨⟨⟨⟨G, r, φ⟩, hinj, hsurj⟩, hP⟩, hπ⟩ => by
            cases y with | mk yv hy =>
            cases yv with | mk Gy ry =>
            have hG : G = Gy := congr_arg (fun z : Y => z.1.1) hπ
            have hr : r = ry := congr_arg (fun z : Y => z.1.2) hπ
            subst hG; subst hr
            rfl
          right_inv := fun e => by ext i; rfl }
      rw [Nat.card_congr eqv, Nat.card_eq_fintype_card,
        Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin ℓ))
          (Fintype.equivFinOfCardEq hleaf_card)),
        Fintype.card_perm, Fintype.card_fin]
    have : Finite (LeafLabelled m ℓ) := finite_leafLabelled m ℓ
    have : Finite (Digraph (Fin m)) := finite_digraph m
    have : Fintype X := Fintype.ofFinite X
    have : Fintype Y := Fintype.ofFinite Y
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hsum : (Finset.univ : Finset X).card =
        ∑ y : Y, (Finset.univ.filter fun x : X => π x = y).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    rw [← Finset.card_univ, hsum]
    have hfib' : ∀ y : Y, (Finset.univ.filter fun x : X => π x = y).card = ℓ.factorial := by
      intro y
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact hfib y
    simp_rw [hfib', Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  -- Step 2: `Nat.card X = m! * Nat.card (Quot LeafLabelledIso)` via free `Perm (Fin m)`-action.
  have hX_eq_Q : Nat.card X =
      m.factorial * Nat.card (Quot fun p q : X => LeafLabelledIso p.val q.val) := by
    let rel : X → X → Prop := fun p q => LeafLabelledIso p.val q.val
    have hrel_equiv : Equivalence rel :=
      { refl := fun p => (leafLabelledIso_equivalence m ℓ).refl p.val
        symm := fun h => (leafLabelledIso_equivalence m ℓ).symm h
        trans := fun h₁ h₂ => (leafLabelledIso_equivalence m ℓ).trans h₁ h₂ }
    have hquot_iff : ∀ p q : X, Quot.mk rel p = Quot.mk rel q ↔ rel p q := fun p q =>
      ⟨fun h => by
        have hlift := congr_arg
          (Quot.lift (fun y => rel p y) fun a b hab =>
            propext ⟨fun hpa => hrel_equiv.trans hpa hab,
              fun hpb => hrel_equiv.trans hpb (hrel_equiv.symm hab)⟩) h
        exact hlift.mp (hrel_equiv.refl p),
       fun h => Quot.sound h⟩
    have hfib : ∀ q : Quot rel, Nat.card {x : X // Quot.mk rel x = q} = m.factorial := by
      intro q
      induction q using Quot.ind with
      | _ x₀ =>
        -- Map `e : Perm (Fin m)` to the relabelled network `e • x₀`.
        let act : Equiv.Perm (Fin m) → {x : X // Quot.mk rel x = Quot.mk rel x₀} := fun e =>
          let G' : Digraph (Fin m) := ⟨fun u v => x₀.val.val.1.Adj (e.symm u) (e.symm v)⟩
          have hadj : ∀ u v, x₀.val.val.1.Adj u v ↔ G'.Adj (e u) (e v) := by
            intro u v; simp [G']
          have hout : ∀ v, outDegree G' (e v) = outDegree x₀.val.val.1 v := by
            intro v
            unfold outDegree outNeighborhood
            have hbi : Set.BijOn e (outNeighborhood x₀.val.val.1 v) (outNeighborhood G' (e v)) :=
              ⟨fun w hw => (hadj v w).mp hw, e.injective.injOn,
               fun w hw => ⟨e.symm w, (hadj v (e.symm w)).mpr (by simpa using hw),
                 e.apply_symm_apply w⟩⟩
            exact (Set.ncard_image_of_injective _ e.injective).symm.trans
              (congr_arg Set.ncard hbi.image_eq) |>.symm
          have hin : ∀ v, inDegree G' (e v) = inDegree x₀.val.val.1 v := by
            intro v
            unfold inDegree
            refine Nat.card_congr
              { toFun := fun ⟨u, hu⟩ => ⟨e.symm u, (hadj (e.symm u) v).mpr (by simpa using hu)⟩
                invFun := fun ⟨u, hu⟩ => ⟨e u, (hadj u v).mp hu⟩
                left_inv := fun ⟨u, _⟩ => Subtype.ext (e.apply_symm_apply u)
                right_inv := fun ⟨u, _⟩ => Subtype.ext (e.symm_apply_apply u) }
          have hret : reticulationCount G' = k := by
            rw [← x₀.2.2]
            unfold reticulationCount IsReticulation
            refine Nat.card_congr
              { toFun := fun ⟨v, hv⟩ => ⟨e.symm v, by
                  have h1 := hin (e.symm v)
                  rw [e.apply_symm_apply] at h1
                  exact h1.symm.trans hv⟩
                invFun := fun ⟨v, hv⟩ => ⟨e v, (hin v).trans hv⟩
                left_inv := fun ⟨v, _⟩ => Subtype.ext (e.apply_symm_apply v)
                right_inv := fun ⟨v, _⟩ => Subtype.ext (e.symm_apply_apply v) }
          let ll : LeafLabelled m ℓ :=
            ⟨(G', e x₀.val.val.2.1, e ∘ x₀.val.val.2.2),
              e.injective.comp x₀.val.2.1,
              fun v => by
                have h1 := hout (e.symm v)
                rw [e.apply_symm_apply] at h1
                rw [h1, x₀.val.2.2 (e.symm v)]
                constructor
                · rintro ⟨i, hi⟩; exact ⟨i, by simp [hi]⟩
                · rintro ⟨i, hi⟩; exact ⟨i, by simp [← hi]⟩⟩
          let x' : X := ⟨ll, hP_iso e rfl hadj x₀.2.1, hret⟩
          ⟨x', (hquot_iff x' x₀).mpr (hrel_equiv.symm ⟨e, rfl, fun _ => rfl, hadj⟩)⟩
        have hbij : Function.Bijective act := by
          constructor
          · intro e₁ e₂ heq
            have hval : (act e₁).val.val.val = (act e₂).val.val.val :=
              congr_arg (fun z => z.val.val.val) heq
            have hG : (act e₁).val.val.val.1 = (act e₂).val.val.val.1 := congr_arg Prod.fst hval
            have hφ : (act e₁).val.val.val.2.2 = (act e₂).val.val.val.2.2 :=
              congr_arg (fun z => z.2.2) hval
            -- `e₂⁻¹ ∘ e₁` is an automorphism of `x₀` fixing all leaves, hence `id`.
            let aut : Fin m ≃ Fin m := e₁.trans e₂.symm
            have haut_adj : ∀ u v, x₀.val.val.1.Adj u v ↔ x₀.val.val.1.Adj (aut u) (aut v) := by
              intro u v
              have h1 := congr_fun (congr_fun (congr_arg Digraph.Adj hG) (e₁ u)) (e₁ v)
              simpa [act, aut] using h1
            have haut_leaves : ∀ v, outDegree x₀.val.val.1 v = 0 → aut v = v := by
              intro v hv
              obtain ⟨i, rfl⟩ := (x₀.val.2.2 v).mp hv
              have hi := congr_fun hφ i
              dsimp [act] at hi
              simp [aut, hi]
            have hid := aut_eq_id_of_fix_leaves (hP_tc x₀.2.1) aut haut_adj haut_leaves
            ext v
            have hv : e₂.symm (e₁ v) = v := hid v
            exact congr_arg Fin.val (e₂.symm_apply_eq.mp hv)
          · rintro ⟨x, hx⟩
            obtain ⟨e, hr, hφ, hadj⟩ := hrel_equiv.symm ((hquot_iff x x₀).mp hx)
            refine ⟨e, Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
            refine Prod.ext ?_ (Prod.ext hr (funext hφ))
            ext u v
            have := hadj (e.symm u) (e.symm v)
            simpa [act, e.apply_symm_apply] using this
        rw [← Nat.card_congr (Equiv.ofBijective act hbij), Nat.card_eq_fintype_card,
          Fintype.card_perm, Fintype.card_fin]
    have : Finite (LeafLabelled m ℓ) := finite_leafLabelled m ℓ
    have : Fintype X := Fintype.ofFinite X
    have : Fintype (Quot rel) := Fintype.ofFinite (Quot rel)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hsum : (Finset.univ : Finset X).card =
        ∑ q : Quot rel, (Finset.univ.filter fun x : X => Quot.mk rel x = q).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    rw [← Finset.card_univ, hsum]
    have hfib' : ∀ q : Quot rel, (Finset.univ.filter fun x : X => Quot.mk rel x = q).card =
        m.factorial := by
      intro q
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact hfib q
    simp_rw [hfib', Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    congr 1
  omega

/-- **Leaf-labelled counts from vertex-labelled ones** (Fuchs, Gittenberger and Mansouri, the
displays after Eqs. (4) and (6)). A network with $\ell$ leaves and $k$ reticulation vertices has
$2\ell + 2k - 1$ vertices, and

$$\tilde T_{k,\ell} = \frac{\ell!}{(2\ell + 2k - 1)!}\,T_{k,\,2\ell + 2k - 1}, \qquad
\tilde N_{k,\ell} = \frac{\ell!}{(2\ell + 2k - 1)!}\,N_{k,\,2\ell + 2k - 1}.$$

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1, the displays following Eq. (4) and Eq. (6). -/
theorem leafLabelledCount_eq (k ℓ : ℕ) :
    (leafLabelledTreeChildCount k ℓ : ℚ) =
      (ℓ.factorial : ℚ) / ((2 * ℓ + 2 * k - 1).factorial : ℚ) *
        (vertexLabelledTreeChildCount k (2 * ℓ + 2 * k - 1) : ℚ) ∧
    (leafLabelledNormalCount k ℓ : ℚ) =
      (ℓ.factorial : ℚ) / ((2 * ℓ + 2 * k - 1).factorial : ℚ) *
        (vertexLabelledNormalCount k (2 * ℓ + 2 * k - 1) : ℚ) := by
  have hiso_net : ∀ {m} {G₁ G₂ : Digraph (Fin m)} {r₁ r₂ : Fin m} (e : Fin m ≃ Fin m),
      e r₁ = r₂ → (∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v)) → IsNetwork G₁ r₁ → IsNetwork G₂ r₂ := by
    intro m G₁ G₂ r₁ r₂ e hr hadj ⟨hacyc, hreach, hrin, hrout, hdeg⟩
    have hin : ∀ v, inDegree G₂ (e v) = inDegree G₁ v := fun v => by
      unfold inDegree
      exact Nat.card_congr
        { toFun := fun ⟨u, hu⟩ => ⟨e.symm u, (hadj (e.symm u) v).mpr (by simpa using hu)⟩
          invFun := fun ⟨u, hu⟩ => ⟨e u, (hadj u v).mp hu⟩
          left_inv := fun ⟨u, _⟩ => Subtype.ext (e.apply_symm_apply u)
          right_inv := fun ⟨u, _⟩ => Subtype.ext (e.symm_apply_apply u) }
    have hout : ∀ v, outDegree G₂ (e v) = outDegree G₁ v := fun v => by
      unfold outDegree outNeighborhood
      have hbi : Set.BijOn e (outNeighborhood G₁ v) (outNeighborhood G₂ (e v)) :=
        ⟨fun w hw => (hadj v w).mp hw, e.injective.injOn,
         fun w hw => ⟨e.symm w, (hadj v (e.symm w)).mpr (by simpa using hw),
           e.apply_symm_apply w⟩⟩
      exact (Set.ncard_image_of_injective _ e.injective).symm.trans
        (congr_arg Set.ncard hbi.image_eq) |>.symm
    have htrans : ∀ u v, Relation.TransGen G₂.Adj (e u) (e v) → Relation.TransGen G₁.Adj u v := by
      intro u v h
      have h' : ∀ x y, Relation.TransGen G₂.Adj x y →
          Relation.TransGen G₁.Adj (e.symm x) (e.symm y) := by
        intro x y hxy
        induction hxy with
        | single h1 =>
          exact Relation.TransGen.single ((hadj _ _).mpr (by simpa using h1))
        | tail _ h1 ih =>
          exact Relation.TransGen.tail ih ((hadj _ _).mpr (by simpa using h1))
      simpa using h' (e u) (e v) h
    have hrefl : ∀ u v, Relation.ReflTransGen G₁.Adj u v →
        Relation.ReflTransGen G₂.Adj (e u) (e v) := by
      intro u v h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ h1 ih => exact Relation.ReflTransGen.tail ih ((hadj _ _).mp h1)
    refine ⟨fun v hv => hacyc (e.symm v) (htrans _ _ (by simpa using hv)),
      fun v => hr ▸ (by simpa using hrefl r₁ (e.symm v) (hreach (e.symm v))),
      hr ▸ (hin r₁).trans hrin, hr ▸ (hout r₁).trans hrout, fun v hv => ?_⟩
    have hv' : e.symm v ≠ r₁ := fun h => hv (by rw [← hr, ← h, e.apply_symm_apply])
    have := hdeg (e.symm v) hv'
    rw [← hin (e.symm v), ← hout (e.symm v), e.apply_symm_apply] at this
    exact this
  have hiso_tc : ∀ {m} {G₁ G₂ : Digraph (Fin m)} {r₁ r₂ : Fin m} (e : Fin m ≃ Fin m),
      e r₁ = r₂ → (∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v)) →
      IsTreeChild G₁ r₁ → IsTreeChild G₂ r₂ := by
    intro m G₁ G₂ r₁ r₂ e hr hadj ⟨hnet, htc⟩
    refine ⟨hiso_net e hr hadj hnet, fun v hv => ?_⟩
    have hout : ∀ x, outDegree G₂ (e x) = outDegree G₁ x := fun x => by
      unfold outDegree outNeighborhood
      have hbi : Set.BijOn e (outNeighborhood G₁ x) (outNeighborhood G₂ (e x)) :=
        ⟨fun w hw => (hadj x w).mp hw, e.injective.injOn,
         fun w hw => ⟨e.symm w, (hadj x (e.symm w)).mpr (by simpa using hw),
           e.apply_symm_apply w⟩⟩
      exact (Set.ncard_image_of_injective _ e.injective).symm.trans
        (congr_arg Set.ncard hbi.image_eq) |>.symm
    have hin : ∀ x, inDegree G₂ (e x) = inDegree G₁ x := fun x => by
      unfold inDegree
      exact Nat.card_congr
        { toFun := fun ⟨u, hu⟩ => ⟨e.symm u, (hadj (e.symm u) x).mpr (by simpa using hu)⟩
          invFun := fun ⟨u, hu⟩ => ⟨e u, (hadj u x).mp hu⟩
          left_inv := fun ⟨u, _⟩ => Subtype.ext (e.apply_symm_apply u)
          right_inv := fun ⟨u, _⟩ => Subtype.ext (e.symm_apply_apply u) }
    have hv' : outDegree G₁ (e.symm v) ≠ 0 := by
      have := hout (e.symm v); rw [e.apply_symm_apply] at this; omega
    obtain ⟨w, hw, hwnret⟩ := htc (e.symm v) hv'
    refine ⟨e w, by simpa using (hadj (e.symm v) w).mp hw, ?_⟩
    unfold IsReticulation at hwnret ⊢
    rw [hin w]; exact hwnret
  have hiso_norm : ∀ {m} {G₁ G₂ : Digraph (Fin m)} {r₁ r₂ : Fin m} (e : Fin m ≃ Fin m),
      e r₁ = r₂ → (∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v)) →
      IsNormal G₁ r₁ → IsNormal G₂ r₂ := by
    intro m G₁ G₂ r₁ r₂ e hr hadj ⟨htc, hsc⟩
    refine ⟨hiso_tc e hr hadj htc, fun u v w huv huw htwv => ?_⟩
    have htrans : ∀ x y, Relation.TransGen G₂.Adj x y →
        Relation.TransGen G₁.Adj (e.symm x) (e.symm y) := by
      intro x y hxy
      induction hxy with
      | single h1 => exact Relation.TransGen.single ((hadj _ _).mpr (by simpa using h1))
      | tail _ h1 ih => exact Relation.TransGen.tail ih ((hadj _ _).mpr (by simpa using h1))
    exact hsc (e.symm u) (e.symm v) (e.symm w)
      ((hadj _ _).mpr (by simpa using huv))
      ((hadj _ _).mpr (by simpa using huw))
      (htrans w v htwv)
  exact ⟨leafLabelledCount_eq_aux (fun G r => IsTreeChild G r) (fun h => h) hiso_tc k ℓ,
    leafLabelledCount_eq_aux (fun G r => IsNormal G r) (fun h => h.1) hiso_norm k ℓ⟩

/-- Relabel the leaves of a `LeafLabelled m ℓ` by a permutation `π : Equiv.Perm (Fin ℓ)`. -/
private def relabelLeaf {m ℓ : ℕ} (p : LeafLabelled m ℓ) (π : Equiv.Perm (Fin ℓ)) :
    LeafLabelled m ℓ :=
  ⟨(p.val.1, p.val.2.1, p.val.2.2 ∘ π), p.2.1.comp π.injective,
    by simpa using fun v => (p.2.2 v).trans ⟨fun ⟨i, hi⟩ => ⟨π.symm i, by simpa using hi⟩,
      fun ⟨i, hi⟩ => ⟨π i, hi⟩⟩⟩

/-- Automorphism group of a rooted digraph `(G, r)` on `Fin m`. -/
private def rootedAutGroup {m : ℕ} (G : Digraph (Fin m)) (r : Fin m) :
    Subgroup (Equiv.Perm (Fin m)) where
  carrier := {e | e r = r ∧ ∀ u v, G.Adj u v ↔ G.Adj (e u) (e v)}
  mul_mem' := fun {a b} ⟨har, ha⟩ ⟨hbr, hb⟩ =>
    ⟨by simp [hbr, har], fun u v => (hb u v).trans (ha (b u) (b v))⟩
  one_mem' := ⟨rfl, fun _ _ => Iff.rfl⟩
  inv_mem' := fun {a} ⟨har, ha⟩ =>
    ⟨by rw [Equiv.Perm.inv_def]; exact a.symm_apply_eq.mpr har.symm,
     fun u v => by
       have := ha (a.symm u) (a.symm v)
       simpa [Equiv.Perm.inv_def, a.apply_symm_apply] using this.symm⟩

/-- A finite group in which every element has order dividing $2$ has order a power of $2$. -/
private lemma card_eq_two_pow_of_sq_eq_one :
    ∀ (n : ℕ) {G : Type*} [Group G] [Fintype G],
      Fintype.card G = n → (∀ g : G, g ^ 2 = 1) → ∃ f : ℕ, n = 2 ^ f := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard hsq
    classical
    by_cases hn1 : n ≤ 1
    · have hpos : 0 < n := hcard ▸ Fintype.card_pos
      exact ⟨0, by omega⟩
    · have hgt : 1 < Fintype.card G := by omega
      obtain ⟨g, hg1⟩ := Fintype.exists_ne_of_one_lt_card hgt (1 : G)
      -- Every element is its own inverse, so `G` is commutative.
      have hinv : ∀ x : G, x⁻¹ = x := fun x =>
        inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq x)
      have hcomm : ∀ x y : G, x * y = y * x := fun x y => by
        have := hinv (x * y)
        rw [mul_inv_rev, hinv, hinv] at this
        exact this.symm
      let K : Subgroup G :=
        { carrier := {1, g}
          mul_mem' := fun {a b} ha hb => by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · left; simp
            · right; simp
            · right; simp
            · left; simpa [sq] using hsq _
          one_mem' := Or.inl rfl
          inv_mem' := fun {a} ha => by rw [hinv]; exact ha }
      have hK_norm : K.Normal := ⟨fun x hx y => by rw [hcomm y x, mul_inv_cancel_right]; exact hx⟩
      have : K.Normal := hK_norm
      have hK_card : Fintype.card K = 2 := by
        have hset : (Finset.univ.filter fun x : G => x ∈ K) = {1, g} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          rfl
        rw [Fintype.card_subtype, hset, Finset.card_pair hg1.symm]
      have hlag : n = Fintype.card (G ⧸ K) * 2 := by
        rw [← hcard, ← hK_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          ← Nat.card_eq_fintype_card]
        exact Subgroup.card_eq_card_quotient_mul_card_subgroup K
      have hq_sq : ∀ q : G ⧸ K, q ^ 2 = 1 := fun q => by
        induction q using QuotientGroup.induction_on with
        | H x => rw [← QuotientGroup.mk_pow, hsq x, QuotientGroup.mk_one]
      have hlt : Fintype.card (G ⧸ K) < n := by omega
      obtain ⟨f, hf⟩ := ih (Fintype.card (G ⧸ K)) hlt rfl hq_sq
      exact ⟨f + 1, by rw [hlag, hf, pow_succ]⟩

/-- Every binary phylogenetic network has a $2$-group as its rooted automorphism group. -/
private lemma card_rootedAutGroup_two_pow {m : ℕ} (G : Digraph (Fin m)) (r : Fin m)
    (hnet : IsNetwork G r) :
    ∃ f : ℕ, Nat.card (rootedAutGroup G r) = 2 ^ f := by
  classical
  -- Longest directed path length from `r` to `v` (bounded by `m`, well-defined since acyclic).
  let depth : Fin m → ℕ := fun v =>
    Nat.find (show ∃ d : ℕ, ∀ p : List (Fin m), p.IsChain G.Adj → p.head? = some r →
        p.getLast? = some v → p.length ≤ d + 1 by
      refine ⟨m, fun p hch _ _ => ?_⟩
      have hnd : p.Nodup := by
        rw [List.nodup_iff_injective_get]
        intro i j hij
        by_contra hne
        have hlt_or : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
        have hcycle : ∀ (a b : Fin p.length), a.val < b.val → p.get a = p.get b → False := by
          intro a b hab heq
          have htrans : Relation.TransGen G.Adj (p.get a) (p.get b) := by
            have hstep : ∀ k (hk : a.val + k + 1 < p.length),
                Relation.TransGen G.Adj (p.get a) (p.get ⟨a.val + k + 1, hk⟩) := by
              intro k
              induction k with
              | zero =>
                intro hk
                exact Relation.TransGen.single (List.isChain_iff_getElem.mp hch a.val hk)
              | succ k ih =>
                intro hk
                exact Relation.TransGen.tail (ih (by omega))
                  (List.isChain_iff_getElem.mp hch (a.val + k + 1) hk)
            have hk : a.val + (b.val - a.val - 1) + 1 < p.length := by omega
            have h := hstep (b.val - a.val - 1) hk
            have hb_eq : (⟨a.val + (b.val - a.val - 1) + 1, hk⟩ : Fin p.length) = b :=
              Fin.ext (by dsimp; omega)
            rwa [hb_eq] at h
          rw [heq] at htrans
          exact hnet.1 (p.get b) htrans
        rcases hlt_or with h | h
        · exact hcycle i j h hij
        · exact hcycle j i h hij.symm
      have hlen : p.length ≤ Fintype.card (Fin m) := hnd.length_le_card
      rw [Fintype.card_fin] at hlen
      omega)
  have hdepth_bound : ∀ (v : Fin m) (p : List (Fin m)), p.IsChain G.Adj → p.head? = some r →
      p.getLast? = some v → p.length ≤ depth v + 1 := fun v => Nat.find_spec (p := fun d =>
        ∀ p : List (Fin m), p.IsChain G.Adj → p.head? = some r → p.getLast? = some v →
          p.length ≤ d + 1) _
  have hdepth_le_m : ∀ v, depth v ≤ m := fun v => by
    refine Nat.find_min' _ fun p hch _ _ => ?_
    have hnd : p.Nodup := by
      rw [List.nodup_iff_injective_get]
      intro i j hij
      by_contra hne
      have hcycle : ∀ (a b : Fin p.length), a.val < b.val → p.get a = p.get b → False := by
        intro a b hab heq
        have hstep : ∀ k (hk : a.val + k + 1 < p.length),
            Relation.TransGen G.Adj (p.get a) (p.get ⟨a.val + k + 1, hk⟩) := by
          intro k
          induction k with
          | zero =>
            intro hk
            exact Relation.TransGen.single (List.isChain_iff_getElem.mp hch a.val hk)
          | succ k ih =>
            intro hk
            exact Relation.TransGen.tail (ih (by omega))
              (List.isChain_iff_getElem.mp hch (a.val + k + 1) hk)
        have hk : a.val + (b.val - a.val - 1) + 1 < p.length := by omega
        have h := hstep (b.val - a.val - 1) hk
        have hb_eq : (⟨a.val + (b.val - a.val - 1) + 1, hk⟩ : Fin p.length) = b :=
          Fin.ext (by dsimp; omega)
        rw [hb_eq, heq] at h
        exact hnet.1 (p.get b) h
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact hcycle i j h hij
      · exact hcycle j i h hij.symm
    have hlen : p.length ≤ m := by simpa using hnd.length_le_card
    omega
  -- `depth` is preserved by every `e ∈ rootedAutGroup G r`.
  have hdepth_aut : ∀ (e : rootedAutGroup G r) (v : Fin m), depth (e.1 v) = depth v := by
    have hle : ∀ (e : rootedAutGroup G r) (v : Fin m), depth (e.1 v) ≤ depth v := by
      intro e v
      refine Nat.find_min' _ fun p hch hhd hlast => ?_
      let q := p.map e.1.symm
      have hqch : q.IsChain G.Adj := by
        rw [List.isChain_iff_getElem] at hch ⊢
        intro i hi
        simp only [q, List.length_map] at hi
        simp only [q, List.getElem_map]
        have := hch i hi
        exact (e.2.2 _ _).mpr (by simpa using this)
      have hqhd : q.head? = some r := by
        have hr_symm : e.1.symm r = r := e.1.symm_apply_eq.mpr e.2.1.symm
        simp [q, hhd, hr_symm]
      have hqlast : q.getLast? = some v := by
        simp [q, hlast]
      have := hdepth_bound v q hqch hqhd hqlast
      simpa [q] using this
    intro e v
    exact le_antisymm (hle e v) (by simpa using hle e⁻¹ (e.1 v))
  -- Every vertex `v` with `depth v = d + 1` has a parent `u` with `depth u = d`.
  have hex_parent : ∀ v d, depth v = d + 1 → ∃ u, G.Adj u v ∧ depth u = d := by
    intro v d hdv
    have hnot : ¬ (∀ p : List (Fin m), p.IsChain G.Adj → p.head? = some r →
        p.getLast? = some v → p.length ≤ d + 1) := by
      intro hall
      have hle : depth v ≤ d := Nat.find_min' _ hall
      omega
    push Not at hnot
    obtain ⟨p, hch, hhd, hlast, hlen⟩ := hnot
    have hp_len : p.length = d + 2 := by
      have := hdepth_bound v p hch hhd hlast
      omega
    -- Take the second-to-last element `u` of `p`.
    let u := p[d]'(by omega)
    have hp_last_eq : p[d + 1]'(by omega) = v := by
      have hget : p.getLast? = some (p[p.length - 1]'(by omega)) :=
        List.getLast?_eq_getElem?.trans (by simp)
      rw [hlast] at hget
      have hidx : p.length - 1 = d + 1 := by omega
      simpa [hidx] using (Option.some.inj hget).symm
    have huv : G.Adj u v := by
      rw [← hp_last_eq]
      exact List.isChain_iff_getElem.mp hch d (by omega)
    have hdu_le : depth u ≤ d := by
      refine Nat.find_min' _ fun q hqch hqhd hqlast => ?_
      by_contra hgt
      push Not at hgt
      have hq' : (q ++ [v]).IsChain G.Adj := by
        rw [List.isChain_append]
        refine ⟨hqch, List.isChain_singleton v, fun x hx y hy => ?_⟩
        rw [hqlast] at hx
        simp only [Option.mem_def, Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hx; subst hy
        exact huv
      have hq'hd : (q ++ [v]).head? = some r := by
        cases q with
        | nil => simp at hqhd
        | cons a l => simpa using hqhd
      have hq'last : (q ++ [v]).getLast? = some v := by simp
      have hbound := hdepth_bound v (q ++ [v]) hq' hq'hd hq'last
      simp only [List.length_append, List.length_singleton] at hbound
      omega
    have hdu_ge : d ≤ depth u := by
      let p' := p.take (d + 1)
      have hp'ch : p'.IsChain G.Adj := hch.take (d + 1)
      have hp'hd : p'.head? = some r := by
        cases p with
        | nil => simp at hp_len
        | cons a l => simpa [p'] using hhd
      have hp'last : p'.getLast? = some u := by
        have hlp' : p'.length = d + 1 := by simp [p', hp_len]
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        simp [p', u, hlp']
      have := hdepth_bound u p' hp'ch hp'hd hp'last
      simp only [p', List.length_take, hp_len, Nat.min_eq_left (by omega : d + 1 ≤ d + 2)] at this
      omega
    exact ⟨u, huv, le_antisymm hdu_le hdu_ge⟩
  -- Filtration `H d = {e ∈ rootedAutGroup G r | ∀ v, depth v ≤ d → e v = v}`.
  let H : ℕ → Subgroup (rootedAutGroup G r) := fun d =>
    { carrier := {e | ∀ v, depth v ≤ d → e.1 v = v}
      mul_mem' := fun {a b} ha hb v hv => by simp [hb v hv, ha v hv]
      one_mem' := fun _ _ => rfl
      inv_mem' := fun {a} ha v hv => by
        have h := ha v hv
        exact a.1.injective (by simpa using h.symm) }
  -- Every `e ∈ H d` satisfies `e ^ 2 ∈ H (d + 1)`.
  have hsq : ∀ d (e : H d), e ^ 2 ∈ (H (d + 1)).subgroupOf (H d) := by
    intro d e v hv
    by_cases hle : depth v ≤ d
    · have hv1 : e.1.1 v = v := e.2 v hle
      change (e.1.1 * e.1.1) v = v
      simp [hv1]
    · have hdv : depth v = d + 1 := by omega
      obtain ⟨u, huv, hdu⟩ := hex_parent v d hdv
      have heu : e.1.1 u = u := e.2 u (le_of_eq hdu)
      -- Both `v` and `e v` and `e (e v)` are children of `u`, and `outDegree G u ≤ 2`!
      have hout_le2 : outDegree G u ≤ 2 := by
        by_cases hur : u = r
        · subst hur; exact le_of_eq hnet.2.2.2.1
        · rcases hnet.2.2.2.2 u hur with ⟨_, ho | ho⟩ | ⟨_, ho⟩ <;> omega
      have h1 : G.Adj u (e.1.1 v) := by rw [← heu]; exact (e.1.2.2 u v).mp huv
      have h2 : G.Adj u (e.1.1 (e.1.1 v)) := by rw [← heu]; exact (e.1.2.2 u (e.1.1 v)).mp h1
      change (e.1.1 * e.1.1) v = v
      simp only [Equiv.Perm.mul_apply]
      by_cases hv1 : e.1.1 v = v
      · simp [hv1]
      · by_contra hv2
        have h12 : e.1.1 (e.1.1 v) ≠ e.1.1 v := fun h => hv1 (e.1.1.injective h)
        have hsub : ({v, e.1.1 v, e.1.1 (e.1.1 v)} : Finset (Fin m)) ⊆
            Finset.univ.filter (fun w => G.Adj u w) := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hw with rfl | rfl | rfl
          · exact huv
          · exact h1
          · exact h2
        have hcard3 : ({v, e.1.1 v, e.1.1 (e.1.1 v)} : Finset (Fin m)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [Ne.symm h12]
          · simp [Ne.symm hv1, Ne.symm hv2]
        have hle3 := Finset.card_le_card hsub
        rw [hcard3, ← outDegree_eq_card_filter] at hle3
        omega
  -- Prove by downward induction from `m` to `0` that `Nat.card (H d)` is a power of 2.
  have hpow : ∀ k : ℕ, k ≤ m → ∃ f : ℕ, Nat.card (H (m - k)) = 2 ^ f := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, ?_⟩
      have hbot : H (m - 0) = ⊥ := by
        ext e
        simp only [Subgroup.mem_bot, Subtype.ext_iff, Subgroup.coe_one]
        constructor
        · intro he
          ext v
          exact congr_arg Fin.val (he v (by simpa using hdepth_le_m v))
        · intro he v _
          rw [he]; rfl
      rw [hbot, pow_zero]
      exact Nat.card_unique
    | succ k ih =>
      intro hk
      obtain ⟨f, hf⟩ := ih (by omega)
      set d := m - (k + 1)
      have hd1 : d + 1 = m - k := by omega
      let N : Subgroup (H d) := (H (d + 1)).subgroupOf (H d)
      have hN_norm : N.Normal := by
        constructor
        intro n hn g v hv
        have hgv : depth (g.1.1⁻¹ v) = depth v := hdepth_aut g.1⁻¹ v
        have h1 : n.1.1 (g.1.1⁻¹ v) = g.1.1⁻¹ v := hn (g.1.1⁻¹ v) (hgv.symm ▸ hv)
        change g.1.1 (n.1.1 (g.1.1⁻¹ v)) = v
        rw [h1, Equiv.Perm.inv_def, g.1.1.apply_symm_apply]
      have : N.Normal := hN_norm
      have hq_sq : ∀ q : H d ⧸ N, q ^ 2 = 1 := by
        intro q
        induction q using QuotientGroup.induction_on with
        | H e =>
          rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
          exact hsq d e
      have : Fintype (H d) := Fintype.ofFinite (H d)
      have : Fintype (H d ⧸ N) := Fintype.ofFinite (H d ⧸ N)
      obtain ⟨f', hf'⟩ := card_eq_two_pow_of_sq_eq_one (Fintype.card (H d ⧸ N)) rfl hq_sq
      have hN_card : Nat.card N = Nat.card (H (d + 1)) := by
        refine Nat.card_congr
          { toFun := fun ⟨⟨e, _⟩, he⟩ => ⟨e, he⟩
            invFun := fun ⟨e, he⟩ => ⟨⟨e, fun v hv => he v (by omega)⟩, he⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
      have hlag : Nat.card (H d) = Nat.card (H d ⧸ N) * Nat.card N :=
        Subgroup.card_eq_card_quotient_mul_card_subgroup N
      rw [hlag, hN_card, hd1, hf, Nat.card_eq_fintype_card, hf', ← pow_add]
      exact ⟨f' + f, rfl⟩
  obtain ⟨f, hf⟩ := hpow m le_rfl
  rw [Nat.sub_self] at hf
  have hH0 : H 0 = ⊤ := by
    ext e
    simp only [Subgroup.mem_top, iff_true]
    intro v hv
    have hv0 : depth v = 0 := Nat.eq_zero_of_le_zero hv
    by_cases hvr : v = r
    · subst hvr; exact e.2.1
    · -- Any `v ≠ r` is reachable from `r`, so there is a path of length ≥ 2, hence `depth v ≥ 1`.
      have hpath : ∀ w, Relation.ReflTransGen G.Adj r w → w ≠ r →
          ∃ p : List (Fin m), p.IsChain G.Adj ∧ p.head? = some r ∧ p.getLast? = some w ∧
            2 ≤ p.length := by
        intro w hrt
        induction hrt with
        | refl => intro h; exact absurd rfl h
        | @tail a b hra hab ih =>
          intro hbr
          by_cases har : a = r
          · subst har
            exact ⟨[a, b], by simp [hab], rfl, rfl, le_rfl⟩
          · obtain ⟨p, hpch, hphd, hplast, hplen⟩ := ih har
            refine ⟨p ++ [b], ?_, ?_, by simp, by simp; omega⟩
            · rw [List.isChain_append]
              refine ⟨hpch, List.isChain_singleton b, fun x hx y hy => ?_⟩
              rw [hplast] at hx
              simp only [Option.mem_def, Option.some.injEq] at hx
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
              subst hx; subst hy
              exact hab
            · cases p with
              | nil => simp at hplen
              | cons c l => simpa using hphd
      obtain ⟨p, hpch, hphd, hplast, hplen⟩ := hpath v (hnet.2.1 v) hvr
      have hle := hdepth_bound v p hpch hphd hplast
      omega
  rw [hH0] at hf
  have htop_card : Nat.card (⊤ : Subgroup (rootedAutGroup G r)) =
      Nat.card (rootedAutGroup G r) :=
    Nat.card_congr Subgroup.topEquiv.toEquiv
  exact ⟨f, htop_card.symm.trans hf⟩

/-- **Labellings against label symmetries** (Fuchs, Gittenberger and Mansouri, Appendix, the
Burnside step). For a network with $\ell$ labelled leaves, the number of leaf-labelled networks
its relabellings give, times the number of permutations of the labels that leave it unchanged,
is $\ell!$; that second number, the order of the stabilizer, is a power of two. The first
conjunct holds of any leaf-labelled digraph; the second needs the network, whose vertices have
at most two children. This is not the source's theorem, which identifies the exponent with the
number $f$ of independent vertices and independent pairs of vertices.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Appendix, the Burnside identity $|P(N)| = \ell!/|F(\tilde N)|$ and the Theorem's
$|F(\tilde N)| = 2^f$, of which the two-power order alone is stated here; the source does not
state these two steps separately. -/
theorem relabellings_mul_labelSymmetries {m ℓ : ℕ} (p : LeafLabelled m ℓ)
    (hp : IsNetwork p.val.1 p.val.2.1) :
    relabellings p * labelSymmetries p = ℓ.factorial ∧
      ∃ f : ℕ, labelSymmetries p = 2 ^ f := by
  classical
  -- Stabilizer subgroup `Stab ≤ Perm (Fin ℓ)`.
  let Stab : Subgroup (Equiv.Perm (Fin ℓ)) :=
    { carrier := {π | ∃ e : Fin m ≃ Fin m, e p.val.2.1 = p.val.2.1 ∧
        (∀ i, e (p.val.2.2 (π i)) = p.val.2.2 i) ∧
        ∀ u v, p.val.1.Adj u v ↔ p.val.1.Adj (e u) (e v)}
      mul_mem' := fun {π σ} ⟨e₁, hr₁, hl₁, ha₁⟩ ⟨e₂, hr₂, hl₂, ha₂⟩ =>
        ⟨e₁.trans e₂, by simp [hr₁, hr₂], fun i => by simp [hl₁, hl₂],
          fun u v => (ha₁ u v).trans (ha₂ (e₁ u) (e₁ v))⟩
      one_mem' := ⟨Equiv.refl _, rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩
      inv_mem' := fun {π} ⟨e, hr, hl, ha⟩ =>
        ⟨e.symm, e.symm_apply_eq.mpr hr.symm,
          fun i => by
            have h1 := hl (π.symm i)
            rw [π.apply_symm_apply] at h1
            exact e.symm_apply_eq.mpr h1.symm,
          fun u v => by
            have := ha (e.symm u) (e.symm v)
            simpa [e.apply_symm_apply] using this.symm⟩ }
  have hsym : labelSymmetries p = Nat.card Stab := rfl
  -- Conjunct 1: `relabellings p = Nat.card (Perm (Fin ℓ) ⧸ Stab)` (left cosets).
  have hrel_cosets : relabellings p = Nat.card (Equiv.Perm (Fin ℓ) ⧸ Stab) := by
    let rrel : Equiv.Perm (Fin ℓ) → Equiv.Perm (Fin ℓ) → Prop := fun π σ =>
      LeafLabelledIso (relabelLeaf p π) (relabelLeaf p σ)
    have hrrel_iff : ∀ π σ : Equiv.Perm (Fin ℓ), rrel π σ ↔ π * σ⁻¹ ∈ Stab := by
      intro π σ
      constructor
      · rintro ⟨e, hr, hl, ha⟩
        refine ⟨e, hr, fun i => ?_, ha⟩
        have h1 := hl (σ⁻¹ i)
        simpa [relabelLeaf] using h1
      · rintro ⟨e, hr, hl, ha⟩
        refine ⟨e, hr, fun i => ?_, ha⟩
        have h1 := hl (σ i)
        simpa [relabelLeaf] using h1
    have hq_eqv : Quot rrel ≃ (Equiv.Perm (Fin ℓ) ⧸ Stab) :=
      { toFun := Quot.lift (fun π => QuotientGroup.mk (s := Stab) π⁻¹) fun π σ h => by
          rw [QuotientGroup.eq, inv_inv]
          exact (hrrel_iff π σ).mp h
        invFun := Quotient.lift (fun π => Quot.mk rrel π⁻¹) fun π σ h => by
          apply Quot.sound
          rw [hrrel_iff, inv_inv]
          exact QuotientGroup.leftRel_apply.mp h
        left_inv := fun q => by
          induction q using Quot.ind with
          | _ π => dsimp; rw [inv_inv]
        right_inv := fun q => by
          induction q using QuotientGroup.induction_on with
          | H π => dsimp; rw [inv_inv] }
    exact Nat.card_congr hq_eqv
  have hmul : relabellings p * labelSymmetries p = ℓ.factorial := by
    rw [hrel_cosets, hsym, ← Subgroup.card_eq_card_quotient_mul_card_subgroup Stab,
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  -- Conjunct 2: `Stab` is a homomorphic image of `rootedAutGroup p.val.1 p.val.2.1` (a 2-group).
  have hpow2 : ∃ f : ℕ, labelSymmetries p = 2 ^ f := by
    have hleaf_perm : ∀ e : rootedAutGroup p.val.1 p.val.2.1,
        ∀ i : Fin ℓ, ∃ j : Fin ℓ, p.val.2.2 j = e.1 (p.val.2.2 i) := by
      intro e i
      have hout_i : outDegree p.val.1 (p.val.2.2 i) = 0 := (p.2.2 (p.val.2.2 i)).mpr ⟨i, rfl⟩
      have hout_e : outDegree p.val.1 (e.1 (p.val.2.2 i)) = 0 := by
        have hbi : Set.BijOn e.1 (outNeighborhood p.val.1 (p.val.2.2 i))
            (outNeighborhood p.val.1 (e.1 (p.val.2.2 i))) :=
          ⟨fun w hw => (e.2.2 _ _).mp hw, e.1.injective.injOn,
           fun w hw => ⟨e.1.symm w, by
             have h1 := (e.2.2 (p.val.2.2 i) (e.1.symm w)).mpr
               (by simpa [outNeighborhood, e.1.apply_symm_apply] using hw)
             exact h1, e.1.apply_symm_apply w⟩⟩
        unfold outDegree
        rw [← hbi.image_eq, Set.ncard_image_of_injective _ e.1.injective]
        exact hout_i
      exact (p.2.2 _).mp hout_e
    let restrict : rootedAutGroup p.val.1 p.val.2.1 →* Equiv.Perm (Fin ℓ) :=
      { toFun := fun e => Equiv.ofBijective
          (fun i => Classical.choose (hleaf_perm e i))
          ⟨fun i₁ i₂ h => by
            dsimp only at h
            have h1 := Classical.choose_spec (hleaf_perm e i₁)
            have h2 := Classical.choose_spec (hleaf_perm e i₂)
            rw [h] at h1
            exact p.2.1 (e.1.injective (h1.symm.trans h2)),
           fun j => by
             obtain ⟨i, hi⟩ := hleaf_perm e⁻¹ j
             refine ⟨i, p.2.1 ?_⟩
             dsimp only
             have h1 := Classical.choose_spec (hleaf_perm e i)
             rw [h1, hi]
             exact e.1.apply_symm_apply _⟩
        map_one' := by
          ext i
          exact congr_arg Fin.val (p.2.1 (by simpa using Classical.choose_spec (hleaf_perm 1 i)))
        map_mul' := fun e₁ e₂ => by
          ext i
          refine congr_arg Fin.val (p.2.1 ?_)
          have h12 := Classical.choose_spec (hleaf_perm (e₁ * e₂) i)
          have h2 := Classical.choose_spec (hleaf_perm e₂ i)
          have h1 := Classical.choose_spec (hleaf_perm e₁ (Classical.choose (hleaf_perm e₂ i)))
          change p.val.2.2 (Classical.choose (hleaf_perm (e₁ * e₂) i)) =
            p.val.2.2 (Classical.choose (hleaf_perm e₁ (Classical.choose (hleaf_perm e₂ i))))
          rw [h12, h1, h2]
          rfl }
    have hrange : restrict.range = Stab := by
      ext π
      simp only [MonoidHom.mem_range]
      constructor
      · rintro ⟨e, rfl⟩
        refine ⟨e.1.symm, e.1.symm_apply_eq.mpr e.2.1.symm, fun i => ?_, fun u v => ?_⟩
        · have hspec := Classical.choose_spec (hleaf_perm e i)
          change e.1.symm (p.val.2.2 (Classical.choose (hleaf_perm e i))) = p.val.2.2 i
          rw [hspec, e.1.symm_apply_apply]
        · have := e.2.2 (e.1.symm u) (e.1.symm v)
          simpa [e.1.apply_symm_apply] using this.symm
      · rintro ⟨e, hr, hl, ha⟩
        refine ⟨⟨e.symm, e.symm_apply_eq.mpr hr.symm, fun u v => by
          have := ha (e.symm u) (e.symm v); simpa [e.apply_symm_apply] using this.symm⟩, ?_⟩
        ext i
        refine congr_arg Fin.val (p.2.1 ?_)
        have hspec := Classical.choose_spec (hleaf_perm ⟨e.symm, e.symm_apply_eq.mpr hr.symm,
          fun u v => by
            have := ha (e.symm u) (e.symm v)
            simpa [e.apply_symm_apply] using this.symm⟩ i)
        change p.val.2.2 (Classical.choose _) = p.val.2.2 (π i)
        rw [hspec]
        exact e.symm_apply_eq.mpr (hl i).symm
    obtain ⟨K, hK⟩ := card_rootedAutGroup_two_pow p.val.1 p.val.2.1 hp
    have hdvd : labelSymmetries p ∣ 2 ^ K := by
      rw [hsym, ← hrange, ← hK]
      have hcard := Nat.card_congr (QuotientGroup.quotientKerEquivRange restrict).toEquiv
      rw [← hcard]
      exact ⟨Nat.card restrict.ker, Subgroup.card_eq_card_quotient_mul_card_subgroup restrict.ker⟩
    obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    exact ⟨f, hf⟩
  exact ⟨hmul, hpow2⟩

/-- **Counts of a label-closed class have a power of two as denominator** (Fuchs, Gittenberger
and Mansouri, Appendix, Corollary). Fix natural numbers $m$ and $\ell$. Let $\mathcal C$ be a
finite set of binary phylogenetic network presentations on `Fin m` whose leaves are labelled
bijectively by `Fin ℓ`. Assume it is closed under permuting the leaf labels and under
isomorphisms preserving the root and every leaf label. Then the number of its isomorphism
classes divided by $\ell!$ is a fraction whose denominator is a power of two.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Appendix, Corollary. -/
theorem exists_card_div_factorial_eq {m ℓ : ℕ} (C : Finset (LeafLabelled m ℓ))
    (hC : ∀ p ∈ C, IsNetwork p.val.1 p.val.2.1)
    (hiso : ∀ p ∈ C, ∀ q : LeafLabelled m ℓ, LeafLabelledIso p q → q ∈ C)
    (hclosed : ∀ p ∈ C, ∀ π : Equiv.Perm (Fin ℓ), ∀ q : LeafLabelled m ℓ,
      q.val.1 = p.val.1 → q.val.2.1 = p.val.2.1 → q.val.2.2 = p.val.2.2 ∘ π → q ∈ C) :
    ∃ (a j : ℕ),
      (Nat.card (Quot fun x y : {p : LeafLabelled m ℓ // p ∈ C} =>
          LeafLabelledIso x.val y.val) : ℚ) / (ℓ.factorial : ℚ) = (a : ℚ) / 2 ^ j := by
  classical
  have _ := hiso
  set X := {p : LeafLabelled m ℓ // p ∈ C}
  let rel : X → X → Prop := fun x y => LeafLabelledIso x.val y.val
  have hrel_equiv : Equivalence rel :=
    { refl := fun x => (leafLabelledIso_equivalence m ℓ).refl x.val
      symm := fun h => (leafLabelledIso_equivalence m ℓ).symm h
      trans := fun h₁ h₂ => (leafLabelledIso_equivalence m ℓ).trans h₁ h₂ }
  have hquot_iff : ∀ x y : X, Quot.mk rel x = Quot.mk rel y ↔ rel x y := fun x y =>
    ⟨fun h => Quotient.exact (s := ⟨rel, hrel_equiv⟩) h, fun h => Quot.sound h⟩
  -- Right action of `Perm (Fin ℓ)` on `Quot rel` via `π • [p] = [relabelLeaf p π⁻¹]`.
  have hrel_mem : ∀ (x : X) (π : Equiv.Perm (Fin ℓ)), relabelLeaf x.val π ∈ C := fun x π =>
    hclosed x.val x.2 π (relabelLeaf x.val π) rfl rfl rfl
  let smulQ : Equiv.Perm (Fin ℓ) → Quot rel → Quot rel := fun π =>
    Quot.lift (fun x => Quot.mk rel ⟨relabelLeaf x.val π⁻¹, hrel_mem x π⁻¹⟩)
      fun x y ⟨e, hr, hl, ha⟩ => Quot.sound ⟨e, hr, fun i => hl (π⁻¹ i), ha⟩
  let _ : MulAction (Equiv.Perm (Fin ℓ)) (Quot rel) :=
    { smul := smulQ
      one_smul := fun q => by
        induction q using Quot.ind with
        | _ x =>
          refine (hquot_iff _ _).mpr ⟨Equiv.refl _, rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩
      mul_smul := fun π σ q => by
        induction q using Quot.ind with
        | _ x =>
          refine (hquot_iff _ _).mpr ⟨Equiv.refl _, rfl, fun i => ?_, fun _ _ => Iff.rfl⟩
          simp [relabelLeaf] }
  have : Fintype X := Fintype.ofFinite X
  have : Fintype (Quot rel) := Fintype.ofFinite (Quot rel)
  -- Every orbit of `q = [x]` has size `relabellings x.val`, hence `|orbit q| / ℓ! = 1 / 2 ^ f_x`.
  have horbit_card : ∀ q : Quot rel, ∃ f : ℕ,
      (Nat.card (MulAction.orbit (Equiv.Perm (Fin ℓ)) q) : ℚ) / (ℓ.factorial : ℚ) =
        1 / (2 : ℚ) ^ f := by
    intro q
    induction q using Quot.ind with
    | _ x =>
      have hmul_sym := relabellings_mul_labelSymmetries x.val (hC x.val x.2)
      obtain ⟨f, hf⟩ := hmul_sym.2
      refine ⟨f, ?_⟩
      -- Bijection between `MulAction.orbit (Perm (Fin ℓ)) [x]` and `Quot (relabelLeaf iso)`.
      let rrel : Equiv.Perm (Fin ℓ) → Equiv.Perm (Fin ℓ) → Prop := fun π σ =>
        LeafLabelledIso (relabelLeaf x.val π) (relabelLeaf x.val σ)
      have heqv : MulAction.orbit (Equiv.Perm (Fin ℓ)) (Quot.mk rel x) ≃ Quot rrel :=
        { toFun := fun ⟨q', hq'⟩ =>
            let π := Classical.choose hq'
            Quot.mk rrel π⁻¹
          invFun := Quot.lift
            (fun π => ⟨π⁻¹ • Quot.mk rel x, ⟨π⁻¹, rfl⟩⟩)
            fun π σ h => Subtype.ext ((hquot_iff _ _).mpr (by
              change LeafLabelledIso (relabelLeaf x.val (π⁻¹)⁻¹) (relabelLeaf x.val (σ⁻¹)⁻¹)
              simpa only [inv_inv] using h))
          left_inv := fun ⟨q', hq'⟩ => by
            apply Subtype.ext
            have hspec := Classical.choose_spec hq'
            dsimp
            rw [inv_inv]
            exact hspec
          right_inv := fun q' => by
            induction q' using Quot.ind with
            | _ π =>
              dsimp
              have hspec := Classical.choose_spec (⟨π⁻¹, rfl⟩ :
                π⁻¹ • Quot.mk rel x ∈ MulAction.orbit (Equiv.Perm (Fin ℓ)) (Quot.mk rel x))
              refine Quot.sound ?_
              have h1 := (hquot_iff _ _).mp hspec
              change LeafLabelledIso (relabelLeaf x.val _) (relabelLeaf x.val π)
              simpa only [inv_inv] using h1 }
      have hcard_eq : Nat.card (MulAction.orbit (Equiv.Perm (Fin ℓ)) (Quot.mk rel x)) =
          relabellings x.val := Nat.card_congr heqv
      rw [hcard_eq]
      have hprod : (relabellings x.val : ℚ) * (2 : ℚ) ^ f = (ℓ.factorial : ℚ) := by
        have h1 : relabellings x.val * 2 ^ f = ℓ.factorial := hf ▸ hmul_sym.1
        exact_mod_cast h1
      have hfac_ne : (ℓ.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
      have h2_ne : (2 : ℚ) ^ f ≠ 0 := by positivity
      field_simp [hfac_ne, h2_ne]
      linarith
  -- Partition `Quot rel` into orbits and sum `1 / 2 ^ f_O` over the finite set of orbits!
  let orbSet : Finset (Set (Quot rel)) :=
    Finset.univ.image fun q : Quot rel => MulAction.orbit (Equiv.Perm (Fin ℓ)) q
  have hsum_orbs : (Nat.card (Quot rel) : ℚ) =
      ∑ O ∈ orbSet, (Nat.card O : ℚ) := by
    have hnat : Fintype.card (Quot rel) = ∑ O ∈ orbSet, Nat.card O := by
      have hdisj : (orbSet : Set (Set (Quot rel))).PairwiseDisjoint id := by
        intro O₁ hO₁ O₂ hO₂ hne
        simp only [Finset.mem_coe, orbSet, Finset.mem_image, Finset.mem_univ, true_and] at hO₁ hO₂
        obtain ⟨q₁, rfl⟩ := hO₁
        obtain ⟨q₂, rfl⟩ := hO₂
        rw [Function.onFun, id, id, Set.disjoint_left]
        intro q hq₁ hq₂
        exact hne ((MulAction.orbit_eq_iff.mpr hq₁).symm.trans (MulAction.orbit_eq_iff.mpr hq₂))
      have hunion : (Finset.univ : Finset (Quot rel)) = orbSet.biUnion fun O => O.toFinset := by
        ext q
        simp only [Finset.mem_univ, Finset.mem_biUnion, Set.mem_toFinset, true_iff]
        exact ⟨MulAction.orbit (Equiv.Perm (Fin ℓ)) q,
          Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩, MulAction.mem_orbit_self q⟩
      rw [← Finset.card_univ, hunion, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun O _ => ?_
        rw [Nat.card_eq_fintype_card, Set.toFinset_card]
      · intro O₁ hO₁ O₂ hO₂ hne
        have hd : Disjoint O₁ O₂ := hdisj hO₁ hO₂ hne
        change Disjoint O₁.toFinset O₂.toFinset
        rw [Finset.disjoint_left]
        intro q hq₁ hq₂
        exact Set.disjoint_left.mp hd (Set.mem_toFinset.mp hq₁) (Set.mem_toFinset.mp hq₂)
    rw [Nat.card_eq_fintype_card, hnat, Nat.cast_sum]
  have horb_pow : ∀ O ∈ orbSet,
      ∃ f : ℕ, (Nat.card O : ℚ) / (ℓ.factorial : ℚ) = 1 / (2 : ℚ) ^ f := by
    intro O hO
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hO
    exact horbit_card q
  -- Take `j = max_{O ∈ orbSet} f_O`.
  let fOf : Set (Quot rel) → ℕ := fun O =>
    if h : O ∈ orbSet then Classical.choose (horb_pow O h) else 0
  let j : ℕ := orbSet.sup fOf
  refine ⟨∑ O ∈ orbSet, 2 ^ (j - fOf O), j, ?_⟩
  rw [hsum_orbs, Finset.sum_div, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun O hO => ?_
  have hspec := Classical.choose_spec (horb_pow O hO)
  have hfO : fOf O = Classical.choose (horb_pow O hO) := by simp [fOf, hO]
  have hle : fOf O ≤ j := Finset.le_sup (f := fOf) hO
  rw [← hfO] at hspec
  rw [hspec, Nat.cast_pow, Nat.cast_ofNat]
  have h2ne : (2 : ℚ) ^ fOf O ≠ 0 := by positivity
  have h2jne : (2 : ℚ) ^ j ≠ 0 := by positivity
  field_simp [h2ne, h2jne]
  rw [← pow_add, Nat.add_sub_of_le hle]

end Stage1

/-! ### Stage 2: Rooted binary trees with forbidden-ancestor free vertices and their EGFs -/

section Stage2

/-- A rooted binary tree on `V` with labelled free vertices `S : Finset ι` (of out-degree $1$)
satisfying the forbidden-ancestor relation `R : ι → ι → Prop`. -/
private structure FreeTree {ι : Type*} (V : Type*) [Finite V]
    (S : Finset ι) (R : ι → ι → Prop) where
  G : Digraph V
  r : V
  φ : S → V
  isTree : G.IsRootedTree r
  φ_inj : Function.Injective φ
  out_free : ∀ a : S, outDegree G (φ a) = 1
  out_other : ∀ v : V, (∀ a : S, φ a ≠ v) → outDegree G v = 0 ∨ outDegree G v = 2
  no_forb : ∀ (a b : S), a ≠ b → R a.1 b.1 → ¬ Relation.TransGen G.Adj (φ a) (φ b)

private instance finite_freeTree {ι : Type*} {V : Type*} [Finite V]
    (S : Finset ι) (R : ι → ι → Prop) : Finite (FreeTree V S R) := by
  have : Finite (Digraph V) :=
    Finite.of_injective (fun G : Digraph V => G.Adj) fun G₁ G₂ h => by cases G₁; cases G₂; congr
  refine Finite.of_injective (fun T : FreeTree V S R => (T.G, T.r, T.φ)) ?_
  intro T₁ T₂ h
  cases T₁; cases T₂
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

private lemma freeTree_ext {ι V : Type*} [Finite V] {S : Finset ι} {R : ι → ι → Prop}
    {T₁ T₂ : FreeTree V S R} (hG : ∀ u v, T₁.G.Adj u v ↔ T₂.G.Adj u v)
    (hr : T₁.r = T₂.r) (hφ : T₁.φ = T₂.φ) : T₁ = T₂ := by
  cases T₁ with | mk G₁ r₁ φ₁ _ _ _ _ _ =>
  cases T₂ with | mk G₂ r₂ φ₂ _ _ _ _ _ =>
  dsimp at hG hr hφ
  subst hr; subst hφ
  have hGeq : G₁ = G₂ := by
    cases G₁; cases G₂; congr 1; funext u v; exact propext (hG u v)
  subst hGeq; rfl

/-- Transport a `FreeTree` along an equivalence of vertex types. -/
private def FreeTree.mapEquiv {ι V W : Type*} [Finite V] [Finite W]
    {S : Finset ι} {R : ι → ι → Prop} (e : V ≃ W) :
    FreeTree V S R ≃ FreeTree W S R where
  toFun T :=
    let G' : Digraph W := ⟨fun u v => T.G.Adj (e.symm u) (e.symm v)⟩
    have hadj : ∀ u v, T.G.Adj u v ↔ G'.Adj (e u) (e v) := fun u v => by simp [G']
    have hout : ∀ v, outDegree G' (e v) = outDegree T.G v := fun v => by
      have hbi : Set.BijOn e (outNeighborhood T.G v) (outNeighborhood G' (e v)) :=
        ⟨fun w hw => (hadj v w).mp hw, e.injective.injOn,
         fun w hw => ⟨e.symm w, (hadj v (e.symm w)).mpr (by simpa using hw), e.apply_symm_apply w⟩⟩
      unfold outDegree
      rw [← hbi.image_eq, Set.ncard_image_of_injective _ e.injective]
    have htrans : ∀ u v, Relation.TransGen G'.Adj (e u) (e v) →
        Relation.TransGen T.G.Adj u v := by
      intro u v h
      have h' : ∀ x y, Relation.TransGen G'.Adj x y →
          Relation.TransGen T.G.Adj (e.symm x) (e.symm y) := by
        intro x y hxy
        induction hxy with
        | single h1 => exact Relation.TransGen.single ((hadj _ _).mpr (by simpa using h1))
        | tail _ h1 ih => exact Relation.TransGen.tail ih ((hadj _ _).mpr (by simpa using h1))
      simpa using h' (e u) (e v) h
    have hrefl : ∀ u v, Relation.ReflTransGen T.G.Adj u v →
        Relation.ReflTransGen G'.Adj (e u) (e v) := by
      intro u v h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ h1 ih => exact Relation.ReflTransGen.tail ih ((hadj _ _).mp h1)
    { G := G'
      r := e T.r
      φ := e ∘ T.φ
      isTree := ⟨fun w hw => T.isTree.1 (e.symm w) (htrans _ _ (by simpa using hw)),
        fun u hu => T.isTree.2.1 (e.symm u) ((hadj _ _).mpr (by simpa using hu)),
        fun w hw => by
          have hw' : e.symm w ≠ T.r := fun h => hw (by rw [← h, e.apply_symm_apply])
          obtain ⟨u, hu, huniq⟩ := T.isTree.2.2.1 (e.symm w) hw'
          refine ⟨e u, (hadj u (e.symm w)).mp hu |> (by simpa using ·), fun u' hu' => ?_⟩
          have := huniq (e.symm u') ((hadj _ _).mpr (by simpa using hu'))
          exact e.symm.injective (by simpa using this),
        fun w => by simpa using hrefl T.r (e.symm w) (T.isTree.2.2.2 (e.symm w))⟩
      φ_inj := e.injective.comp T.φ_inj
      out_free := fun a => (hout (T.φ a)).trans (T.out_free a)
      out_other := fun w hw => by
        have h1 := hout (e.symm w)
        rw [e.apply_symm_apply] at h1
        rw [h1]
        exact T.out_other (e.symm w) fun a ha => hw a (by simp [ha])
      no_forb := fun a b hab hR ht => T.no_forb a b hab hR (htrans _ _ ht) }
  invFun T :=
    let G' : Digraph V := ⟨fun u v => T.G.Adj (e u) (e v)⟩
    have hadj : ∀ u v, T.G.Adj (e u) (e v) ↔ G'.Adj u v := fun _ _ => Iff.rfl
    have hout : ∀ v, outDegree G' v = outDegree T.G (e v) := fun v => by
      have hbi : Set.BijOn e (outNeighborhood G' v) (outNeighborhood T.G (e v)) :=
        ⟨fun w hw => hw, e.injective.injOn,
         fun w hw => ⟨e.symm w, by simpa [G', outNeighborhood] using hw, e.apply_symm_apply w⟩⟩
      unfold outDegree
      rw [← hbi.image_eq, Set.ncard_image_of_injective _ e.injective]
    have htrans : ∀ u v, Relation.TransGen G'.Adj u v →
        Relation.TransGen T.G.Adj (e u) (e v) := by
      intro u v h
      induction h with
      | single h1 => exact Relation.TransGen.single h1
      | tail _ h1 ih => exact Relation.TransGen.tail ih h1
    have hrefl : ∀ x y, Relation.ReflTransGen T.G.Adj x y →
        Relation.ReflTransGen G'.Adj (e.symm x) (e.symm y) := by
      intro x y h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ h1 ih => exact Relation.ReflTransGen.tail ih (by simpa [G'] using h1)
    { G := G'
      r := e.symm T.r
      φ := e.symm ∘ T.φ
      isTree := ⟨fun v hv => T.isTree.1 (e v) (htrans v v hv),
        fun u hu => T.isTree.2.1 (e u) (by simpa [G'] using hu),
        fun v hv => by
          have hv' : e v ≠ T.r := fun h => hv (e.injective (by simpa using h))
          obtain ⟨u, hu, huniq⟩ := T.isTree.2.2.1 (e v) hv'
          refine ⟨e.symm u, by simpa [G'] using hu, fun u' hu' => ?_⟩
          have := huniq (e u') hu'
          exact e.injective (by simpa using this),
        fun v => by simpa using hrefl T.r (e v) (T.isTree.2.2.2 (e v))⟩
      φ_inj := e.symm.injective.comp T.φ_inj
      out_free := fun a => by simpa [hout] using T.out_free a
      out_other := fun v hv => by
        rw [hout v]
        exact T.out_other (e v) fun a ha => hv a (by simp [ha])
      no_forb := fun a b hab hR ht => T.no_forb a b hab hR (by simpa using htrans _ _ ht) }
  left_inv T := by
    cases T; dsimp; congr 1
    · ext u v; simp
    · simp
    · funext a; simp
  right_inv T := by
    cases T; dsimp; congr 1
    · ext u v; simp
    · simp
    · funext a; simp

/-- Number of vertex-labelled `FreeTree`s on `Fin n` with free-vertex labels `S` and
forbidden-ancestor relation `R`. -/
private noncomputable def freeTreeCount {ι : Type*} (S : Finset ι)
    (R : ι → ι → Prop) (n : ℕ) : ℕ :=
  Nat.card (FreeTree (Fin n) S R)

private lemma freeTreeCount_zero {ι : Type*} (S : Finset ι) (R : ι → ι → Prop) :
    freeTreeCount S R 0 = 0 := by
  unfold freeTreeCount
  have : Fintype (FreeTree (Fin 0) S R) := Fintype.ofFinite _
  have : IsEmpty (FreeTree (Fin 0) S R) := ⟨fun T => Fin.elim0 T.r⟩
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_eq_zero

/-- In a rooted tree `(G, r)`, every vertex `v ≠ r` is reachable from `r` via a unique child
`w` of `r`. -/
private lemma rootedTree_unique_child_reach {V : Type*} {G : Digraph V} {r : V}
    (htree : G.IsRootedTree r) {v : V} (hv : v ≠ r) :
    ∃! w : V, G.Adj r w ∧ Relation.ReflTransGen G.Adj w v := by
  -- Existence: peel off the first step of `r →* v`.
  have hex : ∃ w : V, G.Adj r w ∧ Relation.ReflTransGen G.Adj w v := by
    rcases Relation.ReflTransGen.cases_head (htree.2.2.2 v) with rfl | ⟨w, hrw, hwv⟩
    · exact absurd rfl hv
    · exact ⟨w, hrw, hwv⟩
  obtain ⟨w, hrw, hwv⟩ := hex
  refine ⟨w, ⟨hrw, hwv⟩, fun w' ⟨hrw', hw'v⟩ => ?_⟩
  -- Uniqueness: in a rooted tree, if `w →* v` and `w' →* v` with both `r → w` and `r → w'`,
  -- induction on `v` along `w →* v` forces `w' = w` (since every non-root has a unique parent).
  have huniq : ∀ x, Relation.ReflTransGen G.Adj w x → Relation.ReflTransGen G.Adj w' x →
      w' = w := by
    intro x hwx
    induction hwx with
    | refl =>
      intro hw'w
      rcases Relation.ReflTransGen.cases_tail hw'w with rfl | ⟨u, hw'u, huw⟩
      · rfl
      · have hwr : w ≠ r := fun h => htree.2.1 r (h ▸ hrw)
        have hur : u = r := (htree.2.2.1 w hwr).unique huw hrw
        rw [hur] at hw'u
        -- `r → w' →* r` contradicts acyclicity!
        exact False.elim (htree.1 r (Relation.TransGen.head' hrw' hw'u))
    | @tail y z hwy hyz ih =>
      intro hw'z
      rcases Relation.ReflTransGen.cases_tail hw'z with hzw' | ⟨u, hw'u, huz⟩
      · have hzr : w' ≠ r := fun h => htree.2.1 r (h ▸ hrw')
        have hyr : y = r := (htree.2.2.1 w' hzr).unique (hzw' ▸ hyz) hrw'
        rw [hyr] at hwy
        exact False.elim (htree.1 r (Relation.TransGen.head' hrw hwy))
      · have hzr : z ≠ r := fun h => htree.2.1 y (h ▸ hyz)
        have huy : u = y := (htree.2.2.1 z hzr).unique huz hyz
        rw [huy] at hw'u
        exact ih hw'u
  exact huniq v hwv hw'v

/-- Root decomposition recurrence for `freeTreeCount`. -/
private def addRootOneG {n : ℕ} (G' : Digraph (Fin n)) (r' : Fin n) : Digraph (Fin (n + 1)) :=
  ⟨fun u v => (u = 0 ∧ v = r'.succ) ∨
    ∃ (hu : u ≠ 0) (hv : v ≠ 0), G'.Adj (u.pred hu) (v.pred hv)⟩

private def addRootTwoG {n : ℕ} (V₁ : Finset (Fin n))
    (G₁ : Digraph {x : Fin n // x ∈ V₁}) (r₁ : {x : Fin n // x ∈ V₁})
    (G₂ : Digraph {x : Fin n // x ∉ V₁}) (r₂ : {x : Fin n // x ∉ V₁}) : Digraph (Fin (n + 1)) :=
  ⟨fun u v => (u = 0 ∧ (v = r₁.1.succ ∨ v = r₂.1.succ)) ∨
    ∃ (hu : u ≠ 0) (hv : v ≠ 0),
      (∃ (hu1 : u.pred hu ∈ V₁) (hv1 : v.pred hv ∈ V₁),
        G₁.Adj ⟨u.pred hu, hu1⟩ ⟨v.pred hv, hv1⟩) ∨
      (∃ (hu2 : u.pred hu ∉ V₁) (hv2 : v.pred hv ∉ V₁),
        G₂.Adj ⟨u.pred hu, hu2⟩ ⟨v.pred hv, hv2⟩)⟩

private lemma card_freeTree_root_outDegree_one {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (R : ι → ι → Prop) [DecidableRel R] (n : ℕ) :
    Nat.card {z : {T : FreeTree (Fin (n + 1)) S R // T.r = 0} // outDegree z.1.G 0 = 1} =
      ∑ a ∈ S.filter (fun a => ∀ b ∈ S, b ≠ a → ¬ R a b),
        freeTreeCount (S.erase a) R n := by
  classical
  let Z := {T : FreeTree (Fin (n + 1)) S R // T.r = 0}
  let Z1 := {z : Z // outDegree z.1.G 0 = 1}
  let Sgood := S.filter (fun a => ∀ b ∈ S, b ≠ a → ¬ R a b)
  -- Bijection `Z1 ≃ Σ a : Sgood, FreeTree (Fin n) (S.erase a.1) R` via `Fin.succ : Fin n ↪ Fin
  -- (n+1)`.
  have hbij : Z1 ≃ Σ a : Sgood, FreeTree (Fin n) (S.erase a.1) R :=
    { toFun := fun ⟨⟨T, hTr⟩, hout1⟩ =>
        -- `0` must be `T.φ a` for a unique `a : S`.
        have hex_a : ∃ a : S, T.φ a = 0 := by
          by_contra h
          push Not at h
          dsimp at hout1
          rcases T.out_other 0 h with h0 | h2 <;> omega
        let a : S := Classical.choose hex_a
        have ha0 : T.φ a = 0 := Classical.choose_spec hex_a
        have ha_good : a.1 ∈ Sgood := by
          refine Finset.mem_filter.mpr ⟨a.2, fun b hb hba hR => ?_⟩
          have hne : T.φ ⟨b, hb⟩ ≠ 0 := fun h =>
            hba (congr_arg Subtype.val (T.φ_inj (h.trans ha0.symm)))
          have htrans : Relation.TransGen T.G.Adj 0 (T.φ ⟨b, hb⟩) :=
            (Relation.reflTransGen_iff_eq_or_transGen.mp
              ((hTr ▸ T.isTree).2.2.2 _)).resolve_left hne
          exact T.no_forb a ⟨b, hb⟩ (fun h => hba (congr_arg Subtype.val h).symm) hR (ha0 ▸ htrans)
        -- `0` has a unique child `w = Fin.succ w₀`.
        have hchild : ∃! w : Fin (n + 1), T.G.Adj 0 w := by
          rw [outDegree_eq_card_filter] at hout1
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hout1
          refine ⟨w, (Finset.mem_filter.mp (hw.symm ▸ Finset.mem_singleton_self w)).2,
            fun w' hw' =>
              Finset.mem_singleton.mp (hw ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩)⟩
        let w := Classical.choose hchild
        have hw_adj : T.G.Adj 0 w := (Classical.choose_spec hchild).1
        have hw_ne0 : w ≠ 0 := fun h => T.isTree.1 0 (Relation.TransGen.single (h ▸ hw_adj))
        let w₀ : Fin n := w.pred hw_ne0
        have hw_eq : w₀.succ = w := Fin.succ_pred w hw_ne0
        let G' : Digraph (Fin n) := ⟨fun u v => T.G.Adj u.succ v.succ⟩
        have htrans' : ∀ u v : Fin n, Relation.TransGen G'.Adj u v →
            Relation.TransGen T.G.Adj u.succ v.succ := by
          intro u v h; induction h with
          | single h1 => exact Relation.TransGen.single h1
          | tail _ h1 ih => exact Relation.TransGen.tail ih h1
        have hout' : ∀ u : Fin n, outDegree G' u = outDegree T.G u.succ := fun u => by
          rw [outDegree_eq_card_filter, outDegree_eq_card_filter]
          refine Finset.card_bij (fun x _ => x.succ)
            (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
            (fun _ _ _ _ h => Fin.succ_injective _ h)
            (fun y hy => ?_)
          have hy_adj : T.G.Adj u.succ y := (Finset.mem_filter.mp hy).2
          have hy_ne0 : y ≠ 0 := fun h => T.isTree.2.1 u.succ (hTr ▸ h ▸ hy_adj)
          exact ⟨y.pred hy_ne0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa [G'] using hy_adj⟩,
            Fin.succ_pred y hy_ne0⟩
        have hreach' : ∀ v : Fin n, Relation.ReflTransGen G'.Adj w₀ v := by
          intro v
          have hv0 : v.succ ≠ 0 := Fin.succ_ne_zero v
          obtain ⟨c, ⟨h0c, hcv⟩, _⟩ := rootedTree_unique_child_reach (hTr ▸ T.isTree) hv0
          have hcw : c = w := (Classical.choose_spec hchild).2 c h0c
          rw [hcw, ← hw_eq] at hcv
          have hlift : ∀ x y : Fin (n + 1), x ≠ 0 → Relation.ReflTransGen T.G.Adj x y →
              ∀ (hx : x ≠ 0) (hy : y ≠ 0),
                Relation.ReflTransGen G'.Adj (x.pred hx) (y.pred hy) := by
            intro x y hx hxy
            induction hxy with
            | refl => intro _ _; exact Relation.ReflTransGen.refl
            | @tail p q hxp hpq ih =>
              intro hx' hq'
              have hp0 : p ≠ 0 := by
                intro hp; subst hp
                rcases Relation.ReflTransGen.cases_tail hxp with rfl | ⟨u, _, hu0⟩
                · exact hx rfl
                · exact T.isTree.2.1 u (hTr ▸ hu0)
              exact Relation.ReflTransGen.tail (ih hx' hp0) (by simpa [G'] using hpq)
          have :=
            hlift w₀.succ v.succ (Fin.succ_ne_zero _) hcv (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)
          simpa using this
        ⟨⟨a.1, ha_good⟩,
         { G := G'
           r := w₀
           φ := fun b =>
             have hbS : b.1 ∈ S := Finset.mem_of_mem_erase b.2
             have hb_ne0 : T.φ ⟨b.1, hbS⟩ ≠ 0 := fun h =>
               (Finset.ne_of_mem_erase b.2) (congr_arg Subtype.val (T.φ_inj (h.trans ha0.symm)))
             (T.φ ⟨b.1, hbS⟩).pred hb_ne0
           isTree := ⟨fun v hv => T.isTree.1 v.succ (htrans' v v hv),
             fun u hu => by
               have h0w : T.G.Adj 0 w₀.succ := hw_eq ▸ hw_adj
               have hne0 : u.succ ≠ 0 := Fin.succ_ne_zero u
               exact hne0 (((hTr ▸ T.isTree).2.2.1 w₀.succ (Fin.succ_ne_zero _)).unique hu h0w),
             fun v hv => by
               obtain ⟨u, huv, huniq⟩ := (hTr ▸ T.isTree).2.2.1 v.succ (Fin.succ_ne_zero _)
               have hu0 : u ≠ 0 := fun h => hv (Fin.succ_injective _
                 (hw_eq.symm ▸ (Classical.choose_spec hchild).2 v.succ (h ▸ huv)))
               refine ⟨u.pred hu0, by simpa [G'] using huv, fun u' hu' => ?_⟩
               have := huniq u'.succ hu'
               exact Fin.succ_injective _ (by simpa using this),
             hreach'⟩
           φ_inj := fun b₁ b₂ h => by
             have h1 := congr_arg Fin.succ h
             simp only [Fin.succ_pred] at h1
             have h2 := T.φ_inj h1
             exact Subtype.ext (congr_arg (fun x : S => x.1) h2)
           out_free := fun b => by
             rw [hout']; simpa using T.out_free ⟨b.1, Finset.mem_of_mem_erase b.2⟩
           out_other := fun v hv => by
             rw [hout']
             refine T.out_other v.succ fun b hb => ?_
             have hba : b.1 ≠ a.1 := fun h =>
               Fin.succ_ne_zero v (by rw [← hb, Subtype.ext h, ha0])
             exact hv ⟨b.1, Finset.mem_erase.mpr ⟨hba, b.2⟩⟩ (by simp [hb])
           no_forb := fun b₁ b₂ hne hR ht =>
             T.no_forb ⟨b₁.1, Finset.mem_of_mem_erase b₁.2⟩ ⟨b₂.1, Finset.mem_of_mem_erase b₂.2⟩
               (fun h => hne (Subtype.ext (congr_arg (fun x : S => x.1) h))) hR
               (by simpa using htrans' _ _ ht) }⟩
      invFun := fun ⟨⟨a, ha⟩, T'⟩ =>
        have haS : a ∈ S := (Finset.mem_filter.mp ha).1
        have ha_forb : ∀ b ∈ S, b ≠ a → ¬ R a b := (Finset.mem_filter.mp ha).2
        let G : Digraph (Fin (n + 1)) := addRootOneG T'.G T'.r
        have h0_adj : ∀ v, G.Adj 0 v ↔ v = T'.r.succ := fun v => by simp [G, addRootOneG]
        have hsucc_adj : ∀ u v : Fin n, G.Adj u.succ v.succ ↔ T'.G.Adj u v := fun u v => by
          simp [G, addRootOneG, Fin.succ_ne_zero]
        have hout0 : outDegree G 0 = 1 := by
          rw [outDegree_eq_card_filter]
          have hset : Finset.univ.filter (fun v => G.Adj 0 v) = {T'.r.succ} := by
            ext v; simp [h0_adj]
          rw [hset, Finset.card_singleton]
        have hout_succ : ∀ u : Fin n, outDegree G u.succ = outDegree T'.G u := fun u => by
          rw [outDegree_eq_card_filter, outDegree_eq_card_filter]
          refine Finset.card_bij (fun y hy => y.pred (by
              intro h; subst h; simp [G, addRootOneG, Fin.succ_ne_zero] at hy))
            (fun y hy => by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases (Finset.mem_filter.mp hy).2 with ⟨h0, _⟩ | ⟨_, _, h⟩
              · exact absurd h0 (Fin.succ_ne_zero u)
              · simpa using h)
            (fun y₁ hy₁ y₂ hy₂ h => by
              have h1 := congr_arg Fin.succ h; simpa using h1)
            (fun x hx => ⟨x.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hsucc_adj u x).mpr (Finset.mem_filter.mp hx).2⟩, by simp⟩)
        have htrans_succ : ∀ u v : Fin n, Relation.TransGen G.Adj u.succ v.succ →
            Relation.TransGen T'.G.Adj u v := by
          intro u v h
          have h' : ∀ x y, Relation.TransGen G.Adj x y → ∀ (hx : x ≠ 0) (hy : y ≠ 0),
              Relation.TransGen T'.G.Adj (x.pred hx) (y.pred hy) := by
            intro x y hxy
            induction hxy with
            | single h1 =>
              intro hx hy
              rcases h1 with ⟨rfl, _⟩ | ⟨_, _, h1'⟩
              · exact absurd rfl hx
              · exact Relation.TransGen.single h1'
            | @tail p q hxp hpq ih =>
              intro hx hq
              rcases hpq with ⟨rfl, _⟩ | ⟨hp, _, hpq'⟩
              · cases hxp with
                | single h1 =>
                  rcases h1 with ⟨rfl, _⟩ | ⟨_, h0, _⟩
                  · exact absurd rfl hx
                  · exact absurd rfl h0
                | tail _ hz0 =>
                  rcases hz0 with ⟨_, h0⟩ | ⟨_, h0, _⟩
                  · exact absurd h0 (Fin.succ_ne_zero _).symm
                  · exact absurd rfl h0
              · exact Relation.TransGen.tail (ih hx hp) hpq'
          simpa using h' u.succ v.succ h (Fin.succ_ne_zero u) (Fin.succ_ne_zero v)
        ⟨⟨{
          G := G
          r := 0
          φ := fun b =>
            if hba : b.1 = a then 0 else (T'.φ ⟨b.1, Finset.mem_erase.mpr ⟨hba, b.2⟩⟩).succ
          isTree := ⟨fun v hv => by
            by_cases hv0 : v = 0
            · subst hv0
              cases hv with
              | single h1 =>
                rcases h1 with ⟨_, h0⟩ | ⟨h0, _, _⟩
                · exact Fin.succ_ne_zero _ h0.symm
                · exact h0 rfl
              | tail _ hz0 =>
                rcases hz0 with ⟨_, h0⟩ | ⟨_, h0, _⟩
                · exact Fin.succ_ne_zero _ h0.symm
                · exact h0 rfl
            · exact T'.isTree.1 (v.pred hv0)
                (by simpa using htrans_succ (v.pred hv0) (v.pred hv0) (by simpa using hv)),
            fun u hu => by
              rcases hu with ⟨_, h0⟩ | ⟨_, h0, _⟩
              · exact Fin.succ_ne_zero _ h0.symm
              · exact h0 rfl,
            fun v hv => by
              by_cases hvr : v = T'.r.succ
              · subst hvr
                refine ⟨0, Or.inl ⟨rfl, rfl⟩, fun u hu => ?_⟩
                rcases hu with ⟨rfl, _⟩ | ⟨hu0, _, h'⟩
                · rfl
                · exact False.elim (T'.isTree.2.1 (u.pred hu0) (by simpa using h'))
              · have hne : v.pred hv ≠ T'.r := fun h => hvr (by rw [← h, Fin.succ_pred])
                obtain ⟨u', hu', huniq⟩ := T'.isTree.2.2.1 (v.pred hv) hne
                refine ⟨u'.succ, Or.inr ⟨Fin.succ_ne_zero _, hv, by simpa using hu'⟩, fun u hu =>
                  ?_⟩
                rcases hu with ⟨rfl, rfl⟩ | ⟨hu0, _, hu'2⟩
                · exact absurd rfl hvr
                · have := huniq (u.pred hu0) hu'2
                  exact (Fin.succ_pred u hu0).symm.trans (congr_arg Fin.succ this),
            fun v => by
              by_cases hv0 : v = 0
              · subst hv0; exact Relation.ReflTransGen.refl
              · have hr := T'.isTree.2.2.2 (v.pred hv0)
                have hlift : ∀ x y : Fin n, Relation.ReflTransGen T'.G.Adj x y →
                    Relation.ReflTransGen G.Adj x.succ y.succ := by
                  intro x y h; induction h with
                  | refl => exact Relation.ReflTransGen.refl
                  | tail _ h1 ih => exact Relation.ReflTransGen.tail ih ((hsucc_adj _ _).mpr h1)
                have h1 := hlift T'.r (v.pred hv0) hr
                rw [Fin.succ_pred] at h1
                exact Relation.ReflTransGen.head (Or.inl ⟨rfl, rfl⟩) h1⟩
          φ_inj := fun b₁ b₂ h => by
            by_cases h1 : b₁.1 = a <;> by_cases h2 : b₂.1 = a
            · exact Subtype.ext (h1.trans h2.symm)
            · simp [h1, h2] at h; exact absurd h.symm (Fin.succ_ne_zero _)
            · simp [h1, h2] at h
            · simp only [h1, h2, ↓reduceDIte] at h
              have h3 := T'.φ_inj (Fin.succ_injective _ h)
              exact Subtype.ext (congr_arg (fun x : S.erase a => x.1) h3)
          out_free := fun b => by
            by_cases hba : b.1 = a
            · simp [hba, hout0]
            · simp only [hba, ↓reduceDIte, hout_succ]
              exact T'.out_free ⟨b.1, Finset.mem_erase.mpr ⟨hba, b.2⟩⟩
          out_other := fun v hv => by
            have hv0 : v ≠ 0 := fun h => hv ⟨a, haS⟩ (by simp [h])
            have hv' : v = (v.pred hv0).succ := (Fin.succ_pred v hv0).symm
            rw [hv', hout_succ]
            refine T'.out_other (v.pred hv0) fun b hb => ?_
            have hba : b.1 ≠ a := Finset.ne_of_mem_erase b.2
            have hvb : (if h : b.1 = a then (0 : Fin (n + 1))
                else (T'.φ ⟨b.1, Finset.mem_erase.mpr ⟨h, Finset.mem_of_mem_erase b.2⟩⟩).succ) =
                v := by
              simp only [hba, ↓reduceDIte, hb, ← hv']
            exact hv ⟨b.1, Finset.mem_of_mem_erase b.2⟩ hvb
          no_forb := fun b₁ b₂ hne hR ht => by
            by_cases h1 : b₁.1 = a
            · exact ha_forb b₂.1 b₂.2 (fun h => hne (Subtype.ext (h1.trans h.symm))) (h1 ▸ hR)
            · by_cases h2 : b₂.1 = a
              · simp only [h1, h2, ↓reduceDIte] at ht
                cases ht with
                | single h0 =>
                  rcases h0 with ⟨_, h0'⟩ | ⟨_, h0', _⟩
                  · exact Fin.succ_ne_zero _ h0'.symm
                  · exact h0' rfl
                | tail _ hz0 =>
                  rcases hz0 with ⟨_, h0'⟩ | ⟨_, h0', _⟩
                  · exact Fin.succ_ne_zero _ h0'.symm
                  · exact h0' rfl
              · simp only [h1, h2, ↓reduceDIte] at ht
                exact T'.no_forb ⟨b₁.1, Finset.mem_erase.mpr ⟨h1, b₁.2⟩⟩
                  ⟨b₂.1, Finset.mem_erase.mpr ⟨h2, b₂.2⟩⟩
                  (fun h => hne (Subtype.ext (congr_arg (fun x : S.erase a => x.1) h))) hR
                  (htrans_succ _ _ ht) }, rfl⟩, hout0⟩
      left_inv := fun ⟨⟨T, hTr⟩, hout1⟩ => by
        apply Subtype.ext; apply Subtype.ext
        dsimp at hout1
        cases T with | mk G r φ isTree φ_inj out_free out_other no_forb =>
        dsimp at hTr hout1; subst hTr
        have hex_a : ∃ a : S, φ a = 0 := by
          by_contra h; push Not at h
          rcases out_other 0 h with h0 | h2 <;> omega
        have ha0 : φ (Classical.choose hex_a) = 0 := Classical.choose_spec hex_a
        have hchild : ∃! w : Fin (n + 1), G.Adj 0 w := by
          rw [outDegree_eq_card_filter] at hout1
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hout1
          refine ⟨w, (Finset.mem_filter.mp (hw.symm ▸ Finset.mem_singleton_self w)).2,
            fun w' hw' => Finset.mem_singleton.mp
              (hw ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩)⟩
        have hw_adj : G.Adj 0 (Classical.choose hchild) := (Classical.choose_spec hchild).1
        refine freeTree_ext (fun u v => ?_) rfl (funext fun b => ?_)
        · dsimp
          constructor
          · rintro (⟨rfl, rfl⟩ | ⟨hu, hv, h⟩)
            · simpa using hw_adj
            · simpa using h
          · intro huv
            by_cases hu0 : u = 0
            · subst hu0
              left; refine ⟨rfl, ?_⟩
              have := (Classical.choose_spec hchild).2 v huv
              simpa using this
            · have hv0 : v ≠ 0 := fun h => isTree.2.1 u (h ▸ huv)
              right; exact ⟨hu0, hv0, by simpa using huv⟩
        · dsimp
          split_ifs with hba
          · have hb : b = Classical.choose hex_a := Subtype.ext hba
            rw [hb, ha0]
          · simp
      right_inv := fun ⟨⟨a, ha⟩, T'⟩ => by
        let G := addRootOneG T'.G T'.r
        have hpair1 : ∀ (a' : Sgood) (T₁' : FreeTree (Fin n) (S.erase a'.1) R)
            (haeq : a'.1 = a),
            (∀ u v : Fin n, T₁'.G.Adj u v ↔ T'.G.Adj u v) →
            (T₁'.r = T'.r) →
            (∀ b : S.erase a, T₁'.φ ⟨b.1, by rw [haeq]; exact b.2⟩ = T'.φ b) →
            (⟨a', T₁'⟩ : Σ x : Sgood, FreeTree (Fin n) (S.erase x.1) R) = ⟨⟨a, ha⟩, T'⟩ := by
          intro ⟨a', ha'⟩ T₁' haeq hG hr hφ
          dsimp at haeq; subst haeq
          refine Sigma.ext rfl (heq_of_eq ?_)
          exact freeTree_ext hG hr (funext hφ)
        dsimp only
        refine hpair1 _ _ ?_ (fun u v => by simp [addRootOneG, Fin.succ_ne_zero]) ?_ (fun b => ?_)
        · have hex : ∃ b : S, (if hba : b.1 = a then (0 : Fin (n + 1))
              else (T'.φ ⟨b.1, Finset.mem_erase.mpr ⟨hba, b.2⟩⟩).succ) = 0 :=
            ⟨⟨a, (Finset.mem_filter.mp ha).1⟩, by simp⟩
          have hspec := Classical.choose_spec hex
          change (Classical.choose hex).1 = a
          by_contra hne
          simp only [hne, ↓reduceDIte] at hspec
          exact Fin.succ_ne_zero _ hspec
        · apply Fin.succ_injective
          simp only [Fin.succ_pred]
          exact ((Classical.choose_spec (p := fun w : Fin (n + 1) =>
            G.Adj 0 w ∧ ∀ w', G.Adj 0 w' → w' = w) _).2 T'.r.succ (Or.inl ⟨rfl, rfl⟩)).symm
        · have hba : b.1 ≠ a := Finset.ne_of_mem_erase b.2
          simp [hba] }
  rw [Nat.card_congr hbij, Nat.card_sigma]
  have : Fintype Sgood := Finset.fintypeCoeSort Sgood
  rw [← Finset.sum_attach (s := Sgood)]
  rfl

private lemma two_mul_card_freeTree_root_outDegree_two {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (R : ι → ι → Prop) (n : ℕ) :
    2 * Nat.card {z : {T : FreeTree (Fin (n + 1)) S R // T.r = 0} // outDegree z.1.G 0 = 2} =
      ∑ A ∈ S.powerset, ∑ k ∈ Finset.range (n + 1),
        n.choose k * freeTreeCount A R k * freeTreeCount (S \ A) R (n - k) := by
  classical
  let Z := {T : FreeTree (Fin (n + 1)) S R // T.r = 0}
  let Z2 := {z : Z // outDegree z.1.G 0 = 2}
  -- Ordered-child pairs `(z, w₁, w₂)` with `z ∈ Z2`, `G.Adj 0 w₁`, `G.Adj 0 w₂`, `w₁ ≠ w₂`.
  let Z2Ord := {p : Z2 × Fin (n + 1) × Fin (n + 1) //
    p.1.1.1.G.Adj 0 p.2.1 ∧ p.1.1.1.G.Adj 0 p.2.2 ∧ p.2.1 ≠ p.2.2}
  have hZ2Ord_card : Nat.card Z2Ord = 2 * Nat.card Z2 := by
    have : Fintype Z2 := Fintype.ofFinite Z2
    have : Fintype Z2Ord := Fintype.ofFinite Z2Ord
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := fun p : Z2Ord => p.1.1)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ z : Z2, (Finset.univ.filter fun p : Z2Ord => p.1.1 = z).card = 2 := by
      intro z
      have hout2 : (Finset.univ.filter fun w : Fin (n + 1) => z.1.1.G.Adj 0 w).card = 2 := by
        rw [← outDegree_eq_card_filter]; exact z.2
      obtain ⟨w₁, w₂, hne, hset⟩ := Finset.card_eq_two.mp hout2
      have hw1 : z.1.1.G.Adj 0 w₁ :=
        (Finset.mem_filter.mp (hset.symm ▸ Finset.mem_insert_self w₁ {w₂})).2
      have hw2 : z.1.1.G.Adj 0 w₂ :=
        (Finset.mem_filter.mp (hset.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self
          w₂))).2
      let p₁ : Z2Ord := ⟨(z, w₁, w₂), hw1, hw2, hne⟩
      let p₂ : Z2Ord := ⟨(z, w₂, w₁), hw2, hw1, hne.symm⟩
      have hpne : p₁ ≠ p₂ := fun h => hne (congr_arg (fun q : Z2Ord => q.1.2.1) h)
      have hfeq : Finset.univ.filter (fun p : Z2Ord => p.1.1 = z) = {p₁, p₂} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hpz
          cases p with | mk pv hpv =>
          cases pv with | mk pz pw =>
          cases pw with | mk a b =>
          dsimp at hpz; subst hpz
          have ha : a = w₁ ∨ a = w₂ := by
            have := hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hpv.1⟩
            simpa using this
          have hb : b = w₁ ∨ b = w₂ := by
            have := hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ b, hpv.2.1⟩
            simpa using this
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hpv.2.2
          · left; rfl
          · right; rfl
          · exact absurd rfl hpv.2.2
        · rintro (rfl | rfl) <;> rfl
      rw [hfeq, Finset.card_pair hpne]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  -- Bijection between `Z2Ord` and `Σ (A : S.powerset) (V₁ : Finset (Fin n)), FreeTree V₁ A R ×
  -- FreeTree (Finset.univ \ V₁) (S \ A) R`!
  let Split := Σ (A : S.powerset) (V₁ : Finset (Fin n)),
    FreeTree {x : Fin n // x ∈ V₁} A.1 R × FreeTree {x : Fin n // x ∉ V₁} (S \ A.1) R
  have hsplit_card : Nat.card Split =
      ∑ A ∈ S.powerset, ∑ k ∈ Finset.range (n + 1),
        n.choose k * freeTreeCount A R k * freeTreeCount (S \ A) R (n - k) := by
    have : ∀ (A : S.powerset) (V₁ : Finset (Fin n)),
        Nat.card (FreeTree {x : Fin n // x ∈ V₁} A.1 R ×
          FreeTree {x : Fin n // x ∉ V₁} (S \ A.1) R) =
        freeTreeCount A.1 R V₁.card * freeTreeCount (S \ A.1) R (n - V₁.card) := by
      intro A V₁
      rw [Nat.card_prod]
      have h1 : Nat.card (FreeTree {x : Fin n // x ∈ V₁} A.1 R) = freeTreeCount A.1 R V₁.card := by
        unfold freeTreeCount
        exact Nat.card_congr (FreeTree.mapEquiv (V₁.equivFin))
      have hcompl_card : (Finset.univ \ V₁).card = n - V₁.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ V₁), Finset.card_univ, Fintype.card_fin]
      have h2 : Nat.card (FreeTree {x : Fin n // x ∉ V₁} (S \ A.1) R) =
          freeTreeCount (S \ A.1) R (n - V₁.card) := by
        unfold freeTreeCount
        let ecompl : {x : Fin n // x ∉ V₁} ≃ {x : Fin n // x ∈ Finset.univ \ V₁} :=
          { toFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
            invFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_sdiff.mp hx).2⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        exact Nat.card_congr (FreeTree.mapEquiv
          (ecompl.trans ((Finset.univ \ V₁).equivFinOfCardEq hcompl_card)))
      rw [h1, h2]
    rw [Nat.card_sigma]
    simp_rw [Nat.card_sigma, this]
    rw [← Finset.sum_attach (s := S.powerset)]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Fin n))))
      (g := Finset.card) (t := Finset.range (n + 1))
      (fun V₁ _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        have := Finset.card_le_univ V₁; simpa using this)))]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hconst : ∑ V₁ ∈ Finset.univ.filter (fun V₁ : Finset (Fin n) => V₁.card = k),
        freeTreeCount A.1 R V₁.card * freeTreeCount (S \ A.1) R (n - V₁.card) =
        (Finset.univ.filter (fun V₁ : Finset (Fin n) => V₁.card = k)).card *
          (freeTreeCount A.1 R k * freeTreeCount (S \ A.1) R (n - k)) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun V₁ hV₁ => ?_
      rw [(Finset.mem_filter.mp hV₁).2]
    rw [hconst, ← mul_assoc]
    congr 1
    have hpow : Finset.univ.filter (fun V₁ : Finset (Fin n) => V₁.card = k) =
        Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
      ext V₁; simp
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  -- Construct the bijection `Z2Ord ≃ Split`!
  have hbij2 : Z2Ord ≃ Split :=
    { toFun := fun ⟨⟨⟨⟨T, hTr⟩, hout2⟩, w₁, w₂⟩, hw1, hw2, hne⟩ =>
        let V₁ : Finset (Fin n) := Finset.univ.filter fun u : Fin n =>
          Relation.ReflTransGen T.G.Adj w₁ u.succ
        let A : Finset ι := S.filter fun a =>
          ∃ ha : a ∈ S, Relation.ReflTransGen T.G.Adj w₁ (T.φ ⟨a, ha⟩)
        have hAS : A ∈ S.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
        have hw1_ne0 : w₁ ≠ 0 := fun h => T.isTree.1 0 (Relation.TransGen.single (h ▸ hw1))
        have hw2_ne0 : w₂ ≠ 0 := fun h => T.isTree.1 0 (Relation.TransGen.single (h ▸ hw2))
        have hmem_V1_iff : ∀ u : Fin n, u ∉ V₁ ↔ Relation.ReflTransGen T.G.Adj w₂ u.succ := by
          intro u
          simp only [V₁, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hnot
            obtain ⟨c, ⟨h0c, hcu⟩, _⟩ := rootedTree_unique_child_reach (hTr ▸ T.isTree)
              (Fin.succ_ne_zero u)
            have hc12 : c = w₁ ∨ c = w₂ := by
              have hout2' : (Finset.univ.filter fun w => T.G.Adj 0 w).card = 2 := by
                rw [← outDegree_eq_card_filter]; exact hout2
              obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hout2'
              have hw1m := hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w₁, hw1⟩
              have hw2m := hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w₂, hw2⟩
              have hcm := hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ c, h0c⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw1m hw2m hcm
              rcases hw1m with rfl | rfl <;> rcases hw2m with rfl | rfl
              · exact absurd rfl hne
              · exact hcm
              · exact hcm.symm
              · exact absurd rfl hne
            rcases hc12 with rfl | rfl
            · exact absurd hcu hnot
            · exact hcu
          · intro h2 h1
            have huniq := rootedTree_unique_child_reach (hTr ▸ T.isTree) (Fin.succ_ne_zero u)
            exact hne ((huniq.unique ⟨hw1, h1⟩ ⟨hw2, h2⟩))
        -- Subtree 1 on `V₁` rooted at `w₁.pred hw1_ne0`
        let G1 : Digraph {x : Fin n // x ∈ V₁} := ⟨fun u v => T.G.Adj u.1.succ v.1.succ⟩
        let G2 : Digraph {x : Fin n // x ∉ V₁} := ⟨fun u v => T.G.Adj u.1.succ v.1.succ⟩
        have hstep_V1 : ∀ u v : Fin n, u ∈ V₁ → T.G.Adj u.succ v.succ → v ∈ V₁ := by
          intro u v hu huv
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Relation.ReflTransGen.tail (Finset.mem_filter.mp hu).2 huv⟩
        have hstep_V2 : ∀ u v : Fin n, u ∉ V₁ → T.G.Adj u.succ v.succ → v ∉ V₁ := by
          intro u v hu huv
          rw [hmem_V1_iff] at hu ⊢
          exact Relation.ReflTransGen.tail hu huv
        have htrans1 : ∀ u v : {x : Fin n // x ∈ V₁}, Relation.TransGen G1.Adj u v →
            Relation.TransGen T.G.Adj u.1.succ v.1.succ := by
          intro u v h; induction h with
          | single h1 => exact Relation.TransGen.single h1
          | tail _ h1 ih => exact Relation.TransGen.tail ih h1
        have htrans2 : ∀ u v : {x : Fin n // x ∉ V₁}, Relation.TransGen G2.Adj u v →
            Relation.TransGen T.G.Adj u.1.succ v.1.succ := by
          intro u v h; induction h with
          | single h1 => exact Relation.TransGen.single h1
          | tail _ h1 ih => exact Relation.TransGen.tail ih h1
        have hout1 : ∀ u : {x : Fin n // x ∈ V₁}, outDegree G1 u = outDegree T.G u.1.succ := by
          intro u
          rw [outDegree_eq_card_filter, outDegree_eq_card_filter]
          refine Finset.card_bij (fun x _ => x.1.succ)
            (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
            (fun _ _ _ _ h => Subtype.ext (Fin.succ_injective _ h))
            (fun y hy => ?_)
          have hy_adj : T.G.Adj u.1.succ y := (Finset.mem_filter.mp hy).2
          have hy0 : y ≠ 0 := fun h => T.isTree.2.1 u.1.succ (hTr ▸ h ▸ hy_adj)
          refine ⟨⟨y.pred hy0, hstep_V1 u.1 (y.pred hy0) u.2 (by simpa using hy_adj)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [G1] using hy_adj⟩,
            by simp⟩
        have hout2' : ∀ u : {x : Fin n // x ∉ V₁}, outDegree G2 u = outDegree T.G u.1.succ := by
          intro u
          rw [outDegree_eq_card_filter, outDegree_eq_card_filter]
          refine Finset.card_bij (fun x _ => x.1.succ)
            (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
            (fun _ _ _ _ h => Subtype.ext (Fin.succ_injective _ h))
            (fun y hy => ?_)
          have hy_adj : T.G.Adj u.1.succ y := (Finset.mem_filter.mp hy).2
          have hy0 : y ≠ 0 := fun h => T.isTree.2.1 u.1.succ (hTr ▸ h ▸ hy_adj)
          refine ⟨⟨y.pred hy0, hstep_V2 u.1 (y.pred hy0) u.2 (by simpa using hy_adj)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [G2] using hy_adj⟩,
            by simp⟩
        have hφ_ne0 : ∀ a : S, T.φ a ≠ 0 := fun a h => by
          dsimp at hout2
          have := T.out_free a; rw [h, hout2] at this; omega
        have hT1 : FreeTree {x : Fin n // x ∈ V₁} A R :=
          { G := G1
            r := ⟨w₁.pred hw1_ne0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simp only [Fin.succ_pred]; exact Relation.ReflTransGen.refl⟩⟩
            φ := fun a =>
              have haS : a.1 ∈ S := (Finset.mem_filter.mp a.2).1
              ⟨(T.φ ⟨a.1, haS⟩).pred (hφ_ne0 ⟨a.1, haS⟩),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  simpa using (Finset.mem_filter.mp a.2).2.2⟩⟩
            isTree := ⟨fun u hu => T.isTree.1 u.1.succ (htrans1 u u hu),
              fun u hu => Fin.succ_ne_zero u.1
                (((hTr ▸ T.isTree).2.2.1 w₁ hw1_ne0).unique (by simpa [G1] using hu) hw1),
              fun v hv => by
                have hvw1 : v.1.succ ≠ w₁ := fun h => hv (Subtype.ext (by simp [← h]))
                obtain ⟨u, huv, huniq⟩ := (hTr ▸ T.isTree).2.2.1 v.1.succ (Fin.succ_ne_zero _)
                have hu0 : u ≠ 0 := by
                  intro hu; subst hu
                  have :=
                    (rootedTree_unique_child_reach (hTr ▸ T.isTree) (Fin.succ_ne_zero v.1)).unique
                    ⟨huv, Relation.ReflTransGen.refl⟩ ⟨hw1, (Finset.mem_filter.mp v.2).2⟩
                  exact hvw1 this
                have huV1 : u.pred hu0 ∈ V₁ := by
                  have hv1 := (Finset.mem_filter.mp v.2).2
                  rcases Relation.ReflTransGen.cases_tail hv1 with h | ⟨p, hw1p, hpv⟩
                  · exact False.elim (hvw1 h)
                  · have hpu : p = u :=
                    ((hTr ▸ T.isTree).2.2.1 v.1.succ (Fin.succ_ne_zero _)).unique hpv huv
                    subst hpu
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hw1p⟩
                refine ⟨⟨u.pred hu0, huV1⟩, by simpa [G1] using huv, fun u' hu' => ?_⟩
                exact Subtype.ext (Fin.succ_injective _ (by simpa using huniq u'.1.succ hu')),
              fun v => by
                have hv1 := (Finset.mem_filter.mp v.2).2
                have hlift : ∀ y, Relation.ReflTransGen T.G.Adj w₁ y →
                    ∀ (hy : y ≠ 0) (hyV : y.pred hy ∈ V₁),
                      Relation.ReflTransGen G1.Adj
                        ⟨w₁.pred hw1_ne0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                          simp only [Fin.succ_pred]; exact Relation.ReflTransGen.refl⟩⟩
                        ⟨y.pred hy, hyV⟩ := by
                  intro y hy
                  induction hy with
                  | refl => intro _ _; exact Relation.ReflTransGen.refl
                  | @tail p q hw1p hpq ih =>
                    intro hq hqV
                    have hp0 : p ≠ 0 := fun h => by
                      subst h
                      rcases Relation.ReflTransGen.cases_tail hw1p with h1 | ⟨z, _, hz0⟩
                      · exact hw1_ne0 h1.symm
                      · exact T.isTree.2.1 z (hTr ▸ hz0)
                    have hpV : p.pred hp0 ∈ V₁ :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hw1p⟩
                    exact Relation.ReflTransGen.tail (ih hp0 hpV) (by simpa [G1] using hpq)
                have := hlift v.1.succ hv1 (Fin.succ_ne_zero v.1) (by simp)
                simpa using this⟩
            φ_inj := fun a b h => by
              have h1 := congr_arg (fun z : {x : Fin n // x ∈ V₁} => z.1.succ) h
              simp only [Fin.succ_pred] at h1
              have h2 := T.φ_inj h1
              exact Subtype.ext (congr_arg (fun x : S => x.1) h2)
            out_free := fun a => by
              rw [hout1]; simpa using T.out_free ⟨a.1, (Finset.mem_filter.mp a.2).1⟩
            out_other := fun u hu => by
              rw [hout1]
              refine T.out_other u.1.succ fun a ha => ?_
              have haA : a.1 ∈ A := Finset.mem_filter.mpr ⟨a.2, a.2, by
                rw [ha]; exact (Finset.mem_filter.mp u.2).2⟩
              exact hu ⟨a.1, haA⟩ (Subtype.ext (by simp [ha]))
            no_forb := fun a b hne hR ht =>
              T.no_forb ⟨a.1, (Finset.mem_filter.mp a.2).1⟩ ⟨b.1, (Finset.mem_filter.mp b.2).1⟩
                (fun h => hne (Subtype.ext (congr_arg (fun x : S => x.1) h))) hR
                (by simpa using htrans1 _ _ ht) }
        have hw2_notV1 : w₂.pred hw2_ne0 ∉ V₁ :=
          (hmem_V1_iff (w₂.pred hw2_ne0)).mpr (by
            simp only [Fin.succ_pred]; exact Relation.ReflTransGen.refl)
        have hT2 : FreeTree {x : Fin n // x ∉ V₁} (S \ A) R :=
          { G := G2
            r := ⟨w₂.pred hw2_ne0, hw2_notV1⟩
            φ := fun a =>
              have haS : a.1 ∈ S := (Finset.mem_sdiff.mp a.2).1
              have ha_notA : a.1 ∉ A := (Finset.mem_sdiff.mp a.2).2
              have ha_notV1 : (T.φ ⟨a.1, haS⟩).pred (hφ_ne0 ⟨a.1, haS⟩) ∉ V₁ := by
                intro hmem
                exact ha_notA (Finset.mem_filter.mpr ⟨haS, haS, by
                  simpa using (Finset.mem_filter.mp hmem).2⟩)
              ⟨(T.φ ⟨a.1, haS⟩).pred (hφ_ne0 ⟨a.1, haS⟩), ha_notV1⟩
            isTree := ⟨fun u hu => T.isTree.1 u.1.succ (htrans2 u u hu),
              fun u hu => Fin.succ_ne_zero u.1
                (((hTr ▸ T.isTree).2.2.1 w₂ hw2_ne0).unique (by simpa [G2] using hu) hw2),
              fun v hv => by
                have hvw2 : v.1.succ ≠ w₂ := fun h => hv (Subtype.ext (by simp [← h]))
                obtain ⟨u, huv, huniq⟩ := (hTr ▸ T.isTree).2.2.1 v.1.succ (Fin.succ_ne_zero _)
                have hv2 := (hmem_V1_iff v.1).mp v.2
                have hu0 : u ≠ 0 := by
                  intro hu; subst hu
                  have :=
                    (rootedTree_unique_child_reach (hTr ▸ T.isTree) (Fin.succ_ne_zero v.1)).unique
                    ⟨huv, Relation.ReflTransGen.refl⟩ ⟨hw2, hv2⟩
                  exact hvw2 this
                have huV2 : u.pred hu0 ∉ V₁ := by
                  rcases Relation.ReflTransGen.cases_tail hv2 with h | ⟨p, hw2p, hpv⟩
                  · exact False.elim (hvw2 h)
                  · have hpu : p = u :=
                    ((hTr ▸ T.isTree).2.2.1 v.1.succ (Fin.succ_ne_zero _)).unique hpv huv
                    subst hpu
                    exact (hmem_V1_iff _).mpr (by simpa using hw2p)
                refine ⟨⟨u.pred hu0, huV2⟩, by simpa [G2] using huv, fun u' hu' => ?_⟩
                exact Subtype.ext (Fin.succ_injective _ (by simpa using huniq u'.1.succ hu')),
              fun v => by
                have hv2 := (hmem_V1_iff v.1).mp v.2
                have hlift : ∀ y, Relation.ReflTransGen T.G.Adj w₂ y →
                    ∀ (hy : y ≠ 0) (hyV : y.pred hy ∉ V₁),
                      Relation.ReflTransGen G2.Adj ⟨w₂.pred hw2_ne0, hw2_notV1⟩ ⟨y.pred hy, hyV⟩ :=
                        by
                  intro y hy
                  induction hy with
                  | refl => intro _ _; exact Relation.ReflTransGen.refl
                  | @tail p q hw2p hpq ih =>
                    intro hq hqV
                    have hp0 : p ≠ 0 := fun h => by
                      subst h
                      rcases Relation.ReflTransGen.cases_tail hw2p with h1 | ⟨z, _, hz0⟩
                      · exact hw2_ne0 h1.symm
                      · exact T.isTree.2.1 z (hTr ▸ hz0)
                    have hpV : p.pred hp0 ∉ V₁ := (hmem_V1_iff _).mpr (by simpa using hw2p)
                    exact Relation.ReflTransGen.tail (ih hp0 hpV) (by simpa [G2] using hpq)
                have := hlift v.1.succ hv2 (Fin.succ_ne_zero v.1) (by simpa using v.2)
                simpa using this⟩
            φ_inj := fun a b h => by
              have h1 := congr_arg (fun z : {x : Fin n // x ∉ V₁} => z.1.succ) h
              simp only [Fin.succ_pred] at h1
              have h2 := T.φ_inj h1
              exact Subtype.ext (congr_arg (fun x : S => x.1) h2)
            out_free := fun a => by
              rw [hout2']; simpa using T.out_free ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩
            out_other := fun u hu => by
              rw [hout2']
              refine T.out_other u.1.succ fun a ha => ?_
              have ha_notA : a.1 ∉ A := fun hA =>
                u.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  rw [← ha]; exact (Finset.mem_filter.mp hA).2.2⟩)
              exact hu ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha_notA⟩⟩ (Subtype.ext (by simp [ha]))
            no_forb := fun a b hne hR ht =>
              T.no_forb ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩ ⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩
                (fun h => hne (Subtype.ext (congr_arg (fun x : S => x.1) h))) hR
                (by simpa using htrans2 _ _ ht) }
        ⟨⟨A, hAS⟩, V₁, hT1, hT2⟩
      invFun := fun ⟨⟨A, hAS⟩, V₁, T₁, T₂⟩ =>
        have hAS' : A ⊆ S := Finset.mem_powerset.mp hAS
        let G : Digraph (Fin (n + 1)) := addRootTwoG V₁ T₁.G T₁.r T₂.G T₂.r
        have hr_ne : T₁.r.1.succ ≠ T₂.r.1.succ := fun h =>
          T₂.r.2 (Fin.succ_injective _ h ▸ T₁.r.2)
        have h0_adj : ∀ v, G.Adj 0 v ↔ v = T₁.r.1.succ ∨ v = T₂.r.1.succ := fun v => by
          simp [G, addRootTwoG]
        have hout0 : outDegree G 0 = 2 := by
          rw [outDegree_eq_card_filter]
          have hset : Finset.univ.filter (fun v => G.Adj 0 v) = {T₁.r.1.succ, T₂.r.1.succ} := by
            ext v; simp [h0_adj]
          rw [hset, Finset.card_pair hr_ne]
        have hno_cross12 : ∀ u v : Fin (n + 1), G.Adj u v →
            ∀ (hu : u ≠ 0) (hu1 : u.pred hu ∈ V₁),
              ∃ (hv : v ≠ 0) (hv1 : v.pred hv ∈ V₁), T₁.G.Adj ⟨u.pred hu, hu1⟩ ⟨v.pred hv, hv1⟩ :=
                by
          intro u v huv hu hu1
          rcases huv with ⟨rfl, _⟩ | ⟨_, hv, ⟨_, hv1, h1⟩ | ⟨hu2, _, _⟩⟩
          · exact absurd rfl hu
          · exact ⟨hv, hv1, h1⟩
          · exact absurd hu1 hu2
        have hno_cross21 : ∀ u v : Fin (n + 1), G.Adj u v →
            ∀ (hu : u ≠ 0) (hu2 : u.pred hu ∉ V₁),
              ∃ (hv : v ≠ 0) (hv2 : v.pred hv ∉ V₁), T₂.G.Adj ⟨u.pred hu, hu2⟩ ⟨v.pred hv, hv2⟩ :=
                by
          intro u v huv hu hu2
          rcases huv with ⟨rfl, _⟩ | ⟨_, hv, ⟨hu1, _, _⟩ | ⟨_, hv2, h2⟩⟩
          · exact absurd rfl hu
          · exact absurd hu1 hu2
          · exact ⟨hv, hv2, h2⟩
        have htrans1 : ∀ u v : Fin (n + 1), Relation.TransGen G.Adj u v →
            ∀ (hu : u ≠ 0) (hu1 : u.pred hu ∈ V₁),
              ∃ (hv : v ≠ 0) (hv1 : v.pred hv ∈ V₁),
                Relation.TransGen T₁.G.Adj ⟨u.pred hu, hu1⟩ ⟨v.pred hv, hv1⟩ := by
          intro u v h
          induction h with
          | single h1 =>
            intro hu hu1
            obtain ⟨hv, hv1, h1'⟩ := hno_cross12 _ _ h1 hu hu1
            exact ⟨hv, hv1, Relation.TransGen.single h1'⟩
          | tail _ h1 ih =>
            intro hu hu1
            obtain ⟨hp, hp1, hup⟩ := ih hu hu1
            obtain ⟨hq, hq1, hpq⟩ := hno_cross12 _ _ h1 hp hp1
            exact ⟨hq, hq1, Relation.TransGen.tail hup hpq⟩
        have htrans2 : ∀ u v : Fin (n + 1), Relation.TransGen G.Adj u v →
            ∀ (hu : u ≠ 0) (hu2 : u.pred hu ∉ V₁),
              ∃ (hv : v ≠ 0) (hv2 : v.pred hv ∉ V₁),
                Relation.TransGen T₂.G.Adj ⟨u.pred hu, hu2⟩ ⟨v.pred hv, hv2⟩ := by
          intro u v h
          induction h with
          | single h1 =>
            intro hu hu2
            obtain ⟨hv, hv2, h1'⟩ := hno_cross21 _ _ h1 hu hu2
            exact ⟨hv, hv2, Relation.TransGen.single h1'⟩
          | tail _ h1 ih =>
            intro hu hu2
            obtain ⟨hp, hp2, hup⟩ := ih hu hu2
            obtain ⟨hq, hq2, hpq⟩ := hno_cross21 _ _ h1 hp hp2
            exact ⟨hq, hq2, Relation.TransGen.tail hup hpq⟩
        have hout_V1 : ∀ u : {x : Fin n // x ∈ V₁}, outDegree G u.1.succ = outDegree T₁.G u := by
          intro u
          rw [outDegree_eq_card_filter, outDegree_eq_card_filter]
          refine Finset.card_bij (fun y hy =>
            ⟨y.pred (hno_cross12 _ _ (Finset.mem_filter.mp hy).2 (Fin.succ_ne_zero _) (by simp)).1,
             (hno_cross12 _ _ (Finset.mem_filter.mp hy).2 (Fin.succ_ne_zero _) (by simp)).2.1⟩)
            (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have :=
                (hno_cross12 _ _ (Finset.mem_filter.mp hy).2 (Fin.succ_ne_zero _) (by simp)).2.2
              simpa using this⟩)
            (fun y₁ _ y₂ _ h => by
              have h1 := congr_arg (fun z : {x : Fin n // x ∈ V₁} => z.1.succ) h; simpa using h1)
            (fun x hx => ⟨x.1.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Or.inr ⟨Fin.succ_ne_zero _, Fin.succ_ne_zero _, Or.inl ⟨by simp, by simp,
                by simpa using (Finset.mem_filter.mp hx).2⟩⟩⟩, by simp⟩)
        have hout_V2 : ∀ u : {x : Fin n // x ∉ V₁}, outDegree G u.1.succ = outDegree T₂.G u := by
          intro u
          rw [outDegree_eq_card_filter, outDegree_eq_card_filter]
          refine Finset.card_bij (fun y hy =>
            ⟨y.pred (hno_cross21 _ _ (Finset.mem_filter.mp hy).2 (Fin.succ_ne_zero _) (by simpa
              using u.2)).1,
             (hno_cross21 _ _ (Finset.mem_filter.mp hy).2 (Fin.succ_ne_zero _) (by simpa using
               u.2)).2.1⟩)
            (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have :=
                (hno_cross21 _ _ (Finset.mem_filter.mp hy).2 (Fin.succ_ne_zero _) (by simpa using
                  u.2)).2.2
              simpa using this⟩)
            (fun y₁ _ y₂ _ h => by
              have h1 := congr_arg (fun z : {x : Fin n // x ∉ V₁} => z.1.succ) h; simpa using h1)
            (fun x hx => ⟨x.1.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Or.inr ⟨Fin.succ_ne_zero _, Fin.succ_ne_zero _, Or.inr ⟨by simpa using u.2,
                by simpa using x.2,
                by simpa using (Finset.mem_filter.mp hx).2⟩⟩⟩, by simp⟩)
        let T : FreeTree (Fin (n + 1)) S R :=
          { G := G
            r := 0
            φ := fun a =>
              if haA : a.1 ∈ A then (T₁.φ ⟨a.1, haA⟩).1.succ
              else (T₂.φ ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, haA⟩⟩).1.succ
            isTree := ⟨fun v hv => by
              by_cases hv0 : v = 0
              · subst hv0
                cases hv with
                | single h1 =>
                  rcases h1 with ⟨_, h0 | h0⟩ | ⟨h0, _, _⟩
                  · exact Fin.succ_ne_zero _ h0.symm
                  · exact Fin.succ_ne_zero _ h0.symm
                  · exact h0 rfl
                | tail _ hz0 =>
                  rcases hz0 with ⟨_, h0 | h0⟩ | ⟨_, h0, _⟩
                  · exact Fin.succ_ne_zero _ h0.symm
                  · exact Fin.succ_ne_zero _ h0.symm
                  · exact h0 rfl
              · by_cases hv1 : v.pred hv0 ∈ V₁
                · obtain ⟨_, _, ht⟩ := htrans1 v v hv hv0 hv1
                  exact T₁.isTree.1 _ ht
                · obtain ⟨_, _, ht⟩ := htrans2 v v hv hv0 hv1
                  exact T₂.isTree.1 _ ht,
              fun u hu => by
                rcases hu with ⟨_, h0 | h0⟩ | ⟨_, h0, _⟩
                · exact Fin.succ_ne_zero _ h0.symm
                · exact Fin.succ_ne_zero _ h0.symm
                · exact h0 rfl,
              fun v hv => by
                by_cases h1 : v = T₁.r.1.succ
                · subst h1
                  refine ⟨0, Or.inl ⟨rfl, Or.inl rfl⟩, fun u hu => ?_⟩
                  rcases hu with ⟨rfl, _⟩ | ⟨hu0, _, ⟨hu1, hv1, h'⟩ | ⟨_, hv2, _⟩⟩
                  · rfl
                  · exact False.elim (T₁.isTree.2.1 ⟨u.pred hu0, hu1⟩ (by simpa using h'))
                  · exact absurd (by simp) hv2
                · by_cases h2 : v = T₂.r.1.succ
                  · subst h2
                    refine ⟨0, Or.inl ⟨rfl, Or.inr rfl⟩, fun u hu => ?_⟩
                    rcases hu with ⟨rfl, _⟩ | ⟨hu0, _, ⟨_, hv1, _⟩ | ⟨hu2, hv2, h'⟩⟩
                    · rfl
                    · exact absurd hv1 (by simpa using T₂.r.2)
                    · exact False.elim (T₂.isTree.2.1 ⟨u.pred hu0, hu2⟩ (by simpa using h'))
                  · by_cases hv1 : v.pred hv ∈ V₁
                    · have hne : (⟨v.pred hv, hv1⟩ : {x : Fin n // x ∈ V₁}) ≠ T₁.r := fun h =>
                        h1 (by have :=
                          congr_arg (fun z : {x : Fin n // x ∈ V₁} => z.1.succ) h; simpa using this)
                      obtain ⟨u', hu', huniq⟩ := T₁.isTree.2.2.1 ⟨v.pred hv, hv1⟩ hne
                      refine ⟨u'.1.succ, Or.inr ⟨Fin.succ_ne_zero _, hv, Or.inl ⟨by simp, hv1,
                        by simpa using hu'⟩⟩,
                        fun u hu => ?_⟩
                      rcases hu with ⟨rfl, rfl | rfl⟩ | ⟨hu0, _, ⟨hu1, _, h'⟩ | ⟨_, hv2, _⟩⟩
                      · exact absurd rfl h1
                      · exact absurd rfl h2
                      · have := huniq ⟨u.pred hu0, hu1⟩ h'
                        have hval := congr_arg (fun z : {x : Fin n // x ∈ V₁} => z.1.succ) this
                        simpa using hval
                      · exact absurd hv1 hv2
                    · have hne : (⟨v.pred hv, hv1⟩ : {x : Fin n // x ∉ V₁}) ≠ T₂.r := fun h =>
                        h2 (by have :=
                          congr_arg (fun z : {x : Fin n // x ∉ V₁} => z.1.succ) h; simpa using this)
                      obtain ⟨u', hu', huniq⟩ := T₂.isTree.2.2.1 ⟨v.pred hv, hv1⟩ hne
                      refine ⟨u'.1.succ, Or.inr ⟨Fin.succ_ne_zero _, hv,
                        Or.inr ⟨by simpa using u'.2, hv1, by simpa using hu'⟩⟩,
                        fun u hu => ?_⟩
                      rcases hu with ⟨rfl, rfl | rfl⟩ | ⟨hu0, _, ⟨_, hv1', _⟩ | ⟨hu2, _, h'⟩⟩
                      · exact absurd rfl h1
                      · exact absurd rfl h2
                      · exact absurd hv1' hv1
                      · have := huniq ⟨u.pred hu0, hu2⟩ h'
                        have hval := congr_arg (fun z : {x : Fin n // x ∉ V₁} => z.1.succ) this
                        simpa using hval,
              fun v => by
                by_cases hv0 : v = 0
                · subst hv0; exact Relation.ReflTransGen.refl
                · by_cases hv1 : v.pred hv0 ∈ V₁
                  · have hlift : ∀ x y : {x : Fin n // x ∈ V₁}, Relation.ReflTransGen T₁.G.Adj x y →
                        Relation.ReflTransGen G.Adj x.1.succ y.1.succ := by
                      intro x y h; induction h with
                      | refl => exact Relation.ReflTransGen.refl
                      | @tail p q _ h1 ih =>
                        exact Relation.ReflTransGen.tail ih (Or.inr ⟨Fin.succ_ne_zero _,
                          Fin.succ_ne_zero _,
                          Or.inl ⟨by simp [p.2], by simp [q.2], by simpa using h1⟩⟩)
                    have h1 := hlift T₁.r ⟨v.pred hv0, hv1⟩ (T₁.isTree.2.2.2 _)
                    have h01 : G.Adj 0 T₁.r.1.succ := Or.inl ⟨rfl, Or.inl rfl⟩
                    simpa using Relation.ReflTransGen.head h01 h1
                  · have hlift : ∀ x y : {x : Fin n // x ∉ V₁}, Relation.ReflTransGen T₂.G.Adj x y →
                        Relation.ReflTransGen G.Adj x.1.succ y.1.succ := by
                      intro x y h; induction h with
                      | refl => exact Relation.ReflTransGen.refl
                      | @tail p q _ h1 ih =>
                        exact Relation.ReflTransGen.tail ih (Or.inr ⟨Fin.succ_ne_zero _,
                          Fin.succ_ne_zero _,
                          Or.inr ⟨by simp [p.2], by simp [q.2], by simpa using h1⟩⟩)
                    have h2 := hlift T₂.r ⟨v.pred hv0, hv1⟩ (T₂.isTree.2.2.2 _)
                    have h02 : G.Adj 0 T₂.r.1.succ := Or.inl ⟨rfl, Or.inr rfl⟩
                    simpa using Relation.ReflTransGen.head h02 h2⟩
            φ_inj := fun a b h => by
              by_cases ha : a.1 ∈ A <;> by_cases hb : b.1 ∈ A
              · simp only [ha, hb, ↓reduceDIte] at h
                have h1 := T₁.φ_inj (Subtype.ext (Fin.succ_injective _ h))
                exact Subtype.ext (congr_arg (fun x : A => x.1) h1)
              · simp only [ha, hb, ↓reduceDIte] at h
                exact absurd (Fin.succ_injective _ h ▸ (T₁.φ ⟨a.1, ha⟩).2)
                  (T₂.φ ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, hb⟩⟩).2
              · simp only [ha, hb, ↓reduceDIte] at h
                exact absurd (Fin.succ_injective _ h.symm ▸ (T₁.φ ⟨b.1, hb⟩).2)
                  (T₂.φ ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩).2
              · simp only [ha, hb, ↓reduceDIte] at h
                have h1 := T₂.φ_inj (Subtype.ext (Fin.succ_injective _ h))
                exact Subtype.ext (congr_arg (fun x : ↥(S \ A) => x.1) h1)
            out_free := fun a => by
              by_cases ha : a.1 ∈ A
              · simp only [ha, ↓reduceDIte, hout_V1]; exact T₁.out_free ⟨a.1, ha⟩
              · simp only [ha, ↓reduceDIte, hout_V2]
                exact T₂.out_free ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩
            out_other := fun v hv => by
              by_cases hv0 : v = 0
              · subst hv0; exact Or.inr hout0
              · by_cases hv1 : v.pred hv0 ∈ V₁
                · rw [← Fin.succ_pred v hv0, hout_V1 ⟨v.pred hv0, hv1⟩]
                  refine T₁.out_other ⟨v.pred hv0, hv1⟩ fun a ha => ?_
                  exact hv ⟨a.1, hAS' a.2⟩ (by simp [a.2, ha])
                · rw [← Fin.succ_pred v hv0, hout_V2 ⟨v.pred hv0, hv1⟩]
                  refine T₂.out_other ⟨v.pred hv0, hv1⟩ fun a ha => ?_
                  exact hv ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩
                    (by simp [(Finset.mem_sdiff.mp a.2).2, ha])
            no_forb := fun a b hne hR ht => by
              by_cases ha : a.1 ∈ A <;> by_cases hb : b.1 ∈ A
              · simp only [ha, hb, ↓reduceDIte] at ht
                obtain ⟨_, _, ht'⟩ := htrans1 _ _ ht (Fin.succ_ne_zero _) (by simp)
                exact T₁.no_forb ⟨a.1, ha⟩ ⟨b.1, hb⟩
                  (fun h => hne (Subtype.ext (congr_arg (fun x : A =>
                    x.1) h))) hR (by simpa using ht')
              · simp only [ha, hb, ↓reduceDIte] at ht
                obtain ⟨_, hb1, _⟩ := htrans1 _ _ ht (Fin.succ_ne_zero _) (by simp)
                exact (T₂.φ ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, hb⟩⟩).2 (by simpa using hb1)
              · simp only [ha, hb, ↓reduceDIte] at ht
                obtain ⟨_, hb2, _⟩ := htrans2 _ _ ht (Fin.succ_ne_zero _)
                  (by simp [(T₂.φ ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩).2])
                exact hb2 (by simp)
              · simp only [ha, hb, ↓reduceDIte] at ht
                obtain ⟨_, _, ht'⟩ := htrans2 _ _ ht (Fin.succ_ne_zero _)
                  (by simp [(T₂.φ ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩).2])
                exact T₂.no_forb ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩
                  ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, hb⟩⟩
                  (fun h => hne (Subtype.ext (congr_arg (fun x : ↥(S \ A) => x.1) h))) hR
                  (by simpa using ht') }
        ⟨⟨⟨⟨T, rfl⟩, hout0⟩, T₁.r.1.succ, T₂.r.1.succ⟩,
          Or.inl ⟨rfl, Or.inl rfl⟩, Or.inl ⟨rfl, Or.inr rfl⟩, hr_ne⟩
      left_inv := fun ⟨⟨⟨⟨T, hTr⟩, hout2⟩, w₁, w₂⟩, hw1, hw2, hne⟩ => by
        apply Subtype.ext; refine Prod.ext (Subtype.ext (Subtype.ext ?_)) (Prod.ext (by simp) (by
          simp))
        cases T with | mk G r φ isTree φ_inj out_free out_other no_forb =>
        dsimp at hTr hout2; subst hTr
        refine freeTree_ext (fun u v => ?_) rfl (funext fun a => ?_)
        · dsimp
          constructor
          · rintro (⟨rfl, rfl | rfl⟩ | ⟨hu, hv, ⟨_, _, h1⟩ | ⟨_, _, h2⟩⟩)
            · simpa using hw1
            · simpa using hw2
            · simpa using h1
            · simpa using h2
          · intro huv
            by_cases hu0 : u = 0
            · subst hu0
              left; refine ⟨rfl, ?_⟩
              have hout2' : (Finset.univ.filter fun w => G.Adj 0 w).card = 2 := by
                rw [← outDegree_eq_card_filter]; exact hout2
              obtain ⟨a, b, _, hset⟩ := Finset.card_eq_two.mp hout2'
              have hw1m := hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w₁, hw1⟩
              have hw2m := hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w₂, hw2⟩
              have hvm := hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw1m hw2m hvm
              rcases hw1m with rfl | rfl <;> rcases hw2m with rfl | rfl
              · exact absurd rfl hne
              · simp only [Fin.succ_pred]; exact hvm
              · simp only [Fin.succ_pred]; exact hvm.symm
              · exact absurd rfl hne
            · have hv0 : v ≠ 0 := fun h => isTree.2.1 u (h ▸ huv)
              right; refine ⟨hu0, hv0, ?_⟩
              by_cases hu1 : Relation.ReflTransGen G.Adj w₁ u
              · left
                refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hu1⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    by simpa using Relation.ReflTransGen.tail hu1 huv⟩, by simpa using huv⟩
              · right
                have hv1 : ¬ Relation.ReflTransGen G.Adj w₁ v := fun hv1 => by
                  rcases Relation.ReflTransGen.cases_tail hv1 with h | ⟨p, hw1p, hpv⟩
                  · exact hu0 ((isTree.2.2.1 w₁ (fun h0 =>
                    isTree.1 0 (Relation.TransGen.single (h0 ▸ hw1)))).unique
                      (h ▸ huv) hw1)
                  · have hpu : p = u := (isTree.2.2.1 v hv0).unique hpv huv
                    exact hu1 (hpu ▸ hw1p)
                refine ⟨fun h => hu1 (by simpa using (Finset.mem_filter.mp h).2),
                  fun h => hv1 (by simpa using (Finset.mem_filter.mp h).2), by simpa using huv⟩
        · dsimp
          split_ifs with ha <;> simp
      right_inv := fun ⟨⟨A, hAS⟩, V₁, T₁, T₂⟩ => by
        let G := addRootTwoG V₁ T₁.G T₁.r T₂.G T₂.r
        have hreach_iff : ∀ u : Fin n,
            Relation.ReflTransGen G.Adj T₁.r.1.succ u.succ ↔ u ∈ V₁ := by
          intro u
          constructor
          · intro h
            rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with heq | ht
            · exact Fin.succ_injective _ heq ▸ T₁.r.2
            · have hstep : ∀ x y, Relation.TransGen G.Adj x y →
                  ∀ (hx : x ≠ 0), x.pred hx ∈ V₁ → ∃ (hy : y ≠ 0), y.pred hy ∈ V₁ := by
                intro x y hxy
                induction hxy with
                | single h1 =>
                  intro hx hx1
                  rcases h1 with ⟨rfl, _⟩ | ⟨_, hy, ⟨_, hy1, _⟩ | ⟨hx2, _, _⟩⟩
                  · exact absurd rfl hx
                  · exact ⟨hy, hy1⟩
                  · exact absurd hx1 hx2
                | tail _ h1 ih =>
                  intro hx hx1
                  obtain ⟨hp, hp1⟩ := ih hx hx1
                  rcases h1 with ⟨rfl, _⟩ | ⟨_, hq, ⟨_, hq1, _⟩ | ⟨hp2, _, _⟩⟩
                  · exact absurd rfl hp
                  · exact ⟨hq, hq1⟩
                  · exact absurd hp1 hp2
              obtain ⟨_, hu1⟩ := hstep _ _ ht (Fin.succ_ne_zero _) (by simp)
              simpa using hu1
          · intro hu1
            have hlift : ∀ x y : {x : Fin n // x ∈ V₁}, Relation.ReflTransGen T₁.G.Adj x y →
                Relation.ReflTransGen G.Adj x.1.succ y.1.succ := by
              intro x y h; induction h with
              | refl => exact Relation.ReflTransGen.refl
              | @tail p q _ h1 ih =>
                exact Relation.ReflTransGen.tail ih (Or.inr ⟨Fin.succ_ne_zero _, Fin.succ_ne_zero _,
                  Or.inl ⟨by simp [p.2], by simp [q.2], by simpa using h1⟩⟩)
            exact hlift T₁.r ⟨u, hu1⟩ (T₁.isTree.2.2.2 _)
        have hV1_eq : Finset.univ.filter (fun u : Fin n =>
            Relation.ReflTransGen G.Adj T₁.r.1.succ u.succ) = V₁ := by
          ext u; simp [hreach_iff]
        have hA_eq : S.filter (fun a => ∃ ha : a ∈ S,
            Relation.ReflTransGen G.Adj T₁.r.1.succ
              (if haA : a ∈ A then (T₁.φ ⟨a, haA⟩).1.succ
                else (T₂.φ ⟨a, Finset.mem_sdiff.mpr ⟨ha, haA⟩⟩).1.succ)) = A := by
          ext a
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨haS, _, hr⟩
            by_contra haA
            simp only [haA, ↓reduceDIte] at hr
            exact (T₂.φ ⟨a, Finset.mem_sdiff.mpr ⟨haS, haA⟩⟩).2 ((hreach_iff _).mp hr)
          · intro haA
            have haS : a ∈ S := Finset.mem_powerset.mp hAS haA
            refine ⟨haS, haS, ?_⟩
            simp only [haA, ↓reduceDIte]
            exact (hreach_iff _).mpr (T₁.φ ⟨a, haA⟩).2
        -- Prove equality of the `Split` sigma-triple via a clean dependent helper.
        have hpair : ∀ (A'' : Finset ι) (hA'' : A'' ∈ S.powerset) (V'' : Finset (Fin n))
            (T1' : FreeTree {x : Fin n // x ∈ V''} A'' R)
            (T2' : FreeTree {x : Fin n // x ∉ V''} (S \ A'') R)
            (hAeq : A'' = A) (hVeq : V'' = V₁),
            (∀ u v : {x : Fin n // x ∈ V₁},
              T1'.G.Adj ⟨u.1, by rw [hVeq]; exact u.2⟩ ⟨v.1, by rw [hVeq]; exact v.2⟩ ↔
                T₁.G.Adj u v) →
            (T1'.r.1 = T₁.r.1) →
            (∀ a : A, (T1'.φ ⟨a.1, by rw [hAeq]; exact a.2⟩).1 = (T₁.φ a).1) →
            (∀ u v : {x : Fin n // x ∉ V₁},
              T2'.G.Adj ⟨u.1, by rw [hVeq]; exact u.2⟩ ⟨v.1, by rw [hVeq]; exact v.2⟩ ↔
                T₂.G.Adj u v) →
            (T2'.r.1 = T₂.r.1) →
            (∀ a : ↥(S \ A), (T2'.φ ⟨a.1, by rw [hAeq]; exact a.2⟩).1 = (T₂.φ a).1) →
            (⟨⟨A'', hA''⟩, V'', T1', T2'⟩ : Split) = ⟨⟨A, hAS⟩, V₁, T₁, T₂⟩ := by
          intro A'' hA'' V'' T1' T2' hAeq hVeq hG1 hr1 hφ1 hG2 hr2 hφ2
          subst hAeq; subst hVeq
          refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))))
          · exact freeTree_ext hG1 (Subtype.ext hr1) (funext fun a => Subtype.ext (hφ1 a))
          · exact freeTree_ext hG2 (Subtype.ext hr2) (funext fun a => Subtype.ext (hφ2 a))
        dsimp only
        refine hpair _ _ _ _ _ hA_eq hV1_eq
          (fun u v => by simp [addRootTwoG, Fin.succ_ne_zero, u.2, v.2])
          (by simp)
          (fun a => by simp [a.2])
          (fun u v => by simp [addRootTwoG, Fin.succ_ne_zero, u.2, v.2])
          (by simp)
          (fun a => by simp [(Finset.mem_sdiff.mp a.2).2]) }
  rw [← hZ2Ord_card, Nat.card_congr hbij2, hsplit_card]

private lemma two_mul_freeTreeCount_succ {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (R : ι → ι → Prop) [DecidableRel R] (n : ℕ) :
    2 * freeTreeCount S R (n + 1) =
      (n + 1) * (
        (if n = 0 ∧ S = ∅ then 2 else 0) +
        2 * ∑ a ∈ S.filter (fun a => ∀ b ∈ S, b ≠ a → ¬ R a b),
          freeTreeCount (S.erase a) R n +
        ∑ A ∈ S.powerset, ∑ k ∈ Finset.range (n + 1),
          n.choose k * freeTreeCount A R k * freeTreeCount (S \ A) R (n - k)) := by
  classical
  -- Step 1: Fix root `r = 0` (`n + 1` equal fibers for `T.r : Fin (n + 1)`).
  have hfix : freeTreeCount S R (n + 1) =
      (n + 1) * Nat.card {T : FreeTree (Fin (n + 1)) S R // T.r = 0} := by
    have : Finite (FreeTree (Fin (n + 1)) S R) := finite_freeTree S R
    have : Fintype (FreeTree (Fin (n + 1)) S R) := Fintype.ofFinite _
    unfold freeTreeCount
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := fun T : FreeTree (Fin (n + 1)) S R => T.r)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ r₀ : Fin (n + 1),
        (Finset.univ.filter fun T : FreeTree (Fin (n + 1)) S R => T.r = r₀).card =
        Nat.card {T : FreeTree (Fin (n + 1)) S R // T.r = 0} := by
      intro r₀
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      let e := Equiv.swap r₀ (0 : Fin (n + 1))
      refine Nat.card_congr
        { toFun := fun ⟨T, hT⟩ =>
            ⟨FreeTree.mapEquiv e T, by change e T.r = 0; rw [hT]; simp [e]⟩
          invFun := fun ⟨T, hT⟩ =>
            ⟨(FreeTree.mapEquiv e).symm T, by change e.symm T.r = r₀; rw [hT]; simp [e]⟩
          left_inv := fun ⟨T, _⟩ => Subtype.ext ((FreeTree.mapEquiv e).symm_apply_apply T)
          right_inv := fun ⟨T, _⟩ => Subtype.ext ((FreeTree.mapEquiv e).apply_symm_apply T) }
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hfix, ← mul_assoc, mul_comm 2 (n + 1), mul_assoc]
  congr 1
  -- Step 2: Partition `{T : FreeTree (Fin (n + 1)) S R // T.r = 0}` by `outDegree T.G 0 ∈ {0, 1,
  -- 2}`.
  set Z := {T : FreeTree (Fin (n + 1)) S R // T.r = 0}
  have : Finite (FreeTree (Fin (n + 1)) S R) := finite_freeTree S R
  have : Fintype Z := Fintype.ofFinite Z
  let Z0 := {z : Z // outDegree z.1.G 0 = 0}
  let Z1 := {z : Z // outDegree z.1.G 0 = 1}
  let Z2 := {z : Z // outDegree z.1.G 0 = 2}
  have hpart : Nat.card Z = Nat.card Z0 + Nat.card Z1 + Nat.card Z2 := by
    have hdeg : ∀ z : Z, outDegree z.1.G 0 = 0 ∨ outDegree z.1.G 0 = 1 ∨ outDegree z.1.G 0 = 2 := by
      intro z
      by_cases h : ∃ a : S, z.1.φ a = 0
      · obtain ⟨a, ha⟩ := h
        right; left; simpa [ha] using z.1.out_free a
      · push Not at h
        rcases z.1.out_other 0 h with h0 | h2
        · left; exact h0
        · right; right; exact h2
    have heqv : Z ≃ (Z0 ⊕ Z1) ⊕ Z2 :=
      { toFun := fun z =>
          if h0 : outDegree z.1.G 0 = 0 then Sum.inl (Sum.inl ⟨z, h0⟩)
          else if h1 : outDegree z.1.G 0 = 1 then Sum.inl (Sum.inr ⟨z, h1⟩)
          else Sum.inr ⟨z, (hdeg z).resolve_left h0 |>.resolve_left h1⟩
        invFun := fun
          | Sum.inl (Sum.inl ⟨z, _⟩) => z
          | Sum.inl (Sum.inr ⟨z, _⟩) => z
          | Sum.inr ⟨z, _⟩ => z
        left_inv := fun z => by
          by_cases h0 : outDegree z.1.G 0 = 0
          · simp [h0]
          · by_cases h1 : outDegree z.1.G 0 = 1
            · simp [h1]
            · simp [h0, h1]
        right_inv := fun
          | Sum.inl (Sum.inl ⟨z, h0⟩) => by simp [h0]
          | Sum.inl (Sum.inr ⟨z, h1⟩) => by simp [h1]
          | Sum.inr ⟨z, h2⟩ => by simp [h2] }
    rw [Nat.card_congr heqv, Nat.card_sum, Nat.card_sum]
  -- Case 0: `Nat.card Z0 = if n = 0 ∧ S = ∅ then 1 else 0`.
  have hZ0 : Nat.card Z0 = if n = 0 ∧ S = ∅ then 1 else 0 := by
    by_cases hcond : n = 0 ∧ S = ∅
    · rcases hcond with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      have huniq : Unique Z0 :=
        { default := ⟨⟨{
            G := ⟨fun _ _ => False⟩
            r := 0
            φ := fun a => False.elim (Finset.notMem_empty a.1 a.2)
            isTree := ⟨fun _ h => by
              cases h with | single h => exact h | tail _ h => exact h,
              fun _ h => h, fun v hv => absurd (Fin.eq_zero v) hv,
              fun v => by rw [Fin.eq_zero v]⟩
            φ_inj := fun a => False.elim (Finset.notMem_empty a.1 a.2)
            out_free := fun a => False.elim (Finset.notMem_empty a.1 a.2)
            out_other := fun _ _ => Or.inl (by simp [outDegree, outNeighborhood])
            no_forb := fun a => False.elim (Finset.notMem_empty a.1 a.2) }, rfl⟩,
            by simp [outDegree, outNeighborhood]⟩
          uniq := fun ⟨⟨T, hTr⟩, _⟩ => by
            apply Subtype.ext; apply Subtype.ext
            refine freeTree_ext (fun u v => ?_) hTr (funext fun a =>
              False.elim (Finset.notMem_empty a.1 a.2))
            simp only [iff_false]
            rw [Fin.eq_zero u, Fin.eq_zero v]
            exact fun h => T.isTree.1 0 (Relation.TransGen.single h) }
      exact Nat.card_unique
    · simp only [hcond, ↓reduceIte]
      have : Fintype Z0 := Fintype.ofFinite Z0
      have hempty : IsEmpty Z0 := ⟨fun ⟨⟨T, hTr⟩, hout0⟩ => by
        dsimp at hout0
        by_cases hn : n = 0
        · subst hn
          have hS : S ≠ ∅ := fun h => hcond ⟨rfl, h⟩
          obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hS
          have hφ : T.φ ⟨a, ha⟩ = 0 := Fin.eq_zero _
          have h1 := T.out_free ⟨a, ha⟩
          rw [hφ, hout0] at h1
          omega
        · have hne : (⟨1, by omega⟩ : Fin (n + 1)) ≠ 0 := by
            intro h; have := congr_arg Fin.val h; simp at this
          obtain ⟨w, ⟨h0w, _⟩, _⟩ := rootedTree_unique_child_reach (hTr ▸ T.isTree) hne
          have hpos : 0 < outDegree T.G 0 := by
            rw [outDegree_eq_card_filter]
            exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0w⟩⟩
          omega⟩
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_eq_zero
  have hZ1 : Nat.card Z1 =
      ∑ a ∈ S.filter (fun a => ∀ b ∈ S, b ≠ a → ¬ R a b), freeTreeCount (S.erase a) R n :=
    card_freeTree_root_outDegree_one S R n
  have hZ2 : 2 * Nat.card Z2 =
      ∑ A ∈ S.powerset, ∑ k ∈ Finset.range (n + 1),
        n.choose k * freeTreeCount A R k * freeTreeCount (S \ A) R (n - k) :=
    two_mul_card_freeTree_root_outDegree_two S R n
  split_ifs at hZ0 ⊢ <;> omega

/-- Partial-sum antidiagonal inequality for nonnegative real sequences. -/
private lemma sum_range_antidiagonal_le (f g : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (N : ℕ) :
    ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), f k * g (n - k) ≤
      (∑ k ∈ Finset.range N, f k) * (∑ j ∈ Finset.range N, g j) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let S := (Finset.range N).sigma (fun n => Finset.range (n + 1))
  let φ : (n : ℕ) × ℕ → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
  have hinj : Set.InjOn φ (S : Set ((n : ℕ) × ℕ)) := by
    rintro ⟨n₁, k₁⟩ h₁ ⟨n₂, k₂⟩ h₂ h
    simp only [S, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at h₁ h₂
    simp only [φ, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hd⟩
    have hn : n₁ = n₂ := by omega
    subst hn; rfl
  have hsub : S.image φ ⊆ Finset.range N ×ˢ Finset.range N := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨n, k⟩, hmem, rfl⟩
    simp only [S, Finset.mem_sigma, Finset.mem_range] at hmem
    simp only [φ, Finset.mem_product, Finset.mem_range]
    omega
  calc ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), f k * g (n - k)
      = ∑ p ∈ S, f p.2 * g (p.1 - p.2) := by simp [S, Finset.sum_sigma]
    _ = ∑ q ∈ S.image φ, f q.1 * g q.2 := by
        rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    _ ≤ ∑ q ∈ Finset.range N ×ˢ Finset.range N, f q.1 * g q.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => mul_nonneg (hf q.1) (hg q.2)

/-- The exact EGF value $F_{S, R}(z)$ of `freeTreeCount S R` for `2 * z ^ 2 < 1`, defined by
well-founded recursion on `S.card`. -/
private noncomputable def freeTreeVal {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (R : ι → ι → Prop) [DecidableRel R] (z : ℝ) : ℝ :=
  if hS : S = ∅ then
    2 * z / (1 + Real.sqrt (1 - 2 * z ^ 2))
  else
    let Sgood := S.filter (fun a => ∀ b ∈ S, b ≠ a → ¬ R a b)
    let term1 : ℝ := ∑ a ∈ Sgood.attach,
      have : (S.erase a.1).card < S.card :=
        Finset.card_erase_lt_of_mem (Finset.mem_filter.mp a.2).1
      freeTreeVal (S.erase a.1) R z
    let Sprop := S.powerset.filter (fun A => A ≠ ∅ ∧ A ≠ S)
    let term2 : ℝ := ∑ A ∈ Sprop.attach,
      have hA_sub : A.1 ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp A.2).1
      have hA_neS : A.1 ≠ S := (Finset.mem_filter.mp A.2).2.2
      have hA_ne0 : A.1 ≠ ∅ := (Finset.mem_filter.mp A.2).2.1
      have hlt1 : A.1.card < S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hA_sub, hA_neS⟩)
      have hlt2 : (S \ A.1).card < S.card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩)
        intro heq
        obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hA_ne0
        have haS : a ∈ S := hA_sub ha
        rw [← heq] at haS
        exact (Finset.mem_sdiff.mp haS).2 ha
      freeTreeVal A.1 R z * freeTreeVal (S \ A.1) R z
    z / Real.sqrt (1 - 2 * z ^ 2) * (term1 + term2 / 2)
termination_by S.card

private lemma freeTreeVal_empty {ι : Type*} [DecidableEq ι]
    (R : ι → ι → Prop) [DecidableRel R] (z : ℝ) :
    freeTreeVal (∅ : Finset ι) R z = 2 * z / (1 + Real.sqrt (1 - 2 * z ^ 2)) := by
  rw [freeTreeVal]; simp

private lemma z_mul_freeTreeVal_empty {ι : Type*} [DecidableEq ι]
    (R : ι → ι → Prop) [DecidableRel R] {z : ℝ} (hz : 2 * z ^ 2 < 1) :
    z * freeTreeVal (∅ : Finset ι) R z = 1 - Real.sqrt (1 - 2 * z ^ 2) := by
  rw [freeTreeVal_empty]
  have h1 : 0 < 1 - 2 * z ^ 2 := by linarith
  have hs : 0 ≤ Real.sqrt (1 - 2 * z ^ 2) := Real.sqrt_nonneg _
  have hden : 1 + Real.sqrt (1 - 2 * z ^ 2) ≠ 0 := by linarith
  have hsq : Real.sqrt (1 - 2 * z ^ 2) ^ 2 = 1 - 2 * z ^ 2 := Real.sq_sqrt h1.le
  calc z * (2 * z / (1 + Real.sqrt (1 - 2 * z ^ 2)))
      = (2 * z ^ 2) / (1 + Real.sqrt (1 - 2 * z ^ 2)) := by ring
    _ = ((1 - Real.sqrt (1 - 2 * z ^ 2)) * (1 + Real.sqrt (1 - 2 * z ^ 2))) /
          (1 + Real.sqrt (1 - 2 * z ^ 2)) := by congr 1; nlinarith [hsq]
    _ = 1 - Real.sqrt (1 - 2 * z ^ 2) := mul_div_cancel_right₀ _ hden

private lemma freeTreeVal_nonempty {ι : Type*} [DecidableEq ι]
    {S : Finset ι} (hS : S ≠ ∅) (R : ι → ι → Prop) [DecidableRel R] (z : ℝ) :
    freeTreeVal S R z =
      z / Real.sqrt (1 - 2 * z ^ 2) *
        ((∑ a ∈ S.filter (fun a => ∀ b ∈ S, b ≠ a → ¬ R a b), freeTreeVal (S.erase a) R z) +
         (∑ A ∈ S.powerset.filter (fun A => A ≠ ∅ ∧ A ≠ S),
            freeTreeVal A R z * freeTreeVal (S \ A) R z) / 2) := by
  rw [freeTreeVal]
  simp only [hS, ↓reduceDIte]
  congr 2
  · exact Finset.sum_attach _ (fun a => freeTreeVal (S.erase a) R z)
  · congr 1
    exact Finset.sum_attach _ (fun A => freeTreeVal A R z * freeTreeVal (S \ A) R z)

/-- Real-valued EGF recurrence for `a_S(n) = freeTreeCount S R n / n!`. -/
private lemma two_mul_freeTreeCoeff_succ {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (R : ι → ι → Prop) [DecidableRel R] (n : ℕ) :
    2 * ((freeTreeCount S R (n + 1) : ℝ) / ((n + 1).factorial : ℝ)) =
      (if n = 0 ∧ S = ∅ then (2 : ℝ) else 0) +
      2 * (∑ a ∈ S.filter (fun a => ∀ b ∈ S, b ≠ a → ¬ R a b),
        (freeTreeCount (S.erase a) R n : ℝ) / (n.factorial : ℝ)) +
      ∑ A ∈ S.powerset, ∑ k ∈ Finset.range (n + 1),
        ((freeTreeCount A R k : ℝ) / (k.factorial : ℝ)) *
        ((freeTreeCount (S \ A) R (n - k) : ℝ) / ((n - k).factorial : ℝ)) := by
  have hnat := congr_arg (fun m : ℕ => (m : ℝ)) (two_mul_freeTreeCount_succ S R n)
  push_cast at hnat
  have hfact_pos : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnfact_pos : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsucc_pos : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hfact_eq : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [← mul_div_assoc, hnat, hfact_eq, mul_div_mul_left _ _ hsucc_pos]
  rw [add_div, add_div, mul_div_assoc, Finset.sum_div, Finset.sum_div]
  congr 1
  · congr 1
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp
  · refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
        (n.factorial : ℝ) := by
      have := Nat.choose_mul_factorial_mul_factorial hk_le
      exact_mod_cast this
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnkf : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hnfact_pos, hkf, hnkf]
    rw [← hch]; ring

/-- Base case `S = ∅`: absolute convergence and exact `HasSum` for `2 * z ^ 2 < 1`. -/
private lemma hasSum_freeTreeCount_empty {ι : Type*} [DecidableEq ι]
    (R : ι → ι → Prop) [DecidableRel R] {z : ℝ} (hz : 2 * z ^ 2 < 1) :
    Summable (fun n : ℕ => ‖((freeTreeCount (∅ : Finset ι) R n : ℝ) / (n.factorial : ℝ)) * z ^ n‖) ∧
    HasSum (fun n : ℕ => ((freeTreeCount (∅ : Finset ι) R n : ℝ) / (n.factorial : ℝ)) * z ^ n)
      (freeTreeVal (∅ : Finset ι) R z) := by
  let a : ℕ → ℝ := fun n => (freeTreeCount (∅ : Finset ι) R n : ℝ) / (n.factorial : ℝ)
  have ha_nn : ∀ n, 0 ≤ a n := fun n => by positivity
  have ha0 : a 0 = 0 := by simp [a, freeTreeCount_zero]
  have hrec : ∀ n, 2 * a (n + 1) = (if n = 0 then (2 : ℝ) else 0) +
      ∑ k ∈ Finset.range (n + 1), a k * a (n - k) := fun n => by
    have h := two_mul_freeTreeCoeff_succ (∅ : Finset ι) R n
    simpa [a] using h
  let u : ℝ := |z|
  have hu_nn : 0 ≤ u := abs_nonneg z
  have hu2 : 2 * u ^ 2 < 1 := by simpa [u, sq_abs] using hz
  let s : ℝ := Real.sqrt (1 - 2 * u ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 - 2 * u ^ 2 := Real.sq_sqrt (by linarith)
  let r : ℝ := 1 - s
  have hr_nn : 0 ≤ r := by
    have hs_le : s ≤ 1 := by
      have : s ^ 2 ≤ 1 ^ 2 := by nlinarith
      nlinarith
    linarith
  have hr_eq : 2 * u ^ 2 + r ^ 2 = 2 * r := by nlinarith
  -- Key inductive bound: `∑ n < N, a n * u ^ (n + 1) ≤ r`.
  have hbound : ∀ N : ℕ, ∑ n ∈ Finset.range N, a n * u ^ (n + 1) ≤ r := by
    intro N
    induction N with
    | zero => simpa using hr_nn
    | succ N ih =>
      have hshift : ∑ n ∈ Finset.range (N + 1), a n * u ^ (n + 1) =
          ∑ n ∈ Finset.range N, a (n + 1) * u ^ (n + 2) := by
        rw [Finset.sum_range_succ', ha0, zero_mul, add_zero]
      have h2 : 2 * ∑ n ∈ Finset.range (N + 1), a n * u ^ (n + 1) ≤ 2 * r := by
        rw [hshift, Finset.mul_sum]
        have hterm : ∀ n ∈ Finset.range N,
            2 * (a (n + 1) * u ^ (n + 2)) =
              (if n = 0 then 2 * u ^ 2 else 0) +
              ∑ k ∈ Finset.range (n + 1), (a k * u ^ (k + 1)) * (a (n - k) * u ^ (n - k + 1)) := by
          intro n _
          rw [← mul_assoc, hrec n, add_mul, Finset.sum_mul]
          congr 1
          · split_ifs with hn
            · subst hn; ring
            · simp
          · refine Finset.sum_congr rfl fun k hk => ?_
            have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hexp : (k + 1) + (n - k + 1) = n + 2 := by omega
            calc a k * a (n - k) * u ^ (n + 2)
                = a k * a (n - k) * u ^ ((k + 1) + (n - k + 1)) := by rw [hexp]
              _ = a k * a (n - k) * (u ^ (k + 1) * u ^ (n - k + 1)) := by rw [pow_add]
              _ = (a k * u ^ (k + 1)) * (a (n - k) * u ^ (n - k + 1)) := by ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        have h1 : ∑ n ∈ Finset.range N, (if n = 0 then 2 * u ^ 2 else 0) ≤ 2 * u ^ 2 := by
          cases N with
          | zero =>
            simp only [Finset.range_zero, Finset.sum_ite_eq', Finset.notMem_empty, ↓reduceIte,
              Nat.ofNat_pos, mul_nonneg_iff_of_pos_left]; positivity
          | succ M =>
            rw [Finset.sum_ite_eq']
            simp [Finset.mem_range]
        have h2' := sum_range_antidiagonal_le (fun k => a k * u ^ (k + 1))
          (fun k => a k * u ^ (k + 1))
          (fun k => mul_nonneg (ha_nn k) (pow_nonneg hu_nn _))
          (fun k => mul_nonneg (ha_nn k) (pow_nonneg hu_nn _)) N
        have hsq : (∑ k ∈ Finset.range N, a k * u ^ (k + 1)) *
            (∑ k ∈ Finset.range N, a k * u ^ (k + 1)) ≤ r ^ 2 := by
          have hnn : 0 ≤ ∑ k ∈ Finset.range N, a k * u ^ (k + 1) :=
            Finset.sum_nonneg fun k _ => mul_nonneg (ha_nn k) (pow_nonneg hu_nn _)
          nlinarith
        linarith
      linarith
  -- Deduce `Summable (fun n => ‖a n * z ^ n‖)`.
  have hnorm_eq : ∀ n, ‖a n * z ^ n‖ = a n * u ^ n := fun n => by
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (ha_nn n), Real.norm_eq_abs]
  have hsum_abs : Summable (fun n => a n * u ^ n) := by
    by_cases hz0 : z = 0
    · subst hz0
      refine summable_of_ne_finset_zero (s := ∅) fun n _ => ?_
      cases n with
      | zero => simp [ha0]
      | succ m => simp [u]
    · have hu_pos : 0 < u := abs_pos.mpr hz0
      refine summable_of_sum_range_le (c := r / u)
        (fun n => mul_nonneg (ha_nn n) (pow_nonneg hu_nn _)) fun N => ?_
      rw [le_div_iff₀ hu_pos, Finset.sum_mul]
      have : ∀ n ∈ Finset.range N, a n * u ^ n * u = a n * u ^ (n + 1) := fun n _ => by
        rw [pow_succ]; ring
      rw [Finset.sum_congr rfl this]
      exact hbound N
  have hsum_norm : Summable (fun n => ‖a n * z ^ n‖) := by
    simpa [hnorm_eq] using hsum_abs
  have hsum : Summable (fun n => a n * z ^ n) := hsum_norm.of_norm
  refine ⟨hsum_norm, ?_⟩
  -- Identify the sum `L = ∑' n, a n * z ^ n`.
  set L : ℝ := ∑' n, a n * z ^ n
  have hL_hasSum : HasSum (fun n => a n * z ^ n) L := hsum.hasSum
  have hL_eq : L = freeTreeVal (∅ : Finset ι) R z := by
    by_cases hz0 : z = 0
    · subst hz0
      have hzero : ∀ n, a n * (0 : ℝ) ^ n = 0 := fun n => by
        cases n with
        | zero => simp [ha0]
        | succ m => simp
      simp [L, hzero, freeTreeVal_empty]
    · -- Cauchy product: `L * L = ∑' n, (∑ k ≤ n, a k * a (n - k)) * z ^ n`.
      have hcauchy : L * L = ∑' n, (∑ k ∈ Finset.range (n + 1), a k * a (n - k)) * z ^ n := by
        rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_norm hsum_norm]
        refine tsum_congr fun n => ?_
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * z ^ i * (a j * z ^ j)),
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        calc a k * z ^ k * (a (n - k) * z ^ (n - k))
            = a k * a (n - k) * (z ^ k * z ^ (n - k)) := by ring
          _ = a k * a (n - k) * z ^ (k + (n - k)) := by rw [pow_add]
          _ = a k * a (n - k) * z ^ n := by rw [Nat.add_sub_of_le hk_le]
      -- Shift `L = ∑' n, a (n + 1) * z ^ (n + 1)`.
      have hshift_L : HasSum (fun n => a (n + 1) * z ^ (n + 1)) L := by
        have h1 := (hasSum_nat_add_iff' 1 (f := fun n => a n * z ^ n)).mpr hL_hasSum
        simpa [ha0] using h1
      have h2L : HasSum (fun n => 2 * (a (n + 1) * z ^ (n + 1))) (2 * L) :=
        hshift_L.mul_left 2
      have hterm1 : HasSum (fun n : ℕ => if n = 0 then 2 * z else 0) (2 * z) :=
        hasSum_ite_eq 0 (2 * z)
      have hsum_conv : Summable (fun n => (∑ k ∈ Finset.range (n + 1), a k * a (n - k)) * z ^ n) :=
        by
        have h1 := (summable_norm_sum_mul_antidiagonal_of_summable_norm hsum_norm hsum_norm).of_norm
        refine h1.congr fun n => ?_
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * z ^ i * (a j * z ^ j)),
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        calc a k * z ^ k * (a (n - k) * z ^ (n - k))
            = a k * a (n - k) * (z ^ k * z ^ (n - k)) := by ring
          _ = a k * a (n - k) * z ^ (k + (n - k)) := by rw [pow_add]
          _ = a k * a (n - k) * z ^ n := by rw [Nat.add_sub_of_le hk_le]
      have hterm2 : HasSum (fun n => (∑ k ∈ Finset.range (n + 1), a k * a (n - k)) * z ^ (n + 1))
          (z * (L * L)) := by
        have h := hsum_conv.hasSum.mul_left z
        rw [← hcauchy] at h
        refine h.congr_fun fun n => ?_
        rw [pow_succ]; ring
      have hsum_rhs : HasSum (fun n => 2 * (a (n + 1) * z ^ (n + 1))) (2 * z + z * (L * L)) := by
        refine (hterm1.add hterm2).congr_fun fun n => ?_
        rw [← mul_assoc, hrec n, add_mul]
        congr 1
        · split_ifs with hn
          · subst hn; simp
          · simp
      have hquad : 2 * L = 2 * z + z * (L * L) := h2L.unique hsum_rhs
      -- Bound `|z * L| ≤ r < 1` so `1 - z * L > 0`.
      have hzL_le : |z * L| ≤ r := by
        have h1 : ‖L‖ ≤ ∑' n, a n * u ^ n := by
          simpa [hnorm_eq] using norm_tsum_le_tsum_norm hsum_norm
        have h2 : ∑' n, a n * u ^ (n + 1) ≤ r := by
          have hsum_u1 : Summable (fun n => a n * u ^ (n + 1)) := by
            have := hsum_abs.mul_right u
            refine this.congr fun n => ?_; rw [pow_succ]; ring
          exact le_of_tendsto ((hasSum_iff_tendsto_nat_of_nonneg
            (fun n => mul_nonneg (ha_nn n) (pow_nonneg hu_nn _)) _).mp hsum_u1.hasSum)
            (Filter.Eventually.of_forall hbound)
        have h3 : u * ∑' n, a n * u ^ n = ∑' n, a n * u ^ (n + 1) := by
          rw [← tsum_mul_left]
          refine tsum_congr fun n => ?_; rw [pow_succ]; ring
        rw [abs_mul]
        calc u * |L| ≤ u * ∑' n, a n * u ^ n :=
              mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using h1) hu_nn
          _ = ∑' n, a n * u ^ (n + 1) := h3
          _ ≤ r := h2
      have h1mzL_pos : 0 < 1 - z * L := by
        have : z * L ≤ r := le_trans (le_abs_self _) hzL_le
        linarith
      have hsq_eq : (1 - z * L) ^ 2 = s ^ 2 := by
        rw [hs_sq]
        have hu_sq : u ^ 2 = z ^ 2 := sq_abs z
        rw [hu_sq]
        linear_combination -z * hquad
      have h1mzL : 1 - z * L = s := by nlinarith [hsq_eq, h1mzL_pos, hs_pos]
      have hs_eq : s = Real.sqrt (1 - 2 * z ^ 2) := by simp [s, u, sq_abs]
      have hzL_eq : z * L = 1 - Real.sqrt (1 - 2 * z ^ 2) := by
        rw [← hs_eq]; linarith [h1mzL]
      have htarget := z_mul_freeTreeVal_empty R hz
      exact mul_left_cancel₀ hz0 (hzL_eq.trans htarget.symm)
  rwa [← hL_eq]

/-- General case: for every `S : Finset ι`, `R`, and `2 * z ^ 2 < 1`, the EGF of `freeTreeCount S R`
converges absolutely and has sum `freeTreeVal S R z`. -/
private lemma hasSum_freeTreeCount {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (R : ι → ι → Prop) [DecidableRel R] {z : ℝ} (hz : 2 * z ^ 2 < 1) :
    Summable (fun n : ℕ => ‖((freeTreeCount S R n : ℝ) / (n.factorial : ℝ)) * z ^ n‖) ∧
    HasSum (fun n : ℕ => ((freeTreeCount S R n : ℝ) / (n.factorial : ℝ)) * z ^ n)
      (freeTreeVal S R z) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hS : S = ∅
    · subst hS; exact hasSum_freeTreeCount_empty R hz
    · let a : Finset ι → ℕ → ℝ := fun T n => (freeTreeCount T R n : ℝ) / (n.factorial : ℝ)
      have ha_nn : ∀ T n, 0 ≤ a T n := fun _ _ => by positivity
      have ha0 : ∀ T, a T 0 = 0 := fun T => by simp [a, freeTreeCount_zero]
      let u : ℝ := |z|
      have hu_nn : 0 ≤ u := abs_nonneg z
      have hu2 : 2 * u ^ 2 < 1 := by simpa [u, sq_abs] using hz
      have hnorm_eq : ∀ T n, ‖a T n * z ^ n‖ = a T n * u ^ n := fun T n => by
        rw [norm_mul, norm_pow, Real.norm_of_nonneg (ha_nn T n), Real.norm_eq_abs]
      let Sgood := S.filter (fun x => ∀ b ∈ S, b ≠ x → ¬ R x b)
      let Sprop := S.powerset.filter (fun A => A ≠ ∅ ∧ A ≠ S)
      -- Split `S.powerset` into `{∅}`, `{S}`, and `Sprop`.
      have hpow_split : ∀ (f : Finset ι → ℝ),
          ∑ A ∈ S.powerset, f A = f ∅ + f S + ∑ A ∈ Sprop, f A := by
        intro f
        have h0_mem : (∅ : Finset ι) ∈ S.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
        have hS_mem : S ∈ S.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
        have hne : (∅ : Finset ι) ≠ S := Ne.symm hS
        have hsub : ({∅, S} : Finset (Finset ι)) ⊆ S.powerset := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hsdiff : S.powerset \ {∅, S} = Sprop := by
          ext A; simp [Sprop]
        rw [← Finset.sum_sdiff hsub, hsdiff, Finset.sum_pair hne, add_comm]
      -- Recurrence for `a S (n + 1)` with `A = ∅` and `A = S` separated out.
      have hrec : ∀ n, 2 * a S (n + 1) =
          2 * (∑ x ∈ Sgood, a (S.erase x) n) +
          2 * (∑ k ∈ Finset.range (n + 1), a ∅ k * a S (n - k)) +
          ∑ A ∈ Sprop, ∑ k ∈ Finset.range (n + 1), a A k * a (S \ A) (n - k) := by
        intro n
        have h := two_mul_freeTreeCoeff_succ S R n
        simp only [hS, and_false, ↓reduceIte, zero_add] at h
        rw [hpow_split] at h
        have hsym : ∑ k ∈ Finset.range (n + 1), a S k * a (S \ S) (n - k) =
            ∑ k ∈ Finset.range (n + 1), a ∅ k * a S (n - k) := by
          rw [Finset.sdiff_self]
          refine Finset.sum_bij (fun k _ => n - k)
            (fun k hk => by simp only [Finset.mem_range] at hk ⊢; omega)
            (fun k₁ hk₁ k₂ hk₂ h => by simp only [Finset.mem_range] at hk₁ hk₂; omega)
            (fun k hk => ⟨n - k, by simp only [Finset.mem_range] at hk ⊢; omega,
              by simp only [Finset.mem_range] at hk; omega⟩)
            (fun k hk => by
              simp only [Finset.mem_range] at hk
              rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp hk), mul_comm])
        simp only [Finset.sdiff_empty] at h
        rw [hsym] at h
        linarith
      -- IH supplies absolute convergence and `HasSum` for all proper subsets of `S`.
      have hih_empty := hasSum_freeTreeCount_empty R hz
      have hih_empty_u := hasSum_freeTreeCount_empty R hu2
      have hih_erase : ∀ x ∈ Sgood,
          Summable (fun n => ‖a (S.erase x) n * z ^ n‖) ∧
          HasSum (fun n => a (S.erase x) n * z ^ n) (freeTreeVal (S.erase x) R z) := fun x hx =>
        ih (S.erase x) (Finset.erase_ssubset (Finset.mem_filter.mp hx).1)
      have hih_prop1 : ∀ A ∈ Sprop,
          Summable (fun n => ‖a A n * z ^ n‖) ∧
          HasSum (fun n => a A n * z ^ n) (freeTreeVal A R z) := fun A hA =>
        ih A (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1, (Finset.mem_filter.mp hA).2.2⟩)
      have hih_prop2 : ∀ A ∈ Sprop,
          Summable (fun n => ‖a (S \ A) n * z ^ n‖) ∧
          HasSum (fun n => a (S \ A) n * z ^ n) (freeTreeVal (S \ A) R z) := fun A hA => by
        refine ih (S \ A) (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => ?_⟩)
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hA).2.1
        have hxS : x ∈ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1 hx
        rw [← heq] at hxS
        exact (Finset.mem_sdiff.mp hxS).2 hx
      -- Bound partial sums `Q N = ∑ n < N, a S n * u ^ n` uniformly to get `Summable`.
      let M : Finset ι → ℝ := fun T => ∑' n, a T n * u ^ n
      have hM_ge : ∀ T, Summable (fun n => a T n * u ^ n) →
          ∀ N, ∑ n ∈ Finset.range N, a T n * u ^ n ≤ M T := fun T hT N =>
        hT.sum_le_tsum (Finset.range N)
          (fun n _ => mul_nonneg (ha_nn T n) (pow_nonneg hu_nn _))
      have hsum_abs_empty : Summable (fun n => a ∅ n * u ^ n) := by
        simpa [hnorm_eq] using hih_empty.1
      have hM_empty : u * M ∅ = 1 - Real.sqrt (1 - 2 * u ^ 2) := by
        have h1 : M ∅ = freeTreeVal (∅ : Finset ι) R u := hih_empty_u.2.tsum_eq
        rw [h1]
        exact z_mul_freeTreeVal_empty R hu2
      have hsum_abs_S : Summable (fun n => a S n * u ^ n) := by
        let s : ℝ := Real.sqrt (1 - 2 * u ^ 2)
        have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
        let C : ℝ := 2 * u * (∑ x ∈ Sgood, M (S.erase x)) +
          u * (∑ A ∈ Sprop, M A * M (S \ A))
        refine summable_of_sum_range_le (c := C / (2 * s))
          (fun n => mul_nonneg (ha_nn S n) (pow_nonneg hu_nn _)) fun N => ?_
        have h2Q : 2 * s * (∑ n ∈ Finset.range N, a S n * u ^ n) ≤ C := by
          cases N with
          | zero =>
            simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
            have hM_nn : ∀ T, 0 ≤ M T := fun T =>
              tsum_nonneg fun n => mul_nonneg (ha_nn T n) (pow_nonneg hu_nn _)
            have h1 : 0 ≤ ∑ x ∈ Sgood, M (S.erase x) := Finset.sum_nonneg fun x _ => hM_nn _
            have h2 : 0 ≤ ∑ A ∈ Sprop, M A * M (S \ A) :=
              Finset.sum_nonneg fun A _ => mul_nonneg (hM_nn _) (hM_nn _)
            dsimp [C]; nlinarith
          | succ N =>
            have hshift : ∑ n ∈ Finset.range (N + 1), a S n * u ^ n =
                ∑ n ∈ Finset.range N, a S (n + 1) * u ^ (n + 1) := by
              rw [Finset.sum_range_succ', ha0, zero_mul, add_zero]
            have hQle : ∑ n ∈ Finset.range N, a S n * u ^ n ≤
                ∑ n ∈ Finset.range (N + 1), a S n * u ^ n :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
                fun n _ _ => mul_nonneg (ha_nn S n) (pow_nonneg hu_nn _)
            have hstep : 2 * ∑ n ∈ Finset.range (N + 1), a S n * u ^ n ≤
                2 * (u * M ∅) * (∑ n ∈ Finset.range N, a S n * u ^ n) + C := by
              rw [hshift, Finset.mul_sum]
              have hexp : ∀ n ∈ Finset.range N,
                  2 * (a S (n + 1) * u ^ (n + 1)) =
                    2 * u * (∑ x ∈ Sgood, a (S.erase x) n * u ^ n) +
                    2 * u * (∑ k ∈ Finset.range (n +
                      1), (a ∅ k * u ^ k) * (a S (n - k) * u ^ (n - k))) +
                    u * (∑ A ∈ Sprop, ∑ k ∈ Finset.range (n + 1),
                      (a A k * u ^ k) * (a (S \ A) (n - k) * u ^ (n - k))) := by
                intro n _
                rw [← mul_assoc, hrec n, add_mul, add_mul, mul_assoc, mul_assoc,
                  Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
                have hpow : ∀ k ∈ Finset.range (n + 1),
                    ∀ f g : ℕ → ℝ, f k * g (n - k) * u ^ (n + 1) =
                      u * ((f k * u ^ k) * (g (n - k) * u ^ (n - k))) := by
                  intro k hk f g
                  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                  calc f k * g (n - k) * u ^ (n + 1)
                      = u * (f k * g (n - k) * u ^ (k + (n - k))) := by
                        rw [Nat.add_sub_of_le hk_le, pow_succ]; ring
                    _ = u * (f k * g (n - k) * (u ^ k * u ^ (n - k))) := by rw [pow_add]
                    _ = u * ((f k * u ^ k) * (g (n - k) * u ^ (n - k))) := by ring
                congr 1
                · congr 1
                  · rw [Finset.mul_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun x _ => ?_
                    rw [pow_succ]; ring
                  · rw [Finset.mul_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k hk => ?_
                    rw [hpow k hk]; ring
                · rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun A _ => ?_
                  rw [Finset.sum_mul, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun k hk => hpow k hk _ _
              rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
                ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
              have h1 : ∑ n ∈ Finset.range N, ∑ x ∈ Sgood, a (S.erase x) n * u ^ n ≤
                  ∑ x ∈ Sgood, M (S.erase x) := by
                rw [Finset.sum_comm]
                refine Finset.sum_le_sum fun x hx => hM_ge _ ?_ N
                simpa [hnorm_eq] using (hih_erase x hx).1
              have h2 : ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
                    (a ∅ k * u ^ k) * (a S (n - k) * u ^ (n - k)) ≤
                  M ∅ * ∑ n ∈ Finset.range N, a S n * u ^ n := by
                refine (sum_range_antidiagonal_le (fun k => a ∅ k * u ^ k)
                  (fun k => a S k * u ^ k)
                  (fun k => mul_nonneg (ha_nn _ k) (pow_nonneg hu_nn _))
                  (fun k => mul_nonneg (ha_nn _ k) (pow_nonneg hu_nn _)) N).trans ?_
                exact mul_le_mul_of_nonneg_right (hM_ge ∅ hsum_abs_empty N)
                  (Finset.sum_nonneg fun k _ => mul_nonneg (ha_nn S k) (pow_nonneg hu_nn _))
              have h3 : ∑ n ∈ Finset.range N, ∑ A ∈ Sprop, ∑ k ∈ Finset.range (n + 1),
                    (a A k * u ^ k) * (a (S \ A) (n - k) * u ^ (n - k)) ≤
                  ∑ A ∈ Sprop, M A * M (S \ A) := by
                rw [Finset.sum_comm]
                refine Finset.sum_le_sum fun A hA => ?_
                refine (sum_range_antidiagonal_le (fun k => a A k * u ^ k)
                  (fun k => a (S \ A) k * u ^ k)
                  (fun k => mul_nonneg (ha_nn _ k) (pow_nonneg hu_nn _))
                  (fun k => mul_nonneg (ha_nn _ k) (pow_nonneg hu_nn _)) N).trans ?_
                exact mul_le_mul (hM_ge A (by simpa [hnorm_eq] using (hih_prop1 A hA).1) N)
                  (hM_ge (S \ A) (by simpa [hnorm_eq] using (hih_prop2 A hA).1) N)
                  (Finset.sum_nonneg fun k _ => mul_nonneg (ha_nn _ k) (pow_nonneg hu_nn _))
                  (tsum_nonneg fun k => mul_nonneg (ha_nn _ k) (pow_nonneg hu_nn _))
              have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * u)
              have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * u)
              have h3' := mul_le_mul_of_nonneg_left h3 hu_nn
              dsimp [C]
              linarith
            have hM_nn : 0 ≤ u * M ∅ :=
              mul_nonneg hu_nn (tsum_nonneg fun n => mul_nonneg (ha_nn _ n) (pow_nonneg hu_nn _))
            have hQle' := mul_le_mul_of_nonneg_left hQle (by linarith : 0 ≤ 2 * (u * M ∅))
            have hstep' : 2 * (1 - u * M ∅) * (∑ n ∈ Finset.range (N + 1), a S n * u ^ n) ≤ C := by
              linarith
            have h1m : 1 - u * M ∅ = s := by linarith [hM_empty]
            rwa [h1m] at hstep'
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hsum_norm : Summable (fun n => ‖a S n * z ^ n‖) := by
        simpa [hnorm_eq] using hsum_abs_S
      have hsum : Summable (fun n => a S n * z ^ n) := hsum_norm.of_norm
      refine ⟨hsum_norm, ?_⟩
      -- Identify `L = ∑' n, a S n * z ^ n` using Cauchy products!
      set L : ℝ := ∑' n, a S n * z ^ n
      have hL_hasSum : HasSum (fun n => a S n * z ^ n) L := hsum.hasSum
      have hshift_L : HasSum (fun n => a S (n + 1) * z ^ (n + 1)) L := by
        have h1 := (hasSum_nat_add_iff' 1 (f := fun n => a S n * z ^ n)).mpr hL_hasSum
        simpa [ha0] using h1
      have h2L : HasSum (fun n => 2 * (a S (n + 1) * z ^ (n + 1))) (2 * L) :=
        hshift_L.mul_left 2
      -- Helper for Cauchy product `HasSum` of two norm-summable EGFs.
      have hcauchy_hasSum : ∀ (T₁ T₂ : Finset ι) (v₁ v₂ : ℝ),
          Summable (fun n => ‖a T₁ n * z ^ n‖) → HasSum (fun n => a T₁ n * z ^ n) v₁ →
          Summable (fun n => ‖a T₂ n * z ^ n‖) → HasSum (fun n => a T₂ n * z ^ n) v₂ →
          HasSum (fun n => (∑ k ∈ Finset.range (n + 1), a T₁ k * a T₂ (n - k)) * z ^ (n + 1))
            (z * (v₁ * v₂)) := by
        intro T₁ T₂ v₁ v₂ hs1 h1 hs2 h2
        have hconv_sum := (summable_norm_sum_mul_antidiagonal_of_summable_norm hs1 hs2).of_norm
        have hconv_eq : ∑' n, ∑ p ∈ Finset.antidiagonal n,
            (a T₁ p.1 * z ^ p.1) * (a T₂ p.2 * z ^ p.2) = v₁ * v₂ := by
          rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs1 hs2,
            h1.tsum_eq, h2.tsum_eq]
        have hconv : HasSum (fun n => (∑ k ∈ Finset.range (n + 1), a T₁ k * a T₂ (n - k)) * z ^ n)
            (v₁ * v₂) := by
          rw [← hconv_eq]
          refine hconv_sum.hasSum.congr_fun fun n => ?_
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => a T₁ i * z ^ i * (a T₂ j * z ^ j)), Finset.sum_mul]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have h1 : a T₁ k * z ^ k * (a T₂ (n - k) * z ^ (n - k)) =
              a T₁ k * a T₂ (n - k) * z ^ n := by
            calc a T₁ k * z ^ k * (a T₂ (n - k) * z ^ (n - k))
                = a T₁ k * a T₂ (n - k) * (z ^ k * z ^ (n - k)) := by ring
              _ = a T₁ k * a T₂ (n - k) * z ^ (k + (n - k)) := by rw [pow_add]
              _ = a T₁ k * a T₂ (n - k) * z ^ n := by rw [Nat.add_sub_of_le hk_le]
          exact h1.symm
        refine (hconv.mul_left z).congr_fun fun n => ?_
        rw [pow_succ]; ring
      have hterm1 : HasSum (fun n => 2 * (∑ x ∈ Sgood, a (S.erase x) n) * z ^ (n + 1))
          (2 * z * ∑ x ∈ Sgood, freeTreeVal (S.erase x) R z) := by
        have h1 : HasSum (fun n => ∑ x ∈ Sgood, a (S.erase x) n * z ^ n)
            (∑ x ∈ Sgood, freeTreeVal (S.erase x) R z) :=
          hasSum_sum fun x hx => (hih_erase x hx).2
        refine (h1.mul_left (2 * z)).congr_fun fun n => ?_
        rw [← Finset.sum_mul, pow_succ]; ring
      have hterm2 : HasSum (fun n =>
            2 * (∑ k ∈ Finset.range (n + 1), a ∅ k * a S (n - k)) * z ^ (n + 1))
          (2 * (z * (freeTreeVal (∅ : Finset ι) R z * L))) := by
        have h1 := (hcauchy_hasSum ∅ S _ L hih_empty.1 hih_empty.2 hsum_norm hL_hasSum).mul_left 2
        refine h1.congr_fun fun n => ?_; ring
      have hterm3 : HasSum (fun n =>
            (∑ A ∈ Sprop, ∑ k ∈ Finset.range (n + 1), a A k * a (S \ A) (n - k)) * z ^ (n + 1))
          (∑ A ∈ Sprop, z * (freeTreeVal A R z * freeTreeVal (S \ A) R z)) := by
        have h1 : HasSum (fun n => ∑ A ∈ Sprop,
              (∑ k ∈ Finset.range (n + 1), a A k * a (S \ A) (n - k)) * z ^ (n + 1))
            (∑ A ∈ Sprop, z * (freeTreeVal A R z * freeTreeVal (S \ A) R z)) :=
          hasSum_sum fun A hA =>
            hcauchy_hasSum A (S \ A) _ _ (hih_prop1 A hA).1 (hih_prop1 A hA).2
              (hih_prop2 A hA).1 (hih_prop2 A hA).2
        refine h1.congr_fun fun n => ?_
        rw [Finset.sum_mul]
      have hsum_rhs : HasSum (fun n => 2 * (a S (n + 1) * z ^ (n + 1)))
          (2 * z * (∑ x ∈ Sgood, freeTreeVal (S.erase x) R z) +
           2 * (z * (freeTreeVal (∅ : Finset ι) R z * L)) +
           ∑ A ∈ Sprop, z * (freeTreeVal A R z * freeTreeVal (S \ A) R z)) := by
        refine ((hterm1.add hterm2).add hterm3).congr_fun fun n => ?_
        rw [← mul_assoc, hrec n, add_mul, add_mul]
      have heq := h2L.unique hsum_rhs
      have hze : z * freeTreeVal (∅ : Finset ι) R z = 1 - Real.sqrt (1 - 2 * z ^ 2) :=
        z_mul_freeTreeVal_empty R hz
      have hs_pos : 0 < Real.sqrt (1 - 2 * z ^ 2) := Real.sqrt_pos.mpr (by linarith)
      have hs_ne : Real.sqrt (1 - 2 * z ^ 2) ≠ 0 := hs_pos.ne'
      have hL_eq : L = freeTreeVal S R z := by
        rw [freeTreeVal_nonempty hS]
        rw [← Finset.mul_sum] at heq
        have h1 : 2 * Real.sqrt (1 - 2 * z ^ 2) * L =
            2 * z * (∑ x ∈ Sgood, freeTreeVal (S.erase x) R z) +
            z * (∑ A ∈ Sprop, freeTreeVal A R z * freeTreeVal (S \ A) R z) := by
          have : 2 * (z * (freeTreeVal (∅ : Finset ι) R z * L)) =
              2 * (1 - Real.sqrt (1 - 2 * z ^ 2)) * L := by
            rw [← mul_assoc z, hze]; ring
          linarith
        have h2s_ne : 2 * Real.sqrt (1 - 2 * z ^ 2) ≠ 0 := mul_ne_zero two_ne_zero hs_ne
        calc L = (2 * Real.sqrt (1 - 2 * z ^ 2) * L) / (2 * Real.sqrt (1 - 2 * z ^ 2)) := by
              rw [mul_div_cancel_left₀ _ h2s_ne]
          _ = (2 * z * (∑ x ∈ Sgood, freeTreeVal (S.erase x) R z) +
                z * (∑ A ∈ Sprop, freeTreeVal A R z * freeTreeVal (S \ A) R z)) /
                (2 * Real.sqrt (1 - 2 * z ^ 2)) := by rw [h1]
          _ = z / Real.sqrt (1 - 2 * z ^ 2) *
                ((∑ a ∈ S.filter (fun a => ∀ b ∈ S, b ≠ a → ¬ R a b), freeTreeVal (S.erase a) R z) +
                 (∑ A ∈ S.powerset.filter (fun A => A ≠ ∅ ∧ A ≠ S),
                    freeTreeVal A R z * freeTreeVal (S \ A) R z) / 2) := by
              dsimp only [Sgood, Sprop]; ring
      rwa [← hL_eq]

/-! #### Computable exact arithmetic in `ℚ[z, √(1 - 2z²)] / (1 - 2z²)^{p/2}` -/

/-- Evaluate an integer polynomial `P : List ℤ` at `z : ℝ`. -/
private def evalPoly (P : List ℤ) (z : ℝ) : ℝ :=
  match P with
  | [] => 0
  | c :: cs => (c : ℝ) + z * evalPoly cs z

private def polyTrim : List ℤ → List ℤ
  | [] => []
  | c :: cs =>
    match polyTrim cs with
    | [] => if c = 0 then [] else [c]
    | cs' => c :: cs'

private def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

private def polyNeg : List ℤ → List ℤ := List.map (fun c => -c)

private def polyScale (k : ℤ) : List ℤ → List ℤ := List.map (fun c => k * c)

private def polyMulZ (p : List ℤ) : List ℤ := 0 :: p

private def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

private lemma evalPoly_trim (P : List ℤ) (z : ℝ) : evalPoly (polyTrim P) z = evalPoly P z := by
  induction P with
  | nil => rfl
  | cons c cs ih =>
    simp only [polyTrim, evalPoly]
    cases h : polyTrim cs with
    | nil =>
      rw [h] at ih
      simp only [evalPoly] at ih
      rw [← ih, mul_zero, add_zero]
      split_ifs with hc
      · subst hc; simp [evalPoly]
      · simp [evalPoly]
    | cons d ds =>
      rw [h] at ih
      change (c : ℝ) + z * evalPoly (d :: ds) z = (c : ℝ) + z * evalPoly cs z
      rw [ih]

private lemma evalPoly_add (P Q : List ℤ) (z : ℝ) :
    evalPoly (polyAdd P Q) z = evalPoly P z + evalPoly Q z := by
  induction P generalizing Q with
  | nil => simp [polyAdd, evalPoly]
  | cons a p ih =>
    cases Q with
    | nil => simp [polyAdd, evalPoly]
    | cons b q => simp only [polyAdd, evalPoly, ih, Int.cast_add]; ring

private lemma evalPoly_scale (k : ℤ) (P : List ℤ) (z : ℝ) :
    evalPoly (polyScale k P) z = (k : ℝ) * evalPoly P z := by
  induction P with
  | nil => simp [polyScale, evalPoly]
  | cons a p ih =>
    simp only [polyScale, List.map, evalPoly, Int.cast_mul]
    rw [← polyScale, ih]; ring

private lemma evalPoly_mul (P Q : List ℤ) (z : ℝ) :
    evalPoly (polyMul P Q) z = evalPoly P z * evalPoly Q z := by
  induction P with
  | nil => simp [polyMul, evalPoly]
  | cons a p ih =>
    simp only [polyMul, evalPoly_add, evalPoly_scale, evalPoly, ih, Int.cast_zero]
    ring

/-- Computable representation of `(A(z) + B(z) * s) / (2 ^ d * s ^ p)` where `s = √(1 - 2z²)`. -/
private structure QUS where
  A : List ℤ
  B : List ℤ
  d : ℕ
  p : ℕ
deriving DecidableEq

private noncomputable def QUS.eval (q : QUS) (z : ℝ) : ℝ :=
  (evalPoly q.A z + evalPoly q.B z * Real.sqrt (1 - 2 * z ^ 2)) /
    ((2 : ℝ) ^ q.d * Real.sqrt (1 - 2 * z ^ 2) ^ q.p)

private def QUS.zero : QUS := ⟨[], [], 0, 0⟩
private def QUS.one : QUS := ⟨[1], [], 0, 0⟩
private def QUS.oneSubS : QUS := ⟨[1], [-1], 0, 0⟩

private def QUS.trim (q : QUS) : QUS := ⟨polyTrim q.A, polyTrim q.B, q.d, q.p⟩

private def polyMulOneSub2Z2Aux (prev2 prev1 : ℤ) : List ℤ → List ℤ
  | [] => [-2 * prev2, -2 * prev1]
  | c :: cs => (c - 2 * prev2) :: polyMulOneSub2Z2Aux prev1 c cs

private def polyMulOneSub2Z2 (P : List ℤ) : List ℤ :=
  polyMulOneSub2Z2Aux 0 0 P

private lemma evalPoly_mulOneSub2Z2Aux (prev2 prev1 : ℤ) (P : List ℤ) (z : ℝ) :
    evalPoly (polyMulOneSub2Z2Aux prev2 prev1 P) z =
      -2 * (prev2 : ℝ) - 2 * (prev1 : ℝ) * z + (1 - 2 * z ^ 2) * evalPoly P z := by
  induction P generalizing prev2 prev1 with
  | nil => simp [polyMulOneSub2Z2Aux, evalPoly]; ring
  | cons c cs ih =>
    simp only [polyMulOneSub2Z2Aux, evalPoly, ih, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring

private lemma evalPoly_mulOneSub2Z2 (P : List ℤ) (z : ℝ) :
    evalPoly (polyMulOneSub2Z2 P) z = (1 - 2 * z ^ 2) * evalPoly P z := by
  simp [polyMulOneSub2Z2, evalPoly_mulOneSub2Z2Aux]

/-- Multiply `(A + B*s)` by `s^k` (tail-recursive, no inner trimming). -/
private def mulSPow : ℕ → List ℤ → List ℤ → List ℤ × List ℤ
  | 0, A, B => (A, B)
  | k + 1, A, B => mulSPow k (polyMulOneSub2Z2 B) A

private lemma eval_mulSPow (k : ℕ) (A B : List ℤ) {z : ℝ} (hz : 2 * z ^ 2 < 1) :
    let res := mulSPow k A B
    evalPoly res.1 z + evalPoly res.2 z * Real.sqrt (1 - 2 * z ^ 2) =
      (evalPoly A z + evalPoly B z * Real.sqrt (1 - 2 * z ^ 2)) *
        Real.sqrt (1 - 2 * z ^ 2) ^ k := by
  induction k generalizing A B with
  | zero => simp [mulSPow]
  | succ k ih =>
    simp only [mulSPow]
    rw [ih (polyMulOneSub2Z2 B) A]
    simp only [evalPoly_mulOneSub2Z2]
    have hsq : Real.sqrt (1 - 2 * z ^ 2) ^ 2 = 1 - 2 * z ^ 2 := Real.sq_sqrt (by linarith)
    rw [pow_succ (Real.sqrt _)]
    linear_combination -evalPoly B z * Real.sqrt (1 - 2 * z ^ 2) ^ k * hsq

private def allEven : List ℤ → Bool
  | [] => true
  | c :: cs => (c % 2 == 0) && allEven cs

private def polyDiv2 : List ℤ → List ℤ := List.map (fun c => c / 2)

private lemma evalPoly_div2 {P : List ℤ} (h : allEven P = true) (z : ℝ) :
    2 * evalPoly (polyDiv2 P) z = evalPoly P z := by
  induction P with
  | nil => simp [polyDiv2, evalPoly]
  | cons c cs ih =>
    simp only [allEven, Bool.and_eq_true, beq_iff_eq] at h
    simp only [polyDiv2, List.map, evalPoly]
    have hc : (2 : ℝ) * ((c / 2 : ℤ) : ℝ) = (c : ℝ) := by
      have : 2 * (c / 2) = c := by omega
      exact_mod_cast this
    have hcs := ih h.2
    rw [mul_add, hc, mul_left_comm]
    exact congrArg (fun t => (c : ℝ) + z * t) hcs

private def QUS.shrinkAux : ℕ → QUS → QUS
  | 0, q => q
  | n + 1, q =>
    if q.d > 0 && allEven q.A && allEven q.B then
      QUS.shrinkAux n ⟨polyDiv2 q.A, polyDiv2 q.B, q.d - 1, q.p⟩
    else q

private def QUS.shrink (q : QUS) : QUS := QUS.shrinkAux q.d q

private lemma QUS.eval_shrinkAux (n : ℕ) (q : QUS) (z : ℝ) :
    (QUS.shrinkAux n q).eval z = q.eval z := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp only [QUS.shrinkAux]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [ih]
      simp only [QUS.eval]
      have hd : q.d = (q.d - 1) + 1 := by omega
      have hA := evalPoly_div2 h.1.2 z
      have hB := evalPoly_div2 h.2 z
      have h2d : (2 : ℝ) ^ q.d = (2 : ℝ) ^ (q.d - 1) * 2 := by
        conv_lhs => rw [hd]
        rw [pow_succ]
      have hnum : evalPoly q.A z + evalPoly q.B z * Real.sqrt (1 - 2 * z ^ 2) =
          2 * (evalPoly (polyDiv2 q.A) z + evalPoly (polyDiv2 q.B) z * Real.sqrt (1 - 2 * z ^ 2)) :=
            by
        rw [← hA, ← hB]; ring
      rw [h2d, hnum]
      ring
    · rfl

private lemma QUS.eval_shrink (q : QUS) (z : ℝ) : (q.shrink).eval z = q.eval z :=
  QUS.eval_shrinkAux q.d q z

private def QUS.add (q₁ q₂ : QUS) : QUS :=
  let d := max q₁.d q₂.d
  let p := max q₁.p q₂.p
  let (A₁, B₁) := mulSPow (p - q₁.p) (polyScale ((2 : ℤ) ^ (d - q₁.d)) q₁.A)
    (polyScale ((2 : ℤ) ^ (d - q₁.d)) q₁.B)
  let (A₂, B₂) := mulSPow (p - q₂.p) (polyScale ((2 : ℤ) ^ (d - q₂.d)) q₂.A)
    (polyScale ((2 : ℤ) ^ (d - q₂.d)) q₂.B)
  ⟨polyTrim (polyAdd A₁ A₂), polyTrim (polyAdd B₁ B₂), d, p⟩

private def QUS.mul (q₁ q₂ : QUS) : QUS :=
  let A := polyAdd (polyMul q₁.A q₂.A) (polyMulOneSub2Z2 (polyMul q₁.B q₂.B))
  let B := polyAdd (polyMul q₁.A q₂.B) (polyMul q₁.B q₂.A)
  ⟨polyTrim A, polyTrim B, q₁.d + q₂.d, q₁.p + q₂.p⟩

private def QUS.mulZ (q : QUS) : QUS :=
  ⟨polyTrim (0 :: q.A), polyTrim (0 :: q.B), q.d, q.p⟩

private def QUS.divS (q : QUS) : QUS :=
  ⟨q.A, q.B, q.d, q.p + 1⟩

private def QUS.divTwo (q : QUS) : QUS :=
  ⟨q.A, q.B, q.d + 1, q.p⟩

private lemma QUS.eval_zero (z : ℝ) : QUS.zero.eval z = 0 := by
  simp [QUS.eval, QUS.zero, evalPoly]

private lemma QUS.eval_one (z : ℝ) : QUS.one.eval z = 1 := by
  simp [QUS.eval, QUS.one, evalPoly]

private lemma QUS.eval_oneSubS (z : ℝ) : QUS.oneSubS.eval z = 1 - Real.sqrt (1 - 2 * z ^ 2) := by
  simp [QUS.eval, QUS.oneSubS, evalPoly]; ring

private lemma QUS.eval_mulZ (q : QUS) (z : ℝ) : (q.mulZ).eval z = z * q.eval z := by
  simp only [QUS.eval, QUS.mulZ, evalPoly_trim, evalPoly]
  push_cast; ring

private lemma QUS.eval_divS (q : QUS) (z : ℝ) :
    (q.divS).eval z = q.eval z / Real.sqrt (1 - 2 * z ^ 2) := by
  simp only [QUS.eval, QUS.divS, pow_succ]
  ring

private lemma QUS.eval_divTwo (q : QUS) (z : ℝ) : (q.divTwo).eval z = q.eval z / 2 := by
  simp only [QUS.eval, QUS.divTwo, pow_succ]
  ring

private lemma QUS.eval_add (q₁ q₂ : QUS) {z : ℝ} (hz : 2 * z ^ 2 < 1) :
    (q₁.add q₂).eval z = q₁.eval z + q₂.eval z := by
  have hs_ne : Real.sqrt (1 - 2 * z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  simp only [QUS.add, QUS.eval, evalPoly_trim, evalPoly_add]
  let r₁ := mulSPow (max q₁.p q₂.p - q₁.p)
    (polyScale ((2 : ℤ) ^ (max q₁.d q₂.d - q₁.d)) q₁.A)
    (polyScale ((2 : ℤ) ^ (max q₁.d q₂.d - q₁.d)) q₁.B)
  let r₂ := mulSPow (max q₁.p q₂.p - q₂.p)
    (polyScale ((2 : ℤ) ^ (max q₁.d q₂.d - q₂.d)) q₂.A)
    (polyScale ((2 : ℤ) ^ (max q₁.d q₂.d - q₂.d)) q₂.B)
  have h1 : evalPoly r₁.1 z + evalPoly r₁.2 z * Real.sqrt (1 - 2 * z ^ 2) =
      ((2 : ℝ) ^ (max q₁.d q₂.d - q₁.d) *
        (evalPoly q₁.A z + evalPoly q₁.B z * Real.sqrt (1 - 2 * z ^ 2))) *
      Real.sqrt (1 - 2 * z ^ 2) ^ (max q₁.p q₂.p - q₁.p) := by
    have h := eval_mulSPow (max q₁.p q₂.p - q₁.p)
      (polyScale ((2 : ℤ) ^ (max q₁.d q₂.d - q₁.d)) q₁.A)
      (polyScale ((2 : ℤ) ^ (max q₁.d q₂.d - q₁.d)) q₁.B) hz
    simp only [evalPoly_scale, Int.cast_pow, Int.cast_ofNat] at h
    dsimp only [r₁]; linarith
  have h2 : evalPoly r₂.1 z + evalPoly r₂.2 z * Real.sqrt (1 - 2 * z ^ 2) =
      ((2 : ℝ) ^ (max q₁.d q₂.d - q₂.d) *
        (evalPoly q₂.A z + evalPoly q₂.B z * Real.sqrt (1 - 2 * z ^ 2))) *
      Real.sqrt (1 - 2 * z ^ 2) ^ (max q₁.p q₂.p - q₂.p) := by
    have h := eval_mulSPow (max q₁.p q₂.p - q₂.p)
      (polyScale ((2 : ℤ) ^ (max q₁.d q₂.d - q₂.d)) q₂.A)
      (polyScale ((2 : ℤ) ^ (max q₁.d q₂.d - q₂.d)) q₂.B) hz
    simp only [evalPoly_scale, Int.cast_pow, Int.cast_ofNat] at h
    dsimp only [r₂]; linarith
  have hnum : (evalPoly r₁.1 z + evalPoly r₂.1 z) +
      (evalPoly r₁.2 z + evalPoly r₂.2 z) * Real.sqrt (1 - 2 * z ^ 2) =
      ((2 : ℝ) ^ (max q₁.d q₂.d - q₁.d) *
        (evalPoly q₁.A z + evalPoly q₁.B z * Real.sqrt (1 - 2 * z ^ 2))) *
        Real.sqrt (1 - 2 * z ^ 2) ^ (max q₁.p q₂.p - q₁.p) +
      ((2 : ℝ) ^ (max q₁.d q₂.d - q₂.d) *
        (evalPoly q₂.A z + evalPoly q₂.B z * Real.sqrt (1 - 2 * z ^ 2))) *
        Real.sqrt (1 - 2 * z ^ 2) ^ (max q₁.p q₂.p - q₂.p) := by
    linarith
  change ((evalPoly r₁.1 z + evalPoly r₂.1 z) +
      (evalPoly r₁.2 z + evalPoly r₂.2 z) * Real.sqrt (1 - 2 * z ^ 2)) / _ = _
  rw [hnum, add_div]
  have hd1 : (2 : ℝ) ^ max q₁.d q₂.d = (2 : ℝ) ^ q₁.d * (2 : ℝ) ^ (max q₁.d q₂.d - q₁.d) := by
    rw [← pow_add, Nat.add_sub_of_le (le_max_left _ _)]
  have hd2 : (2 : ℝ) ^ max q₁.d q₂.d = (2 : ℝ) ^ q₂.d * (2 : ℝ) ^ (max q₁.d q₂.d - q₂.d) := by
    rw [← pow_add, Nat.add_sub_of_le (le_max_right _ _)]
  have hp1 : Real.sqrt (1 - 2 * z ^ 2) ^ max q₁.p q₂.p =
      Real.sqrt (1 - 2 * z ^ 2) ^ q₁.p * Real.sqrt (1 - 2 * z ^ 2) ^ (max q₁.p q₂.p - q₁.p) := by
    rw [← pow_add, Nat.add_sub_of_le (le_max_left _ _)]
  have hp2 : Real.sqrt (1 - 2 * z ^ 2) ^ max q₁.p q₂.p =
      Real.sqrt (1 - 2 * z ^ 2) ^ q₂.p * Real.sqrt (1 - 2 * z ^ 2) ^ (max q₁.p q₂.p - q₂.p) := by
    rw [← pow_add, Nat.add_sub_of_le (le_max_right _ _)]
  congr 1
  · rw [hd1, hp1]
    have h2ne : (2 : ℝ) ^ (max q₁.d q₂.d - q₁.d) ≠ 0 := by positivity
    have hsne : Real.sqrt (1 - 2 * z ^ 2) ^ (max q₁.p q₂.p - q₁.p) ≠ 0 := pow_ne_zero _ hs_ne
    field_simp [h2ne, hsne]
  · rw [hd2, hp2]
    have h2ne : (2 : ℝ) ^ (max q₁.d q₂.d - q₂.d) ≠ 0 := by positivity
    have hsne : Real.sqrt (1 - 2 * z ^ 2) ^ (max q₁.p q₂.p - q₂.p) ≠ 0 := pow_ne_zero _ hs_ne
    field_simp [h2ne, hsne]

private lemma QUS.eval_mul (q₁ q₂ : QUS) {z : ℝ} (hz : 2 * z ^ 2 < 1) :
    (q₁.mul q₂).eval z = q₁.eval z * q₂.eval z := by
  have hs_sq : Real.sqrt (1 - 2 * z ^ 2) ^ 2 = 1 - 2 * z ^ 2 := Real.sq_sqrt (by linarith)
  simp only [QUS.mul, QUS.eval, evalPoly_trim, evalPoly_add, evalPoly_mul,
    evalPoly_mulOneSub2Z2, pow_add]
  have hnum :
      (evalPoly q₁.A z * evalPoly q₂.A z + (1 - 2 * z ^ 2) * (evalPoly q₁.B z * evalPoly q₂.B z)) +
        (evalPoly q₁.A z * evalPoly q₂.B z + evalPoly q₁.B z * evalPoly q₂.A z) *
          Real.sqrt (1 - 2 * z ^ 2) =
      (evalPoly q₁.A z + evalPoly q₁.B z * Real.sqrt (1 - 2 * z ^ 2)) *
        (evalPoly q₂.A z + evalPoly q₂.B z * Real.sqrt (1 - 2 * z ^ 2)) := by
    linear_combination -(evalPoly q₁.B z * evalPoly q₂.B z) * hs_sq
  rw [hnum]; ring

/-- Exact decidable equality of two `QUS` values (cross-multiplied to a common denominator). -/
private def QUS.equiv (q₁ q₂ : QUS) : Bool :=
  let d := max q₁.d q₂.d
  let p := max q₁.p q₂.p
  let (A₁, B₁) := mulSPow (p - q₁.p) (polyScale ((2 : ℤ) ^ (d - q₁.d)) q₁.A)
    (polyScale ((2 : ℤ) ^ (d - q₁.d)) q₁.B)
  let (A₂, B₂) := mulSPow (p - q₂.p) (polyScale ((2 : ℤ) ^ (d - q₂.d)) q₂.A)
    (polyScale ((2 : ℤ) ^ (d - q₂.d)) q₂.B)
  decide (polyTrim A₁ = polyTrim A₂ ∧ polyTrim B₁ = polyTrim B₂)

private lemma QUS.eval_eq_of_equiv {q₁ q₂ : QUS} (h : q₁.equiv q₂ = true)
    {z : ℝ} (hz : 2 * z ^ 2 < 1) : q₁.eval z = q₂.eval z := by
  have hs_ne : Real.sqrt (1 - 2 * z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  simp only [QUS.equiv, decide_eq_true_eq] at h
  rcases h with ⟨hA, hB⟩
  let r₁ := mulSPow (max q₁.p q₂.p - q₁.p)
    (polyScale ((2 : ℤ) ^ (max q₁.d q₂.d - q₁.d)) q₁.A)
    (polyScale ((2 : ℤ) ^ (max q₁.d q₂.d - q₁.d)) q₁.B)
  let r₂ := mulSPow (max q₁.p q₂.p - q₂.p)
    (polyScale ((2 : ℤ) ^ (max q₁.d q₂.d - q₂.d)) q₂.A)
    (polyScale ((2 : ℤ) ^ (max q₁.d q₂.d - q₂.d)) q₂.B)
  have h1 : evalPoly r₁.1 z + evalPoly r₁.2 z * Real.sqrt (1 - 2 * z ^ 2) =
      ((2 : ℝ) ^ (max q₁.d q₂.d - q₁.d) *
        (evalPoly q₁.A z + evalPoly q₁.B z * Real.sqrt (1 - 2 * z ^ 2))) *
      Real.sqrt (1 - 2 * z ^ 2) ^ (max q₁.p q₂.p - q₁.p) := by
    have h := eval_mulSPow (max q₁.p q₂.p - q₁.p)
      (polyScale ((2 : ℤ) ^ (max q₁.d q₂.d - q₁.d)) q₁.A)
      (polyScale ((2 : ℤ) ^ (max q₁.d q₂.d - q₁.d)) q₁.B) hz
    simp only [evalPoly_scale, Int.cast_pow, Int.cast_ofNat] at h
    dsimp only [r₁]; linarith
  have h2 : evalPoly r₂.1 z + evalPoly r₂.2 z * Real.sqrt (1 - 2 * z ^ 2) =
      ((2 : ℝ) ^ (max q₁.d q₂.d - q₂.d) *
        (evalPoly q₂.A z + evalPoly q₂.B z * Real.sqrt (1 - 2 * z ^ 2))) *
      Real.sqrt (1 - 2 * z ^ 2) ^ (max q₁.p q₂.p - q₂.p) := by
    have h := eval_mulSPow (max q₁.p q₂.p - q₂.p)
      (polyScale ((2 : ℤ) ^ (max q₁.d q₂.d - q₂.d)) q₂.A)
      (polyScale ((2 : ℤ) ^ (max q₁.d q₂.d - q₂.d)) q₂.B) hz
    simp only [evalPoly_scale, Int.cast_pow, Int.cast_ofNat] at h
    dsimp only [r₂]; linarith
  have hA' : evalPoly r₁.1 z = evalPoly r₂.1 z := by
    rw [← evalPoly_trim, hA, evalPoly_trim]
  have hB' : evalPoly r₁.2 z = evalPoly r₂.2 z := by
    rw [← evalPoly_trim, hB, evalPoly_trim]
  have heq : ((2 : ℝ) ^ (max q₁.d q₂.d - q₁.d) *
        (evalPoly q₁.A z + evalPoly q₁.B z * Real.sqrt (1 - 2 * z ^ 2))) *
      Real.sqrt (1 - 2 * z ^ 2) ^ (max q₁.p q₂.p - q₁.p) =
      ((2 : ℝ) ^ (max q₁.d q₂.d - q₂.d) *
        (evalPoly q₂.A z + evalPoly q₂.B z * Real.sqrt (1 - 2 * z ^ 2))) *
      Real.sqrt (1 - 2 * z ^ 2) ^ (max q₁.p q₂.p - q₂.p) := by
    rw [← h1, ← h2, hA', hB']
  have hd1 : (2 : ℝ) ^ max q₁.d q₂.d = (2 : ℝ) ^ q₁.d * (2 : ℝ) ^ (max q₁.d q₂.d - q₁.d) := by
    rw [← pow_add, Nat.add_sub_of_le (le_max_left _ _)]
  have hd2 : (2 : ℝ) ^ max q₁.d q₂.d = (2 : ℝ) ^ q₂.d * (2 : ℝ) ^ (max q₁.d q₂.d - q₂.d) := by
    rw [← pow_add, Nat.add_sub_of_le (le_max_right _ _)]
  have hp1 : Real.sqrt (1 - 2 * z ^ 2) ^ max q₁.p q₂.p =
      Real.sqrt (1 - 2 * z ^ 2) ^ q₁.p * Real.sqrt (1 - 2 * z ^ 2) ^ (max q₁.p q₂.p - q₁.p) := by
    rw [← pow_add, Nat.add_sub_of_le (le_max_left _ _)]
  have hp2 : Real.sqrt (1 - 2 * z ^ 2) ^ max q₁.p q₂.p =
      Real.sqrt (1 - 2 * z ^ 2) ^ q₂.p * Real.sqrt (1 - 2 * z ^ 2) ^ (max q₁.p q₂.p - q₂.p) := by
    rw [← pow_add, Nat.add_sub_of_le (le_max_right _ _)]
  simp only [QUS.eval]
  have h21 : (2 : ℝ) ^ q₁.d ≠ 0 := by positivity
  have h22 : (2 : ℝ) ^ q₂.d ≠ 0 := by positivity
  have hs1 : Real.sqrt (1 - 2 * z ^ 2) ^ q₁.p ≠ 0 := pow_ne_zero _ hs_ne
  have hs2 : Real.sqrt (1 - 2 * z ^ 2) ^ q₂.p ≠ 0 := pow_ne_zero _ hs_ne
  have h2m : (2 : ℝ) ^ max q₁.d q₂.d ≠ 0 := by positivity
  have hsm : Real.sqrt (1 - 2 * z ^ 2) ^ max q₁.p q₂.p ≠ 0 := pow_ne_zero _ hs_ne
  calc (evalPoly q₁.A z + evalPoly q₁.B z * Real.sqrt (1 - 2 * z ^ 2)) /
        ((2 : ℝ) ^ q₁.d * Real.sqrt (1 - 2 * z ^ 2) ^ q₁.p)
      = ((2 : ℝ) ^ (max q₁.d q₂.d - q₁.d) *
          (evalPoly q₁.A z + evalPoly q₁.B z * Real.sqrt (1 - 2 * z ^ 2)) *
          Real.sqrt (1 - 2 * z ^ 2) ^ (max q₁.p q₂.p - q₁.p)) /
        ((2 : ℝ) ^ max q₁.d q₂.d * Real.sqrt (1 - 2 * z ^ 2) ^ max q₁.p q₂.p) := by
          rw [hd1, hp1]; field_simp [h21, hs1]
    _ = ((2 : ℝ) ^ (max q₁.d q₂.d - q₂.d) *
          (evalPoly q₂.A z + evalPoly q₂.B z * Real.sqrt (1 - 2 * z ^ 2)) *
          Real.sqrt (1 - 2 * z ^ 2) ^ (max q₁.p q₂.p - q₂.p)) /
        ((2 : ℝ) ^ max q₁.d q₂.d * Real.sqrt (1 - 2 * z ^ 2) ^ max q₁.p q₂.p) := by
          rw [heq]
    _ = (evalPoly q₂.A z + evalPoly q₂.B z * Real.sqrt (1 - 2 * z ^ 2)) /
        ((2 : ℝ) ^ q₂.d * Real.sqrt (1 - 2 * z ^ 2) ^ q₂.p) := by
          rw [hd2, hp2]; field_simp [h22, hs2]

/-- Computable `QUS` for `freeTreeVal S R z` when `S` is a nonempty list of distinct elements of `ι`
(represented via `List.foldl QUS.add QUS.zero`), and `z * freeTreeVal S R z` for any `S`! -/
private def qusSum (L : List QUS) : QUS :=
  L.foldl QUS.add QUS.zero

private lemma eval_qusSum (L : List QUS) {z : ℝ} (hz : 2 * z ^ 2 < 1) :
    (qusSum L).eval z = (L.map (fun q => q.eval z)).sum := by
  unfold qusSum
  suffices ∀ (acc : QUS) (L : List QUS),
      (L.foldl QUS.add acc).eval z = acc.eval z + (L.map (fun q => q.eval z)).sum by
    simpa [QUS.eval_zero] using this QUS.zero L
  intro acc L
  induction L generalizing acc with
  | nil => simp
  | cons q qs ih =>
    simp only [List.foldl, List.map, List.sum_cons, ih, QUS.eval_add _ _ hz]
    ring

/-- All ordered partitions `(A, B)` of a list `L` into two sublists. -/
private def allSplits {ι : Type*} : List ι → List (List ι × List ι)
  | [] => [([], [])]
  | a :: t =>
    let rest := allSplits t
    rest.map (fun p => (a :: p.1, p.2)) ++ rest.map (fun p => (p.1, a :: p.2))

private lemma allSplits_mem_props {ι : Type*} [DecidableEq ι] {L : List ι} (hL : L.Nodup)
    {A B : List ι} (h : (A, B) ∈ allSplits L) :
    A.Nodup ∧ B.Nodup ∧ A.toFinset ∪ B.toFinset = L.toFinset ∧
      Disjoint A.toFinset B.toFinset := by
  induction L generalizing A B with
  | nil =>
    simp only [allSplits, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | cons a t ih =>
    rw [List.nodup_cons] at hL
    simp only [allSplits, List.mem_append, List.mem_map] at h
    rcases h with ⟨⟨A', B'⟩, hmem, heq⟩ | ⟨⟨A', B'⟩, hmem, heq⟩
    · simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      obtain ⟨hA', hB', hunion, hdisj⟩ := ih hL.2 hmem
      have haA' : a ∉ A' := fun ha =>
        hL.1 (List.mem_toFinset.mp (hunion ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr ha)))
      have haB' : a ∉ B' := fun ha =>
        hL.1 (List.mem_toFinset.mp (hunion ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr ha)))
      refine ⟨List.nodup_cons.mpr ⟨haA', hA'⟩, hB', ?_, ?_⟩
      · simp only [List.toFinset_cons, Finset.insert_union, hunion]
      · simp only [List.toFinset_cons, Finset.disjoint_insert_left, List.mem_toFinset]
        exact ⟨haB', hdisj⟩
    · simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      obtain ⟨hA', hB', hunion, hdisj⟩ := ih hL.2 hmem
      have haA' : a ∉ A' := fun ha =>
        hL.1 (List.mem_toFinset.mp (hunion ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr ha)))
      have haB' : a ∉ B' := fun ha =>
        hL.1 (List.mem_toFinset.mp (hunion ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr ha)))
      refine ⟨hA', List.nodup_cons.mpr ⟨haB', hB'⟩, ?_, ?_⟩
      · simp only [List.toFinset_cons, Finset.union_insert, hunion]
      · simp only [List.toFinset_cons, Finset.disjoint_insert_right, List.mem_toFinset]
        exact ⟨haA', hdisj⟩

private lemma allSplits_map_toFinset {ι : Type*} [DecidableEq ι] {L : List ι} (hL : L.Nodup) :
    ((allSplits L).map (fun p => p.1.toFinset)).Nodup ∧
    ∀ A : Finset ι, A ∈ (allSplits L).map (fun p => p.1.toFinset) ↔ A ∈ L.toFinset.powerset := by
  induction L with
  | nil =>
    simp [allSplits]
  | cons a t ih =>
    rw [List.nodup_cons] at hL
    obtain ⟨hnodup, hmem⟩ := ih hL.2
    have h1 : (allSplits (a :: t)).map (fun p => p.1.toFinset) =
        ((allSplits t).map (fun p => p.1.toFinset)).map (insert a) ++
        (allSplits t).map (fun p => p.1.toFinset) := by
      simp [allSplits, List.map_append, List.map_map, Function.comp_def]
    rw [h1]
    have ha_not_in : ∀ A ∈ (allSplits t).map (fun p => p.1.toFinset), a ∉ A := by
      intro A hA ha
      have hsub := Finset.mem_powerset.mp ((hmem A).mp hA)
      exact hL.1 (List.mem_toFinset.mp (hsub ha))
    constructor
    · rw [List.nodup_append]
      refine ⟨?_, hnodup, ?_⟩
      · refine List.Nodup.map_on (fun A hA B hB h => ?_) hnodup
        have h1 := congr_arg (fun s => Finset.erase s a) h
        simpa [Finset.erase_insert (ha_not_in A hA), Finset.erase_insert (ha_not_in B hB)] using h1
      · intro X hX Y hY hXY
        rcases List.mem_map.mp hX with ⟨A, hA, rfl⟩
        exact ha_not_in Y hY (hXY ▸ Finset.mem_insert_self a A)
    · intro A
      rw [List.mem_append, List.mem_map, hmem, Finset.mem_powerset, Finset.mem_powerset,
        List.toFinset_cons]
      constructor
      · rintro (⟨B, hB, rfl⟩ | hsub)
        · exact Finset.insert_subset_insert a (Finset.mem_powerset.mp ((hmem B).mp hB))
        · exact hsub.trans (Finset.subset_insert a _)
      · intro hsub
        by_cases ha : a ∈ A
        · left
          refine ⟨A.erase a, (hmem _).mpr (Finset.mem_powerset.mpr fun x hx => ?_),
            Finset.insert_erase ha⟩
          have hx' := hsub (Finset.mem_of_mem_erase hx)
          exact (Finset.mem_insert.mp hx').resolve_left (Finset.ne_of_mem_erase hx)
        · right
          intro x hx
          exact (Finset.mem_insert.mp (hsub hx)).resolve_left (fun h => ha (h ▸ hx))

/-- Computable `QUS` for `freeTreeVal L.toFinset R z` (when `L ≠ []`) and `z *
  freeTreeVal L.toFinset R z`
(for any `L`), using structural recursion on `fuel`. -/
private def freeTreeQUSFuel {ι : Type*} [DecidableEq ι] (R : ι → ι → Bool) :
    ℕ → List ι → QUS × QUS
  | 0, _ => (QUS.zero, QUS.oneSubS)
  | _ + 1, [] => (QUS.zero, QUS.oneSubS)
  | n + 1, a :: t =>
    let L := a :: t
    let good := L.filter (fun x => L.all (fun y => decide (y = x) || !R x y))
    let term1 := qusSum (good.map (fun x => (freeTreeQUSFuel R n (L.erase x)).2))
    let props := (allSplits L).filter (fun p => !p.1.isEmpty && !p.2.isEmpty)
    let term2 := qusSum (props.map (fun p =>
      (freeTreeQUSFuel R n p.1).1.mul (freeTreeQUSFuel R n p.2).1))
    let fQ := (term1.add ((term2.divTwo).mulZ)).divS
    (fQ, fQ.mulZ)

private lemma allSplits_length_sum {ι : Type*} {L A B : List ι} (h : (A, B) ∈ allSplits L) :
    A.length + B.length = L.length := by
  induction L generalizing A B with
  | nil =>
    simp only [allSplits, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | cons a t ih =>
    simp only [allSplits, List.mem_append, List.mem_map] at h
    rcases h with ⟨⟨A', B'⟩, hmem, heq⟩ | ⟨⟨A', B'⟩, hmem, heq⟩
    · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      have := ih hmem; simp; omega
    · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      have := ih hmem; simp; omega

private lemma list_map_sum_eq_finset_sum {α : Type*} [DecidableEq α]
    (L : List α) (hL : L.Nodup) (f : α → ℝ) :
    (L.map f).sum = ∑ x ∈ L.toFinset, f x := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa using hL.1), ih hL.2]

private lemma eval_freeTreeQUSFuel {ι : Type*} [DecidableEq ι] (R : ι → ι → Bool)
    (n : ℕ) (L : List ι) (hL : L.Nodup) (hlen : L.length ≤ n)
    {z : ℝ} (hz : 2 * z ^ 2 < 1) :
    (L ≠ [] → (freeTreeQUSFuel R n L).1.eval z =
      freeTreeVal L.toFinset (fun a b => R a b = true) z) ∧
    (freeTreeQUSFuel R n L).2.eval z =
      z * freeTreeVal L.toFinset (fun a b => R a b = true) z := by
  induction n generalizing L with
  | zero =>
    have hL0 : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hL0
    refine ⟨fun h => absurd rfl h, ?_⟩
    simp only [freeTreeQUSFuel, QUS.eval_oneSubS, List.toFinset_nil]
    exact (z_mul_freeTreeVal_empty _ hz).symm
  | succ n ih =>
    cases L with
    | nil =>
      refine ⟨fun h => absurd rfl h, ?_⟩
      simp only [freeTreeQUSFuel, QUS.eval_oneSubS, List.toFinset_nil]
      exact (z_mul_freeTreeVal_empty _ hz).symm
    | cons a t =>
      set L := a :: t
      have hL_ne : L ≠ [] := List.cons_ne_nil a t
      have hS_ne : L.toFinset ≠ ∅ := by simp [L]
      have hmain : (freeTreeQUSFuel R (n + 1) (a :: t)).1.eval z =
          freeTreeVal (a :: t).toFinset (fun x y => R x y = true) z := by
        simp only [freeTreeQUSFuel, QUS.eval_divS, QUS.eval_add _ _ hz, QUS.eval_mulZ,
          QUS.eval_divTwo, eval_qusSum _ hz, List.map_map]
        rw [freeTreeVal_nonempty hS_ne]
        let good := L.filter (fun x => L.all (fun y => decide (y = x) || !R x y))
        let props := (allSplits L).filter (fun p => !p.1.isEmpty && !p.2.isEmpty)
        have hterm1 : (good.map (fun x => (freeTreeQUSFuel R n (L.erase x)).2.eval z)).sum =
            z * ∑ x ∈ L.toFinset.filter (fun x => ∀ y ∈ L.toFinset, y ≠ x → ¬ R x y = true),
              freeTreeVal (L.toFinset.erase x) (fun x y => R x y = true) z := by
          have hmap : good.map (fun x => (freeTreeQUSFuel R n (L.erase x)).2.eval z) =
              good.map (fun x => z * freeTreeVal (L.toFinset.erase x) (fun x y =>
                R x y = true) z) := by
            refine List.map_congr_left fun x hx => ?_
            have hxL : x ∈ L := (List.mem_filter.mp hx).1
            have hle : (L.erase x).length ≤ n := by
              rw [List.length_erase_of_mem hxL]; omega
            have h := (ih (L.erase x) (hL.erase x) hle).2
            have herase : (L.erase x).toFinset = L.toFinset.erase x := by
              ext y; simp [hL.mem_erase_iff]
            rwa [herase] at h
          rw [hmap]
          have hgood_nodup : good.Nodup := hL.filter _
          have hgood_fin : good.toFinset =
              L.toFinset.filter (fun x => ∀ y ∈ L.toFinset, y ≠ x → ¬ R x y = true) := by
            ext x
            simp only [good, List.mem_toFinset, List.mem_filter, List.all_eq_true, Bool.or_eq_true,
              decide_eq_true_eq, Bool.not_eq_true', Finset.mem_filter]
            constructor
            · rintro ⟨hx, hall⟩
              refine ⟨hx, fun y hy hne hR => ?_⟩
              rcases hall y hy with rfl | hfalse
              · exact hne rfl
              · rw [hR] at hfalse; exact Bool.noConfusion hfalse
            · rintro ⟨hx, hall⟩
              refine ⟨hx, fun y hy => ?_⟩
              by_cases hyx : y = x
              · left; exact hyx
              · right; cases hR : R x y
                · rfl
                · exact absurd hR (hall y hy hyx)
          rw [← hgood_fin, list_map_sum_eq_finset_sum good hgood_nodup, Finset.mul_sum]
        have hterm2 : (props.map (fun p =>
              ((freeTreeQUSFuel R n p.1).1.mul (freeTreeQUSFuel R n p.2).1).eval z)).sum =
            ∑ A ∈ L.toFinset.powerset.filter (fun A => A ≠ ∅ ∧ A ≠ L.toFinset),
              freeTreeVal A (fun x y => R x y = true) z *
                freeTreeVal (L.toFinset \ A) (fun x y => R x y = true) z := by
          have hmap : props.map (fun p =>
                ((freeTreeQUSFuel R n p.1).1.mul (freeTreeQUSFuel R n p.2).1).eval z) =
              props.map (fun p =>
                freeTreeVal p.1.toFinset (fun x y => R x y = true) z *
                  freeTreeVal (L.toFinset \ p.1.toFinset) (fun x y => R x y = true) z) := by
            refine List.map_congr_left fun p hp => ?_
            have hp_mem : p ∈ allSplits L := (List.mem_filter.mp hp).1
            have hp_ne : p.1 ≠ [] ∧ p.2 ≠ [] := by
              have hb := (List.mem_filter.mp hp).2
              simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hb
              exact hb
            obtain ⟨h1n, h2n, hunion, hdisj⟩ := allSplits_mem_props hL hp_mem
            have hsumlen := allSplits_length_sum hp_mem
            have h1pos : 0 < p.1.length := List.length_pos_of_ne_nil hp_ne.1
            have h2pos : 0 < p.2.length := List.length_pos_of_ne_nil hp_ne.2
            have h1 := (ih p.1 h1n (by omega)).1 hp_ne.1
            have h2 := (ih p.2 h2n (by omega)).1 hp_ne.2
            have hcompl : p.2.toFinset = L.toFinset \ p.1.toFinset := by
              rw [← hunion, Finset.union_sdiff_cancel_left hdisj]
            rw [QUS.eval_mul _ _ hz, h1, h2, hcompl]
          rw [hmap]
          -- Convert `props.map (fun p => f p.1.toFinset)` to a `Finset.sum`.
          let f : Finset ι → ℝ := fun A =>
            freeTreeVal A (fun x y => R x y = true) z *
              freeTreeVal (L.toFinset \ A) (fun x y => R x y = true) z
          change (props.map (fun p => f p.1.toFinset)).sum = _
          have hcomp : props.map (fun p => f p.1.toFinset) =
              (props.map (fun p => p.1.toFinset)).map f := by
            simp [List.map_map, Function.comp_def]
          rw [hcomp]
          obtain ⟨hall_nodup, hall_mem⟩ := allSplits_map_toFinset hL
          have hprops_nodup : (props.map (fun p => p.1.toFinset)).Nodup := by
            have hsub : props.Sublist (allSplits L) := List.filter_sublist
            exact hall_nodup.sublist (hsub.map _)
          have hprops_fin : (props.map (fun p => p.1.toFinset)).toFinset =
              L.toFinset.powerset.filter (fun A => A ≠ ∅ ∧ A ≠ L.toFinset) := by
            ext A
            simp only [List.mem_toFinset, List.mem_map, Finset.mem_filter]
            constructor
            · rintro ⟨p, hp, rfl⟩
              have hp_mem : p ∈ allSplits L := (List.mem_filter.mp hp).1
              have hp_ne : p.1 ≠ [] ∧ p.2 ≠ [] := by
                have hb := (List.mem_filter.mp hp).2
                simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hb
                exact hb
              obtain ⟨_, _, hunion, hdisj⟩ := allSplits_mem_props hL hp_mem
              refine ⟨(hall_mem _).mp (List.mem_map.mpr ⟨p, hp_mem, rfl⟩), ?_, ?_⟩
              · simpa using hp_ne.1
              · intro heq
                have h2e : p.2.toFinset = ∅ := by
                  rw [← Finset.union_sdiff_cancel_left hdisj, hunion, heq, Finset.sdiff_self]
                exact hp_ne.2 (by
                  cases hp2 : p.2 with
                  | nil => rfl
                  | cons b bs =>
                    exfalso
                    exact Finset.notMem_empty b (h2e ▸ List.mem_toFinset.mpr (by simp [hp2])))
            · rintro ⟨hApow, hA0, hAL⟩
              obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp ((hall_mem A).mpr hApow)
              obtain ⟨_, _, hunion, hdisj⟩ := allSplits_mem_props hL hp_mem
              have h1ne : p.1 ≠ [] := fun h => hA0 (by simp [h])
              have h2ne : p.2 ≠ [] := fun h => hAL (by rw [← hunion, h]; simp)
              refine ⟨p, List.mem_filter.mpr ⟨hp_mem, ?_⟩, rfl⟩
              simp [h1ne, h2ne]
          rw [← hprops_fin, list_map_sum_eq_finset_sum _ hprops_nodup]
        change ((good.map (fun x => (freeTreeQUSFuel R n (L.erase x)).2.eval z)).sum +
            z * ((props.map (fun p =>
              ((freeTreeQUSFuel R n p.1).1.mul (freeTreeQUSFuel R n p.2).1).eval z)).sum / 2)) /
            Real.sqrt (1 - 2 * z ^ 2) = _
        rw [hterm1, hterm2]
        ring
      refine ⟨fun _ => hmain, ?_⟩
      change ((freeTreeQUSFuel R (n + 1) L).1.mulZ).eval z = _
      rw [QUS.eval_mulZ, hmain]

end Stage2

/-! ### Stage 3: Component-DAG decomposition and generating functions (Theorems 2 & 3) -/

section Stage3A

/-- Raw parent-component assignment for `k` reticulations: reticulation `i.succ` has parent
components `(H i).1` and `(H i).2` (ordered `(H i).1 ≤ (H i).2`). -/
private abbrev CompDAGData (k : ℕ) := Fin k → Fin (k + 1) × Fin (k + 1)

/-- Directed adjacency in the component DAG: `c → d` iff `d = i.succ` and `c` is a parent of `i`. -/
private def dagEdge {k : ℕ} (H : CompDAGData k) (c d : Fin (k + 1)) : Bool :=
  match d with
  | ⟨0, _⟩ => false
  | ⟨i + 1, hi⟩ =>
    let p := H ⟨i, Nat.lt_of_succ_lt_succ hi⟩
    decide (c = p.1 ∨ c = p.2)

/-- Reflexive-transitive reachability in `dagEdge H` within `n` steps (only steps through
non-root vertices `i.succ`, since `dagEdge H _ 0 = false`). -/
private def dagReachAux {k : ℕ} (H : CompDAGData k) : ℕ → Fin (k + 1) → Fin (k + 1) → Bool
  | 0, c, d => decide (c = d)
  | n + 1, c, d =>
    dagReachAux H n c d ||
      (List.finRange k).any fun i => dagEdge H c i.succ && dagReachAux H n i.succ d

private lemma dagReachAux_zero {k : ℕ} (H : CompDAGData k) (c d : Fin (k + 1)) :
    dagReachAux H 0 c d = decide (c = d) := rfl

private lemma dagReachAux_succ {k : ℕ} (H : CompDAGData k) (n : ℕ) (c d : Fin (k + 1)) :
    dagReachAux H (n + 1) c d =
      (dagReachAux H n c d ||
        (List.finRange k).any fun i => dagEdge H c i.succ && dagReachAux H n i.succ d) := rfl

private def dagReach {k : ℕ} (H : CompDAGData k) (c d : Fin (k + 1)) : Bool :=
  dagReachAux H k c d

/-- Strict (nonempty-path) reachability in `dagEdge H`. -/
private def dagTrans {k : ℕ} (H : CompDAGData k) (c d : Fin (k + 1)) : Bool :=
  (List.finRange k).any (fun i => dagEdge H c i.succ && dagReach H i.succ d)

/-- Soundness & completeness of `dagReach` with respect to `Relation.ReflTransGen`. -/
private lemma dagReachAux_spec {k : ℕ} (H : CompDAGData k) (n : ℕ) (c d : Fin (k + 1)) :
    dagReachAux H n c d = true → Relation.ReflTransGen (fun u v => dagEdge H u v = true) c d := by
  induction n generalizing c d with
  | zero =>
    intro h; rw [dagReachAux_zero,
      decide_eq_true_eq] at h; subst h; exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro h
    rw [dagReachAux_succ] at h
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨i, _, hci, hid⟩
    · exact ih c d h
    · exact Relation.ReflTransGen.head hci (ih i.succ d hid)

private lemma dagReachAux_of_reflTransGen_len {k : ℕ} (H : CompDAGData k) :
    ∀ {c d : Fin (k + 1)}, Relation.ReflTransGen (fun u v => dagEdge H u v = true) c d →
      ∃ m ≤ k, dagReachAux H m c d = true := by
  intro c d h
  have hmono : ∀ n c d, dagReachAux H n c d = true → dagReachAux H (n + 1) c d = true := by
    intro n c d h1; rw [dagReachAux_succ, h1]; rfl
  have hstep : ∀ n c w d, dagEdge H c w = true → dagReachAux H n w d = true →
      dagReachAux H (n + 1) c d = true := by
    intro n c w d h1 h2
    rcases w with ⟨v, hv⟩
    cases v with
    | zero => simp [dagEdge] at h1
    | succ i =>
      rw [dagReachAux_succ]
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
      exact Or.inr ⟨⟨i, Nat.lt_of_succ_lt_succ hv⟩, List.mem_finRange _, h1, h2⟩
  -- For fixed `d`, `S n = {c | dagReachAux H n c d = true}` is increasing and contains `d` at `n =
  -- 0`.
  let S : ℕ → Finset (Fin (k + 1)) :=
    fun n => Finset.univ.filter (fun c => dagReachAux H n c d = true)
  have hS_mono : ∀ n, S n ⊆ S (n + 1) := fun n x hx => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hmono n x d hx
  have hS0 : 1 ≤ (S 0).card := Finset.card_pos.mpr ⟨d, by simp [S, dagReachAux]⟩
  have hfix : ∃ m ≤ k, S m = S (m + 1) := by
    by_contra hall
    push Not at hall
    have hlt : ∀ m ≤ k, (S m).card < (S (m + 1)).card := fun m hm =>
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS_mono m, hall m hm⟩)
    have hge : ∀ m ≤ k + 1, m + 1 ≤ (S m).card := by
      intro m
      induction m with
      | zero => intro _; exact hS0
      | succ m ih =>
        intro hm
        have h1 := ih (by omega)
        have h2 := hlt m (by omega)
        omega
    have hcard := hge (k + 1) le_rfl
    have hle : (S (k + 1)).card ≤ k + 1 := by
      simpa using Finset.card_le_univ (S (k + 1))
    omega
  obtain ⟨m, hm_le, hm_eq⟩ := hfix
  refine ⟨m, hm_le, ?_⟩
  have hmem : ∀ x, Relation.ReflTransGen (fun u v => dagEdge H u v = true) x d → x ∈ S m := by
    intro x hx
    induction hx using Relation.ReflTransGen.head_induction_on with
    | refl =>
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have h0 : dagReachAux H 0 d d = true := by rw [dagReachAux_zero]; simp
      have hm : ∀ t, dagReachAux H t d d = true := by
        intro t; induction t with | zero => exact h0 | succ t iht => exact hmono t d d iht
      exact hm m
    | @head y z hyz _ ih =>
      rw [hm_eq]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ih ⊢
      exact hstep m y z d hyz ih
  exact (Finset.mem_filter.mp (hmem c h)).2

private lemma dagReach_iff {k : ℕ} (H : CompDAGData k) (c d : Fin (k + 1)) :
    dagReach H c d = true ↔ Relation.ReflTransGen (fun u v => dagEdge H u v = true) c d := by
  constructor
  · exact dagReachAux_spec H k c d
  · intro h
    obtain ⟨m, hm, hreach⟩ := dagReachAux_of_reflTransGen_len H h
    have hmono : ∀ a b, a ≤ b → dagReachAux H a c d = true → dagReachAux H b c d = true := by
      intro a b hab
      induction hab with
      | refl => exact id
      | step _ ih => intro h1; rw [dagReachAux_succ, ih h1]; rfl
    exact hmono m k hm hreach

private lemma dagTrans_iff {k : ℕ} (H : CompDAGData k) (c d : Fin (k + 1)) :
    dagTrans H c d = true ↔ Relation.TransGen (fun u v => dagEdge H u v = true) c d := by
  simp only [dagTrans, List.any_eq_true, Bool.and_eq_true, List.mem_finRange, true_and,
    dagReach_iff]
  constructor
  · rintro ⟨i, hci, hid⟩; exact Relation.TransGen.head' hci hid
  · intro h
    obtain ⟨w, hcw, hwd⟩ := Relation.TransGen.head'_iff.mp h
    rcases w with ⟨v, hv⟩
    cases v with
    | zero => simp [dagEdge] at hcw
    | succ i => exact ⟨⟨i, Nat.lt_of_succ_lt_succ hv⟩, hcw, hwd⟩

/-- Validity predicate for a component DAG: ordered parent pairs and acyclicity. -/
private def isValidCompDAG {k : ℕ} (H : CompDAGData k) : Bool :=
  (List.finRange k).all (fun i => decide ((H i).1 ≤ (H i).2)) &&
  (List.finRange k).all (fun i => !dagTrans H i.succ i.succ)

private lemma isValidCompDAG_iff {k : ℕ} (H : CompDAGData k) :
    isValidCompDAG H = true ↔
      (∀ i : Fin k, (H i).1 ≤ (H i).2) ∧
      (∀ c : Fin (k + 1), ¬ Relation.TransGen (fun u v => dagEdge H u v = true) c c) := by
  simp only [isValidCompDAG, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, Bool.not_eq_true', ← dagTrans_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun c hc => ?_⟩
    rcases c with ⟨v, hv⟩
    cases v with
    | zero =>
      rw [dagTrans_iff] at hc
      cases hc with
      | single h => simp [dagEdge] at h
      | tail _ h => simp [dagEdge] at h
    | succ i =>
      have := h2 ⟨i, Nat.lt_of_succ_lt_succ hv⟩
      exact Bool.noConfusion (this.symm.trans hc)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i => ?_⟩
    cases h : dagTrans H i.succ i.succ
    · rfl
    · exact absurd h (h2 i.succ)

/-- In any valid component DAG with `k ≥ 1`, component `0` has at least one outgoing edge. -/
private lemma validCompDAG_out_zero_nonempty {k : ℕ} (hk : 1 ≤ k) {H : CompDAGData k}
    (hH : isValidCompDAG H = true) :
    ∃ i : Fin k, (H i).1 = 0 ∨ (H i).2 = 0 := by
  have hacyc := (isValidCompDAG_iff H).mp hH |>.2
  -- Walk backwards from `⟨1, _⟩` along parents: by acyclicity and finiteness, must hit `0`!
  have hreach0 : ∀ c : Fin (k + 1),
      Relation.ReflTransGen (fun u v => dagEdge H u v = true) 0 c := by
    -- Strong induction on the number of vertices reachable FROM `c`? Easier: walk backwards at most
    -- `k + 1` steps!
    let prev : Fin (k + 1) → Fin (k + 1) := fun c =>
      match c with
      | ⟨0, _⟩ => 0
      | ⟨i + 1, hi⟩ => (H ⟨i, Nat.lt_of_succ_lt_succ hi⟩).1
    have hprev_edge : ∀ c : Fin (k + 1), c ≠ 0 → dagEdge H (prev c) c = true := by
      intro c hc
      rcases c with ⟨v, hv⟩
      cases v with
      | zero => exact absurd rfl hc
      | succ i => simp [prev, dagEdge]
    intro c
    -- Show `∃ m ≤ k + 1, prev^[m] c = 0`, otherwise pigeonhole gives a cycle!
    have hhit : ∃ m ≤ k + 1, prev^[m] c = 0 := by
      by_contra hno
      push Not at hno
      have hne : ∀ m ≤ k + 1, prev^[m] c ≠ 0 := hno
      -- `fun j : Fin (k + 2) => prev^[j.1] c` cannot be injective into `Fin (k + 1)`.
      have hnotinj : ¬ Function.Injective (fun j : Fin (k + 2) => prev^[j.1] c) := fun hinj => by
        have := Fintype.card_le_of_injective _ hinj
        simp at this
      rw [Function.Injective] at hnotinj
      push Not at hnotinj
      obtain ⟨j₁, j₂, heq, hjne⟩ := hnotinj
      wlog hlt : j₁.1 < j₂.1 generalizing j₁ j₂
      · exact this j₂ j₁ heq.symm hjne.symm (by omega)
      -- `prev^[j₂] c →+ prev^[j₁] c` since each `prev` step is a reversed edge!
      have hpath : ∀ d : ℕ, 1 ≤ d → j₁.1 + d ≤ k + 1 →
          Relation.TransGen (fun u v => dagEdge H u v = true)
            (prev^[j₁.1 + d] c) (prev^[j₁.1] c) := by
        intro d hd hle
        induction d with
        | zero => omega
        | succ d ih =>
          have hstep : dagEdge H (prev^[j₁.1 + (d + 1)] c) (prev^[j₁.1 + d] c) = true := by
            rw [show j₁.1 + (d + 1) = (j₁.1 + d) + 1 by omega, Function.iterate_succ_apply']
            exact hprev_edge _ (hne (j₁.1 + d) (by omega))
          by_cases hd0 : d = 0
          · subst hd0; exact Relation.TransGen.single hstep
          · exact Relation.TransGen.head hstep (ih (by omega) (by omega))
      have hcyc := hpath (j₂.1 - j₁.1) (by omega) (by omega)
      rw [Nat.add_sub_of_le hlt.le, heq] at hcyc
      exact hacyc _ hcyc
    obtain ⟨m, _, hm0⟩ := hhit
    have hwalk : ∀ m, (∀ j < m, prev^[j] c ≠ 0) →
        Relation.ReflTransGen (fun u v => dagEdge H u v = true) (prev^[m] c) c := by
      intro m
      induction m with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ m ih =>
        intro hne
        have hstep : dagEdge H (prev^[m + 1] c) (prev^[m] c) = true := by
          rw [Function.iterate_succ_apply']
          exact hprev_edge _ (hne m (Nat.lt_succ_self m))
        exact Relation.ReflTransGen.head hstep (ih fun j hj => hne j (Nat.lt_succ_of_lt hj))
    -- Take the smallest `m` with `prev^[m] c = 0`.
    let m₀ := Nat.find (⟨m, hm0⟩ : ∃ m, prev^[m] c = 0)
    have hm₀_eq : prev^[m₀] c = 0 := Nat.find_spec (⟨m, hm0⟩ : ∃ m, prev^[m] c = 0)
    have hm₀_min : ∀ j < m₀, prev^[j] c ≠ 0 := fun j hj =>
      Nat.find_min (⟨m, hm0⟩ : ∃ m, prev^[m] c = 0) hj
    rw [← hm₀_eq]
    exact hwalk m₀ hm₀_min
  have h1 := hreach0 ⟨1, by omega⟩
  rcases Relation.ReflTransGen.cases_head h1 with h01 | ⟨w, h0w, _⟩
  · have := congr_arg Fin.val h01; simp at this
  · rcases w with ⟨v, hv⟩
    cases v with
    | zero => simp [dagEdge] at h0w
    | succ i =>
      simp only [dagEdge, decide_eq_true_eq] at h0w
      exact ⟨⟨i, Nat.lt_of_succ_lt_succ hv⟩, h0w.imp Eq.symm Eq.symm⟩

/-- Outgoing edge labels from component `c` as a nodup list in `Fin k × Bool`. -/
private def outList {k : ℕ} (H : CompDAGData k) (c : Fin (k + 1)) : List (Fin k × Bool) :=
  ((List.finRange k).flatMap fun i => [(i, false), (i, true)]).filter fun p =>
    if p.2 then decide ((H p.1).2 = c) else decide ((H p.1).1 = c)

private lemma outList_nodup {k : ℕ} (H : CompDAGData k) (c : Fin (k + 1)) :
    (outList H c).Nodup := by
  refine List.Nodup.filter _ ?_
  have h1 : ∀ L : List (Fin k), L.Nodup →
      (L.flatMap fun i => [(i, false), (i, true)]).Nodup := by
    intro L hL
    induction L with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hL
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false, Prod.mk.injEq, not_or]
      refine ⟨⟨by simp, fun ⟨i, hi, h⟩ =>
          hL.1 (by rcases h with ⟨ha1, _⟩ | ⟨ha1, _⟩ <;> subst ha1 <;> exact hi)⟩,
        ⟨fun ⟨i, hi, h⟩ => hL.1 (by rcases h with ⟨ha1, _⟩ | ⟨ha1, _⟩ <;> subst ha1 <;>
          exact hi), ih hL.2⟩⟩
  exact h1 (List.finRange k) (List.nodup_finRange k)

private lemma mem_outList_iff {k : ℕ} (H : CompDAGData k) (c : Fin (k + 1)) (p : Fin k × Bool) :
    p ∈ outList H c ↔ (if p.2 then (H p.1).2 = c else (H p.1).1 = c) := by
  simp only [outList, List.mem_filter, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro ⟨_, h⟩
    cases pb : p.2 <;>
      simp only [pb, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h ⊢ <;>
      exact h
  · intro h
    refine ⟨⟨p.1, by cases pb : p.2 <;> simp [Prod.ext_iff, pb]⟩, ?_⟩
    cases pb : p.2 <;>
      simp only [pb, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h ⊢ <;>
      exact h

private def doubleCount {k : ℕ} (H : CompDAGData k) : ℕ :=
  ((List.finRange k).filter (fun i => decide ((H i).1 = (H i).2))).length

/-- Boolean adjacency matrix of a forbidden-ancestor relation on a list. -/
private abbrev RMat := List (List Bool)

private def matOf {ι : Type*} [DecidableEq ι] (L : List ι) (R : ι → ι → Bool) : RMat :=
  L.map fun a => L.map fun b => decide (a ≠ b) && R a b

private def subMat (M : RMat) (js : List ℕ) : RMat :=
  js.map fun i => js.map fun j => (M.getD i []).getD j false

private def lookupCert (cert : List (RMat × QUS × QUS)) (M : RMat) : Option (QUS × QUS) :=
  (cert.find? (fun e => e.1 == M)).map Prod.snd

/-- Scale a `QUS` to a fixed denominator `(2 ^ D *
  s ^ P)`, returning `none` if `q.d > D` or `q.p > P`. -/
private def scaleToDP (D P : ℕ) (q : QUS) : Option (List ℤ × List ℤ) :=
  if q.d ≤ D ∧ q.p ≤ P then
    let c : ℤ := Int.ofNat (2 ^ (D - q.d))
    some (mulSPow (P - q.p) (polyScale c q.A) (polyScale c q.B))
  else none

private lemma eval_scaleToDP {D P : ℕ} {q : QUS} {A B : List ℤ}
    (h : scaleToDP D P q = some (A, B)) {z : ℝ} (hz : 2 * z ^ 2 < 1) :
    (QUS.mk A B D P).eval z = q.eval z := by
  simp only [scaleToDP] at h
  split_ifs at h with hle
  simp only [Option.some.injEq] at h
  have hs_ne : Real.sqrt (1 - 2 * z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hmul := eval_mulSPow (P - q.p) (polyScale (Int.ofNat (2 ^ (D - q.d))) q.A)
    (polyScale (Int.ofNat (2 ^ (D - q.d))) q.B) hz
  rw [h] at hmul
  simp only [evalPoly_scale, Int.ofNat_eq_natCast] at hmul
  push_cast at hmul
  simp only [QUS.eval]
  rw [hmul]
  have hD : (2 : ℝ) ^ D = (2 : ℝ) ^ q.d * (2 : ℝ) ^ (D - q.d) := by
    rw [← pow_add, Nat.add_sub_of_le hle.1]
  have hP : Real.sqrt (1 - 2 * z ^ 2) ^ P =
      Real.sqrt (1 - 2 * z ^ 2) ^ q.p * Real.sqrt (1 - 2 * z ^ 2) ^ (P - q.p) := by
    rw [← pow_add, Nat.add_sub_of_le hle.2]
  rw [hD, hP]
  have h2ne : (2 : ℝ) ^ (D - q.d) ≠ 0 := by positivity
  have hsne : Real.sqrt (1 - 2 * z ^ 2) ^ (P - q.p) ≠ 0 := pow_ne_zero _ hs_ne
  have h2q : (2 : ℝ) ^ q.d ≠ 0 := by positivity
  have hsq : Real.sqrt (1 - 2 * z ^ 2) ^ q.p ≠ 0 := pow_ne_zero _ hs_ne
  field_simp [h2ne, hsne, h2q, hsq]

private def sumPairsDP (D P : ℕ) : List (Option QUS) → Option (List ℤ × List ℤ)
  | [] => some ([], [])
  | o :: os =>
    match o with
    | none => none
    | some q =>
      match scaleToDP D P q, sumPairsDP D P os with
      | some (A, B), some (As, Bs) => some (polyAdd A As, polyAdd B Bs)
      | _, _ => none

private def sumOptQUSDP (D P : ℕ) (L : List (Option QUS)) : Option QUS :=
  (sumPairsDP D P L).map fun (A, B) => ⟨polyTrim A, polyTrim B, D, P⟩

private def sumOptQUS (L : List (Option QUS)) : Option QUS := sumOptQUSDP 8 12 L

private lemma eval_sumOptQUSDP {D P : ℕ} {L : List (Option QUS)} {q : QUS}
    (h : sumOptQUSDP D P L = some q) {z : ℝ} (hz : 2 * z ^ 2 < 1) :
    (∀ o ∈ L, o.isSome) ∧
    q.eval z = (L.map (fun o => (o.getD QUS.zero).eval z)).sum := by
  simp only [sumOptQUSDP, Option.map_eq_some_iff] at h
  rcases h with ⟨⟨A, B⟩, hsum, rfl⟩
  have haux : ∀ (L : List (Option QUS)) (A B : List ℤ), sumPairsDP D P L = some (A, B) →
      (∀ o ∈ L, o.isSome) ∧
      (QUS.mk A B D P).eval z = (L.map (fun o => (o.getD QUS.zero).eval z)).sum := by
    intro L
    induction L with
    | nil =>
      intro A B h
      simp only [sumPairsDP, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [QUS.eval, evalPoly]
    | cons o os ih =>
      intro A B h
      simp only [sumPairsDP] at h
      cases ho : o with
      | none => simp [ho] at h
      | some q₀ =>
        simp only [ho] at h
        cases hsc : scaleToDP D P q₀ with
        | none => simp [hsc] at h
        | some p₀ =>
          rcases p₀ with ⟨A₀, B₀⟩
          cases hos : sumPairsDP D P os with
          | none => simp [hsc, hos] at h
          | some ps =>
            rcases ps with ⟨As, Bs⟩
            simp only [hsc, hos, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            obtain ⟨hall, heval⟩ := ih As Bs hos
            refine ⟨fun x hx => ?_, ?_⟩
            · rcases List.mem_cons.mp hx with rfl | hx'
              · rfl
              · exact hall x hx'
            · simp only [List.map_cons, List.sum_cons, Option.getD_some, ← heval,
                ← eval_scaleToDP hsc hz]
              simp only [QUS.eval, evalPoly_add]
              ring
  obtain ⟨hall, heval⟩ := haux L A B hsum
  refine ⟨hall, ?_⟩
  simpa [QUS.eval, evalPoly_trim] using heval

private lemma eval_sumOptQUS {L : List (Option QUS)} {q : QUS} (h : sumOptQUS L = some q)
    {z : ℝ} (hz : 2 * z ^ 2 < 1) :
    (∀ o ∈ L, o.isSome) ∧
    q.eval z = (L.map (fun o => (o.getD QUS.zero).eval z)).sum :=
  eval_sumOptQUSDP h hz

private def checkEntry (prev : List (RMat × QUS × QUS)) (M : RMat) (q₁ q₂ : QUS) : Bool :=
  if M.isEmpty then q₂.equiv QUS.oneSubS
  else
    let m := M.length
    let idxs := List.range m
    let good := idxs.filter fun i =>
      idxs.all fun j => decide (j = i) || !((M.getD i []).getD j false)
    let props := (allSplits idxs).filter fun p => !p.1.isEmpty && !p.2.isEmpty
    match sumOptQUSDP m (2 * m) (good.map fun i =>
      (lookupCert prev (subMat M (idxs.erase i))).map Prod.snd),
          sumOptQUSDP m (2 * m) (props.map fun p =>
            match lookupCert prev (subMat M p.1), lookupCert prev (subMat M p.2) with
            | some a, some b => some (a.1.mul b.1)
            | _, _ => none) with
    | some t1, some t2 =>
      let fQ := (t1.add ((t2.divTwo).mulZ)).divS
      q₁.equiv fQ && q₂.equiv fQ.mulZ
    | _, _ => false

private def checkCert : List (RMat × QUS × QUS) → Bool
  | [] => true
  | (M, q₁, q₂) :: rest => checkEntry rest M q₁ q₂ && checkCert rest

private lemma lookupCert_mem {cert : List (RMat × QUS × QUS)} {M : RMat} {v : QUS × QUS}
    (h : lookupCert cert M = some v) : (M, v) ∈ cert := by
  simp only [lookupCert, Option.map_eq_some_iff] at h
  rcases h with ⟨e, hfind, rfl⟩
  have hmem := List.mem_of_find?_eq_some hfind
  have heq : e.1 = M := by
    have := List.find?_some hfind
    simpa using this
  cases e with | mk M' v' =>
  dsimp at heq; subst heq; exact hmem

private lemma subMat_matOf {ι : Type*} [DecidableEq ι] (L : List ι) (R : ι → ι → Bool)
    (js : List ℕ) (hjs : ∀ i ∈ js, i < L.length) (x₀ : ι) :
    subMat (matOf L R) js = matOf (js.map fun i => L.getD i x₀) R := by
  unfold subMat matOf
  simp only [List.map_map, Function.comp_def]
  refine List.map_congr_left fun i hi => ?_
  have hi' := hjs i hi
  refine List.map_congr_left fun j hj => ?_
  have hj' := hjs j hj
  simp [List.getD_eq_getElem?_getD, hi', hj']

private lemma eval_cert {cert : List (RMat × QUS × QUS)} (hcert : checkCert cert = true)
    {z : ℝ} (hz : 2 * z ^ 2 < 1) :
    ∀ e ∈ cert, ∀ {ι : Type*} [DecidableEq ι] (L : List ι) (_ : L.Nodup) (R : ι → ι → Bool),
      matOf L R = e.1 →
      (L ≠ [] → e.2.1.eval z = freeTreeVal L.toFinset (fun a b => R a b = true) z) ∧
      e.2.2.eval z = z * freeTreeVal L.toFinset (fun a b => R a b = true) z := by
  induction cert with
  | nil => intro _ h; cases h
  | cons hd rest ih =>
    rcases hd with ⟨M, q₁, q₂⟩
    simp only [checkCert, Bool.and_eq_true] at hcert
    intro e he ι _ L hL R hM
    rcases List.mem_cons.mp he with rfl | he_rest
    · dsimp only at hM ⊢
      have hchk := hcert.1
      unfold checkEntry at hchk
      cases hLcase : L with
      | nil =>
        have hMe : M = [] := by rw [← hM, hLcase]; rfl
        subst hMe
        simp only [List.isEmpty_nil, ↓reduceIte] at hchk
        refine ⟨fun h => absurd rfl h, ?_⟩
        rw [QUS.eval_eq_of_equiv hchk hz, QUS.eval_oneSubS, List.toFinset_nil]
        exact (z_mul_freeTreeVal_empty _ hz).symm
      | cons x₀ xs =>
        have hMlen : M.length = L.length := by rw [← hM, matOf, List.length_map]
        have hMne : M.isEmpty = false := by
          cases hM' : M with
          | nil => rw [hM', hLcase] at hMlen; simp at hMlen
          | cons _ _ => rfl
        simp only [hMne, Bool.false_eq_true, ↓reduceIte] at hchk
        set idxs := List.range M.length
        set good := idxs.filter fun i =>
          idxs.all fun j => decide (j = i) || !((M.getD i []).getD j false)
        set props := (allSplits idxs).filter fun p => !p.1.isEmpty && !p.2.isEmpty
        have hce_elim :
            ∃ t1 t2 : QUS,
              sumOptQUSDP M.length (2 * M.length)
                (good.map fun i =>
                  (lookupCert rest (subMat M (idxs.erase i))).map Prod.snd) = some t1 ∧
              sumOptQUSDP M.length (2 * M.length)
                (props.map fun p =>
                  match lookupCert rest (subMat M p.1), lookupCert rest (subMat M p.2) with
                  | some a, some b => some (a.1.mul b.1) | _, _ => none) = some t2 ∧
              q₁.equiv ((t1.add ((t2.divTwo).mulZ)).divS) = true ∧
              q₂.equiv (((t1.add ((t2.divTwo).mulZ)).divS).mulZ) = true := by
          split at hchk
          · rename_i t1 t2 ht1 ht2
            simp only [Bool.and_eq_true] at hchk
            exact ⟨t1, t2, ht1, ht2, hchk.1, hchk.2⟩
          · exact Bool.noConfusion hchk
        obtain ⟨t1, t2, ht1, ht2, hchk1, hchk2⟩ := hce_elim
        have hchk : q₁.equiv ((t1.add ((t2.divTwo).mulZ)).divS) = true ∧
            q₂.equiv (((t1.add ((t2.divTwo).mulZ)).divS).mulZ) = true := ⟨hchk1, hchk2⟩
        have hih := ih hcert.2
        have hL_eq_map : idxs.map (fun i => L.getD i x₀) = L := by
          refine List.ext_getElem (by simp [idxs, hMlen]) fun i hi1 hi2 => ?_
          simp [idxs, List.getD_eq_getElem?_getD, hi2]
        have hmemL : ∀ i ∈ idxs, L.getD i x₀ ∈ L := fun i hi => by
          have h1 : L.getD i x₀ ∈ idxs.map (fun i => L.getD i x₀) := List.mem_map.mpr ⟨i, hi, rfl⟩
          rwa [hL_eq_map] at h1
        have hL_ne : L ≠ [] := by rw [hLcase]; exact List.cons_ne_nil _ _
        have hS_ne : L.toFinset ≠ ∅ := by rw [hLcase]; simp
        have hidx_inj : ∀ i ∈ idxs, ∀ j ∈ idxs, L.getD i x₀ = L.getD j x₀ → i = j := by
          intro i hi j hj heq
          simp only [idxs, List.mem_range, hMlen] at hi hj
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
            List.getElem?_eq_getElem hj, Option.getD_some] at heq
          exact (List.Nodup.getElem_inj_iff hL).mp heq
        have hM_get : ∀ i ∈ idxs, ∀ j ∈ idxs,
            (M.getD i []).getD j false =
              (decide (L.getD i x₀ ≠ L.getD j x₀) && R (L.getD i x₀) (L.getD j x₀)) := by
          intro i hi j hj
          simp only [idxs, List.mem_range, hMlen] at hi hj
          rw [← hM, matOf]
          simp [List.getD_eq_getElem?_getD, hi, hj]
        obtain ⟨hall1, ht1_eval⟩ := eval_sumOptQUSDP ht1 hz
        have ht1_eq : t1.eval z =
            z * ∑ x ∈ L.toFinset.filter (fun x => ∀ y ∈ L.toFinset, y ≠ x → ¬ R x y = true),
              freeTreeVal (L.toFinset.erase x) (fun a b => R a b = true) z := by
          rw [ht1_eval, List.map_map]
          have hmap : good.map (fun i =>
                (((lookupCert rest (subMat M (idxs.erase i))).map Prod.snd).getD QUS.zero).eval z) =
              good.map (fun i =>
                z * freeTreeVal (L.toFinset.erase (L.getD i x₀)) (fun a b => R a b = true) z) := by
            refine List.map_congr_left fun i hi => ?_
            have hsome := hall1 _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
            cases hlu : lookupCert rest (subMat M (idxs.erase i)) with
            | none => simp [hlu] at hsome
            | some v =>
              simp only [Option.map_some, Option.getD_some]
              have hmem := lookupCert_mem hlu
              have her_lt : ∀ j ∈ idxs.erase i, j < L.length := fun j hj => by
                have hj' := List.mem_of_mem_erase hj
                simp only [idxs, List.mem_range, hMlen] at hj'; exact hj'
              have hsub := subMat_matOf L R (idxs.erase i) her_lt x₀
              rw [hM] at hsub
              have hnodup_er : ((idxs.erase i).map (fun j => L.getD j x₀)).Nodup := by
                refine List.Nodup.map_on (fun a ha b hb h => hidx_inj a (List.mem_of_mem_erase ha)
                  b (List.mem_of_mem_erase hb) h) ((List.nodup_range).erase i)
              have hval := (hih _ hmem ((idxs.erase i).map (fun j => L.getD j x₀))
                hnodup_er R hsub.symm).2
              have hfin : ((idxs.erase i).map (fun j => L.getD j x₀)).toFinset =
                  L.toFinset.erase (L.getD i x₀) := by
                ext y
                simp only [List.mem_toFinset, List.mem_map, Finset.mem_erase, idxs,
                  (List.nodup_range).mem_erase_iff]
                constructor
                · rintro ⟨j, ⟨hne, hj⟩, rfl⟩
                  refine ⟨fun h => hne (hidx_inj j hj i (List.mem_filter.mp hi).1 h), hmemL j hj⟩
                · rintro ⟨hne, hy⟩
                  have hy' : y ∈ idxs.map (fun j => L.getD j x₀) := hL_eq_map.symm ▸ hy
                  rcases List.mem_map.mp hy' with ⟨j, hj, rfl⟩
                  exact ⟨j, ⟨fun h => hne (by rw [h]), hj⟩, rfl⟩
              rwa [hfin] at hval
          change (good.map (fun i =>
            (((lookupCert rest (subMat M (idxs.erase i))).map Prod.snd).getD QUS.zero).eval z)).sum
              = _
          rw [hmap]
          set goodL := good.map (fun i => L.getD i x₀)
          have hgl_nodup : goodL.Nodup :=
            List.Nodup.map_on (fun a ha b hb h =>
              hidx_inj a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 h)
              (List.nodup_range.filter _)
          have hgl_fin : goodL.toFinset =
              L.toFinset.filter (fun x => ∀ y ∈ L.toFinset, y ≠ x → ¬ R x y = true) := by
            ext x
            simp only [goodL, good, List.mem_toFinset, List.mem_map, List.mem_filter,
              List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
              Finset.mem_filter]
            constructor
            · rintro ⟨i, ⟨hi, hall⟩, rfl⟩
              refine ⟨hmemL i hi, fun y hy hne hR => ?_⟩
              have hy' : y ∈ idxs.map (fun j => L.getD j x₀) := hL_eq_map.symm ▸ hy
              rcases List.mem_map.mp hy' with ⟨j, hj, rfl⟩
              rcases hall j hj with rfl | hfalse
              · exact hne rfl
              · rw [hM_get i hi j hj] at hfalse
                have hne' : L.getD i x₀ ≠ L.getD j x₀ := hne.symm
                simp only [List.getD_eq_getElem?_getD] at hne' hR
                simp [hne', hR] at hfalse
            · rintro ⟨hx, hall⟩
              have hx' : x ∈ idxs.map (fun i => L.getD i x₀) := hL_eq_map.symm ▸ hx
              rcases List.mem_map.mp hx' with ⟨i, hi, rfl⟩
              refine ⟨i, ⟨hi, fun j hj => ?_⟩, rfl⟩
              by_cases hji : j = i
              · left; exact hji
              · right
                rw [hM_get i hi j hj]
                have hne : L.getD j x₀ ≠ L.getD i x₀ := fun h => hji (hidx_inj j hj i hi h)
                have hnr := hall (L.getD j x₀) (hmemL j hj) hne
                cases hR : R (L.getD i x₀) (L.getD j x₀)
                · simp
                · exact absurd hR hnr
          have hcomp : good.map (fun i =>
                z * freeTreeVal (L.toFinset.erase (L.getD i x₀)) (fun a b => R a b = true) z) =
              goodL.map (fun x => z * freeTreeVal (L.toFinset.erase x) (fun a b =>
                R a b = true) z) := by
            simp [goodL, List.map_map, Function.comp_def]
          rw [hcomp, list_map_sum_eq_finset_sum goodL hgl_nodup, hgl_fin, Finset.mul_sum]
        obtain ⟨hall2, ht2_eval⟩ := eval_sumOptQUSDP ht2 hz
        have ht2_eq : t2.eval z =
            ∑ A ∈ L.toFinset.powerset.filter (fun A => A ≠ ∅ ∧ A ≠ L.toFinset),
              freeTreeVal A (fun a b => R a b = true) z *
                freeTreeVal (L.toFinset \ A) (fun a b => R a b = true) z := by
          rw [ht2_eval, List.map_map]
          have hprops_sub : ∀ p ∈ props, (∀ j ∈ p.1, j < L.length) ∧ (∀ j ∈ p.2, j < L.length) ∧
              p.1.Nodup ∧ p.2.Nodup ∧ p.1 ≠ [] ∧ p.2 ≠ [] ∧
              p.1.toFinset ∪ p.2.toFinset = idxs.toFinset ∧ Disjoint p.1.toFinset p.2.toFinset := by
            intro p hp
            have hp_mem := (List.mem_filter.mp hp).1
            have hp_ne : p.1 ≠ [] ∧ p.2 ≠ [] := by
              have hb := (List.mem_filter.mp hp).2
              simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hb
              exact hb
            obtain ⟨h1n, h2n, hunion, hdisj⟩ := allSplits_mem_props List.nodup_range hp_mem
            refine ⟨fun j hj => ?_, fun j hj => ?_, h1n, h2n, hp_ne.1, hp_ne.2, hunion, hdisj⟩
            · have : j ∈ idxs :=
              List.mem_toFinset.mp (hunion ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr hj))
              simp only [idxs, List.mem_range, hMlen] at this; exact this
            · have : j ∈ idxs :=
              List.mem_toFinset.mp (hunion ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hj))
              simp only [idxs, List.mem_range, hMlen] at this; exact this
          have hmap : props.map (fun p =>
                ((match lookupCert rest (subMat M p.1), lookupCert rest (subMat M p.2) with
                  | some a, some b => some (a.1.mul b.1) | _, _ => none).getD QUS.zero).eval z) =
              props.map (fun p =>
                freeTreeVal (p.1.map (fun i => L.getD i x₀)).toFinset (fun a b => R a b = true) z *
                  freeTreeVal (L.toFinset \ (p.1.map (fun i => L.getD i x₀)).toFinset)
                    (fun a b => R a b = true) z) := by
            refine List.map_congr_left fun p hp => ?_
            have hsome := hall2 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
            obtain ⟨h1lt, h2lt, h1n, h2n, h1ne, h2ne, hunion, hdisj⟩ := hprops_sub p hp
            cases hlu1 : lookupCert rest (subMat M p.1) with
            | none => simp [hlu1] at hsome
            | some a =>
              cases hlu2 : lookupCert rest (subMat M p.2) with
              | none => simp [hlu1, hlu2] at hsome
              | some b =>
                simp only [Option.getD_some, QUS.eval_mul _ _ hz]
                have hsub1 := subMat_matOf L R p.1 h1lt x₀; rw [hM] at hsub1
                have hsub2 := subMat_matOf L R p.2 h2lt x₀; rw [hM] at hsub2
                have h1nodup : (p.1.map (fun i => L.getD i x₀)).Nodup :=
                  List.Nodup.map_on (fun i hi j hj h => hidx_inj i
                    (by simp only [idxs, List.mem_range, hMlen]; exact h1lt i hi)
                    j (by simp only [idxs, List.mem_range, hMlen]; exact h1lt j hj) h) h1n
                have h2nodup : (p.2.map (fun i => L.getD i x₀)).Nodup :=
                  List.Nodup.map_on (fun i hi j hj h => hidx_inj i
                    (by simp only [idxs, List.mem_range, hMlen]; exact h2lt i hi)
                    j (by simp only [idxs, List.mem_range, hMlen]; exact h2lt j hj) h) h2n
                have ha := (hih _ (lookupCert_mem hlu1) _ h1nodup R hsub1.symm).1 (by simp [h1ne])
                have hb := (hih _ (lookupCert_mem hlu2) _ h2nodup R hsub2.symm).1 (by simp [h2ne])
                have hcompl : (p.2.map (fun i => L.getD i x₀)).toFinset =
                    L.toFinset \ (p.1.map (fun i => L.getD i x₀)).toFinset := by
                  ext y
                  simp only [List.mem_toFinset, List.mem_map, Finset.mem_sdiff]
                  constructor
                  · rintro ⟨j, hj, rfl⟩
                    have hj_idx : j ∈ idxs := by
                      simp only [idxs, List.mem_range, hMlen]; exact h2lt j hj
                    refine ⟨hmemL j hj_idx, ?_⟩
                    rintro ⟨i, hi, heq⟩
                    have hi_idx : i ∈ idxs := by
                      simp only [idxs, List.mem_range, hMlen]; exact h1lt i hi
                    have hij : i = j := hidx_inj i hi_idx j hj_idx heq
                    subst hij
                    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hi)
                      (List.mem_toFinset.mpr hj)
                  · rintro ⟨hy, hnot⟩
                    have hy' : y ∈ idxs.map (fun j => L.getD j x₀) := hL_eq_map.symm ▸ hy
                    rcases List.mem_map.mp hy' with ⟨j, hj, rfl⟩
                    have hj_u : j ∈ p.1.toFinset ∪ p.2.toFinset := by
                      rw [hunion]; exact List.mem_toFinset.mpr hj
                    rcases Finset.mem_union.mp hj_u with hj1 | hj2
                    · exact absurd ⟨j, List.mem_toFinset.mp hj1, rfl⟩ hnot
                    · exact ⟨j, List.mem_toFinset.mp hj2, rfl⟩
                rw [ha, hb, hcompl]
          change (props.map (fun p =>
            ((match lookupCert rest (subMat M p.1), lookupCert rest (subMat M p.2) with
              | some a, some b => some (a.1.mul b.1) | _, _ => none).getD QUS.zero).eval z)).sum = _
          rw [hmap]
          let g : List ℕ × List ℕ → Finset ι := fun p => (p.1.map (fun i => L.getD i x₀)).toFinset
          let f : Finset ι → ℝ := fun A =>
            freeTreeVal A (fun a b => R a b = true) z *
              freeTreeVal (L.toFinset \ A) (fun a b => R a b = true) z
          have hcomp : props.map (fun p => f (g p)) = (props.map g).map f := by
            simp [List.map_map, Function.comp_def]
          change (props.map (fun p => f (g p))).sum = _
          rw [hcomp]
          obtain ⟨hall_nodup, hall_mem⟩ := allSplits_map_toFinset (L := idxs) List.nodup_range
          have hg_nodup : (props.map g).Nodup := by
            have h1 : (props.map (fun p => p.1.toFinset)).Nodup :=
              hall_nodup.sublist (List.filter_sublist.map _)
            have hg_eq : props.map g = (props.map (fun p => p.1.toFinset)).map
                (Finset.image (fun i => L.getD i x₀)) := by
              rw [List.map_map]
              refine List.map_congr_left fun p _ => ?_
              ext y; simp [g]
            rw [hg_eq]
            refine List.Nodup.map_on (fun A hA B hB h => ?_) h1
            rcases List.mem_map.mp hA with ⟨pA, hpA, rfl⟩
            rcases List.mem_map.mp hB with ⟨pB, hpB, rfl⟩
            ext i
            constructor
            · intro hi
              have hi_idx : i ∈ idxs := by
                have := (hprops_sub pA hpA).1 i (List.mem_toFinset.mp hi)
                simp only [idxs, List.mem_range, hMlen]; exact this
              have hmem : L.getD i x₀ ∈ pB.1.toFinset.image (fun i => L.getD i x₀) := by
                rw [← h]; exact Finset.mem_image_of_mem _ hi
              rcases Finset.mem_image.mp hmem with ⟨j, hj, heq⟩
              have hj_idx : j ∈ idxs := by
                have := (hprops_sub pB hpB).1 j (List.mem_toFinset.mp hj)
                simp only [idxs, List.mem_range, hMlen]; exact this
              rw [← hidx_inj j hj_idx i hi_idx heq]; exact hj
            · intro hi
              have hi_idx : i ∈ idxs := by
                have := (hprops_sub pB hpB).1 i (List.mem_toFinset.mp hi)
                simp only [idxs, List.mem_range, hMlen]; exact this
              have hmem : L.getD i x₀ ∈ pA.1.toFinset.image (fun i => L.getD i x₀) := by
                rw [h]; exact Finset.mem_image_of_mem _ hi
              rcases Finset.mem_image.mp hmem with ⟨j, hj, heq⟩
              have hj_idx : j ∈ idxs := by
                have := (hprops_sub pA hpA).1 j (List.mem_toFinset.mp hj)
                simp only [idxs, List.mem_range, hMlen]; exact this
              rw [← hidx_inj j hj_idx i hi_idx heq]; exact hj
          have hg_fin : (props.map g).toFinset =
              L.toFinset.powerset.filter (fun A => A ≠ ∅ ∧ A ≠ L.toFinset) := by
            ext A
            simp only [List.mem_toFinset, List.mem_map, Finset.mem_filter, Finset.mem_powerset]
            constructor
            · rintro ⟨p, hp, rfl⟩
              obtain ⟨h1lt, h2lt, _, _, h1ne, h2ne, _, hdisj⟩ := hprops_sub p hp
              refine ⟨fun y hy => ?_, ?_, ?_⟩
              · rcases List.mem_map.mp (List.mem_toFinset.mp hy) with ⟨i, hi, rfl⟩
                exact List.mem_toFinset.mpr
                  (hmemL i (by simp only [idxs, List.mem_range, hMlen]; exact h1lt i hi))
              · cases hp1 : p.1 with
                | nil => exact absurd hp1 h1ne
                | cons i _ => simp [g, hp1]
              · intro heq
                cases hp2 : p.2 with
                | nil => exact absurd hp2 h2ne
                | cons j _ =>
                  have hj_idx : j ∈ idxs := by
                    simp only [idxs, List.mem_range, hMlen]; exact h2lt j (by simp [hp2])
                  have hjL : L.getD j x₀ ∈ L.toFinset := List.mem_toFinset.mpr (hmemL j hj_idx)
                  rw [← heq] at hjL
                  rcases List.mem_map.mp (List.mem_toFinset.mp hjL) with ⟨i, hi, hij⟩
                  have hi_idx : i ∈ idxs := by
                    simp only [idxs, List.mem_range, hMlen]; exact h1lt i hi
                  have hji := hidx_inj i hi_idx j hj_idx hij
                  subst hji
                  exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hi)
                    (List.mem_toFinset.mpr (by simp [hp2]))
            · rintro ⟨hAsub, hA0, hAL⟩
              let I : Finset ℕ := idxs.toFinset.filter (fun i => L.getD i x₀ ∈ A)
              have hI_pow : I ∈ idxs.toFinset.powerset :=
                Finset.mem_powerset.mpr (Finset.filter_subset _ _)
              obtain ⟨p, hp_mem, hp_eq⟩ := List.mem_map.mp ((hall_mem I).mpr hI_pow)
              obtain ⟨_, _, hunion, hdisj⟩ := allSplits_mem_props List.nodup_range hp_mem
              have hgA : g p = A := by
                ext y
                simp only [g, List.mem_toFinset, List.mem_map]
                constructor
                · rintro ⟨i, hi, rfl⟩
                  have hiI : i ∈ I := hp_eq ▸ List.mem_toFinset.mpr hi
                  exact (Finset.mem_filter.mp hiI).2
                · intro hy
                  have hyL : y ∈ idxs.map (fun i => L.getD i x₀) :=
                    hL_eq_map.symm ▸ List.mem_toFinset.mp (hAsub hy)
                  rcases List.mem_map.mp hyL with ⟨i, hi, rfl⟩
                  have hiI : i ∈ I := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi, hy⟩
                  exact ⟨i, List.mem_toFinset.mp (hp_eq.symm ▸ hiI), rfl⟩
              have h1ne : p.1 ≠ [] := fun h => hA0 (by rw [← hgA]; dsimp only [g]; rw [h]; simp)
              have h2ne : p.2 ≠ [] := fun h => hAL (by
                rw [← hgA]; ext y
                simp only [g, List.mem_toFinset, List.mem_map]
                constructor
                · rintro ⟨i, hi, rfl⟩
                  exact hmemL i (List.mem_toFinset.mp (hunion ▸ Finset.mem_union_left _
                    (List.mem_toFinset.mpr hi)))
                · intro hy
                  have hy' : y ∈ idxs.map (fun i => L.getD i x₀) := hL_eq_map.symm ▸ hy
                  rcases List.mem_map.mp hy' with ⟨i, hi, rfl⟩
                  have hi' : i ∈ p.1.toFinset ∪ p.2.toFinset :=
                    hunion.symm ▸ List.mem_toFinset.mpr hi
                  rw [h] at hi'
                  simp only [List.toFinset_nil, Finset.union_empty, List.mem_toFinset] at hi'
                  exact ⟨i, hi', rfl⟩)
              refine ⟨p, List.mem_filter.mpr ⟨hp_mem, ?_⟩, hgA⟩
              simp [h1ne, h2ne]
          rw [list_map_sum_eq_finset_sum _ hg_nodup, hg_fin]
        have hfQ_eval : (((t1.add ((t2.divTwo).mulZ)).divS).eval z) =
            freeTreeVal L.toFinset (fun a b => R a b = true) z := by
          rw [QUS.eval_divS, QUS.eval_add _ _ hz, QUS.eval_mulZ, QUS.eval_divTwo,
            ht1_eq, ht2_eq, freeTreeVal_nonempty hS_ne]
          ring
        have hq1_eval : q₁.eval z = freeTreeVal L.toFinset (fun a b => R a b = true) z :=
          (QUS.eval_eq_of_equiv hchk.1 hz).trans hfQ_eval
        have hq2_eval : q₂.eval z = z * freeTreeVal L.toFinset (fun a b => R a b = true) z := by
          rw [QUS.eval_eq_of_equiv hchk.2 hz, QUS.eval_mulZ, hfQ_eval]
        rw [← hLcase]
        exact ⟨fun _ => hq1_eval, hq2_eval⟩
    · exact ih hcert.2 e he_rest L hL R hM

private def freeTreeCert : List (RMat × QUS × QUS) := [
  ([
    [false, true, false, false, false, false],
    [true, false, false, false, false, false],
    [false, false, false, true, false, false],
    [false, false, true, false, false, false],
    [false, false, false, false, false, true],
    [false, false, false, false, true, false]],
   ⟨[0, 0, 0, 0, 0, 1200, 0, 1200, 0, -3240, 0, -360],
    [0, 0, 0, 0, 0, -1200, 0, -2400, 0, 384], 0, 11⟩,
   ⟨[0, 0, 0, 0, 0, 0, 1200, 0, 1200, 0, -3240, 0, -360],
    [0, 0, 0, 0, 0, 0, -1200, 0, -2400, 0, 384], 0, 11⟩),
  ([
    [false, false, false, false, false, false],
    [false, false, false, false, false, false],
    [false, false, false, false, false, false],
    [false, false, false, false, false, false],
    [false, false, false, false, false, false],
    [false, false, false, false, false, false]],
   ⟨[0, 0, 0, 0, 0, 0, 0, 720, 0, 2160, 0, 360], [], 0, 11⟩,
   ⟨[0, 0, 0, 0, 0, 0, 0, 0, 720, 0, 2160, 0, 360], [], 0, 11⟩),
  ([
    [false, true, true, false, false],
    [false, false, true, false, false],
    [false, true, false, false, false],
    [false, false, false, false, true],
    [false, false, false, true, false]],
   ⟨[0, 0, 0, 0, 216, 0, -96, 0, -252], [0, 0, 0, 0, -216, 0, -120, 0, 48], 0, 9⟩,
   ⟨[0, 0, 0, 0, 0, 216, 0, -96, 0, -252], [0, 0, 0, 0, 0, -216, 0, -120, 0, 48], 0, 9⟩),
  ([
    [false, true, false, false, false],
    [true, false, false, false, false],
    [true, true, false, false, false],
    [false, false, false, false, true],
    [false, false, false, true, false]],
   ⟨[0, 0, 0, 0, 216, 0, -96, 0, -252], [0, 0, 0, 0, -216, 0, -120, 0, 48], 0, 9⟩,
   ⟨[0, 0, 0, 0, 0, 216, 0, -96, 0, -252], [0, 0, 0, 0, 0, -216, 0, -120, 0, 48], 0, 9⟩),
  ([
    [false, true, false, false, false],
    [true, false, false, false, false],
    [false, false, false, true, true],
    [false, false, false, false, true],
    [false, false, false, true, false]],
   ⟨[0, 0, 0, 0, 216, 0, -96, 0, -252], [0, 0, 0, 0, -216, 0, -120, 0, 48], 0, 9⟩,
   ⟨[0, 0, 0, 0, 0, 216, 0, -96, 0, -252], [0, 0, 0, 0, 0, -216, 0, -120, 0, 48], 0, 9⟩),
  ([
    [false, true, false, false, false],
    [true, false, false, false, false],
    [false, false, false, true, false],
    [false, false, true, false, false],
    [true, true, false, false, false]],
   ⟨[0, 0, 0, 0, 216, 0, -96, 0, -252], [0, 0, 0, 0, -216, 0, -120, 0, 48], 0, 9⟩,
   ⟨[0, 0, 0, 0, 0, 216, 0, -96, 0, -252], [0, 0, 0, 0, 0, -216, 0, -120, 0, 48], 0, 9⟩),
  ([
    [false, true, false, false, false],
    [true, false, false, false, false],
    [false, false, false, true, false],
    [false, false, true, false, false],
    [false, false, true, true, false]],
   ⟨[0, 0, 0, 0, 216, 0, -96, 0, -252], [0, 0, 0, 0, -216, 0, -120, 0, 48], 0, 9⟩,
   ⟨[0, 0, 0, 0, 0, 216, 0, -96, 0, -252], [0, 0, 0, 0, 0, -216, 0, -120, 0, 48], 0, 9⟩),
  ([
    [false, true, false, false, false],
    [true, false, false, false, false],
    [false, false, false, true, false],
    [false, false, true, false, false],
    [false, false, false, false, false]],
   ⟨[0, 0, 0, 0, 72, 0, 152, 0, -172], [0, 0, 0, 0, -72, 0, -224, 0, -32], 0, 9⟩,
   ⟨[0, 0, 0, 0, 0, 72, 0, 152, 0, -172], [0, 0, 0, 0, 0, -72, 0, -224, 0, -32], 0, 9⟩),
  ([
    [false, true, false, false, false],
    [true, false, false, false, false],
    [false, false, false, false, false],
    [false, false, false, false, true],
    [false, false, false, true, false]],
   ⟨[0, 0, 0, 0, 72, 0, 152, 0, -172], [0, 0, 0, 0, -72, 0, -224, 0, -32], 0, 9⟩,
   ⟨[0, 0, 0, 0, 0, 72, 0, 152, 0, -172], [0, 0, 0, 0, 0, -72, 0, -224, 0, -32], 0, 9⟩),
  ([
    [false, false, false, true, true],
    [false, false, true, false, false],
    [false, true, false, false, false],
    [false, false, false, false, true],
    [false, false, false, true, false]],
   ⟨[0, 0, 0, 0, 216, 0, -96, 0, -252], [0, 0, 0, 0, -216, 0, -120, 0, 48], 0, 9⟩,
   ⟨[0, 0, 0, 0, 0, 216, 0, -96, 0, -252], [0, 0, 0, 0, 0, -216, 0, -120, 0, 48], 0, 9⟩),
  ([
    [false, false, false, false, false],
    [false, false, true, false, false],
    [false, true, false, false, false],
    [false, false, false, false, true],
    [false, false, false, true, false]],
   ⟨[0, 0, 0, 0, 72, 0, 152, 0, -172], [0, 0, 0, 0, -72, 0, -224, 0, -32], 0, 9⟩,
   ⟨[0, 0, 0, 0, 0, 72, 0, 152, 0, -172], [0, 0, 0, 0, 0, -72, 0, -224, 0, -32], 0, 9⟩),
  ([
    [false, false, false, false, false],
    [false, false, false, false, false],
    [false, false, false, false, false],
    [false, false, false, false, false],
    [false, false, false, false, false]],
   ⟨[0, 0, 0, 0, 0, 0, 120, 0, 180], [], 0, 9⟩,
   ⟨[0, 0, 0, 0, 0, 0, 0, 120, 0, 180], [], 0, 9⟩),
  ([
    [false, true, true, true],
    [false, false, true, true],
    [false, false, false, true],
    [false, false, true, false]],
   ⟨[0, 0, 0, 60, 0, -94, 0, 8], [0, 0, 0, -60, 0, 34], 0, 7⟩,
   ⟨[0, 0, 0, 0, 60, 0, -94, 0, 8], [0, 0, 0, 0, -60, 0, 34], 0, 7⟩),
  ([
    [false, true, true, true],
    [false, false, true, false],
    [false, true, false, false],
    [false, true, true, false]],
   ⟨[0, 0, 0, 60, 0, -94, 0, 8], [0, 0, 0, -60, 0, 34], 0, 7⟩,
   ⟨[0, 0, 0, 0, 60, 0, -94, 0, 8], [0, 0, 0, 0, -60, 0, 34], 0, 7⟩),
  ([
    [false, true, true, false],
    [false, false, true, false],
    [false, true, false, false],
    [true, true, true, false]],
   ⟨[0, 0, 0, 60, 0, -94, 0, 8], [0, 0, 0, -60, 0, 34], 0, 7⟩,
   ⟨[0, 0, 0, 0, 60, 0, -94, 0, 8], [0, 0, 0, 0, -60, 0, 34], 0, 7⟩),
  ([
    [false, true, true, false],
    [false, false, true, false],
    [false, true, false, false],
    [false, true, true, false]],
   ⟨[0, 0, 0, 52, 0, -76, 0, 4], [0, 0, 0, -52, 0, 24], 0, 7⟩,
   ⟨[0, 0, 0, 0, 52, 0, -76, 0, 4], [0, 0, 0, 0, -52, 0, 24], 0, 7⟩),
  ([
    [false, true, true, false],
    [false, false, true, false],
    [false, true, false, false],
    [false, false, false, false]],
   ⟨[0, 0, 0, 16, 0, 8, 0, -20], [0, 0, 0, -16, 0, -24], 0, 7⟩,
   ⟨[0, 0, 0, 0, 16, 0, 8, 0, -20], [0, 0, 0, 0, -16, 0, -24], 0, 7⟩),
  ([
    [false, true, false, false],
    [true, false, false, false],
    [true, true, false, true],
    [true, true, false, false]],
   ⟨[0, 0, 0, 60, 0, -94, 0, 8], [0, 0, 0, -60, 0, 34], 0, 7⟩,
   ⟨[0, 0, 0, 0, 60, 0, -94, 0, 8], [0, 0, 0, 0, -60, 0, 34], 0, 7⟩),
  ([
    [false, true, false, false],
    [true, false, false, false],
    [true, true, false, false],
    [true, true, true, false]],
   ⟨[0, 0, 0, 60, 0, -94, 0, 8], [0, 0, 0, -60, 0, 34], 0, 7⟩,
   ⟨[0, 0, 0, 0, 60, 0, -94, 0, 8], [0, 0, 0, 0, -60, 0, 34], 0, 7⟩),
  ([
    [false, true, false, false],
    [true, false, false, false],
    [true, true, false, false],
    [true, true, false, false]],
   ⟨[0, 0, 0, 52, 0, -76, 0, 4], [0, 0, 0, -52, 0, 24], 0, 7⟩,
   ⟨[0, 0, 0, 0, 52, 0, -76, 0, 4], [0, 0, 0, 0, -52, 0, 24], 0, 7⟩),
  ([
    [false, true, false, false],
    [true, false, false, false],
    [true, true, false, false],
    [false, false, false, false]],
   ⟨[0, 0, 0, 16, 0, 8, 0, -20], [0, 0, 0, -16, 0, -24], 0, 7⟩,
   ⟨[0, 0, 0, 0, 16, 0, 8, 0, -20], [0, 0, 0, 0, -16, 0, -24], 0, 7⟩),
  ([
    [false, true, false, false],
    [true, false, false, false],
    [false, false, false, true],
    [false, false, true, false]],
   ⟨[0, 0, 0, 24, 0, -8, 0, -20], [0, 0, 0, -24, 0, -16], 0, 7⟩,
   ⟨[0, 0, 0, 0, 24, 0, -8, 0, -20], [0, 0, 0, 0, -24, 0, -16], 0, 7⟩),
  ([
    [false, true, false, false],
    [true, false, false, false],
    [false, false, false, true],
    [false, false, false, false]],
   ⟨[0, 0, 0, 14, 0, 6, 0, -8], [0, 0, 0, -14, 0, -20], 0, 7⟩,
   ⟨[0, 0, 0, 0, 14, 0, 6, 0, -8], [0, 0, 0, 0, -14, 0, -20], 0, 7⟩),
  ([
    [false, true, false, false],
    [true, false, false, false],
    [false, false, false, false],
    [true, true, false, false]],
   ⟨[0, 0, 0, 16, 0, 8, 0, -20], [0, 0, 0, -16, 0, -24], 0, 7⟩,
   ⟨[0, 0, 0, 0, 16, 0, 8, 0, -20], [0, 0, 0, 0, -16, 0, -24], 0, 7⟩),
  ([
    [false, true, false, false],
    [true, false, false, false],
    [false, false, false, false],
    [false, false, true, false]],
   ⟨[0, 0, 0, 14, 0, 6, 0, -8], [0, 0, 0, -14, 0, -20], 0, 7⟩,
   ⟨[0, 0, 0, 0, 14, 0, 6, 0, -8], [0, 0, 0, 0, -14, 0, -20], 0, 7⟩),
  ([
    [false, true, false, false],
    [true, false, false, false],
    [false, false, false, false],
    [false, false, false, false]],
   ⟨[0, 0, 0, 4, 0, 20, 0, 4], [0, 0, 0, -4, 0, -24], 0, 7⟩,
   ⟨[0, 0, 0, 0, 4, 0, 20, 0, 4], [0, 0, 0, 0, -4, 0, -24], 0, 7⟩),
  ([
    [false, true, false, false],
    [false, false, false, false],
    [false, false, false, true],
    [false, false, true, false]],
   ⟨[0, 0, 0, 14, 0, 6, 0, -8], [0, 0, 0, -14, 0, -20], 0, 7⟩,
   ⟨[0, 0, 0, 0, 14, 0, 6, 0, -8], [0, 0, 0, 0, -14, 0, -20], 0, 7⟩),
  ([
    [false, false, true, true],
    [true, false, true, true],
    [false, false, false, true],
    [false, false, true, false]],
   ⟨[0, 0, 0, 60, 0, -94, 0, 8], [0, 0, 0, -60, 0, 34], 0, 7⟩,
   ⟨[0, 0, 0, 0, 60, 0, -94, 0, 8], [0, 0, 0, 0, -60, 0, 34], 0, 7⟩),
  ([
    [false, false, true, true],
    [false, false, true, true],
    [false, false, false, true],
    [false, false, true, false]],
   ⟨[0, 0, 0, 52, 0, -76, 0, 4], [0, 0, 0, -52, 0, 24], 0, 7⟩,
   ⟨[0, 0, 0, 0, 52, 0, -76, 0, 4], [0, 0, 0, 0, -52, 0, 24], 0, 7⟩),
  ([
    [false, false, true, true],
    [false, false, false, false],
    [false, false, false, true],
    [false, false, true, false]],
   ⟨[0, 0, 0, 16, 0, 8, 0, -20], [0, 0, 0, -16, 0, -24], 0, 7⟩,
   ⟨[0, 0, 0, 0, 16, 0, 8, 0, -20], [0, 0, 0, 0, -16, 0, -24], 0, 7⟩),
  ([
    [false, false, false, true],
    [false, false, true, false],
    [false, true, false, false],
    [false, false, false, false]],
   ⟨[0, 0, 0, 14, 0, 6, 0, -8], [0, 0, 0, -14, 0, -20], 0, 7⟩,
   ⟨[0, 0, 0, 0, 14, 0, 6, 0, -8], [0, 0, 0, 0, -14, 0, -20], 0, 7⟩),
  ([
    [false, false, false, false],
    [true, false, false, false],
    [false, false, false, true],
    [false, false, true, false]],
   ⟨[0, 0, 0, 14, 0, 6, 0, -8], [0, 0, 0, -14, 0, -20], 0, 7⟩,
   ⟨[0, 0, 0, 0, 14, 0, 6, 0, -8], [0, 0, 0, 0, -14, 0, -20], 0, 7⟩),
  ([
    [false, false, false, false],
    [false, false, true, true],
    [false, false, false, true],
    [false, false, true, false]],
   ⟨[0, 0, 0, 16, 0, 8, 0, -20], [0, 0, 0, -16, 0, -24], 0, 7⟩,
   ⟨[0, 0, 0, 0, 16, 0, 8, 0, -20], [0, 0, 0, 0, -16, 0, -24], 0, 7⟩),
  ([
    [false, false, false, false],
    [false, false, true, false],
    [false, true, false, false],
    [true, false, false, false]],
   ⟨[0, 0, 0, 14, 0, 6, 0, -8], [0, 0, 0, -14, 0, -20], 0, 7⟩,
   ⟨[0, 0, 0, 0, 14, 0, 6, 0, -8], [0, 0, 0, 0, -14, 0, -20], 0, 7⟩),
  ([
    [false, false, false, false],
    [false, false, true, false],
    [false, true, false, false],
    [false, true, true, false]],
   ⟨[0, 0, 0, 16, 0, 8, 0, -20], [0, 0, 0, -16, 0, -24], 0, 7⟩,
   ⟨[0, 0, 0, 0, 16, 0, 8, 0, -20], [0, 0, 0, 0, -16, 0, -24], 0, 7⟩),
  ([
    [false, false, false, false],
    [false, false, true, false],
    [false, true, false, false],
    [false, false, false, false]],
   ⟨[0, 0, 0, 4, 0, 20, 0, 4], [0, 0, 0, -4, 0, -24], 0, 7⟩,
   ⟨[0, 0, 0, 0, 4, 0, 20, 0, 4], [0, 0, 0, 0, -4, 0, -24], 0, 7⟩),
  ([
    [false, false, false, false],
    [false, false, false, false],
    [false, false, false, true],
    [false, false, true, false]],
   ⟨[0, 0, 0, 4, 0, 20, 0, 4], [0, 0, 0, -4, 0, -24], 0, 7⟩,
   ⟨[0, 0, 0, 0, 4, 0, 20, 0, 4], [0, 0, 0, 0, -4, 0, -24], 0, 7⟩),
  ([
    [false, false, false, false],
    [false, false, false, false],
    [false, false, false, false],
    [false, false, false, false]],
   ⟨[0, 0, 0, 0, 0, 24, 0, 12], [], 0, 7⟩,
   ⟨[0, 0, 0, 0, 0, 0, 24, 0, 12], [], 0, 7⟩),
  ([[false, true, true], [false, false, true], [false, true, false]],
   ⟨[0, 0, 8, 0, -10], [0, 0, -8, 0, 2], 0, 5⟩,
   ⟨[0, 0, 0, 8, 0, -10], [0, 0, 0, -8, 0, 2], 0, 5⟩),
  ([[false, true, true], [false, false, true], [false, false, false]],
   ⟨[0, 0, 5, 0, -4], [0, 0, -5], 0, 5⟩,
   ⟨[0, 0, 0, 5, 0, -4], [0, 0, 0, -5], 0, 5⟩),
  ([[false, true, true], [false, false, false], [false, true, false]],
   ⟨[0, 0, 5, 0, -4], [0, 0, -5], 0, 5⟩,
   ⟨[0, 0, 0, 5, 0, -4], [0, 0, 0, -5], 0, 5⟩),
  ([[false, true, false], [true, false, false], [true, true, false]],
   ⟨[0, 0, 8, 0, -10], [0, 0, -8, 0, 2], 0, 5⟩,
   ⟨[0, 0, 0, 8, 0, -10], [0, 0, 0, -8, 0, 2], 0, 5⟩),
  ([[false, true, false], [true, false, false], [false, false, false]],
   ⟨[0, 0, 2, 0, 2], [0, 0, -2, 0, -4], 0, 5⟩,
   ⟨[0, 0, 0, 2, 0, 2], [0, 0, 0, -2, 0, -4], 0, 5⟩),
  ([[false, true, false], [false, false, false], [true, true, false]],
   ⟨[0, 0, 5, 0, -4], [0, 0, -5], 0, 5⟩,
   ⟨[0, 0, 0, 5, 0, -4], [0, 0, 0, -5], 0, 5⟩),
  ([[false, true, false], [false, false, false], [false, true, false]],
   ⟨[0, 0, 4, 0, -2], [0, 0, -4], 0, 5⟩,
   ⟨[0, 0, 0, 4, 0, -2], [0, 0, 0, -4], 0, 5⟩),
  ([[false, true, false], [false, false, false], [false, false, false]],
   ⟨[0, 0, 1, 0, 4], [0, 0, -1, 0, -2], 0, 5⟩,
   ⟨[0, 0, 0, 1, 0, 4], [0, 0, 0, -1, 0, -2], 0, 5⟩),
  ([[false, false, true], [true, false, true], [false, false, false]],
   ⟨[0, 0, 5, 0, -4], [0, 0, -5], 0, 5⟩,
   ⟨[0, 0, 0, 5, 0, -4], [0, 0, 0, -5], 0, 5⟩),
  ([[false, false, true], [false, false, true], [false, false, false]],
   ⟨[0, 0, 4, 0, -2], [0, 0, -4], 0, 5⟩,
   ⟨[0, 0, 0, 4, 0, -2], [0, 0, 0, -4], 0, 5⟩),
  ([[false, false, true], [false, false, false], [false, false, false]],
   ⟨[0, 0, 1, 0, 4], [0, 0, -1, 0, -2], 0, 5⟩,
   ⟨[0, 0, 0, 1, 0, 4], [0, 0, 0, -1, 0, -2], 0, 5⟩),
  ([[false, false, false], [true, false, true], [true, false, false]],
   ⟨[0, 0, 5, 0, -4], [0, 0, -5], 0, 5⟩,
   ⟨[0, 0, 0, 5, 0, -4], [0, 0, 0, -5], 0, 5⟩),
  ([[false, false, false], [true, false, false], [true, true, false]],
   ⟨[0, 0, 5, 0, -4], [0, 0, -5], 0, 5⟩,
   ⟨[0, 0, 0, 5, 0, -4], [0, 0, 0, -5], 0, 5⟩),
  ([[false, false, false], [true, false, false], [true, false, false]],
   ⟨[0, 0, 4, 0, -2], [0, 0, -4], 0, 5⟩,
   ⟨[0, 0, 0, 4, 0, -2], [0, 0, 0, -4], 0, 5⟩),
  ([[false, false, false], [true, false, false], [false, false, false]],
   ⟨[0, 0, 1, 0, 4], [0, 0, -1, 0, -2], 0, 5⟩,
   ⟨[0, 0, 0, 1, 0, 4], [0, 0, 0, -1, 0, -2], 0, 5⟩),
  ([[false, false, false], [false, false, true], [false, true, false]],
   ⟨[0, 0, 2, 0, 2], [0, 0, -2, 0, -4], 0, 5⟩,
   ⟨[0, 0, 0, 2, 0, 2], [0, 0, 0, -2, 0, -4], 0, 5⟩),
  ([[false, false, false], [false, false, true], [false, false, false]],
   ⟨[0, 0, 1, 0, 4], [0, 0, -1, 0, -2], 0, 5⟩,
   ⟨[0, 0, 0, 1, 0, 4], [0, 0, 0, -1, 0, -2], 0, 5⟩),
  ([[false, false, false], [false, false, false], [true, false, false]],
   ⟨[0, 0, 1, 0, 4], [0, 0, -1, 0, -2], 0, 5⟩,
   ⟨[0, 0, 0, 1, 0, 4], [0, 0, 0, -1, 0, -2], 0, 5⟩),
  ([[false, false, false], [false, false, false], [false, true, false]],
   ⟨[0, 0, 1, 0, 4], [0, 0, -1, 0, -2], 0, 5⟩,
   ⟨[0, 0, 0, 1, 0, 4], [0, 0, 0, -1, 0, -2], 0, 5⟩),
  ([[false, false, false], [false, false, false], [false, false, false]],
   ⟨[0, 0, 0, 0, 6], [], 0, 5⟩,
   ⟨[0, 0, 0, 0, 0, 6], [], 0, 5⟩),
  ([[false, true], [true, false]],
   ⟨[0, 2, 0, -2], [0, -2], 0, 3⟩,
   ⟨[0, 0, 2, 0, -2], [0, 0, -2], 0, 3⟩),
  ([[false, true], [false, false]],
   ⟨[0, 1], [0, -1], 0, 3⟩,
   ⟨[0, 0, 1], [0, 0, -1], 0, 3⟩),
  ([[false, false], [true, false]],
   ⟨[0, 1], [0, -1], 0, 3⟩,
   ⟨[0, 0, 1], [0, 0, -1], 0, 3⟩),
  ([[false, false], [false, false]],
   ⟨[0, 0, 0, 2], [], 0, 3⟩,
   ⟨[0, 0, 0, 0, 2], [], 0, 3⟩),
  ([[false]],
   ⟨[1], [-1], 0, 1⟩,
   ⟨[0, 1], [0, -1], 0, 1⟩),
  ([],
   ⟨[], [], 0, 0⟩,
   ⟨[1], [-1], 0, 0⟩)
]

private lemma cert_ok : checkCert freeTreeCert = true := by decide +kernel

/-- Ordered parent pairs `(c₁, c₂)` with `c₁ ≤ c₂` and neither equal to `i.succ`. -/
private def validPairsFor (k : ℕ) (i : Fin k) : List (Fin (k + 1) × Fin (k + 1)) :=
  ((List.finRange (k + 1)).flatMap fun c₁ =>
    (List.finRange (k + 1)).map fun c₂ => (c₁, c₂)).filter fun p =>
      decide (p.1 ≤ p.2 ∧ p.1 ≠ i.succ ∧ p.2 ≠ i.succ)

/-- Build all `Fin m → α` from lists of allowed values at each coordinate. -/
private def allTupleLists {α : Type*} : ∀ {m : ℕ}, (Fin m → List α) → List (Fin m → α)
  | 0, _ => [Fin.elim0]
  | _ + 1, Ls =>
    (Ls 0).flatMap fun x =>
      (allTupleLists (fun i => Ls i.succ)).map fun f => Fin.cons x f

private lemma mem_allTupleLists {α : Type*} :
    ∀ {m : ℕ} (Ls : Fin m → List α) (f : Fin m → α),
      f ∈ allTupleLists Ls ↔ ∀ i : Fin m, f i ∈ Ls i
  | 0, _, f => by
    simp only [allTupleLists, List.mem_singleton]
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; funext i; exact Fin.elim0 i
  | m + 1, Ls, f => by
    simp only [allTupleLists, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, g, hg, rfl⟩ i
      refine Fin.cases hx (fun j => ?_) i
      exact (mem_allTupleLists (fun j => Ls j.succ) g).mp hg j
    · intro hf
      refine ⟨f 0, hf 0, fun j => f j.succ,
        (mem_allTupleLists (fun j => Ls j.succ) (fun j => f j.succ)).mpr (fun j => hf j.succ), ?_⟩
      funext i; refine Fin.cases rfl (fun _ => rfl) i

private lemma nodup_allTupleLists {α : Type*} :
    ∀ {m : ℕ} (Ls : Fin m → List α), (∀ i, (Ls i).Nodup) → (allTupleLists Ls).Nodup
  | 0, _, _ => by simp [allTupleLists]
  | m + 1, Ls, hLs => by
    simp only [allTupleLists]
    rw [List.nodup_flatMap]
    refine ⟨fun x _ => ?_, ?_⟩
    · refine List.Nodup.map (fun g₁ g₂ h => ?_) (nodup_allTupleLists _ (fun j => hLs j.succ))
      funext j; have := congr_fun h j.succ; simpa using this
    · refine List.Pairwise.imp_of_mem (fun {x y} _ _ hxy => ?_) (hLs 0)
      intro f hf1 hf2
      rcases List.mem_map.mp hf1 with ⟨g₁, _, rfl⟩
      rcases List.mem_map.mp hf2 with ⟨g₂, _, h⟩
      have := congr_fun h 0; simp at this; exact hxy this.symm

/-- All valid `CompDAGData k`, enumerated computably without duplicates. -/
private def allValidCompDAGs (k : ℕ) : List (CompDAGData k) :=
  (allTupleLists (validPairsFor k)).filter isValidCompDAG

private lemma allValidCompDAGs_nodup (k : ℕ) : (allValidCompDAGs k).Nodup := by
  refine List.Nodup.filter _ (nodup_allTupleLists _ fun i => List.Nodup.filter _ ?_)
  rw [List.nodup_flatMap]
  refine ⟨fun c₁ _ => List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) (List.nodup_finRange _), ?_⟩
  refine List.Pairwise.imp_of_mem (fun {x y} _ _ hxy => ?_) (List.nodup_finRange _)
  intro p hp1 hp2
  rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
  rcases List.mem_map.mp hp2 with ⟨_, _, h⟩
  exact hxy (Prod.mk.inj h).1.symm

private lemma mem_allValidCompDAGs_iff {k : ℕ} (H : CompDAGData k) :
    H ∈ allValidCompDAGs k ↔ isValidCompDAG H = true := by
  simp only [allValidCompDAGs, List.mem_filter, mem_allTupleLists]
  refine ⟨fun h => h.2, fun hH => ⟨fun i => ?_, hH⟩⟩
  have ⟨hord, hacyc⟩ := (isValidCompDAG_iff H).mp hH
  simp only [validPairsFor, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_finRange,
    true_and, decide_eq_true_eq]
  refine ⟨⟨(H i).1, (H i).2, rfl⟩, hord i, ?_, ?_⟩
  · intro h1
    rcases i with ⟨i, hi⟩
    exact hacyc ⟨i + 1, Nat.succ_lt_succ hi⟩ (Relation.TransGen.single (by simp [dagEdge, h1]))
  · intro h2
    rcases i with ⟨i, hi⟩
    exact hacyc ⟨i + 1, Nat.succ_lt_succ hi⟩ (Relation.TransGen.single (by simp [dagEdge, h2]))

/-- Certified `QUS` contribution of a single valid `CompDAGData k` (via `freeTreeCert` lookup). -/
private def prodOptQUS : List (Option QUS) → Option QUS
  | [] => some QUS.one
  | o :: os =>
    match o, prodOptQUS os with
    | some q, some acc => some (q.mul acc)
    | _, _ => none

private def dagTermCertQUS (k : ℕ) (isNormal : Bool) (H : CompDAGData k) : Option QUS :=
  let R : (Fin k × Bool) → (Fin k × Bool) → Bool :=
    fun a b => if isNormal then dagReach H b.1.succ a.1.succ else false
  match lookupCert freeTreeCert (matOf (outList H 0) R),
        prodOptQUS ((List.finRange k).map fun i =>
          (lookupCert freeTreeCert (matOf (outList H i.succ) R)).map Prod.snd) with
  | some q0, some rest =>
    let p := q0.1.mul rest
    some ⟨p.A, p.B, p.d + doubleCount H, p.p⟩
  | _, _ => none

private def checkSumCompDAGs (k : ℕ) (isNormal : Bool) (target : QUS) : Bool :=
  match sumOptQUS ((allValidCompDAGs k).map (dagTermCertQUS k isNormal)) with
  | some q => q.equiv target
  | none => false

private def targetTC1 : QUS := ⟨[0, 0, 0, 1], [0, 0, 0, -1], 0, 3⟩
private def targetTC2 : QUS := ⟨[0, 0, 0, 0, 0, 0, 0, 16, 0, -2], [0, 0, 0, 0, 0, 0, 0, -16], 0, 7⟩
private def targetTC3 : QUS :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1050, 0, -210],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1050, 0, -204], 0, 11⟩
private def targetN1 : QUS := ⟨[0, 2, 0, -3], [0, -2, 0, 1], 0, 3⟩
private def targetN2 : QUS :=
  ⟨[0, 0, 0, -16, 0, 100, 0, -132, 0, 22], [0, 0, 0, 16, 0, -84, 0, 56], 0, 7⟩
private def targetN3 : QUS :=
  ⟨[0, 0, 0, 0, 0, 384, 0, -3768, 0, 14352, 0, -18390, 0, 5262],
   [0, 0, 0, 0, 0, -384, 0, 3384, 0, -11160, 0, 8730, 0, -660], 0, 11⟩

private lemma qus_tc1_eq : checkSumCompDAGs 1 false targetTC1 = true := by decide +kernel
private lemma qus_tc2_eq : checkSumCompDAGs 2 false targetTC2 = true := by decide +kernel
private lemma qus_tc3_eq : checkSumCompDAGs 3 false targetTC3 = true := by decide +kernel
private lemma qus_n1_eq : checkSumCompDAGs 1 true targetN1 = true := by decide +kernel
private lemma qus_n2_eq : checkSumCompDAGs 2 true targetN2 = true := by decide +kernel
private lemma qus_n3_eq : checkSumCompDAGs 3 true targetN3 = true := by decide +kernel

private lemma eval_prodOptQUS {L : List (Option QUS)} {q : QUS} (h : prodOptQUS L = some q)
    {z : ℝ} (hz : 2 * z ^ 2 < 1) :
    (∀ o ∈ L, o.isSome) ∧
    q.eval z = (L.map (fun o => (o.getD QUS.zero).eval z)).prod := by
  induction L generalizing q with
  | nil =>
    simp only [prodOptQUS, Option.some.injEq] at h
    subst h; simp [QUS.eval_one]
  | cons o os ih =>
    simp only [prodOptQUS] at h
    cases ho : o with
    | none => simp [ho] at h
    | some q₀ =>
      cases hos : prodOptQUS os with
      | none => simp [ho, hos] at h
      | some acc =>
        simp only [ho, hos, Option.some.injEq] at h
        subst h
        obtain ⟨hall, heval⟩ := ih hos
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · rfl
          · exact hall x hx'
        · simp only [List.map_cons, List.prod_cons, Option.getD_some, QUS.eval_mul _ _ hz, heval]

/-- The forbidden-ancestor relation on `Fin k × Bool` for a component DAG `H`. -/
private def compRel {k : ℕ} (H : CompDAGData k) (isNormal : Bool) :
    (Fin k × Bool) → (Fin k × Bool) → Bool :=
  fun a b => if isNormal then dagReach H b.1.succ a.1.succ else false

private lemma eval_checkSumCompDAGs {k : ℕ} (hk : 1 ≤ k) (isNormal : Bool) (target : QUS)
    (hchk : checkSumCompDAGs k isNormal target = true) {z : ℝ} (hz : 2 * z ^ 2 < 1) :
    ∑ H ∈ (allValidCompDAGs k).toFinset,
      (1 / (2 : ℝ) ^ doubleCount H) *
        freeTreeVal (outList H 0).toFinset (fun a b => compRel H isNormal a b = true) z *
        ∏ i : Fin k,
          (z * freeTreeVal (outList H i.succ).toFinset (fun a b =>
            compRel H isNormal a b = true) z) =
      target.eval z := by
  unfold checkSumCompDAGs at hchk
  cases hsum : sumOptQUS ((allValidCompDAGs k).map (dagTermCertQUS k isNormal)) with
  | none => simp [hsum] at hchk
  | some q =>
    simp only [hsum] at hchk
    rw [← QUS.eval_eq_of_equiv hchk hz]
    obtain ⟨hall, hq_eval⟩ := eval_sumOptQUS hsum hz
    rw [hq_eval, List.map_map]
    have hcert := eval_cert cert_ok hz
    have hmap : (allValidCompDAGs k).map (fun H =>
      ((dagTermCertQUS k isNormal H).getD QUS.zero).eval z) =
        (allValidCompDAGs k).map (fun H =>
          (1 / (2 : ℝ) ^ doubleCount H) *
            freeTreeVal (outList H 0).toFinset (fun a b => compRel H isNormal a b = true) z *
            ∏ i : Fin k,
              (z * freeTreeVal (outList H i.succ).toFinset
                (fun a b => compRel H isNormal a b = true) z)) := by
      refine List.map_congr_left fun H hH => ?_
      have hsome := hall _ (List.mem_map.mpr ⟨H, hH, rfl⟩)
      have hHvalid : isValidCompDAG H = true := (mem_allValidCompDAGs_iff H).mp hH
      unfold dagTermCertQUS at hsome ⊢
      set o0 := lookupCert freeTreeCert (matOf (outList H 0) (compRel H isNormal))
      set op := prodOptQUS ((List.finRange k).map fun i : Fin k =>
          (lookupCert freeTreeCert (matOf (outList H i.succ) (compRel H isNormal))).map Prod.snd)
      cases hlu0 : o0 with
      | none =>
        change (match o0, op with | some _, some _ => _ | _, _ => none).isSome = true at hsome
        rw [hlu0] at hsome; simp at hsome
      | some q0 =>
        cases hprod : op with
        | none =>
          change (match o0, op with | some _, some _ => _ | _, _ => none).isSome = true at hsome
          rw [hlu0, hprod] at hsome; simp at hsome
        | some rest =>
          change ((match o0, op with
            | some q0, some rest =>
              some (let q := q0.1.mul rest; QUS.mk q.A q.B (q.d + doubleCount H) q.p)
            | _, _ => none).getD QUS.zero).eval z = _
          rw [hlu0, hprod]
          simp only [Option.getD_some]
          have hdiv2 : (QUS.mk (q0.1.mul rest).A (q0.1.mul rest).B
              ((q0.1.mul rest).d + doubleCount H) (q0.1.mul rest).p).eval z =
              (1 / (2 : ℝ) ^ doubleCount H) * (q0.1.mul rest).eval z := by
            simp only [QUS.eval, pow_add]; ring
          rw [hdiv2, QUS.eval_mul _ _ hz, ← mul_assoc]
          -- Evaluate `q0.1.eval z`
          have hout0_ne : outList H 0 ≠ [] := by
            obtain ⟨i, hi⟩ := validCompDAG_out_zero_nonempty hk hHvalid
            rcases hi with h1 | h2
            · intro hem
              have : (i, false) ∈ outList H 0 := (mem_outList_iff H 0 (i, false)).mpr h1
              rw [hem] at this; exact List.not_mem_nil this
            · intro hem
              have : (i, true) ∈ outList H 0 := (mem_outList_iff H 0 (i, true)).mpr h2
              rw [hem] at this; exact List.not_mem_nil this
          have hq0_eval := (hcert _ (lookupCert_mem hlu0) (outList H 0) (outList_nodup H 0)
            (compRel H isNormal) rfl).1 hout0_ne
          -- Evaluate `rest.eval z`
          obtain ⟨hallp, hrest_eval⟩ := eval_prodOptQUS hprod hz
          have hrest_eq : rest.eval z = ∏ i : Fin k,
              (z * freeTreeVal (outList H i.succ).toFinset
                (fun a b => compRel H isNormal a b = true) z) := by
            rw [hrest_eval, List.map_map]
            have hm : (List.finRange k).map (fun i =>
                  (((lookupCert freeTreeCert (matOf (outList H i.succ) (compRel H isNormal))).map
                    Prod.snd).getD QUS.zero).eval z) =
                (List.finRange k).map (fun i =>
                  z * freeTreeVal (outList H i.succ).toFinset
                    (fun a b => compRel H isNormal a b = true) z) := by
              refine List.map_congr_left fun i _ => ?_
              have hsi := hallp _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
              cases hlui : lookupCert freeTreeCert (matOf (outList H i.succ) (compRel H isNormal))
                with
              | none => simp [hlui] at hsi
              | some qi =>
                simp only [Option.map_some, Option.getD_some]
                exact (hcert _ (lookupCert_mem hlui) (outList H i.succ) (outList_nodup H i.succ)
                  (compRel H isNormal) rfl).2
            change ((List.finRange k).map (fun i =>
              (((lookupCert freeTreeCert (matOf (outList H i.succ) (compRel H isNormal))).map
                Prod.snd).getD QUS.zero).eval z)).prod = _
            rw [hm]
            -- Convert `(List.finRange k).map f |>.prod` to `∏ i : Fin k, f i`
            have hprod_fin : ∀ (f : Fin k → ℝ), ((List.finRange k).map f).prod = ∏ i : Fin k, f i :=
              by
              intro f
              rw [← Fin.prod_univ_def]
            exact hprod_fin _
          rw [hq0_eval, hrest_eq]
    rw [← list_map_sum_eq_finset_sum _ (allValidCompDAGs_nodup k), ← hmap]
    rfl

end Stage3A

section Stage3B

/-- Multinomial Cauchy product for exponential generating functions via `comp : Fin n → Fin m`. -/
private lemma hasSum_multinomial_egf {m : ℕ} (f : Fin m → ℕ → ℕ) (v : Fin m → ℝ) (z : ℝ)
    (hsum : ∀ i : Fin m, Summable (fun n : ℕ => ‖((f i n : ℝ) / (n.factorial : ℝ)) * z ^ n‖))
    (hval : ∀ i : Fin m, HasSum (fun n : ℕ => ((f i n : ℝ) / (n.factorial : ℝ)) * z ^ n) (v i)) :
    Summable (fun n : ℕ =>
      ‖((∑ comp : Fin n → Fin m, ∏ i : Fin m,
          f i (Finset.univ.filter fun x : Fin n => comp x = i).card : ℕ) : ℝ) /
        (n.factorial : ℝ) * z ^ n‖) ∧
    HasSum (fun n : ℕ =>
      ((∑ comp : Fin n → Fin m, ∏ i : Fin m,
          f i (Finset.univ.filter fun x : Fin n => comp x = i).card : ℕ) : ℝ) /
        (n.factorial : ℝ) * z ^ n)
      (∏ i : Fin m, v i) := by
  induction m with
  | zero =>
    have h0 : ∀ n : ℕ, ((∑ comp : Fin n → Fin 0, (1 : ℕ) : ℕ) : ℝ) / (n.factorial : ℝ) * z ^ n =
        if n = 0 then (1 : ℝ) else 0 := by
      intro n
      cases n with
      | zero =>
        have : Unique (Fin 0 → Fin 0) := ⟨⟨Fin.elim0⟩, fun g => funext fun x => Fin.elim0 x⟩
        simp
      | succ n =>
        rw [Finset.sum_eq_zero (fun g _ => Fin.elim0 (g 0))]; simp
    simp only [Fin.prod_univ_zero]
    have h1 : Summable (fun n : ℕ => ‖if n = 0 then (1 : ℝ) else 0‖) :=
      summable_of_ne_finset_zero (s := {0}) fun n hn => by
        simp only [Finset.mem_singleton] at hn; simp [hn]
    refine ⟨h1.congr fun n => by rw [h0 n], (hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun n => h0 n⟩
  | succ m ih =>
    let f' : Fin m → ℕ → ℕ := fun j => f j.succ
    let v' : Fin m → ℝ := fun j => v j.succ
    obtain ⟨hsum', hval'⟩ := ih f' v' (fun j => hsum j.succ) (fun j => hval j.succ)
    -- Recurrence for the multinomial count: split `comp : Fin n → Fin (m + 1)` by `{x | comp x =
    -- 0}`.
    let C : ℕ → ℕ := fun n =>
      ∑ comp : Fin n → Fin m, ∏ j : Fin m, f' j (Finset.univ.filter fun x : Fin n =>
        comp x = j).card
    let D : ℕ → ℕ := fun n =>
      ∑ comp : Fin n → Fin (m + 1),
        ∏ i : Fin (m + 1), f i (Finset.univ.filter fun x : Fin n => comp x = i).card
    have hD_eq : ∀ n : ℕ, D n = ∑ k ∈ Finset.range (n + 1), n.choose k * f 0 k * C (n - k) := by
      intro n
      -- Group `comp : Fin n → Fin (m + 1)` by `S = {x : Fin n | comp x = 0}`.
      have hfib : D n = ∑ S : Finset (Fin n),
          ∑ comp ∈ Finset.univ.filter (fun comp : Fin n → Fin (m + 1) =>
              Finset.univ.filter (fun x => comp x = 0) = S),
            ∏ i : Fin (m + 1), f i (Finset.univ.filter fun x : Fin n => comp x = i).card := by
        unfold D
        rw [Finset.sum_fiberwise_of_maps_to (g := fun comp : Fin n → Fin (m + 1) =>
          Finset.univ.filter fun x => comp x = 0) (fun _ _ => Finset.mem_univ _)]
      rw [hfib]
      have hS_val : ∀ S : Finset (Fin n),
          (∑ comp ∈ Finset.univ.filter (fun comp : Fin n → Fin (m + 1) =>
              Finset.univ.filter (fun x => comp x = 0) = S),
            ∏ i : Fin (m + 1), f i (Finset.univ.filter fun x : Fin n => comp x = i).card) =
          f 0 S.card * C (n - S.card) := by
        intro S
        have hcompl_card : (Finset.univ \ S).card = n - S.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
            Fintype.card_fin]
        let e : {x : Fin n // x ∉ S} ≃ Fin (n - S.card) :=
          ({ toFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
             invFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_sdiff.mp hx).2⟩
             left_inv := fun ⟨_, _⟩ => rfl
             right_inv := fun ⟨_, _⟩ => rfl } :
            {x : Fin n // x ∉ S} ≃ {x : Fin n // x ∈ Finset.univ \ S}).trans
            ((Finset.univ \ S).equivFinOfCardEq hcompl_card)
        -- Biject `{comp | filter (comp · = 0) = S}` with `Fin (n - S.card) → Fin m`.
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij
          (fun (g : Fin (n - S.card) → Fin m) _ =>
            fun x : Fin n => if hx : x ∈ S then 0 else (g (e ⟨x, hx⟩)).succ)
          (fun g _ => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with hx
            · simp [hx]
            · simp [hx, Fin.succ_ne_zero])
          (fun g₁ _ g₂ _ h => by
            funext y
            have hx := congr_fun h (e.symm y).1
            have hnot : (e.symm y).1 ∉ S := (e.symm y).2
            simp only [hnot, ↓reduceDIte] at hx
            have heq : (⟨(e.symm y).1, hnot⟩ : {x : Fin n // x ∉ S}) = e.symm y := Subtype.ext rfl
            rw [heq, e.apply_symm_apply] at hx
            exact Fin.succ_injective _ hx)
          (fun comp hcomp => by
            have hS_eq : Finset.univ.filter (fun x : Fin n => comp x = 0) = S :=
              (Finset.mem_filter.mp hcomp).2
            have hnot0 : ∀ y : Fin (n - S.card), comp (e.symm y).1 ≠ 0 := fun y h0 => by
              have hmem : (e.symm y).1 ∈ Finset.univ.filter (fun x : Fin n => comp x = 0) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
              exact (e.symm y).2 (hS_eq ▸ hmem)
            refine ⟨fun y => (comp (e.symm y).1).pred (hnot0 y), Finset.mem_univ _, ?_⟩
            funext x
            split_ifs with hx
            · rw [← hS_eq] at hx
              exact (Finset.mem_filter.mp hx).2.symm
            · simp)
          (fun g _ => by
            rw [Fin.prod_univ_succ]
            congr 1
            · congr 1
              have h0 : Finset.univ.filter (fun x : Fin n =>
                  (if hx : x ∈ S then (0 : Fin (m + 1)) else (g (e ⟨x, hx⟩)).succ) = 0) = S := by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                split_ifs with hx
                · simp [hx]
                · simp [hx, Fin.succ_ne_zero]
              rw [h0]
            · refine Finset.prod_congr rfl fun j _ => ?_
              congr 1
              refine Finset.card_bij (fun y _ => (e.symm y).1)
                (fun y hy => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
                  simp [(e.symm y).2, hy])
                (fun y₁ _ y₂ _ h => e.symm.injective (Subtype.ext h))
                (fun x hx => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                  have hxnot : x ∉ S := fun hS => by
                    simp only [hS, ↓reduceDIte] at hx; exact Fin.succ_ne_zero _ hx.symm
                  simp only [hxnot, ↓reduceDIte] at hx
                  exact ⟨e ⟨x, hxnot⟩, Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, Fin.succ_injective _ hx⟩, by simp⟩))
      simp_rw [hS_val]
      rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Fin n))))
        (g := Finset.card) (t := Finset.range (n + 1))
        (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
          have := Finset.card_le_univ S; simpa using this)))]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hconst : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
          f 0 S.card * C (n - S.card) =
          (Finset.univ.filter (fun S : Finset (Fin n) => S.card = k)).card *
            (f 0 k * C (n - k)) := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
      rw [hconst, ← mul_assoc]
      congr 1
      have hpow : Finset.univ.filter (fun S : Finset (Fin n) => S.card = k) =
          Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by ext S; simp
      rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    -- Now apply the 2-factor Cauchy product!
    have hcoeff : ∀ n : ℕ, ((D n : ℝ) / (n.factorial : ℝ)) * z ^ n =
        ∑ p ∈ Finset.antidiagonal n,
          (((f 0 p.1 : ℝ) / (p.1.factorial : ℝ)) * z ^ p.1) *
          (((C p.2 : ℝ) / (p.2.factorial : ℝ)) * z ^ p.2) := by
      intro n
      rw [hD_eq n, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => (((f 0 a : ℝ) / (a.factorial : ℝ)) * z ^ a) *
          (((C b : ℝ) / (b.factorial : ℝ)) * z ^ b))]
      push_cast
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
          (n.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnkf : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hpow : z ^ k * z ^ (n - k) = z ^ n := by rw [← pow_add, Nat.add_sub_of_le hk_le]
      field_simp [hnf, hkf, hnkf]
      rw [← hch, ← hpow]; ring
    have hnorm_sum := summable_norm_sum_mul_antidiagonal_of_summable_norm (hsum 0) hsum'
    have hprod_eq : ∑' n, ∑ p ∈ Finset.antidiagonal n,
        (((f 0 p.1 : ℝ) / (p.1.factorial : ℝ)) * z ^ p.1) *
        (((C p.2 : ℝ) / (p.2.factorial : ℝ)) * z ^ p.2) = v 0 * ∏ j : Fin m, v' j := by
      rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hsum 0) hsum',
        (hval 0).tsum_eq, hval'.tsum_eq]
    rw [Fin.prod_univ_succ]
    refine ⟨hnorm_sum.congr fun n => by rw [← hcoeff n], ?_⟩
    rw [← hprod_eq]
    exact hnorm_sum.of_norm.hasSum.congr_fun fun n => hcoeff n

/-- Reticulation-component count: `n` choices for the reticulation vertex `u_i`, times a `FreeTree`
on the remaining `n - 1` vertices. -/
private noncomputable def retCompCount {ι : Type*} (S : Finset ι)
    (R : ι → ι → Prop) (n : ℕ) : ℕ :=
  n * freeTreeCount S R (n - 1)

private lemma hasSum_retCompCount {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (R : ι → ι → Prop) [DecidableRel R] {z : ℝ} (hz : 2 * z ^ 2 < 1) :
    Summable (fun n : ℕ => ‖((retCompCount S R n : ℝ) / (n.factorial : ℝ)) * z ^ n‖) ∧
    HasSum (fun n : ℕ => ((retCompCount S R n : ℝ) / (n.factorial : ℝ)) * z ^ n)
      (z * freeTreeVal S R z) := by
  obtain ⟨hnorm, hval⟩ := hasSum_freeTreeCount S R hz
  have h0 : ((retCompCount S R 0 : ℝ) / ((0 : ℕ).factorial : ℝ)) * z ^ 0 = 0 := by
    simp [retCompCount]
  have hsucc : ∀ n : ℕ, ((retCompCount S R (n + 1) : ℝ) / ((n + 1).factorial : ℝ)) * z ^ (n + 1) =
      z * (((freeTreeCount S R n : ℝ) / (n.factorial : ℝ)) * z ^ n) := by
    intro n
    simp only [retCompCount, Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [h1]
  have hnorm_shift : Summable (fun n : ℕ =>
      ‖((retCompCount S R (n + 1) : ℝ) / ((n + 1).factorial : ℝ)) * z ^ (n + 1)‖) := by
    have h1 := hnorm.mul_left ‖z‖
    refine h1.congr fun n => ?_
    simp only [hsucc n, norm_mul]
  refine ⟨(summable_nat_add_iff 1).mp hnorm_shift, ?_⟩
  have h1 : HasSum (fun n : ℕ =>
      ((retCompCount S R (n + 1) : ℝ) / ((n + 1).factorial : ℝ)) * z ^ (n + 1))
      (z * freeTreeVal S R z -
        ∑ i ∈ Finset.range 1, ((retCompCount S R i : ℝ) / (i.factorial : ℝ)) * z ^ i) := by
    have hval' := (hval.mul_left z).congr_fun fun n => hsucc n
    have hsub : z * freeTreeVal S R z -
        ∑ i ∈ Finset.range 1, ((retCompCount S R i : ℝ) / (i.factorial : ℝ)) * z ^ i =
        z * freeTreeVal S R z := by
      simp [retCompCount]
    rw [hsub]
    exact hval'
  exact (hasSum_nat_add_iff' 1 (f := fun n : ℕ =>
    ((retCompCount S R n : ℝ) / (n.factorial : ℝ)) * z ^ n)).mp h1

private lemma rpow_div_two_eq_sqrt_pow {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    x ^ ((m : ℝ) / 2) = Real.sqrt x ^ m := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1; ring

/-- Vertex-labelled tree-child or normal networks on `Fin n` with `k` ordered reticulations. -/
private def LabNet (k n : ℕ) (isNormal : Bool) : Type :=
  {p : (Digraph (Fin n) × Fin n) × (Fin k → Fin n) //
    (if isNormal then IsNormal p.1.1 p.1.2 else IsTreeChild p.1.1 p.1.2) ∧
    reticulationCount p.1.1 = k ∧ Function.Injective p.2 ∧
    ∀ v : Fin n, IsReticulation p.1.1 v ↔ ∃ i : Fin k, p.2 i = v}

private instance finite_labNet (k n : ℕ) (isNormal : Bool) : Finite (LabNet k n isNormal) := by
  have : Finite (Digraph (Fin n)) :=
    Finite.of_injective (fun G : Digraph (Fin n) => G.Adj) fun G₁ G₂ h => by
      cases G₁; cases G₂; congr
  exact Subtype.finite

private lemma card_labNet_eq (k n : ℕ) (isNormal : Bool) :
    Nat.card (LabNet k n isNormal) =
      k.factorial *
        (if isNormal then vertexLabelledNormalCount k n else vertexLabelledTreeChildCount k n) := by
  classical
  let Base := {p : Digraph (Fin n) × Fin n //
    (if isNormal then IsNormal p.1 p.2 else IsTreeChild p.1 p.2) ∧ reticulationCount p.1 = k}
  have hbase_card : Nat.card Base =
      if isNormal then vertexLabelledNormalCount k n else vertexLabelledTreeChildCount k n := by
    cases isNormal <;> rfl
  rw [← hbase_card]
  have heqv : LabNet k n isNormal ≃ Σ b : Base, (Fin k ≃ {v : Fin n // IsReticulation b.1.1 v}) :=
    { toFun := fun ⟨⟨p, u⟩, hcond, hret, hinj, hiff⟩ =>
        ⟨⟨p, hcond, hret⟩,
          Equiv.ofBijective (fun i => ⟨u i, (hiff (u i)).mpr ⟨i, rfl⟩⟩)
            ⟨fun i j h => hinj (congr_arg Subtype.val h),
             fun ⟨v, hv⟩ => let ⟨i, hi⟩ := (hiff v).mp hv; ⟨i, Subtype.ext hi⟩⟩⟩
      invFun := fun ⟨⟨p, hcond, hret⟩, e⟩ =>
        ⟨⟨p, fun i => (e i).1⟩, hcond, hret,
          fun i j h => e.injective (Subtype.ext h),
          fun v => ⟨fun hv => ⟨e.symm ⟨v, hv⟩, congr_arg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)⟩,
            fun ⟨i, hi⟩ => hi ▸ (e i).2⟩⟩
      left_inv := fun ⟨⟨p, u⟩, _⟩ => Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun ⟨⟨p, _, _⟩, e⟩ => by
        refine Sigma.ext rfl (heq_of_eq (Equiv.ext fun i => Subtype.ext rfl)) }
  have hfib : ∀ b : Base, Nat.card (Fin k ≃ {v : Fin n // IsReticulation b.1.1 v}) = k.factorial :=
    by
    intro b
    have hcard : Fintype.card {v : Fin n // IsReticulation b.1.1 v} = k := by
      have := b.2.2; unfold reticulationCount at this
      rwa [Nat.card_eq_fintype_card] at this
    have e0 : {v : Fin n // IsReticulation b.1.1 v} ≃ Fin k := Fintype.equivFinOfCardEq hcard
    rw [Nat.card_congr (Equiv.equivCongr (Equiv.refl (Fin k)) e0),
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have : Fintype Base := Fintype.ofFinite Base
  rw [Nat.card_congr heqv, Nat.card_sigma]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
    Nat.card_eq_fintype_card]

/-- Component-tree decomposition for a fixed component DAG `H`. -/
private structure CompDecomp {k n : ℕ} (H : CompDAGData k) (isNormal : Bool) where
  comp : Fin n → Fin (k + 1)
  u : Fin k → Fin n
  hu : ∀ i, comp (u i) = i.succ
  T0 : FreeTree {v : Fin n // comp v = 0} (outList H 0).toFinset
    (fun a b => compRel H isNormal a b = true)
  Trest : ∀ i : Fin k, FreeTree {v : Fin n // comp v = i.succ ∧ v ≠ u i}
    (outList H i.succ).toFinset (fun a b => compRel H isNormal a b = true)

private instance finite_compDecomp {k n : ℕ} (H : CompDAGData k) (isNormal : Bool) :
    Finite (CompDecomp (n := n) H isNormal) := by
  refine Finite.of_injective
    (fun x : CompDecomp (n := n) H isNormal =>
      (⟨x.comp, ⟨x.u, x.T0, x.Trest⟩⟩ :
        Σ comp : Fin n → Fin (k + 1),
          Σ u : Fin k → Fin n,
            FreeTree {v : Fin n // comp v = 0} (outList H 0).toFinset
              (fun a b => compRel H isNormal a b = true) ×
            ∀ i : Fin k, FreeTree {v : Fin n // comp v = i.succ ∧ v ≠ u i}
              (outList H i.succ).toFinset (fun a b => compRel H isNormal a b = true))) ?_
  intro x y h
  cases x; cases y
  simp only [Sigma.mk.inj_iff] at h
  rcases h with ⟨rfl, h2⟩
  simp only [heq_eq_eq, Sigma.mk.inj_iff] at h2
  rcases h2 with ⟨rfl, h3⟩
  simp only [heq_eq_eq, Prod.mk.injEq] at h3
  rcases h3 with ⟨rfl, rfl⟩
  rfl

private noncomputable def compCount {k : ℕ} (H : CompDAGData k) (isNormal : Bool) :
    Fin (k + 1) → ℕ → ℕ :=
  Fin.cases (freeTreeCount (outList H 0).toFinset (fun a b => compRel H isNormal a b = true))
    (fun i => retCompCount (outList H i.succ).toFinset (fun a b => compRel H isNormal a b = true))

private lemma card_compDecomp_eq {k n : ℕ} (H : CompDAGData k) (isNormal : Bool) :
    Nat.card (CompDecomp (n := n) H isNormal) =
      ∑ comp : Fin n → Fin (k + 1),
        ∏ c : Fin (k + 1), compCount H isNormal c (Finset.univ.filter fun v : Fin n =>
          comp v = c).card := by
  classical
  let F (comp : Fin n → Fin (k + 1)) :=
    FreeTree {v : Fin n // comp v = 0} (outList H 0).toFinset
      (fun a b => compRel H isNormal a b = true) ×
    ∀ i : Fin k, Σ u : {v : Fin n // comp v = i.succ},
      FreeTree {v : Fin n // comp v = i.succ ∧ v ≠ u.1} (outList H i.succ).toFinset
        (fun a b => compRel H isNormal a b = true)
  have heqv : CompDecomp (n := n) H isNormal ≃ Σ comp : Fin n → Fin (k + 1), F comp :=
    { toFun := fun x => ⟨x.comp, x.T0, fun i => ⟨⟨x.u i, x.hu i⟩, x.Trest i⟩⟩
      invFun := fun ⟨comp, T0, rest⟩ =>
        { comp := comp
          u := fun i => (rest i).1.1
          hu := fun i => (rest i).1.2
          T0 := T0
          Trest := fun i => (rest i).2 }
      left_inv := fun x => by cases x; rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [Nat.card_congr heqv, Nat.card_sigma]
  refine Finset.sum_congr rfl fun comp _ => ?_
  rw [Fin.prod_univ_succ, Nat.card_prod, Nat.card_pi]
  congr 1
  · -- Root component `c = 0`
    let V0 := Finset.univ.filter fun v : Fin n => comp v = 0
    let e0 : {v : Fin n // comp v = 0} ≃ Fin V0.card :=
      ({ toFun := fun ⟨v, hv⟩ => ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
         invFun := fun ⟨v, hv⟩ => ⟨v, (Finset.mem_filter.mp hv).2⟩
         left_inv := fun ⟨_, _⟩ => rfl
         right_inv := fun ⟨_, _⟩ => rfl } :
        {v : Fin n // comp v = 0} ≃ {v : Fin n // v ∈ V0}).trans V0.equivFin
    exact Nat.card_congr (FreeTree.mapEquiv e0)
  · -- Reticulation components `c = i.succ`
    refine Finset.prod_congr rfl fun i _ => ?_
    let Vi := Finset.univ.filter fun v : Fin n => comp v = i.succ
    have hcard_Vi : Fintype.card {v : Fin n // comp v = i.succ} = Vi.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨v, hv⟩ => ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
          invFun := fun ⟨v, hv⟩ => ⟨v, (Finset.mem_filter.mp hv).2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [Nat.card_sigma]
    have hfib : ∀ u : {v : Fin n // comp v = i.succ},
        Nat.card (FreeTree {v : Fin n // comp v = i.succ ∧ v ≠ u.1} (outList H i.succ).toFinset
          (fun a b => compRel H isNormal a b = true)) =
        freeTreeCount (outList H i.succ).toFinset (fun a b => compRel H isNormal a b = true)
          (Vi.card - 1) := by
      intro u
      have hu_mem : u.1 ∈ Vi := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩
      have hcard_er : (Vi.erase u.1).card = Vi.card - 1 := Finset.card_erase_of_mem hu_mem
      let eu : {v : Fin n // comp v = i.succ ∧ v ≠ u.1} ≃ Fin (Vi.card - 1) :=
        ({ toFun := fun ⟨v, hv1, hv2⟩ =>
            ⟨v, Finset.mem_erase.mpr ⟨hv2, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv1⟩⟩⟩
           invFun := fun ⟨v, hv⟩ =>
            ⟨v, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2, Finset.ne_of_mem_erase hv⟩
           left_inv := fun ⟨_, _, _⟩ => rfl
           right_inv := fun ⟨_, _⟩ => rfl } :
          {v : Fin n // comp v = i.succ ∧ v ≠ u.1} ≃ {v : Fin n // v ∈ Vi.erase u.1}).trans
          ((Vi.erase u.1).equivFinOfCardEq hcard_er)
      exact Nat.card_congr (FreeTree.mapEquiv eu)
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, hcard_Vi, smul_eq_mul]
    rfl

/-- Tree-edge subgraph of `G`: edges `(u, v)` whose target `v` is not a reticulation. -/
private def treeG {V : Type*} [Finite V] (G : Digraph V) : Digraph V :=
  ⟨fun u v => G.Adj u v ∧ ¬ IsReticulation G v⟩

private lemma network_nonretic_unique_parent {V : Type*} [Finite V] {G : Digraph V} {r : V}
    (hnet : IsNetwork G r) {v : V} (hvr : v ≠ r) (hnotret : ¬ IsReticulation G v) :
    ∃! u : V, G.Adj u v := by
  classical
  cases nonempty_fintype V
  have hin1 : inDegree G v = 1 := by
    rcases hnet.2.2.2.2 v hvr with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact h1
    · exact absurd h2 hnotret
  rw [inDegree_eq_card_filter] at hin1
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hin1
  have hu_mem : u ∈ Finset.univ.filter (fun u => G.Adj u v) := hu.symm ▸ Finset.mem_singleton_self u
  refine ⟨u, (Finset.mem_filter.mp hu_mem).2,
    fun u' hu' => Finset.mem_singleton.mp (hu ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩)⟩

private lemma treeChild_retic_unique_child {V : Type*} [Finite V] {G : Digraph V} {r : V}
    (htc : IsTreeChild G r) {u : V} (hret : IsReticulation G u) :
    ∃! w : V, G.Adj u w ∧ ¬ IsReticulation G w := by
  classical
  cases nonempty_fintype V
  have hur : u ≠ r := fun h => by
    have h0 := htc.1.2.2.1; rw [← h] at h0; unfold IsReticulation at hret; omega
  have hout1 : outDegree G u = 1 := by
    rcases htc.1.2.2.2.2 u hur with ⟨h1, _⟩ | ⟨_, ho⟩
    · unfold IsReticulation at hret; omega
    · exact ho
  obtain ⟨w, huw, hnotret⟩ := htc.2 u (by omega)
  refine ⟨w, ⟨huw, hnotret⟩, fun w' ⟨huw', _⟩ => ?_⟩
  rw [outDegree_eq_card_filter] at hout1
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hout1
  have h1 : w = c := Finset.mem_singleton.mp (hc ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩)
  have h2 : w' = c := Finset.mem_singleton.mp (hc ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw'⟩)
  exact h2.trans h1.symm

private lemma treeChild_parent_of_retic {V : Type*} [Finite V] {G : Digraph V} {r : V}
    (htc : IsTreeChild G r) {p u : V} (hpu : G.Adj p u) (hret : IsReticulation G u) :
    ¬ IsReticulation G p ∧ outDegree G p = 2 ∧
      (∀ u', G.Adj p u' → IsReticulation G u' → u' = u) ∧
      (∃! w : V, G.Adj p w ∧ ¬ IsReticulation G w) := by
  classical
  cases nonempty_fintype V
  have hout_pos : outDegree G p ≠ 0 := by
    rw [outDegree_eq_card_filter]
    exact (Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu⟩⟩).ne'
  obtain ⟨w, hpw, hwnotret⟩ := htc.2 p hout_pos
  have hwu : w ≠ u := fun h => hwnotret (h ▸ hret)
  have hout_ge2 : 2 ≤ outDegree G p := by
    rw [outDegree_eq_card_filter]
    have hsub : ({u, w} : Finset V) ⊆ Finset.univ.filter (fun x => G.Adj p x) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hwu.symm] at this
  have hout2 : outDegree G p = 2 := by
    by_cases hpr : p = r
    · subst hpr; exact htc.1.2.2.2.1
    · rcases htc.1.2.2.2.2 p hpr with ⟨_, ho | ho⟩ | ⟨_, ho⟩ <;> omega
  have hnotret_p : ¬ IsReticulation G p := by
    intro hret_p
    have hpr : p ≠ r := fun h => by
      have h0 := htc.1.2.2.1; rw [← h] at h0; unfold IsReticulation at hret_p; omega
    rcases htc.1.2.2.2.2 p hpr with ⟨h1, _⟩ | ⟨_, ho⟩
    · unfold IsReticulation at hret_p; omega
    · omega
  have hset : Finset.univ.filter (fun x => G.Adj p x) = {u, w} := by
    have hsub : ({u, w} : Finset V) ⊆ Finset.univ.filter (fun x => G.Adj p x) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [← outDegree_eq_card_filter, hout2, Finset.card_pair hwu.symm]
  refine ⟨hnotret_p, hout2, fun u' hpu' hu'ret => ?_, ⟨w, ⟨hpw, hwnotret⟩, fun w' ⟨hpw', hw'nr⟩ =>
    ?_⟩⟩
  · have hm : u' ∈ ({u, w} : Finset V) := hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu'⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.resolve_right fun h => hwnotret (h ▸ hu'ret)
  · have hm : w' ∈ ({u, w} : Finset V) := hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpw'⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.resolve_left fun h => hw'nr (h ▸ hret)

private lemma treeChild_unique_compRoot {V : Type*} [Finite V] {G : Digraph V} {r : V}
    (htc : IsTreeChild G r) (v : V) :
    ∃! s : V, (s = r ∨ IsReticulation G s) ∧ Relation.ReflTransGen (treeG G).Adj s v := by
  classical
  cases nonempty_fintype V
  -- Step 1: Existence by walking backwards from `v` via unique parent of non-root
  -- non-reticulations.
  let prev : V → V := fun x =>
    if hx : x = r ∨ IsReticulation G x then x
    else Classical.choose (network_nonretic_unique_parent htc.1 (fun h => hx (Or.inl h))
      (fun h => hx (Or.inr h)))
  have hprev_step : ∀ x : V, ¬ (x = r ∨ IsReticulation G x) → (treeG G).Adj (prev x) x := by
    intro x hx
    have h1 : G.Adj (prev x) x := by
      simp only [prev, hx, ↓reduceDIte]
      exact (Classical.choose_spec (network_nonretic_unique_parent htc.1
        (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h)))).1
    exact ⟨h1, fun h => hx (Or.inr h)⟩
  have hhit : ∃ m : ℕ, prev^[m] v = r ∨ IsReticulation G (prev^[m] v) := by
    by_contra hno
    push Not at hno
    have hnotinj : ¬ Function.Injective (fun j : Fin (Fintype.card V + 1) => prev^[j.1] v) :=
      fun hinj => by have := Fintype.card_le_of_injective _ hinj; simp at this
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨j₁, j₂, heq, hjne⟩ := hnotinj
    wlog hlt : j₁.1 < j₂.1 generalizing j₁ j₂
    · exact this j₂ j₁ heq.symm hjne.symm (by omega)
    have hpath : ∀ d : ℕ, 1 ≤ d → Relation.TransGen G.Adj (prev^[j₁.1 + d] v) (prev^[j₁.1] v) := by
      intro d hd
      induction d with
      | zero => omega
      | succ d ih =>
        have hstep : G.Adj (prev^[j₁.1 + (d + 1)] v) (prev^[j₁.1 + d] v) := by
          rw [show j₁.1 + (d + 1) = (j₁.1 + d) + 1 by omega, Function.iterate_succ_apply']
          have hnd := hno (j₁.1 + d)
          exact (hprev_step _ (fun h => h.elim hnd.1 hnd.2)).1
        by_cases hd0 : d = 0
        · subst hd0; exact Relation.TransGen.single hstep
        · exact Relation.TransGen.head hstep (ih (by omega))
    have hcyc := hpath (j₂.1 - j₁.1) (by omega)
    rw [Nat.add_sub_of_le hlt.le, heq] at hcyc
    exact htc.1.1 _ hcyc
  let m₀ := Nat.find hhit
  have hm₀_spec : prev^[m₀] v = r ∨ IsReticulation G (prev^[m₀] v) := Nat.find_spec hhit
  have hm₀_min : ∀ j < m₀, ¬ (prev^[j] v = r ∨ IsReticulation G (prev^[j] v)) := fun j hj =>
    Nat.find_min hhit hj
  have hwalk : ∀ m, (∀ j < m, ¬ (prev^[j] v = r ∨ IsReticulation G (prev^[j] v))) →
      Relation.ReflTransGen (treeG G).Adj (prev^[m] v) v := by
    intro m
    induction m with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ m ih =>
      intro hne
      have hstep : (treeG G).Adj (prev^[m + 1] v) (prev^[m] v) := by
        rw [Function.iterate_succ_apply']
        exact hprev_step _ (hne m (Nat.lt_succ_self m))
      exact Relation.ReflTransGen.head hstep (ih fun j hj => hne j (Nat.lt_succ_of_lt hj))
  -- Step 2: Uniqueness by induction on `ReflTransGen (treeG G).Adj s₁ v`.
  have huniq : ∀ s₁ s₂ x : V,
      (s₁ = r ∨ IsReticulation G s₁) → (s₂ = r ∨ IsReticulation G s₂) →
      Relation.ReflTransGen (treeG G).Adj s₁ x →
      Relation.ReflTransGen (treeG G).Adj s₂ x → s₁ = s₂ := by
    intro s₁ s₂ x hs₁ hs₂ h1
    induction h1 with
    | refl =>
      intro h2
      rcases Relation.ReflTransGen.cases_tail h2 with rfl | ⟨u, _, hus⟩
      · rfl
      · rcases hs₁ with rfl | hret
        · have h0 := htc.1.2.2.1
          rw [inDegree_eq_card_filter] at h0
          have hpos : 0 < (Finset.univ.filter fun y => G.Adj y s₁).card :=
            Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hus.1⟩⟩
          omega
        · exact absurd hret hus.2
    | @tail y z hsy hyz ih =>
      intro h2
      rcases Relation.ReflTransGen.cases_tail h2 with rfl | ⟨u, hsu, huz⟩
      · rcases hs₂ with rfl | hret
        · have h0 := htc.1.2.2.1
          rw [inDegree_eq_card_filter] at h0
          have hpos : 0 < (Finset.univ.filter fun y => G.Adj y z).card :=
            Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz.1⟩⟩
          omega
        · exact absurd hret hyz.2
      · have hzr : z ≠ r := fun h => by
          have h0 := htc.1.2.2.1; rw [inDegree_eq_card_filter] at h0
          have hpos : 0 < (Finset.univ.filter fun w => G.Adj w r).card :=
            Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hyz.1⟩⟩
          omega
        have huy : u = y := (network_nonretic_unique_parent htc.1 hzr hyz.2).unique huz.1 hyz.1
        rw [huy] at hsu
        exact ih hsu
  exact ⟨prev^[m₀] v, ⟨hm₀_spec, hwalk m₀ hm₀_min⟩,
    fun s ⟨hs, hsv⟩ => huniq s (prev^[m₀] v) v hs hm₀_spec hsv (hwalk m₀ hm₀_min)⟩

private lemma isNormal_iff_no_retic_shortcut {V : Type*} [Finite V] {G : Digraph V} {r : V}
    (htc : IsTreeChild G r) :
    IsNormal G r ↔
      ∀ p u, G.Adj p u → IsReticulation G u →
        ∀ w, G.Adj p w → ¬ IsReticulation G w → ¬ Relation.TransGen G.Adj w u := by
  classical
  cases nonempty_fintype V
  constructor
  · intro hnorm p u hpu _ w hpw _ htrans
    exact hnorm.2 p u w hpu hpw htrans
  · intro h
    refine ⟨htc, fun u v w huv huw htrans => ?_⟩
    by_cases hvret : IsReticulation G v
    · by_cases hwret : IsReticulation G w
      · have hwv : w = v := (treeChild_parent_of_retic htc huv hvret).2.2.1 w huw hwret
        subst hwv
        exact htc.1.1 w htrans
      · exact h u v huv hvret w huw hwret htrans
    · -- Tree edge `(u, v)` can NEVER be a shortcut because `v` has unique parent `u`!
      have hvr : v ≠ r := fun hr => by
        have h0 := htc.1.2.2.1; rw [inDegree_eq_card_filter] at h0
        have hpos : 0 < (Finset.univ.filter fun y => G.Adj y r).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr ▸ huv⟩⟩
        omega
      cases htrans with
      | single hwv =>
        have hwu : w = u := (network_nonretic_unique_parent htc.1 hvr hvret).unique hwv huv
        subst hwu
        exact htc.1.1 w (Relation.TransGen.single huw)
      | tail hwx hxv =>
        have hxu := (network_nonretic_unique_parent htc.1 hvr hvret).unique hxv huv
        subst hxu
        exact htc.1.1 _ (Relation.TransGen.head huw hwx)

/-- Component root vertex of component `c : Fin (k + 1)` in `y : LabNet k n isNormal`. -/
private def compRootOf {k n : ℕ} {isNormal : Bool} (y : LabNet k n isNormal) :
    Fin (k + 1) → Fin n :=
  Fin.cases y.1.1.2 y.1.2

private lemma labNet_isTreeChild {k n : ℕ} {isNormal : Bool} (y : LabNet k n isNormal) :
    IsTreeChild y.1.1.1 y.1.1.2 := by
  have h := y.2.1
  cases isNormal with
  | false => exact h
  | true => exact h.1

private lemma compRootOf_inj {k n : ℕ} {isNormal : Bool} (y : LabNet k n isNormal) :
    Function.Injective (compRootOf y) := by
  intro c₁ c₂ h
  have htc := labNet_isTreeChild y
  have hr_notret : ¬ IsReticulation y.1.1.1 y.1.1.2 := fun hret => by
    have h0 := htc.1.2.2.1; unfold IsReticulation at hret; omega
  refine Fin.cases (fun h' => ?_) (fun i h' => ?_) c₁ h
  · refine Fin.cases (fun _ => rfl) (fun j h'' => ?_) c₂ h'
    dsimp [compRootOf] at h''
    exact absurd (h'' ▸ (y.2.2.2.2 (y.1.2 j)).mpr ⟨j, rfl⟩) hr_notret
  · refine Fin.cases (fun h'' => ?_) (fun j h'' => ?_) c₂ h'
    · dsimp [compRootOf] at h''
      exact absurd (h''.symm ▸ (y.2.2.2.2 (y.1.2 i)).mpr ⟨i, rfl⟩) hr_notret
    · dsimp [compRootOf] at h''
      exact congr_arg Fin.succ (y.2.2.2.1 h'')

private lemma compOf_exists {k n : ℕ} {isNormal : Bool} (y : LabNet k n isNormal) (v : Fin n) :
    ∃ c : Fin (k + 1), Relation.ReflTransGen (treeG y.1.1.1).Adj (compRootOf y c) v := by
  obtain ⟨s, ⟨hs, hsv⟩, _⟩ := treeChild_unique_compRoot (labNet_isTreeChild y) v
  rcases hs with rfl | hret
  · exact ⟨0, hsv⟩
  · obtain ⟨i, hi⟩ := (y.2.2.2.2 s).mp hret
    refine ⟨i.succ, ?_⟩
    dsimp [compRootOf]
    rwa [hi]

/-- Unique component index `c : Fin (k + 1)` whose root reaches `v` in `treeG y.1.1.1`. -/
private noncomputable def compOf {k n : ℕ} {isNormal : Bool} (y : LabNet k n isNormal)
    (v : Fin n) : Fin (k + 1) :=
  Classical.choose (compOf_exists y v)

private lemma compOf_spec {k n : ℕ} {isNormal : Bool} (y : LabNet k n isNormal) (v : Fin n) :
    Relation.ReflTransGen (treeG y.1.1.1).Adj (compRootOf y (compOf y v)) v :=
  Classical.choose_spec (compOf_exists y v)

private lemma compOf_eq_iff {k n : ℕ} {isNormal : Bool} (y : LabNet k n isNormal)
    (v : Fin n) (c : Fin (k + 1)) :
    compOf y v = c ↔ Relation.ReflTransGen (treeG y.1.1.1).Adj (compRootOf y c) v := by
  constructor
  · rintro rfl; exact compOf_spec y v
  · intro h
    have htc := labNet_isTreeChild y
    have hroot : ∀ c' : Fin (k + 1), compRootOf y c' = y.1.1.2 ∨
        IsReticulation y.1.1.1 (compRootOf y c') := fun c' =>
      Fin.cases (Or.inl rfl) (fun i => Or.inr ((y.2.2.2.2 _).mpr ⟨i, rfl⟩)) c'
    have heq := (treeChild_unique_compRoot htc v).unique
      ⟨hroot (compOf y v), compOf_spec y v⟩ ⟨hroot c, h⟩
    exact compRootOf_inj y heq

/-- The canonical `CompDAGData k` extracted from `y : LabNet k n isNormal`. -/
private noncomputable def compDAGOf {k n : ℕ} {isNormal : Bool} (y : LabNet k n isNormal) :
    CompDAGData k := fun i =>
  letI := Classical.decRel y.1.1.1.Adj
  let hret : IsReticulation y.1.1.1 (y.1.2 i) := (y.2.2.2.2 _).mpr ⟨i, rfl⟩
  let hcard : (Finset.univ.filter fun p : Fin n => y.1.1.1.Adj p (y.1.2 i)).card = 2 := by
    unfold IsReticulation at hret
    convert hret using 1; rw [inDegree_eq_card_filter]
  let hex := Finset.card_eq_two.mp hcard
  let p₁ := Classical.choose hex
  let p₂ := Classical.choose (Classical.choose_spec hex)
  (min (compOf y p₁) (compOf y p₂), max (compOf y p₁) (compOf y p₂))

private lemma compDAGOf_spec {k n : ℕ} {isNormal : Bool} (y : LabNet k n isNormal) (i : Fin k)
    {p₁ p₂ : Fin n} (hne : p₁ ≠ p₂) (hp1 : y.1.1.1.Adj p₁ (y.1.2 i))
    (hp2 : y.1.1.1.Adj p₂ (y.1.2 i)) :
    compDAGOf y i = (min (compOf y p₁) (compOf y p₂), max (compOf y p₁) (compOf y p₂)) := by
  classical
  have hret : IsReticulation y.1.1.1 (y.1.2 i) := (y.2.2.2.2 _).mpr ⟨i, rfl⟩
  have hcard : (Finset.univ.filter fun p : Fin n => y.1.1.1.Adj p (y.1.2 i)).card = 2 := by
    unfold IsReticulation at hret
    convert hret using 1; rw [inDegree_eq_card_filter]
  have hsub : ({p₁, p₂} : Finset (Fin n)) ⊆ Finset.univ.filter fun p => y.1.1.1.Adj p (y.1.2 i) :=
    by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
  have hset : Finset.univ.filter (fun p => y.1.1.1.Adj p (y.1.2 i)) = {p₁, p₂} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hne])).symm
  unfold compDAGOf
  dsimp only
  generalize_proofs _ hp
  set q₁ := Classical.choose hp
  set q₂ := Classical.choose (Classical.choose_spec hp)
  obtain ⟨hqne, hqset⟩ := Classical.choose_spec (Classical.choose_spec hp)
  have hpair : ({q₁, q₂} : Finset (Fin n)) = {p₁, p₂} := by
    convert hqset.symm.trans hset
  have hq1m : q₁ ∈ ({p₁, p₂} : Finset (Fin n)) := hpair ▸ Finset.mem_insert_self q₁ {q₂}
  have hq2m : q₂ ∈ ({p₁, p₂} : Finset (Fin n)) :=
    hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq1m hq2m
  change (min (compOf y q₁) (compOf y q₂), max (compOf y q₁) (compOf y q₂)) = _
  rcases hq1m with h1 | h1 <;> rcases hq2m with h2 | h2
  · exact absurd (h1.trans h2.symm) hqne
  · rw [h1, h2]
  · rw [h1, h2, min_comm, max_comm]
  · exact absurd (h1.trans h2.symm) hqne

private lemma compDAGOf_valid {k n : ℕ} {isNormal : Bool} (y : LabNet k n isNormal) :
    isValidCompDAG (compDAGOf y) = true := by
  classical
  rw [isValidCompDAG_iff]
  refine ⟨fun i => min_le_max, fun c hcyc => ?_⟩
  -- Every `dagEdge (compDAGOf y) a b = true` lifts to `TransGen y.1.1.1.Adj (compRootOf y a)
  -- (compRootOf y b)`.
  have hlift_edge : ∀ a b : Fin (k + 1), dagEdge (compDAGOf y) a b = true →
      Relation.TransGen y.1.1.1.Adj (compRootOf y a) (compRootOf y b) := by
    intro a b hab
    rcases b with ⟨v, hv⟩
    cases v with
    | zero => simp [dagEdge] at hab
    | succ i =>
      let idx : Fin k := ⟨i, Nat.lt_of_succ_lt_succ hv⟩
      have hret : IsReticulation y.1.1.1 (y.1.2 idx) := (y.2.2.2.2 _).mpr ⟨idx, rfl⟩
      have hcard : (Finset.univ.filter fun p : Fin n => y.1.1.1.Adj p (y.1.2 idx)).card = 2 := by
        unfold IsReticulation at hret
        convert hret using 1; rw [inDegree_eq_card_filter]
      obtain ⟨p₁, p₂, hne, hset⟩ := Finset.card_eq_two.mp hcard
      have hp1m : p₁ ∈ Finset.univ.filter (fun p => y.1.1.1.Adj p (y.1.2 idx)) :=
        hset.symm ▸ Finset.mem_insert_self p₁ {p₂}
      have hp2m : p₂ ∈ Finset.univ.filter (fun p => y.1.1.1.Adj p (y.1.2 idx)) :=
        hset.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂)
      have hp1 : y.1.1.1.Adj p₁ (y.1.2 idx) := (Finset.mem_filter.mp hp1m).2
      have hp2 : y.1.1.1.Adj p₂ (y.1.2 idx) := (Finset.mem_filter.mp hp2m).2
      have hdag := compDAGOf_spec y idx hne hp1 hp2
      simp only [dagEdge, decide_eq_true_eq] at hab
      change a = (compDAGOf y idx).1 ∨ a = (compDAGOf y idx).2 at hab
      rw [hdag] at hab
      have ha_eq : a = compOf y p₁ ∨ a = compOf y p₂ := by
        rcases le_total (compOf y p₁) (compOf y p₂) with hle | hle
        · simpa [min_eq_left hle, max_eq_right hle] using hab
        · simpa [min_eq_right hle, max_eq_left hle, or_comm] using hab
      have htree_to_G : ∀ x z, Relation.ReflTransGen (treeG y.1.1.1).Adj x z →
          Relation.ReflTransGen y.1.1.1.Adj x z := fun x z h => by
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ h' ih => exact ih.tail h'.1
      rcases ha_eq with rfl | rfl
      · exact Relation.TransGen.tail' (htree_to_G _ _ (compOf_spec y p₁)) hp1
      · exact Relation.TransGen.tail' (htree_to_G _ _ (compOf_spec y p₂)) hp2
  have hlift : ∀ a b, Relation.TransGen (fun u v => dagEdge (compDAGOf y) u v = true) a b →
      Relation.TransGen y.1.1.1.Adj (compRootOf y a) (compRootOf y b) := by
    intro a b h
    induction h with
    | single h1 => exact hlift_edge _ _ h1
    | tail _ h1 ih => exact ih.trans (hlift_edge _ _ h1)
  exact (labNet_isTreeChild y).1.1 (compRootOf y c) (hlift c c hcyc)

private def freeVertAux {k n : ℕ} {H : CompDAGData k} {isNormal : Bool}
    (x : CompDecomp (n := n) H isNormal) (a : Fin k × Bool) :
    (c : Fin (k + 1)) → a ∈ (outList H c).toFinset → Fin n :=
  Fin.cases (motive := fun c => a ∈ (outList H c).toFinset → Fin n)
    (fun h => (x.T0.φ ⟨a, h⟩).1)
    (fun j h => ((x.Trest j).φ ⟨a, h⟩).1)

/-- The free vertex in `Fin n` assigned to label `a : Fin k × Bool` by `x`. -/
private def freeVert {k n : ℕ} {H : CompDAGData k} {isNormal : Bool}
    (x : CompDecomp (n := n) H isNormal) (a : Fin k × Bool) : Fin n :=
  freeVertAux x a (if a.2 then (H a.1).2 else (H a.1).1) (by
    rw [List.mem_toFinset, mem_outList_iff]
    cases hb : a.2 <;> simp)

private lemma freeVert_eq_T0 {k n : ℕ} {H : CompDAGData k} {isNormal : Bool}
    (x : CompDecomp (n := n) H isNormal) (a : Fin k × Bool)
    (hc : (if a.2 then (H a.1).2 else (H a.1).1) = 0)
    (ha : a ∈ (outList H 0).toFinset) :
    freeVert x a = (x.T0.φ ⟨a, ha⟩).1 := by
  have hgen : ∀ (c : Fin (k + 1)) (h : a ∈ (outList H c).toFinset), c = 0 →
      freeVertAux x a c h = (x.T0.φ ⟨a, ha⟩).1 := by
    intro c h hc0; subst hc0; rfl
  exact hgen _ _ hc

private lemma freeVert_eq_Trest {k n : ℕ} {H : CompDAGData k} {isNormal : Bool}
    (x : CompDecomp (n := n) H isNormal) (a : Fin k × Bool) (j : Fin k)
    (hc : (if a.2 then (H a.1).2 else (H a.1).1) = j.succ)
    (ha : a ∈ (outList H j.succ).toFinset) :
    freeVert x a = ((x.Trest j).φ ⟨a, ha⟩).1 := by
  have hgen : ∀ (c : Fin (k + 1)) (h : a ∈ (outList H c).toFinset), c = j.succ →
      freeVertAux x a c h = ((x.Trest j).φ ⟨a, ha⟩).1 := by
    intro c h hcj; subst hcj; rfl
  exact hgen _ _ hc

private lemma freeVert_comp {k n : ℕ} {H : CompDAGData k} {isNormal : Bool}
    (x : CompDecomp (n := n) H isNormal) (a : Fin k × Bool) :
    x.comp (freeVert x a) = (if a.2 then (H a.1).2 else (H a.1).1) := by
  have hgen : ∀ (c : Fin (k + 1)) (h : a ∈ (outList H c).toFinset),
      x.comp (freeVertAux x a c h) = c :=
    Fin.cases (motive :=
      fun c => ∀ h : a ∈ (outList H c).toFinset, x.comp (freeVertAux x a c h) = c)
      (fun h => (x.T0.φ ⟨a, h⟩).2)
      (fun j h => ((x.Trest j).φ ⟨a, h⟩).2.1)
  exact hgen _ _

private lemma freeVert_ne_u {k n : ℕ} {H : CompDAGData k} {isNormal : Bool}
    (x : CompDecomp (n := n) H isNormal) (a : Fin k × Bool) (i : Fin k) :
    freeVert x a ≠ x.u i := by
  intro heq
  have hcomp := freeVert_comp x a
  rw [heq, x.hu i] at hcomp
  have ha : a ∈ (outList H i.succ).toFinset := by
    rw [List.mem_toFinset, mem_outList_iff]
    cases hb : a.2 <;>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hcomp ⊢ <;> exact hcomp.symm
  rw [freeVert_eq_Trest x a i hcomp.symm ha] at heq
  exact ((x.Trest i).φ ⟨a, ha⟩).2.2 heq

private lemma freeVert_inj {k n : ℕ} {H : CompDAGData k} {isNormal : Bool}
    (x : CompDecomp (n := n) H isNormal) : Function.Injective (freeVert x) := by
  intro a b h
  have hc : (if a.2 then (H a.1).2 else (H a.1).1) = (if b.2 then (H b.1).2 else (H b.1).1) := by
    rw [← freeVert_comp x a, ← freeVert_comp x b, h]
  refine Fin.cases (motive := fun c =>
      (if a.2 then (H a.1).2 else (H a.1).1) = c →
      (if b.2 then (H b.1).2 else (H b.1).1) = c → a = b)
    (fun hca hcb => by
      have ha : a ∈ (outList H 0).toFinset := by
        rw [List.mem_toFinset, mem_outList_iff]; cases hb : a.2 <;>
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hca ⊢ <;> exact hca
      have hb : b ∈ (outList H 0).toFinset := by
        rw [List.mem_toFinset, mem_outList_iff]; cases hb : b.2 <;>
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hcb ⊢ <;> exact hcb
      rw [freeVert_eq_T0 x a hca ha, freeVert_eq_T0 x b hcb hb] at h
      exact congr_arg Subtype.val (x.T0.φ_inj (Subtype.ext h)))
    (fun j hca hcb => by
      have ha : a ∈ (outList H j.succ).toFinset := by
        rw [List.mem_toFinset, mem_outList_iff]; cases hb : a.2 <;>
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hca ⊢ <;> exact hca
      have hb : b ∈ (outList H j.succ).toFinset := by
        rw [List.mem_toFinset, mem_outList_iff]; cases hb : b.2 <;>
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hcb ⊢ <;> exact hcb
      rw [freeVert_eq_Trest x a j hca ha, freeVert_eq_Trest x b j hcb hb] at h
      exact congr_arg Subtype.val ((x.Trest j).φ_inj (Subtype.ext h)))
    (if a.2 then (H a.1).2 else (H a.1).1) rfl hc.symm

private lemma dagEdge_succ_left {k : ℕ} (H : CompDAGData k) (i : Fin k) :
    dagEdge H (H i).1 i.succ = true := by
  simp [dagEdge, Fin.succ]

private lemma dagEdge_succ_right {k : ℕ} (H : CompDAGData k) (i : Fin k) :
    dagEdge H (H i).2 i.succ = true := by
  simp [dagEdge, Fin.succ]

/-- Assemble a `Digraph (Fin n)` from a component-tree decomposition `x : CompDecomp H isNormal`. -/
private def assembleDigraph {k n : ℕ} {H : CompDAGData k} {isNormal : Bool}
    (x : CompDecomp (n := n) H isNormal) : Digraph (Fin n) :=
  ⟨fun v w =>
    (∃ (hv : x.comp v = 0) (hw : x.comp w = 0), x.T0.G.Adj ⟨v, hv⟩ ⟨w, hw⟩) ∨
    (∃ (i : Fin k) (hv : x.comp v = i.succ ∧ v ≠ x.u i) (hw : x.comp w = i.succ ∧ w ≠ x.u i),
      (x.Trest i).G.Adj ⟨v, hv⟩ ⟨w, hw⟩) ∨
    (∃ i : Fin k, v = x.u i ∧ w = (x.Trest i).r.1) ∨
    (∃ i : Fin k, (v = freeVert x (i, false) ∨ v = freeVert x (i, true)) ∧ w = x.u i)⟩

private lemma assembleDigraph_adj_comp {k n : ℕ} {H : CompDAGData k} {isNormal : Bool}
    (x : CompDecomp (n := n) H isNormal) {v w : Fin n} (h : (assembleDigraph x).Adj v w) :
    x.comp v = x.comp w ∨ dagEdge H (x.comp v) (x.comp w) = true := by
  rcases h with ⟨hv, hw, _⟩ | ⟨i, hv, hw, _⟩ | ⟨i, rfl, rfl⟩ | ⟨i, hv, rfl⟩
  · left; exact hv.trans hw.symm
  · left; exact hv.1.trans hw.1.symm
  · left; exact (x.hu i).trans (x.Trest i).r.2.1.symm
  · right
    rw [x.hu i]
    rcases hv with rfl | rfl
    · rw [freeVert_comp]; exact dagEdge_succ_left H i
    · rw [freeVert_comp]; exact dagEdge_succ_right H i

private lemma assembleDigraph_acyclic {k n : ℕ} {H : CompDAGData k} (hH : isValidCompDAG H = true)
    {isNormal : Bool} (x : CompDecomp (n := n) H isNormal) :
    ∀ v : Fin n, ¬ Relation.TransGen (assembleDigraph x).Adj v v := by
  have hHacyc := ((isValidCompDAG_iff H).mp hH).2
  have hpath : ∀ v w : Fin n, Relation.TransGen (assembleDigraph x).Adj v w →
      Relation.TransGen (fun a b => dagEdge H a b = true) (x.comp v) (x.comp w) ∨
      (x.comp v = x.comp w ∧
        ((∃ (hv : x.comp v = 0) (hw : x.comp w = 0),
            Relation.TransGen x.T0.G.Adj ⟨v, hv⟩ ⟨w, hw⟩) ∨
         (∃ (i : Fin k), (v = x.u i ∧ x.comp w = i.succ ∧ w ≠ x.u i) ∨
            (∃ (hv : x.comp v = i.succ ∧ v ≠ x.u i) (hw : x.comp w = i.succ ∧ w ≠ x.u i),
              Relation.TransGen (x.Trest i).G.Adj ⟨v, hv⟩ ⟨w, hw⟩)))) := by
    intro v w h
    induction h with
    | single h1 =>
      rcases h1 with ⟨hv, hw, hadj⟩ | ⟨i, hv, hw, hadj⟩ | ⟨i, rfl, rfl⟩ | ⟨i, hv, rfl⟩
      · right; exact ⟨hv.trans hw.symm, Or.inl ⟨hv, hw, Relation.TransGen.single hadj⟩⟩
      · right; exact ⟨hv.1.trans hw.1.symm,
          Or.inr ⟨i, Or.inr ⟨hv, hw, Relation.TransGen.single hadj⟩⟩⟩
      · right; exact ⟨(x.hu i).trans (x.Trest i).r.2.1.symm,
          Or.inr ⟨i, Or.inl ⟨rfl, (x.Trest i).r.2⟩⟩⟩
      · left; rw [x.hu i]
        rcases hv with rfl | rfl
        · rw [freeVert_comp]; exact Relation.TransGen.single (dagEdge_succ_left H i)
        · rw [freeVert_comp]; exact Relation.TransGen.single (dagEdge_succ_right H i)
    | @tail p q hvp hpq ih =>
      rcases ih with hdag | ⟨hcvp, hsame⟩
      · rcases assembleDigraph_adj_comp x hpq with heq | hedge
        · left; rwa [← heq]
        · left; exact Relation.TransGen.tail hdag hedge
      · rcases hpq with ⟨hp, hq, hadj⟩ | ⟨i, hp, hq, hadj⟩ | ⟨i, rfl, rfl⟩ | ⟨i, hp, rfl⟩
        · right
          refine ⟨hcvp.trans (hp.trans hq.symm), Or.inl ⟨hcvp.trans hp, hq, ?_⟩⟩
          rcases hsame with ⟨hv0, _, ht0⟩ | ⟨j, hj⟩
          · exact Relation.TransGen.tail ht0 hadj
          · rcases hj with ⟨_, hpj, _⟩ | ⟨_, hpj, _⟩
            · exact absurd (hp.symm.trans hpj) (Fin.succ_ne_zero j).symm
            · exact absurd (hp.symm.trans hpj.1) (Fin.succ_ne_zero j).symm
        · right
          refine ⟨hcvp.trans (hp.1.trans hq.1.symm), Or.inr ⟨i, ?_⟩⟩
          rcases hsame with ⟨_, hp0, _⟩ | ⟨j, hj⟩
          · exact absurd (hp0.symm.trans hp.1) (Fin.succ_ne_zero i).symm
          · have hji : j = i := by
              rcases hj with ⟨_, hpj, _⟩ | ⟨_, hpj, _⟩
              · exact Fin.succ_injective _ (hpj.symm.trans hp.1)
              · exact Fin.succ_injective _ (hpj.1.symm.trans hp.1)
            subst hji
            rcases hj with ⟨rfl, _, _⟩ | ⟨hv, _, hti⟩
            · exact Or.inl ⟨rfl, hq⟩
            · exact Or.inr ⟨hv, hq, Relation.TransGen.tail hti hadj⟩
        · -- `p = x.u i`: impossible to reach `x.u i` staying inside component `i.succ`!
          rcases hsame with ⟨_, hp0, _⟩ | ⟨j, hj⟩
          · exact absurd (hp0.symm.trans (x.hu i)) (Fin.succ_ne_zero i).symm
          · have hji : j = i := by
              rcases hj with ⟨_, hpj, _⟩ | ⟨_, hpj, _⟩
              · exact Fin.succ_injective _ (hpj.symm.trans (x.hu i))
              · exact Fin.succ_injective _ (hpj.1.symm.trans (x.hu i))
            subst hji
            rcases hj with ⟨_, _, hne⟩ | ⟨_, ⟨_, hne⟩, _⟩
            · exact absurd rfl hne
            · exact absurd rfl hne
        · left
          rw [hcvp, x.hu i]
          rcases hp with rfl | rfl
          · rw [freeVert_comp]; exact Relation.TransGen.single (dagEdge_succ_left H i)
          · rw [freeVert_comp]; exact Relation.TransGen.single (dagEdge_succ_right H i)
  intro v hv
  rcases hpath v v hv with hdag | ⟨_, hsame⟩
  · exact hHacyc (x.comp v) hdag
  · rcases hsame with ⟨hv0, _, ht0⟩ | ⟨i, hi⟩
    · exact x.T0.isTree.1 ⟨v, hv0⟩ ht0
    · rcases hi with ⟨hvu, _, hne⟩ | ⟨hvi, _, hti⟩
      · exact hne hvu
      · exact (x.Trest i).isTree.1 ⟨v, hvi⟩ hti

/-- Assemble a `CompDecomp H isNormal` into a `LabNet k n isNormal`. -/
private lemma assemble_valid {k n : ℕ} (hk : 1 ≤ k) {H : CompDAGData k}
    (hH : isValidCompDAG H = true) {isNormal : Bool} (x : CompDecomp (n := n) H isNormal) :
    (if isNormal then IsNormal (assembleDigraph x) x.T0.r.1
      else IsTreeChild (assembleDigraph x) x.T0.r.1) ∧
    reticulationCount (assembleDigraph x) = k ∧
    Function.Injective x.u ∧
    ∀ v : Fin n, IsReticulation (assembleDigraph x) v ↔ ∃ i : Fin k, x.u i = v := by
  classical
  set G := assembleDigraph x
  have hu_inj : Function.Injective x.u := fun i j h => by
    have := congr_arg x.comp h; rw [x.hu i, x.hu j] at this; exact Fin.succ_injective _ this
  -- Exact `inDegree` characterization for every vertex `v : Fin n`.
  have hin_root : inDegree G x.T0.r.1 = 0 := by
    rw [inDegree_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    rcases hp with ⟨hp0, hr0, hadj⟩ | ⟨i, _, hri, _⟩ | ⟨i, _, hreq⟩ | ⟨i, _, hreq⟩
    · exact x.T0.isTree.2.1 ⟨p, hp0⟩ hadj
    · exact Fin.succ_ne_zero i (hri.1.symm.trans x.T0.r.2)
    · exact Fin.succ_ne_zero i ((x.Trest i).r.2.1.symm.trans (hreq.symm ▸ x.T0.r.2))
    · exact Fin.succ_ne_zero i ((x.hu i).symm.trans (hreq.symm ▸ x.T0.r.2))
  have hin_u : ∀ i : Fin k, inDegree G (x.u i) = 2 := by
    intro i
    rw [inDegree_eq_card_filter]
    have hne : freeVert x (i, false) ≠ freeVert x (i, true) := fun h => by
      have := freeVert_inj x h; simp at this
    have hset : Finset.univ.filter (fun p => G.Adj p (x.u i)) =
        {freeVert x (i, false), freeVert x (i, true)} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (⟨_, h0, _⟩ | ⟨j, _, hj, _⟩ | ⟨j, _, heq⟩ | ⟨j, hp, heq⟩)
        · exact absurd (h0.symm.trans (x.hu i)) (Fin.succ_ne_zero i).symm
        · have hij : j = i := Fin.succ_injective _ (hj.1.symm.trans (x.hu i))
          subst hij; exact absurd rfl hj.2
        · have hij : j = i :=
          Fin.succ_injective _ ((x.Trest j).r.2.1.symm.trans (heq.symm ▸ x.hu i))
          subst hij; exact absurd heq.symm (x.Trest j).r.2.2
        · have hij : j = i := hu_inj heq.symm; subst hij; exact hp
      · intro hp; exact Or.inr (Or.inr (Or.inr ⟨i, hp, rfl⟩))
    rw [hset, Finset.card_pair hne]
  have hin_other : ∀ v : Fin n, v ≠ x.T0.r.1 → (∀ i : Fin k, x.u i ≠ v) → inDegree G v = 1 := by
    intro v hvr hvu
    rw [inDegree_eq_card_filter]
    rcases hcv : x.comp v with ⟨c, hc⟩
    cases c with
    | zero =>
      have hne : (⟨v, hcv⟩ : {w : Fin n // x.comp w = 0}) ≠ x.T0.r := fun h =>
        hvr (congr_arg Subtype.val h)
      obtain ⟨p, hp, huniq⟩ := x.T0.isTree.2.2.1 ⟨v, hcv⟩ hne
      have hset : Finset.univ.filter (fun q => G.Adj q v) = {p.1} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro (⟨hq0, _, hadj⟩ | ⟨i, _, hi, _⟩ | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩)
          · exact congr_arg Subtype.val (huniq ⟨q, hq0⟩ hadj)
          · exact absurd (hi.1.symm.trans hcv) (Fin.succ_ne_zero i)
          · exact absurd ((x.Trest i).r.2.1.symm.trans hcv) (Fin.succ_ne_zero i)
          · exact absurd (hvu i rfl) id
        · rintro rfl; exact Or.inl ⟨p.2, hcv, hp⟩
      rw [hset, Finset.card_singleton]
    | succ j =>
      let idx : Fin k := ⟨j, Nat.lt_of_succ_lt_succ hc⟩
      have hv_ne : v ≠ x.u idx := (hvu idx).symm
      by_cases hvr' : v = (x.Trest idx).r.1
      · have hset : Finset.univ.filter (fun q => G.Adj q v) = {x.u idx} := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro (⟨_, hv0, _⟩ | ⟨i, hq, hv', hadj⟩ | ⟨i, rfl, heq⟩ | ⟨i, _, rfl⟩)
            · exact absurd (hv0.symm.trans hcv) (Fin.succ_ne_zero idx).symm
            · have hi : i = idx := Fin.succ_injective _ (hv'.1.symm.trans hcv)
              subst i
              have hv_eq : (⟨v, hv'⟩ : {w : Fin n // x.comp w = idx.succ ∧
                w ≠ x.u idx}) = (x.Trest idx).r :=
                Subtype.ext hvr'
              exact False.elim ((x.Trest idx).isTree.2.1 ⟨q, hq⟩ (hv_eq ▸ hadj))
            · have hi : i = idx := Fin.succ_injective _ ((x.Trest i).r.2.1.symm.trans (heq ▸ hcv))
              subst hi; rfl
            · exact absurd (hvu i rfl) id
          · rintro rfl; exact Or.inr (Or.inr (Or.inl ⟨idx, rfl, hvr'⟩))
        rw [hset, Finset.card_singleton]
      · have hne : (⟨v, hcv, hv_ne⟩ : {w : Fin n // x.comp w = idx.succ ∧ w ≠ x.u idx}) ≠
            (x.Trest idx).r := fun h => hvr' (congr_arg Subtype.val h)
        obtain ⟨p, hp, huniq⟩ := (x.Trest idx).isTree.2.2.1 ⟨v, hcv, hv_ne⟩ hne
        have hset : Finset.univ.filter (fun q => G.Adj q v) = {p.1} := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro (⟨_, hv0, _⟩ | ⟨i, hq, hv', hadj⟩ | ⟨i, _, heq⟩ | ⟨i, _, rfl⟩)
            · exact absurd (hv0.symm.trans hcv) (Fin.succ_ne_zero idx).symm
            · have hi : i = idx := Fin.succ_injective _ (hv'.1.symm.trans hcv)
              subst hi; exact congr_arg Subtype.val (huniq ⟨q, hq⟩ hadj)
            · have hi : i = idx := Fin.succ_injective _ ((x.Trest i).r.2.1.symm.trans (heq ▸ hcv))
              subst hi; exact absurd heq hvr'
            · exact absurd (hvu i rfl) id
          · rintro rfl; exact Or.inr (Or.inl ⟨idx, p.2, ⟨hcv, hv_ne⟩, hp⟩)
        rw [hset, Finset.card_singleton]
  have hret_iff : ∀ v : Fin n, IsReticulation G v ↔ ∃ i : Fin k, x.u i = v := by
    intro v
    constructor
    · intro hret
      by_contra hno
      push Not at hno
      by_cases hvr : v = x.T0.r.1
      · rw [hvr] at hret; unfold IsReticulation at hret; omega
      · have := hin_other v hvr hno; unfold IsReticulation at hret; omega
    · rintro ⟨i, rfl⟩; exact hin_u i
  have hret_count : reticulationCount G = k := by
    unfold reticulationCount
    have heqv : {v : Fin n // IsReticulation G v} ≃ Fin k :=
      (Equiv.ofBijective (fun i : Fin k => (⟨x.u i, (hret_iff _).mpr ⟨i, rfl⟩⟩ :
          {v : Fin n // IsReticulation G v}))
        ⟨fun i j h => hu_inj (congr_arg Subtype.val h),
         fun ⟨v, hv⟩ => let ⟨i, hi⟩ := (hret_iff v).mp hv; ⟨i, Subtype.ext hi⟩⟩).symm
    rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_fin]
  -- Exact `outDegree` and tree-child property!
  have hout_u : ∀ i : Fin k, outDegree G (x.u i) = 1 := by
    intro i
    rw [outDegree_eq_card_filter]
    have hset : Finset.univ.filter (fun w => G.Adj (x.u i) w) = {(x.Trest i).r.1} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro (⟨h0, _, _⟩ | ⟨j, hj, _, _⟩ | ⟨j, heq, rfl⟩ | ⟨j, hfv, _⟩)
        · exact absurd (h0.symm.trans (x.hu i)) (Fin.succ_ne_zero i).symm
        · have hij : j = i := Fin.succ_injective _ (hj.1.symm.trans (x.hu i))
          subst hij; exact absurd rfl hj.2
        · have hij : j = i := hu_inj heq.symm; subst hij; rfl
        · rcases hfv with h1 | h1
          · exact absurd h1.symm (freeVert_ne_u x (j, false) i)
          · exact absurd h1.symm (freeVert_ne_u x (j, true) i)
      · rintro rfl; exact Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩))
    rw [hset, Finset.card_singleton]
  -- For any non-reticulation `v`, its tree-children in `G` are its children in `T_c`, and it has
  -- a reticulation child iff `v = freeVert x a` for some unique `a`.
  have hout_nonret : ∀ v : Fin n, (∀ i : Fin k, x.u i ≠ v) →
      (outDegree G v = 0 ∨ outDegree G v = 2) ∧
      (outDegree G v ≠ 0 → ∃ w : Fin n, G.Adj v w ∧ ¬ IsReticulation G w) := by
    intro v hvu
    -- Count tree children and reticulation children separately.
    let treeC := Finset.univ.filter fun w : Fin n => G.Adj v w ∧ ¬ IsReticulation G w
    let retC := Finset.univ.filter fun w : Fin n => G.Adj v w ∧ IsReticulation G w
    have hsum_deg : outDegree G v = treeC.card + retC.card := by
      rw [outDegree_eq_card_filter, ← Finset.card_union_of_disjoint]
      · congr 1; ext w; simp only [treeC, retC, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        by_cases h : IsReticulation G w <;> simp [h]
      · rw [Finset.disjoint_filter]; intro w _ h1 h2; exact h1.2 h2.2
    -- Tree children biject with children in `T_c`.
    have htree_eq0 : ∀ hcv : x.comp v = 0, treeC.card = outDegree x.T0.G ⟨v, hcv⟩ := by
      intro hcv
      rw [outDegree_eq_card_filter]
      refine Finset.card_bij (fun w hw => ⟨w, ?_⟩) ?_ (fun _ _ _ _ h => congr_arg Subtype.val h) ?_
      · have hadj := (Finset.mem_filter.mp hw).2.1
        have hnr := (Finset.mem_filter.mp hw).2.2
        rcases hadj with ⟨_, hw0, _⟩ | ⟨i, hv', _, _⟩ | ⟨i, heq, _⟩ | ⟨i, _, rfl⟩
        · exact hw0
        · exact absurd (hv'.1.symm.trans hcv) (Fin.succ_ne_zero i)
        · exact absurd heq.symm (hvu i)
        · exact absurd ((hret_iff _).mpr ⟨i, rfl⟩) hnr
      · intro w hw
        have hadj := (Finset.mem_filter.mp hw).2.1
        have hnr := (Finset.mem_filter.mp hw).2.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hadj with ⟨_, _, h1⟩ | ⟨i, hv', _, _⟩ | ⟨i, heq, _⟩ | ⟨i, _, rfl⟩
        · exact h1
        · exact absurd (hv'.1.symm.trans hcv) (Fin.succ_ne_zero i)
        · exact absurd heq.symm (hvu i)
        · exact absurd ((hret_iff _).mpr ⟨i, rfl⟩) hnr
      · intro w hw
        have hadj := (Finset.mem_filter.mp hw).2
        have hnr : ¬ IsReticulation G w.1 := fun h => by
          obtain ⟨i, hi⟩ := (hret_iff w.1).mp h
          exact Fin.succ_ne_zero i ((x.hu i).symm.trans (hi ▸ w.2))
        exact ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hcv, w.2, hadj⟩, hnr⟩, rfl⟩
    have htree_eq_succ : ∀ (idx : Fin k) (hcv : x.comp v = idx.succ),
        treeC.card = outDegree (x.Trest idx).G ⟨v, hcv, (hvu idx).symm⟩ := by
      intro idx hcv
      rw [outDegree_eq_card_filter]
      refine Finset.card_bij (fun w hw => ⟨w, ?_⟩) ?_ (fun _ _ _ _ h => congr_arg Subtype.val h) ?_
      · have hadj := (Finset.mem_filter.mp hw).2.1
        have hnr := (Finset.mem_filter.mp hw).2.2
        rcases hadj with ⟨hv0, _, _⟩ | ⟨i, hv', hw', _⟩ | ⟨i, heq, _⟩ | ⟨i, _, rfl⟩
        · exact absurd (hv0.symm.trans hcv) (Fin.succ_ne_zero idx).symm
        · have hi : i = idx := Fin.succ_injective _ (hv'.1.symm.trans hcv)
          subst hi; exact hw'
        · exact absurd heq.symm (hvu i)
        · exact absurd ((hret_iff _).mpr ⟨i, rfl⟩) hnr
      · intro w hw
        have hadj := (Finset.mem_filter.mp hw).2.1
        have hnr := (Finset.mem_filter.mp hw).2.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hadj with ⟨hv0, _, _⟩ | ⟨i, hv', _, h1⟩ | ⟨i, heq, _⟩ | ⟨i, _, rfl⟩
        · exact absurd (hv0.symm.trans hcv) (Fin.succ_ne_zero idx).symm
        · have hi : i = idx := Fin.succ_injective _ (hv'.1.symm.trans hcv)
          subst hi; exact h1
        · exact absurd heq.symm (hvu i)
        · exact absurd ((hret_iff _).mpr ⟨i, rfl⟩) hnr
      · intro w hw
        have hadj := (Finset.mem_filter.mp hw).2
        have hnr : ¬ IsReticulation G w.1 := fun h => by
          obtain ⟨i, hi⟩ := (hret_iff w.1).mp h
          have hji : i = idx := Fin.succ_injective _ ((x.hu i).symm.trans (hi ▸ w.2.1))
          subst hji; exact w.2.2 hi.symm
        exact ⟨w.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨idx, ⟨hcv, (hvu idx).symm⟩, w.2, hadj⟩), hnr⟩, rfl⟩
    -- Reticulation children: `1` if `∃ a, freeVert x a = v`, `0` otherwise.
    by_cases hfv : ∃ a : Fin k × Bool, freeVert x a = v
    · obtain ⟨a, ha⟩ := hfv
      have hret1 : retC.card = 1 := by
        have hset : retC = {x.u a.1} := by
          ext w
          simp only [retC, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hadj, hret⟩
            obtain ⟨j, rfl⟩ := (hret_iff w).mp hret
            rcases hadj with ⟨_, h0, _⟩ | ⟨i, _, hi, _⟩ | ⟨i, heq, _⟩ | ⟨i, hfv', heq⟩
            · exact absurd (h0.symm.trans (x.hu j)) (Fin.succ_ne_zero j).symm
            · have hij : i = j := Fin.succ_injective _ (hi.1.symm.trans (x.hu j))
              subst hij; exact absurd rfl hi.2
            · exact absurd heq.symm (hvu i)
            · have hij : i = j := hu_inj heq.symm; subst hij
              rcases hfv' with h1 | h1
              · have := freeVert_inj x (ha.trans h1); rw [this]
              · have := freeVert_inj x (ha.trans h1); rw [this]
          · rintro rfl
            refine ⟨Or.inr (Or.inr (Or.inr ⟨a.1, ?_, rfl⟩)), (hret_iff _).mpr ⟨a.1, rfl⟩⟩
            rcases a with ⟨a1, a2⟩
            cases a2
            · left; exact ha.symm
            · right; exact ha.symm
        rw [hset, Finset.card_singleton]
      have htree1 : treeC.card = 1 := by
        have hcv : x.comp v = (if a.2 then (H a.1).2 else (H a.1).1) := ha ▸ freeVert_comp x a
        refine Fin.cases (motive := fun c => (if a.2 then (H a.1).2 else (H a.1).1) = c →
            x.comp v = c → treeC.card = 1)
          (fun hc hcv0 => by
            rw [htree_eq0 hcv0]
            have ha_mem : a ∈ (outList H 0).toFinset := by
              rw [List.mem_toFinset, mem_outList_iff]
              cases hb : a.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hc ⊢ <;> exact hc
            have hφ : x.T0.φ ⟨a, ha_mem⟩ = ⟨v, hcv0⟩ :=
              Subtype.ext ((freeVert_eq_T0 x a hc ha_mem).symm.trans ha)
            rw [← hφ]; exact x.T0.out_free _)
          (fun idx hc hcvj => by
            rw [htree_eq_succ idx hcvj]
            have ha_mem : a ∈ (outList H idx.succ).toFinset := by
              rw [List.mem_toFinset, mem_outList_iff]
              cases hb : a.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hc ⊢ <;> exact hc
            have hφ : (x.Trest idx).φ ⟨a, ha_mem⟩ = ⟨v, hcvj, (hvu idx).symm⟩ :=
              Subtype.ext ((freeVert_eq_Trest x a idx hc ha_mem).symm.trans ha)
            rw [← hφ]; exact (x.Trest idx).out_free _)
          (if a.2 then (H a.1).2 else (H a.1).1) rfl hcv
      refine ⟨Or.inr (by omega), fun _ => ?_⟩
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < treeC.card)
      exact ⟨w, (Finset.mem_filter.mp hw).2⟩
    · push Not at hfv
      have hret0 : retC.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _ ⟨hadj, hret⟩
        obtain ⟨j, rfl⟩ := (hret_iff w).mp hret
        rcases hadj with ⟨_, h0, _⟩ | ⟨i, _, hi, _⟩ | ⟨i, heq, _⟩ | ⟨i, hfv', _⟩
        · exact absurd (h0.symm.trans (x.hu j)) (Fin.succ_ne_zero j).symm
        · have hij : i = j := Fin.succ_injective _ (hi.1.symm.trans (x.hu j))
          subst hij; exact absurd rfl hi.2
        · exact absurd heq.symm (hvu i)
        · rcases hfv' with h1 | h1
          · exact hfv (i, false) h1.symm
          · exact hfv (i, true) h1.symm
      have htree02 : treeC.card = 0 ∨ treeC.card = 2 := by
        refine Fin.cases (motive := fun c => x.comp v = c → treeC.card = 0 ∨ treeC.card = 2)
          (fun hcv0 => by
            rw [htree_eq0 hcv0]
            refine x.T0.out_other ⟨v, hcv0⟩ fun a ha => ?_
            have hca : (if a.1.2 then (H a.1.1).2 else (H a.1.1).1) = 0 := by
              have := (mem_outList_iff H 0 a.1).mp (List.mem_toFinset.mp a.2)
              cases hb : a.1.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;>
                exact this
            exact hfv a.1 ((freeVert_eq_T0 x a.1 hca a.2).trans (congr_arg Subtype.val ha)))
          (fun idx hcvj => by
            rw [htree_eq_succ idx hcvj]
            refine (x.Trest idx).out_other ⟨v, hcvj, (hvu idx).symm⟩ fun a ha => ?_
            have hca : (if a.1.2 then (H a.1.1).2 else (H a.1.1).1) = idx.succ := by
              have := (mem_outList_iff H idx.succ a.1).mp (List.mem_toFinset.mp a.2)
              cases hb : a.1.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;>
                exact this
            exact hfv a.1 ((freeVert_eq_Trest x a.1 idx hca a.2).trans (congr_arg Subtype.val ha)))
          (x.comp v) rfl
      refine ⟨by omega, fun hpos => ?_⟩
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < treeC.card)
      exact ⟨w, (Finset.mem_filter.mp hw).2⟩
  -- Reachability from `x.T0.r.1` in `G`!
  have hreach_G : ∀ v : Fin n, Relation.ReflTransGen G.Adj x.T0.r.1 v := by
    -- First show every component root `c` is reachable from `0` in `dagEdge H`, hence in `G`!
    have hcomp_root : ∀ c : Fin (k + 1),
        Relation.ReflTransGen (fun a b => dagEdge H a b = true) 0 c := by
      let prev : Fin (k + 1) → Fin (k + 1) := fun c =>
        match c with
        | ⟨0, _⟩ => 0
        | ⟨i + 1, hi⟩ => (H ⟨i, Nat.lt_of_succ_lt_succ hi⟩).1
      have hpe : ∀ c : Fin (k + 1), c ≠ 0 → dagEdge H (prev c) c = true := by
        intro c hc; rcases c with ⟨v, hv⟩; cases v with
        | zero => exact absurd rfl hc | succ i => simp [prev, dagEdge]
      intro c
      have hhit : ∃ m : ℕ, prev^[m] c = 0 := by
        by_contra hno; push Not at hno
        have hnotinj : ¬ Function.Injective (fun j : Fin (k + 2) => prev^[j.1] c) := fun hinj => by
          have := Fintype.card_le_of_injective _ hinj; simp at this
        rw [Function.Injective] at hnotinj; push Not at hnotinj
        obtain ⟨j₁, j₂, heq, hjne⟩ := hnotinj
        wlog hlt : j₁.1 < j₂.1 generalizing j₁ j₂
        · exact this j₂ j₁ heq.symm hjne.symm (by omega)
        have hp : ∀ d : ℕ, 1 ≤ d →
            Relation.TransGen (fun a b =>
              dagEdge H a b = true) (prev^[j₁.1 + d] c) (prev^[j₁.1] c) := by
          intro d hd; induction d with
          | zero => omega
          | succ d ih =>
            have hs : dagEdge H (prev^[j₁.1 + (d + 1)] c) (prev^[j₁.1 + d] c) = true := by
              rw [show j₁.1 + (d + 1) = (j₁.1 + d) + 1 by omega, Function.iterate_succ_apply']
              exact hpe _ (hno (j₁.1 + d))
            by_cases hd0 : d = 0
            · subst hd0; exact Relation.TransGen.single hs
            · exact Relation.TransGen.head hs (ih (by omega))
        have hcyc := hp (j₂.1 - j₁.1) (by omega)
        rw [Nat.add_sub_of_le hlt.le, heq] at hcyc
        exact ((isValidCompDAG_iff H).mp hH).2 _ hcyc
      let m₀ := Nat.find hhit
      have hwalk : ∀ m, (∀ j < m, prev^[j] c ≠ 0) →
          Relation.ReflTransGen (fun a b => dagEdge H a b = true) (prev^[m] c) c := by
        intro m; induction m with
        | zero => intro _; exact Relation.ReflTransGen.refl
        | succ m ih =>
          intro hne
          rw [Function.iterate_succ_apply']
          exact Relation.ReflTransGen.head (hpe _ (hne m (Nat.lt_succ_self m)))
            (ih fun j hj => hne j (Nat.lt_succ_of_lt hj))
      rw [← Nat.find_spec hhit]
      exact hwalk m₀ (fun j hj => Nat.find_min hhit hj)
    have hT0_lift : ∀ a b : {w : Fin n // x.comp w = 0},
        Relation.ReflTransGen x.T0.G.Adj a b → Relation.ReflTransGen G.Adj a.1 b.1 := by
      intro a b h; induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail p q _ h1 ih => exact Relation.ReflTransGen.tail ih (Or.inl ⟨p.2, q.2, h1⟩)
    have hTi_lift : ∀ (i : Fin k) (a b : {w : Fin n // x.comp w = i.succ ∧ w ≠ x.u i}),
        Relation.ReflTransGen (x.Trest i).G.Adj a b → Relation.ReflTransGen G.Adj a.1 b.1 := by
      intro i a b h; induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail p q _ h1 ih => exact Relation.ReflTransGen.tail ih (Or.inr (Or.inl ⟨i, p.2, q.2, h1⟩))
    let rootV : Fin (k + 1) → Fin n := Fin.cases x.T0.r.1 x.u
    have hroot_reach : ∀ c : Fin (k + 1), Relation.ReflTransGen G.Adj x.T0.r.1 (rootV c) := by
      intro c
      have hr := hcomp_root c
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b _ hab ih =>
        rcases b with ⟨bv, hbv⟩
        cases bv with
        | zero => simp [dagEdge] at hab
        | succ i =>
          let idx : Fin k := ⟨i, Nat.lt_of_succ_lt_succ hbv⟩
          simp only [dagEdge, decide_eq_true_eq] at hab
          have hex_fv : ∃ f : Bool, x.comp (freeVert x (idx, f)) = a := by
            rcases hab with h1 | h2
            · exact ⟨false, by rw [freeVert_comp]; exact h1.symm⟩
            · exact ⟨true, by rw [freeVert_comp]; exact h2.symm⟩
          obtain ⟨f, hf⟩ := hex_fv
          have hfv_to_u : G.Adj (freeVert x (idx, f)) (x.u idx) :=
            Or.inr (Or.inr (Or.inr ⟨idx, by cases f <;> simp, rfl⟩))
          have hroot_to_fv : Relation.ReflTransGen G.Adj (rootV a) (freeVert x (idx, f)) := by
            rcases a with ⟨av, hav⟩
            cases av with
            | zero => exact hT0_lift x.T0.r ⟨freeVert x (idx, f), hf⟩ (x.T0.isTree.2.2.2 _)
            | succ j =>
              let jdx : Fin k := ⟨j, Nat.lt_of_succ_lt_succ hav⟩
              exact Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inl ⟨jdx, rfl, rfl⟩)))
                (hTi_lift jdx (x.Trest jdx).r ⟨freeVert x (idx, f), hf, freeVert_ne_u x _ jdx⟩
                  ((x.Trest jdx).isTree.2.2.2 _))
          exact (ih.trans hroot_to_fv).tail hfv_to_u
    intro v
    rcases hcv : x.comp v with ⟨cv, hcv_lt⟩
    cases cv with
    | zero => exact hT0_lift x.T0.r ⟨v, hcv⟩ (x.T0.isTree.2.2.2 _)
    | succ i =>
      let idx : Fin k := ⟨i, Nat.lt_of_succ_lt_succ hcv_lt⟩
      by_cases hvu : v = x.u idx
      · subst hvu; exact hroot_reach idx.succ
      · exact (hroot_reach idx.succ).trans
          (Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inl ⟨idx, rfl, rfl⟩)))
            (hTi_lift idx (x.Trest idx).r ⟨v, hcv, hvu⟩ ((x.Trest idx).isTree.2.2.2 _)))
  have hnet : IsNetwork G x.T0.r.1 := by
    refine ⟨assembleDigraph_acyclic hH x, hreach_G, hin_root, ?_, fun v hvr => ?_⟩
    · have hr_out := (hout_nonret x.T0.r.1 fun i h =>
        Fin.succ_ne_zero i ((x.hu i).symm.trans (h ▸ x.T0.r.2))).1
      have hr_pos : outDegree G x.T0.r.1 ≠ 0 := by
        obtain ⟨i, hi⟩ := validCompDAG_out_zero_nonempty hk hH
        have ha0 : ∃ a : Fin k × Bool, a ∈ (outList H 0).toFinset ∧
            (if a.2 then (H a.1).2 else (H a.1).1) = 0 := by
          rcases hi with h1 | h2
          · exact ⟨(i, false), List.mem_toFinset.mpr ((mem_outList_iff H 0 (i, false)).mpr h1), h1⟩
          · exact ⟨(i, true), List.mem_toFinset.mpr ((mem_outList_iff H 0 (i, true)).mpr h2), h2⟩
        obtain ⟨a, ha_mem, ha_c⟩ := ha0
        rw [outDegree_eq_card_filter]
        by_cases hrfv : x.T0.φ ⟨a, ha_mem⟩ = x.T0.r
        · have hadj : G.Adj x.T0.r.1 (x.u a.1) := by
            have hfv : freeVert x a = x.T0.r.1 :=
              (freeVert_eq_T0 x a ha_c ha_mem).trans (congr_arg Subtype.val hrfv)
            rcases a with ⟨a1, a2⟩
            cases a2
            · exact Or.inr (Or.inr (Or.inr ⟨a1, Or.inl hfv.symm, rfl⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨a1, Or.inr hfv.symm, rfl⟩))
          exact (Finset.card_pos.mpr ⟨x.u a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩).ne'
        · rcases Relation.ReflTransGen.cases_head (x.T0.isTree.2.2.2 (x.T0.φ ⟨a, ha_mem⟩)) with
            heq | ⟨w, hrw, _⟩
          · exact absurd heq.symm hrfv
          · exact (Finset.card_pos.mpr ⟨w.1, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Or.inl ⟨x.T0.r.2, w.2, hrw⟩⟩⟩).ne'
      omega
    · by_cases hu : ∃ i : Fin k, x.u i = v
      · obtain ⟨i, rfl⟩ := hu; exact Or.inr ⟨hin_u i, hout_u i⟩
      · push Not at hu
        exact Or.inl ⟨hin_other v hvr hu, (hout_nonret v hu).1⟩
  have htc : IsTreeChild G x.T0.r.1 := by
    refine ⟨hnet, fun v hpos => ?_⟩
    by_cases hu : ∃ i : Fin k, x.u i = v
    · obtain ⟨i, rfl⟩ := hu
      refine ⟨(x.Trest i).r.1, Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩)), fun hret => ?_⟩
      obtain ⟨j, hj⟩ := (hret_iff _).mp hret
      have hij : j = i := Fin.succ_injective _ ((x.hu j).symm.trans (hj ▸ (x.Trest i).r.2.1))
      subst j; exact (x.Trest i).r.2.2 hj.symm
    · push Not at hu
      exact (hout_nonret v hu).2 hpos
  refine ⟨?_, hret_count, hu_inj, hret_iff⟩
  by_cases hisN : isNormal = true
  · simp only [hisN]
    rw [isNormal_iff_no_retic_shortcut htc]
    intro p u hpu hret w hpw hwnr htrans
    obtain ⟨i, rfl⟩ := (hret_iff u).mp hret
    -- `p` must be `freeVert x (i, f)` for some `f : Bool`, and `w` is in the SAME component `c =
    -- x.comp p`!
    have hpu_fv : p = freeVert x (i, false) ∨ p = freeVert x (i, true) := by
      rcases hpu with ⟨_, h0, _⟩ | ⟨j, _, hj, _⟩ | ⟨j, _, heq⟩ | ⟨j, hfv, heq⟩
      · exact absurd (h0.symm.trans (x.hu i)) (Fin.succ_ne_zero i).symm
      · have hij : j = i := Fin.succ_injective _ (hj.1.symm.trans (x.hu i))
        subst hij; exact absurd rfl hj.2
      · have hij : j = i := Fin.succ_injective _ ((x.Trest j).r.2.1.symm.trans (heq.symm ▸ x.hu i))
        subst hij; exact absurd heq.symm (x.Trest j).r.2.2
      · have hij : j = i := hu_inj heq.symm; subst hij; exact hfv
    obtain ⟨f, hpf⟩ : ∃ f : Bool, p = freeVert x (i, f) := by
      rcases hpu_fv with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    -- Follow `w →+ x.u i` to the FIRST reticulation edge `(q, x.u j)`!
    -- Show by induction on `htrans : TransGen G.Adj w (x.u i)` that there exists `b : Fin k × Bool`
    -- with `x.comp (freeVert x b) = x.comp p`, `TransGen T_c.G.Adj p (freeVert x b)`, and
    -- `dagReach H b.1.succ i.succ = true`!
    have hG_comp_reach : ∀ a b : Fin n, Relation.ReflTransGen G.Adj a b →
        dagReach H (x.comp a) (x.comp b) = true := by
      intro a b h
      rw [dagReach_iff]
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail y z _ hyz ih =>
        rcases assembleDigraph_adj_comp x hyz with heq | hedge
        · rwa [← heq]
        · exact Relation.ReflTransGen.tail ih hedge
    -- Extract the first reticulation hit from `w` along `htrans`:
    have hfirst : ∀ y z : Fin n, Relation.TransGen G.Adj y z →
        ¬ IsReticulation G y → IsReticulation G z →
        ∃ (q : Fin n) (b : Fin k × Bool),
          Relation.ReflTransGen (treeG G).Adj y q ∧ q = freeVert x b ∧
          Relation.ReflTransGen G.Adj (x.u b.1) z := by
      intro y z h
      induction h using Relation.TransGen.head_induction_on with
      | @single y hyz =>
        intro hynr hzret
        obtain ⟨j, rfl⟩ := (hret_iff z).mp hzret
        have hyfv : y = freeVert x (j, false) ∨ y = freeVert x (j, true) := by
          rcases hyz with ⟨_, h0, _⟩ | ⟨l, _, hl, _⟩ | ⟨l, _, heq⟩ | ⟨l, hfv, heq⟩
          · exact absurd (h0.symm.trans (x.hu j)) (Fin.succ_ne_zero j).symm
          · have hlj : l = j := Fin.succ_injective _ (hl.1.symm.trans (x.hu j))
            subst hlj; exact absurd rfl hl.2
          · have hlj : l = j :=
            Fin.succ_injective _ ((x.Trest l).r.2.1.symm.trans (heq.symm ▸ x.hu j))
            subst hlj; exact absurd heq.symm (x.Trest l).r.2.2
          · have hlj : l = j := hu_inj heq.symm; subst hlj; exact hfv
        rcases hyfv with h1 | h1
        · exact ⟨y, (j, false), Relation.ReflTransGen.refl, h1, Relation.ReflTransGen.refl⟩
        · exact ⟨y, (j, true), Relation.ReflTransGen.refl, h1, Relation.ReflTransGen.refl⟩
      | @head y mid hy_mid hmid_z ih =>
        intro hynr hzret
        by_cases hmid_ret : IsReticulation G mid
        · obtain ⟨j, rfl⟩ := (hret_iff mid).mp hmid_ret
          have hyfv : y = freeVert x (j, false) ∨ y = freeVert x (j, true) := by
            rcases hy_mid with ⟨_, h0, _⟩ | ⟨l, _, hl, _⟩ | ⟨l, _, heq⟩ | ⟨l, hfv, heq⟩
            · exact absurd (h0.symm.trans (x.hu j)) (Fin.succ_ne_zero j).symm
            · have hlj : l = j := Fin.succ_injective _ (hl.1.symm.trans (x.hu j))
              subst hlj; exact absurd rfl hl.2
            · have hlj : l = j :=
              Fin.succ_injective _ ((x.Trest l).r.2.1.symm.trans (heq.symm ▸ x.hu j))
              subst hlj; exact absurd heq.symm (x.Trest l).r.2.2
            · have hlj : l = j := hu_inj heq.symm; subst hlj; exact hfv
          rcases hyfv with h1 | h1
          · exact ⟨y, (j, false), Relation.ReflTransGen.refl, h1, hmid_z.to_reflTransGen⟩
          · exact ⟨y, (j, true), Relation.ReflTransGen.refl, h1, hmid_z.to_reflTransGen⟩
        · obtain ⟨q, b, hmid_q, hqb, hreach⟩ := ih hmid_ret hzret
          exact ⟨q, b, Relation.ReflTransGen.head ⟨hy_mid, hmid_ret⟩ hmid_q, hqb, hreach⟩
    obtain ⟨q, b, hwq, rfl, hbu_reach⟩ := hfirst w (x.u i) htrans hwnr ((hret_iff _).mpr ⟨i, rfl⟩)
    have hdag_bi : dagReach H b.1.succ i.succ = true := by
      have := hG_comp_reach (x.u b.1) (x.u i) hbu_reach
      rwa [x.hu b.1, x.hu i] at this
    -- `p → w →* freeVert x b` in `treeG G` stays inside component `c = x.comp p` and gives a
    -- strict path in `T_c` from `p` to `freeVert x b`!
    have htree_p_q : Relation.TransGen (treeG G).Adj p (freeVert x b) :=
      Relation.TransGen.head' ⟨hpw, hwnr⟩ hwq
    have hne_ab : (i, f) ≠ b := fun heq => by
      subst heq; rw [← hpf] at htree_p_q
      have hlift : ∀ a b, Relation.TransGen (treeG G).Adj a b → Relation.TransGen G.Adj a b := by
        intro a b h; induction h with
        | single h1 => exact Relation.TransGen.single h1.1
        | tail _ h1 ih => exact ih.tail h1.1
      exact htc.1.1 p (hlift _ _ htree_p_q)
    -- Every `treeG G` edge from a non-reticulation stays in `T_c`!
    have htree_edge_same : ∀ y z : Fin n, (treeG G).Adj y z → (∀ l, x.u l ≠ y) →
        x.comp y = x.comp z ∧ (∀ l, x.u l ≠ z) := by
      intro y z ⟨hyz, hznr⟩ hynu
      refine ⟨?_, fun l h => hznr ((hret_iff z).mpr ⟨l, h⟩)⟩
      rcases hyz with ⟨h1, h2, _⟩ | ⟨l, h1, h2, _⟩ | ⟨l, rfl, _⟩ | ⟨l, _, rfl⟩
      · exact h1.trans h2.symm
      · exact h1.1.trans h2.1.symm
      · exact absurd rfl (hynu l)
      · exact absurd ((hret_iff _).mpr ⟨l, rfl⟩) hznr
    have hp_nu : ∀ l, x.u l ≠ p := fun l h => freeVert_ne_u x (i, f) l (hpf.symm.trans h.symm)
    -- Lift `htree_p_q` to `T0` or `Trest j` and contradict `no_forb`!
    set c := x.comp p
    have hcp : x.comp (freeVert x (i, f)) = c := hpf.symm ▸ rfl
    have hcb : x.comp (freeVert x b) = c := by
      have hsame : ∀ y z, Relation.TransGen (treeG G).Adj y z → (∀ l, x.u l ≠ y) →
          x.comp y = x.comp z := by
        intro y z h; induction h using Relation.TransGen.head_induction_on with
        | single h1 => intro hy; exact (htree_edge_same _ _ h1 hy).1
        | head h1 _ ih =>
          intro hy; obtain ⟨hcomp, hnu⟩ := htree_edge_same _ _ h1 hy
          exact hcomp.trans (ih hnu)
      exact (hsame p (freeVert x b) htree_p_q hp_nu).symm
    have ha_mem : (i, f) ∈ (outList H c).toFinset := by
      rw [List.mem_toFinset, mem_outList_iff]
      have := freeVert_comp x (i, f); rw [hcp] at this
      cases f <;> simpa using this.symm
    have hb_mem : b ∈ (outList H c).toFinset := by
      rw [List.mem_toFinset, mem_outList_iff]
      have := freeVert_comp x b; rw [hcb] at this
      cases hb2 : b.2 <;>
        simp only [hb2, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;> exact this.symm
    have hR_ab : compRel H true (i, f) b = true := by simpa [compRel] using hdag_bi
    rcases hce : c with ⟨cv, hcv_lt⟩
    cases cv with
    | zero =>
      have hce0 : c = 0 := hce
      have hlift0 : ∀ y z : Fin n, Relation.TransGen (treeG G).Adj y z →
          ∀ (hy : x.comp y = 0) (hz : x.comp z = 0),
            Relation.TransGen x.T0.G.Adj ⟨y, hy⟩ ⟨z, hz⟩ := by
        intro y z h; induction h using Relation.TransGen.head_induction_on with
        | single h1 =>
          intro hy hz
          rcases h1.1 with ⟨_, _, hadj⟩ | ⟨l, hl, _, _⟩ | ⟨l, rfl, _⟩ | ⟨l, _, rfl⟩
          · exact Relation.TransGen.single hadj
          · exact absurd (hl.1.symm.trans hy) (Fin.succ_ne_zero l)
          · exact absurd ((x.hu l).symm.trans hy) (Fin.succ_ne_zero l)
          · exact absurd ((hret_iff _).mpr ⟨l, rfl⟩) h1.2
        | @head y mid h1 _ ih =>
          intro hy hz
          have hynu : ∀ l, x.u l ≠ y := fun l heq =>
            Fin.succ_ne_zero l ((x.hu l).symm.trans (heq.symm ▸ hy))
          have hmid0 : x.comp mid = 0 := (htree_edge_same y mid h1 hynu).1.symm.trans hy
          rcases h1.1 with ⟨_, _, hadj⟩ | ⟨l, hl, _, _⟩ | ⟨l, rfl, _⟩ | ⟨l, _, rfl⟩
          · exact Relation.TransGen.head hadj (ih hmid0 hz)
          · exact absurd (hl.1.symm.trans hy) (Fin.succ_ne_zero l)
          · exact absurd ((x.hu l).symm.trans hy) (Fin.succ_ne_zero l)
          · exact absurd ((hret_iff _).mpr ⟨l, rfl⟩) h1.2
      have ht0 := hlift0 p (freeVert x b) htree_p_q hce0 (hcb.trans hce0)
      have hφa : x.T0.φ ⟨(i, f), hce0 ▸ ha_mem⟩ = ⟨p, hce0⟩ := by
        have hcomp_a : (if f then (H i).2 else (H i).1) = 0 :=
          (freeVert_comp x (i, f)).symm.trans (hcp.trans hce0)
        exact Subtype.ext ((freeVert_eq_T0 x (i, f) hcomp_a (hce0 ▸ ha_mem)).symm.trans hpf.symm)
      have hφb : x.T0.φ ⟨b, hce0 ▸ hb_mem⟩ = ⟨freeVert x b, hcb.trans hce0⟩ := by
        have hcomp_b : (if b.2 then (H b.1).2 else (H b.1).1) = 0 :=
          (freeVert_comp x b).symm.trans (hcb.trans hce0)
        exact Subtype.ext (freeVert_eq_T0 x b hcomp_b (hce0 ▸ hb_mem)).symm
      exact x.T0.no_forb ⟨(i, f), hce0 ▸ ha_mem⟩ ⟨b, hce0 ▸ hb_mem⟩
        (fun h => hne_ab (congr_arg Subtype.val h)) (by simpa [hisN] using hR_ab)
        (by rwa [hφa, hφb])
    | succ j =>
      let idx : Fin k := ⟨j, Nat.lt_of_succ_lt_succ hcv_lt⟩
      have hcei : c = idx.succ := hce
      have hlifti : ∀ y z : Fin n, Relation.TransGen (treeG G).Adj y z →
          ∀ (hy : x.comp y = idx.succ ∧ y ≠ x.u idx) (hz : x.comp z = idx.succ ∧ z ≠ x.u idx),
            Relation.TransGen (x.Trest idx).G.Adj ⟨y, hy⟩ ⟨z, hz⟩ := by
        intro y z h; induction h using Relation.TransGen.head_induction_on with
        | single h1 =>
          intro hy hz
          rcases h1.1 with ⟨h0, _, _⟩ | ⟨l, hl, _, hadj⟩ | ⟨l, rfl, _⟩ | ⟨l, _, rfl⟩
          · exact absurd (h0.symm.trans hy.1) (Fin.succ_ne_zero idx).symm
          · have hli : l = idx := Fin.succ_injective _ (hl.1.symm.trans hy.1)
            subst hli; exact Relation.TransGen.single hadj
          · have hli : l = idx := Fin.succ_injective _ ((x.hu l).symm.trans hy.1)
            subst hli; exact absurd rfl hy.2
          · exact absurd ((hret_iff _).mpr ⟨l, rfl⟩) h1.2
        | @head y mid h1 _ ih =>
          intro hy hz
          have hynu : ∀ l, x.u l ≠ y := fun l heq => by
            have hli : l = idx := Fin.succ_injective _ ((x.hu l).symm.trans (heq.symm ▸ hy.1))
            subst hli; exact hy.2 heq.symm
          obtain ⟨hym, hmnu⟩ := htree_edge_same y mid h1 hynu
          have hmid : x.comp mid = idx.succ ∧ mid ≠ x.u idx :=
            ⟨hym.symm.trans hy.1, (hmnu idx).symm⟩
          rcases h1.1 with ⟨h0, _, _⟩ | ⟨l, hl, _, hadj⟩ | ⟨l, rfl, _⟩ | ⟨l, _, rfl⟩
          · exact absurd (h0.symm.trans hy.1) (Fin.succ_ne_zero idx).symm
          · have hli : l = idx := Fin.succ_injective _ (hl.1.symm.trans hy.1)
            subst hli; exact Relation.TransGen.head hadj (ih hmid hz)
          · have hli : l = idx := Fin.succ_injective _ ((x.hu l).symm.trans hy.1)
            subst hli; exact absurd rfl hy.2
          · exact absurd ((hret_iff _).mpr ⟨l, rfl⟩) h1.2
      have hti := hlifti p (freeVert x b) htree_p_q ⟨hcei, (hp_nu idx).symm⟩
        ⟨hcb.trans hcei, freeVert_ne_u x b idx⟩
      have hφa : (x.Trest idx).φ ⟨(i, f), hcei ▸ ha_mem⟩ = ⟨p, hcei, (hp_nu idx).symm⟩ := by
        have hcomp_a : (if f then (H i).2 else (H i).1) = idx.succ :=
          (freeVert_comp x (i, f)).symm.trans (hcp.trans hcei)
        exact Subtype.ext ((freeVert_eq_Trest x (i,
          f) idx hcomp_a (hcei ▸ ha_mem)).symm.trans hpf.symm)
      have hφb : (x.Trest idx).φ ⟨b, hcei ▸ hb_mem⟩ =
          ⟨freeVert x b, hcb.trans hcei, freeVert_ne_u x b idx⟩ := by
        have hcomp_b : (if b.2 then (H b.1).2 else (H b.1).1) = idx.succ :=
          (freeVert_comp x b).symm.trans (hcb.trans hcei)
        exact Subtype.ext (freeVert_eq_Trest x b idx hcomp_b (hcei ▸ hb_mem)).symm
      exact (x.Trest idx).no_forb ⟨(i, f), hcei ▸ ha_mem⟩ ⟨b, hcei ▸ hb_mem⟩
        (fun h => hne_ab (congr_arg Subtype.val h)) (by simpa [hisN] using hR_ab)
        (by rwa [hφa, hφb])
  · simp only [hisN]
    exact htc

private def assemble {k n : ℕ} (hk : 1 ≤ k) {H : CompDAGData k} (hH : isValidCompDAG H = true)
    {isNormal : Bool} (x : CompDecomp (n := n) H isNormal) : LabNet k n isNormal :=
  ⟨((assembleDigraph x, x.T0.r.1), x.u), assemble_valid hk hH x⟩

private lemma compOf_assemble {k n : ℕ} (hk : 1 ≤ k) {H : CompDAGData k}
    (hH : isValidCompDAG H = true) {isNormal : Bool} (x : CompDecomp (n := n) H isNormal) :
    compOf (assemble hk hH x) = x.comp := by
  funext v
  rw [compOf_eq_iff]
  have hret_iff := (assemble_valid hk hH x).2.2.2
  have hT0_tree : ∀ a b : {w : Fin n // x.comp w = 0},
      Relation.ReflTransGen x.T0.G.Adj a b →
        Relation.ReflTransGen (treeG (assembleDigraph x)).Adj a.1 b.1 := by
    intro a b h; induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail p q _ h1 ih =>
      refine Relation.ReflTransGen.tail ih ⟨Or.inl ⟨p.2, q.2, h1⟩, fun hret => ?_⟩
      obtain ⟨i, hi⟩ := (hret_iff q.1).mp hret
      exact Fin.succ_ne_zero i ((x.hu i).symm.trans (hi ▸ q.2))
  have hTi_tree : ∀ (i : Fin k) (a b : {w : Fin n // x.comp w = i.succ ∧ w ≠ x.u i}),
      Relation.ReflTransGen (x.Trest i).G.Adj a b →
        Relation.ReflTransGen (treeG (assembleDigraph x)).Adj a.1 b.1 := by
    intro i a b h; induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail p q _ h1 ih =>
      refine Relation.ReflTransGen.tail ih ⟨Or.inr (Or.inl ⟨i, p.2, q.2, h1⟩), fun hret => ?_⟩
      obtain ⟨j, hj⟩ := (hret_iff q.1).mp hret
      have hji : j = i := Fin.succ_injective _ ((x.hu j).symm.trans (hj ▸ q.2.1))
      subst hji; exact q.2.2 hj.symm
  rcases hcv : x.comp v with ⟨cv, hcv_lt⟩
  cases cv with
  | zero =>
    exact hT0_tree x.T0.r ⟨v, hcv⟩ (x.T0.isTree.2.2.2 _)
  | succ j =>
    let idx : Fin k := ⟨j, Nat.lt_of_succ_lt_succ hcv_lt⟩
    change Relation.ReflTransGen (treeG (assembleDigraph x)).Adj (x.u idx) v
    by_cases hvu : v = x.u idx
    · subst hvu; exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.head ⟨Or.inr (Or.inr (Or.inl ⟨idx, rfl, rfl⟩)), fun hret => ?_⟩
        (hTi_tree idx (x.Trest idx).r ⟨v, hcv, hvu⟩ ((x.Trest idx).isTree.2.2.2 _))
      obtain ⟨l, hl⟩ := (hret_iff _).mp hret
      have hli : l = idx := Fin.succ_injective _ ((x.hu l).symm.trans (hl ▸ (x.Trest idx).r.2.1))
      subst hli; exact (x.Trest idx).r.2.2 hl.symm

private lemma compDAGOf_assemble {k n : ℕ} (hk : 1 ≤ k) {H : CompDAGData k}
    (hH : isValidCompDAG H = true) {isNormal : Bool} (x : CompDecomp (n := n) H isNormal) :
    compDAGOf (assemble hk hH x) = H := by
  funext i
  have hord := ((isValidCompDAG_iff H).mp hH).1 i
  have hne : freeVert x (i, false) ≠ freeVert x (i, true) := fun h => by
    have := freeVert_inj x h; simp at this
  have hp1 : (assembleDigraph x).Adj (freeVert x (i, false)) (x.u i) :=
    Or.inr (Or.inr (Or.inr ⟨i, Or.inl rfl, rfl⟩))
  have hp2 : (assembleDigraph x).Adj (freeVert x (i, true)) (x.u i) :=
    Or.inr (Or.inr (Or.inr ⟨i, Or.inr rfl, rfl⟩))
  rw [compDAGOf_spec (assemble hk hH x) i hne hp1 hp2, compOf_assemble hk hH x,
    freeVert_comp, freeVert_comp]
  simp only [Bool.false_eq_true, ↓reduceIte, min_eq_left hord, max_eq_right hord]

private lemma card_fiber_assemble {k n : ℕ} (hk : 1 ≤ k) {H : CompDAGData k}
    (hH : isValidCompDAG H = true) {isNormal : Bool} (y : LabNet k n isNormal)
    (hyH : compDAGOf y = H) :
    Nat.card {x : CompDecomp (n := n) H isNormal // assemble hk hH x = y} = 2 ^ doubleCount H := by
  classical
  -- Choose canonical parents `(pL i, pR i)` of `y.1.2 i` with `compOf y (pL i) = (H i).1` and
  -- `compOf y (pR i) = (H i).2`.
  have hparents : ∀ i : Fin k, ∃ p₁ p₂ : Fin n, p₁ ≠ p₂ ∧
      y.1.1.1.Adj p₁ (y.1.2 i) ∧ y.1.1.1.Adj p₂ (y.1.2 i) ∧
      compOf y p₁ = (H i).1 ∧ compOf y p₂ = (H i).2 := by
    intro i
    have hret : IsReticulation y.1.1.1 (y.1.2 i) := (y.2.2.2.2 _).mpr ⟨i, rfl⟩
    have hcard : (Finset.univ.filter fun p : Fin n => y.1.1.1.Adj p (y.1.2 i)).card = 2 := by
      unfold IsReticulation at hret
      convert hret using 1; rw [inDegree_eq_card_filter]
    obtain ⟨q₁, q₂, hne, hset⟩ := Finset.card_eq_two.mp hcard
    have hq1m : q₁ ∈ Finset.univ.filter (fun p => y.1.1.1.Adj p (y.1.2 i)) :=
      hset.symm ▸ Finset.mem_insert_self q₁ {q₂}
    have hq2m : q₂ ∈ Finset.univ.filter (fun p => y.1.1.1.Adj p (y.1.2 i)) :=
      hset.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)
    have hq1 : y.1.1.1.Adj q₁ (y.1.2 i) := (Finset.mem_filter.mp hq1m).2
    have hq2 : y.1.1.1.Adj q₂ (y.1.2 i) := (Finset.mem_filter.mp hq2m).2
    have hdag := (compDAGOf_spec y i hne hq1 hq2).symm.trans (congr_fun hyH i)
    rcases le_total (compOf y q₁) (compOf y q₂) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hdag
      exact ⟨q₁, q₂, hne, hq1, hq2, congr_arg Prod.fst hdag, congr_arg Prod.snd hdag⟩
    · rw [min_eq_right hle, max_eq_left hle] at hdag
      exact ⟨q₂, q₁, hne.symm, hq2, hq1, congr_arg Prod.fst hdag, congr_arg Prod.snd hdag⟩
  let pL : Fin k → Fin n := fun i => Classical.choose (hparents i)
  let pR : Fin k → Fin n := fun i => Classical.choose (Classical.choose_spec (hparents i))
  have hp_spec : ∀ i : Fin k, pL i ≠ pR i ∧ y.1.1.1.Adj (pL i) (y.1.2 i) ∧
      y.1.1.1.Adj (pR i) (y.1.2 i) ∧ compOf y (pL i) = (H i).1 ∧ compOf y (pR i) = (H i).2 :=
    fun i => Classical.choose_spec (Classical.choose_spec (hparents i))
  have hp_set : ∀ i : Fin k, ∀ p : Fin n, y.1.1.1.Adj p (y.1.2 i) ↔ p = pL i ∨ p = pR i := by
    intro i p
    have hret : IsReticulation y.1.1.1 (y.1.2 i) := (y.2.2.2.2 _).mpr ⟨i, rfl⟩
    have hcard : (Finset.univ.filter fun q : Fin n => y.1.1.1.Adj q (y.1.2 i)).card = 2 := by
      unfold IsReticulation at hret
      convert hret using 1; rw [inDegree_eq_card_filter]
    have hsub : ({pL i, pR i} : Finset (Fin n)) ⊆ Finset.univ.filter fun q =>
      y.1.1.1.Adj q (y.1.2 i) := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp_spec i).2.1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp_spec i).2.2.1⟩
    have hset : Finset.univ.filter (fun q => y.1.1.1.Adj q (y.1.2 i)) = {pL i, pR i} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair (hp_spec i).1])).symm
    have := Finset.ext_iff.mp hset p
    simpa using this
  -- Unique child `rRest i` of `y.1.2 i` in `y.1.1.1`.
  have htc := labNet_isTreeChild y
  let rRest : Fin k → Fin n := fun i =>
    Classical.choose (treeChild_retic_unique_child htc ((y.2.2.2.2 _).mpr ⟨i, rfl⟩))
  have hrRest_spec : ∀ i : Fin k, y.1.1.1.Adj (y.1.2 i) (rRest i) ∧
      ¬ IsReticulation y.1.1.1 (rRest i) ∧
      ∀ w, y.1.1.1.Adj (y.1.2 i) w ∧ ¬ IsReticulation y.1.1.1 w → w = rRest i := by
    intro i
    have h := Classical.choose_spec (treeChild_retic_unique_child htc ((y.2.2.2.2 _).mpr ⟨i, rfl⟩))
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hrRest_comp : ∀ i : Fin k, compOf y (rRest i) = i.succ ∧ rRest i ≠ y.1.2 i := by
    intro i
    refine ⟨(compOf_eq_iff y (rRest i) i.succ).mpr
      (Relation.ReflTransGen.single ⟨(hrRest_spec i).1, (hrRest_spec i).2.1⟩), fun h => ?_⟩
    exact (hrRest_spec i).2.1 (h ▸ (y.2.2.2.2 _).mpr ⟨i, rfl⟩)
  -- Biject `{x : CompDecomp H isNormal // assemble hH x = y}` with `({i : Fin k // (H i).1 = (H
  -- i).2} → Bool)`.
  let Dbl := {i : Fin k // (H i).1 = (H i).2}
  have hDbl_card : Fintype.card Dbl = doubleCount H := by
    unfold doubleCount
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)]
    have hfin : ((List.finRange k).filter (fun i => decide ((H i).1 = (H i).2))).toFinset =
        Finset.univ.filter (fun i : Fin k => (H i).1 = (H i).2) := by
      ext i; simp
    rw [hfin, ← Fintype.card_subtype]
  -- Helper: given `flip : Dbl → Bool`, assign `pOf flip (i, b)` to `pL i` or `pR i`.
  let pOf (flip : Dbl → Bool) (a : Fin k × Bool) : Fin n :=
    if hd : (H a.1).1 = (H a.1).2 then
      if xor a.2 (flip ⟨a.1, hd⟩) then pR a.1 else pL a.1
    else
      if a.2 then pR a.1 else pL a.1
  have hpOf_comp : ∀ flip a, compOf y (pOf flip a) = (if a.2 then (H a.1).2 else (H a.1).1) := by
    intro flip a
    unfold pOf
    split_ifs with hd h1 h2
    · exact (hp_spec a.1).2.2.2.2
    · rw [(hp_spec a.1).2.2.2.2, hd]
    · rw [(hp_spec a.1).2.2.2.1, hd]
    · exact (hp_spec a.1).2.2.2.1
    · exact (hp_spec a.1).2.2.2.2
    · exact (hp_spec a.1).2.2.2.1
  have hpOf_adj : ∀ flip a, y.1.1.1.Adj (pOf flip a) (y.1.2 a.1) := by
    intro flip a; unfold pOf
    by_cases hd : (H a.1).1 = (H a.1).2
    · simp only [hd, ↓reduceDIte]
      by_cases h1 : (xor a.2 (flip ⟨a.1, hd⟩)) = true
      · simp only [h1, ↓reduceIte]; exact (hp_spec a.1).2.2.1
      · simp only [h1]; exact (hp_spec a.1).2.1
    · simp only [hd, ↓reduceDIte]
      cases hb : a.2
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact (hp_spec a.1).2.1
      · simp only [↓reduceIte]; exact (hp_spec a.1).2.2.1
  have hpOf_notret : ∀ flip a, ¬ IsReticulation y.1.1.1 (pOf flip a) := fun flip a =>
    (treeChild_parent_of_retic htc (hpOf_adj flip a) ((y.2.2.2.2 _).mpr ⟨a.1, rfl⟩)).1
  have hpOf_inj : ∀ flip, Function.Injective (pOf flip) := by
    intro flip a b h
    have ha := hpOf_adj flip a
    have hb := hpOf_adj flip b
    have hret_a : IsReticulation y.1.1.1 (y.1.2 a.1) := (y.2.2.2.2 _).mpr ⟨a.1, rfl⟩
    have hret_b : IsReticulation y.1.1.1 (y.1.2 b.1) := (y.2.2.2.2 _).mpr ⟨b.1, rfl⟩
    have hu_eq : y.1.2 a.1 = y.1.2 b.1 :=
      (treeChild_parent_of_retic htc ha hret_a).2.2.1 (y.1.2 b.1) (h ▸ hb) hret_b |>.symm
    have h1 : a.1 = b.1 := y.2.2.2.1 hu_eq
    rcases a with ⟨i, fa⟩; rcases b with ⟨j, fb⟩; dsimp at h1; subst h1
    have hne := (hp_spec i).1
    congr 1
    unfold pOf at h
    by_cases hd : (H i).1 = (H i).2
    · simp only [hd, ↓reduceDIte] at h
      cases fa <;> cases fb <;> cases hfl : flip ⟨i, hd⟩ <;>
        simp only [hfl, Bool.false_eq_true, Bool.true_eq_false] at h ⊢
      · exact absurd h hne
      · exact absurd h hne.symm
      · exact absurd h hne.symm
      · exact absurd h hne
    · simp only [hd, ↓reduceDIte] at h
      cases fa <;> cases fb <;> simp only [Bool.false_eq_true, Bool.true_eq_false] at h ⊢
      · exact absurd h hne
      · exact absurd h hne.symm
  -- Helper: every `treeG y.1.1.1` edge preserves `compOf y`.
  have htree_comp : ∀ v w : Fin n, (treeG y.1.1.1).Adj v w → compOf y v = compOf y w := by
    intro v w hvw
    exact ((compOf_eq_iff y w (compOf y v)).mpr (Relation.ReflTransGen.tail (compOf_spec y v)
      hvw)).symm
  -- Helper: `outDegree` in `treeG y.1.1.1` for non-reticulations.
  have htree_out : ∀ flip (v : Fin n), ¬ IsReticulation y.1.1.1 v →
      (∃ a : Fin k × Bool, pOf flip a = v) →
        (Finset.univ.filter fun w => (treeG y.1.1.1).Adj v w).card = 1 := by
    intro flip v _ ⟨a, ha⟩
    obtain ⟨w, hw, huniq⟩ :=
      (treeChild_parent_of_retic htc (ha ▸ hpOf_adj flip a) ((y.2.2.2.2 _).mpr ⟨a.1, rfl⟩)).2.2.2
    have hset : Finset.univ.filter (fun z => (treeG y.1.1.1).Adj v z) = {w} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hz => huniq z hz, fun h => h ▸ hw⟩
    rw [hset, Finset.card_singleton]
  have htree_out_other : ∀ flip (v : Fin n), ¬ IsReticulation y.1.1.1 v →
      (∀ a : Fin k × Bool, pOf flip a ≠ v) →
        (Finset.univ.filter fun w => (treeG y.1.1.1).Adj v w).card = 0 ∨
        (Finset.univ.filter fun w => (treeG y.1.1.1).Adj v w).card = 2 := by
    intro flip v hvnr hno
    -- `v` has no reticulation child!
    have hno_ret_child : ∀ w, y.1.1.1.Adj v w → ¬ IsReticulation y.1.1.1 w := by
      intro w hvw hwret
      obtain ⟨i, rfl⟩ := (y.2.2.2.2 w).mp hwret
      rcases (hp_set i v).mp hvw with rfl | rfl
      · by_cases hd : (H i).1 = (H i).2
        · refine hno (i, flip ⟨i, hd⟩) ?_
          unfold pOf; simp [hd]
        · refine hno (i, false) ?_
          unfold pOf; simp [hd]
      · by_cases hd : (H i).1 = (H i).2
        · refine hno (i, !flip ⟨i, hd⟩) ?_
          unfold pOf; cases hfl : flip ⟨i, hd⟩ <;> simp [hd, hfl]
        · refine hno (i, true) ?_
          unfold pOf; simp [hd]
    have hfilt : Finset.univ.filter (fun w => (treeG y.1.1.1).Adj v w) =
        Finset.univ.filter (fun w => y.1.1.1.Adj v w) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, hno_ret_child w h⟩⟩
    rw [hfilt, ← outDegree_eq_card_filter]
    by_cases hvr : v = y.1.1.2
    · rw [hvr]; exact Or.inr htc.1.2.2.2.1
    · rcases htc.1.2.2.2.2 v hvr with ⟨_, ho⟩ | ⟨hret, _⟩
      · exact ho
      · exact absurd hret hvnr
  have htree_to_G : ∀ a b : Fin n, Relation.ReflTransGen (treeG y.1.1.1).Adj a b →
      Relation.ReflTransGen y.1.1.1.Adj a b := fun a b h => by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h1 ih => exact ih.tail h1.1
  -- Helper: `no_forb` holds in `y` when `isNormal = true`.
  have hno_forb : ∀ flip (a b : Fin k × Bool), a ≠ b →
      compRel H isNormal a b = true →
      ¬ Relation.TransGen (treeG y.1.1.1).Adj (pOf flip a) (pOf flip b) := by
    intro flip a b hab hR htr
    cases hisN : isNormal with
    | false => simp [compRel, hisN] at hR
    | true =>
      have hnorm : IsNormal y.1.1.1 y.1.1.2 := by simpa [hisN] using y.2.1
      simp only [compRel, hisN, ↓reduceIte, dagReach_iff] at hR
      -- Lift `dagReach H b.1.succ a.1.succ` to `ReflTransGen y.1.1.1.Adj (y.1.2 b.1) (y.1.2 a.1)`.
      have hlift : ∀ c d : Fin (k + 1),
          Relation.ReflTransGen (fun u v => dagEdge H u v = true) c d →
            Relation.ReflTransGen y.1.1.1.Adj (compRootOf y c) (compRootOf y d) := by
        intro c d h; induction h with
        | refl => exact Relation.ReflTransGen.refl
        | @tail c₁ c₂ _ hc ih =>
          rcases c₂ with ⟨cv, hcv⟩
          cases cv with
          | zero => simp [dagEdge] at hc
          | succ j =>
            let idx : Fin k := ⟨j, Nat.lt_of_succ_lt_succ hcv⟩
            simp only [dagEdge, decide_eq_true_eq] at hc
            have hstep : Relation.ReflTransGen y.1.1.1.Adj (compRootOf y c₁) (y.1.2 idx) := by
              rcases hc with h1 | h2
              · have hsp := compOf_spec y (pL idx); rw [(hp_spec idx).2.2.2.1, ← h1] at hsp
                exact (htree_to_G _ _ hsp).tail (hp_spec idx).2.1
              · have hsp := compOf_spec y (pR idx); rw [(hp_spec idx).2.2.2.2, ← h2] at hsp
                exact (htree_to_G _ _ hsp).tail (hp_spec idx).2.2.1
            exact ih.trans hstep
      have hba : Relation.ReflTransGen y.1.1.1.Adj (y.1.2 b.1) (y.1.2 a.1) :=
        hlift b.1.succ a.1.succ hR
      -- Peel off the first step `pOf flip a → w` of `htr`.
      obtain ⟨w, haw, hwb⟩ := Relation.TransGen.head'_iff.mp htr
      have hw_to_a : Relation.TransGen y.1.1.1.Adj w (y.1.2 a.1) := by
        have htrans_right : ∀ x₁ x₂ x₃ : Fin n,
            Relation.TransGen y.1.1.1.Adj x₁ x₂ → Relation.ReflTransGen y.1.1.1.Adj x₂ x₃ →
            Relation.TransGen y.1.1.1.Adj x₁ x₃ := fun x₁ x₂ x₃ h1 h2 => by
          induction h2 with
          | refl => exact h1
          | tail _ hs ih => exact ih.tail hs
        exact htrans_right w (y.1.2 b.1) (y.1.2 a.1)
          (Relation.TransGen.tail' (htree_to_G _ _ hwb) (hpOf_adj flip b)) hba
      exact hnorm.2 (pOf flip a) (y.1.2 a.1) w (hpOf_adj flip a) haw.1 hw_to_a
  -- Construct the bijection `{x // assemble hk hH x = y} ≃ (Dbl → Bool)`!
  have hbij : {x : CompDecomp (n := n) H isNormal // assemble hk hH x = y} ≃ (Dbl → Bool) :=
    { toFun := fun ⟨x, hx⟩ i => decide (freeVert x (i.1, false) = pR i.1)
      invFun := fun flip => by
        have hcomp_u : ∀ i : Fin k, compOf y (y.1.2 i) = i.succ := fun i =>
          (compOf_eq_iff y (y.1.2 i) i.succ).mpr Relation.ReflTransGen.refl
        have hcomp_r : compOf y y.1.1.2 = 0 :=
          (compOf_eq_iff y y.1.1.2 0).mpr Relation.ReflTransGen.refl
        have h0_notret : ∀ v : Fin n, compOf y v = 0 → ¬ IsReticulation y.1.1.1 v := by
          intro v hv hret
          obtain ⟨i, rfl⟩ := (y.2.2.2.2 v).mp hret
          exact Fin.succ_ne_zero i ((hcomp_u i).symm.trans hv)
        have hi_notret : ∀ (i : Fin k) (v : Fin n), compOf y v = i.succ → v ≠ y.1.2 i →
            ¬ IsReticulation y.1.1.1 v := by
          intro i v hv hne hret
          obtain ⟨j, rfl⟩ := (y.2.2.2.2 v).mp hret
          have hij : j = i := Fin.succ_injective _ ((hcomp_u j).symm.trans hv)
          exact hne (by rw [hij])
        let T0 : FreeTree {v : Fin n // compOf y v = 0} (outList H 0).toFinset
            (fun a b => compRel H isNormal a b = true) :=
          { G := ⟨fun v w => (treeG y.1.1.1).Adj v.1 w.1⟩
            r := ⟨y.1.1.2, hcomp_r⟩
            φ := fun a => ⟨pOf flip a.1, by
              rw [hpOf_comp]
              have := (mem_outList_iff H 0 a.1).mp (List.mem_toFinset.mp a.2)
              cases hb : a.1.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;>
                exact this⟩
            isTree := ⟨fun v hv => htc.1.1 v.1 (by
                have hlift : ∀ p q : {v : Fin n // compOf y v = 0},
                    Relation.TransGen (fun a b : {v : Fin n // compOf y v = 0} =>
                      (treeG y.1.1.1).Adj a.1 b.1) p q → Relation.TransGen y.1.1.1.Adj p.1 q.1 := by
                  intro p q h; induction h with
                  | single h1 => exact Relation.TransGen.single h1.1
                  | tail _ h1 ih => exact Relation.TransGen.tail ih h1.1
                exact hlift v v hv),
              fun u hu => by
                have h0 := htc.1.2.2.1; rw [inDegree_eq_card_filter] at h0
                have hpos : 0 < (Finset.univ.filter fun w => y.1.1.1.Adj w y.1.1.2).card :=
                  Finset.card_pos.mpr ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.1⟩⟩
                omega,
              fun v hv => by
                have hvr : v.1 ≠ y.1.1.2 := fun h => hv (Subtype.ext h)
                obtain ⟨p, hp, huniq⟩ :=
                  network_nonretic_unique_parent htc.1 hvr (h0_notret v.1 v.2)
                have hptree : (treeG y.1.1.1).Adj p v.1 := ⟨hp, h0_notret v.1 v.2⟩
                refine ⟨⟨p, (htree_comp p v.1 hptree).trans v.2⟩, hptree,
                  fun q hq => Subtype.ext (huniq q.1 hq.1)⟩,
              fun v => by
                have hr := compOf_spec y v.1; rw [v.2] at hr
                have hlift : ∀ x : Fin n, Relation.ReflTransGen (treeG y.1.1.1).Adj y.1.1.2 x →
                    ∀ (hx : compOf y x = 0),
                      Relation.ReflTransGen (fun a b : {v : Fin n // compOf y v = 0} =>
                        (treeG y.1.1.1).Adj a.1 b.1) ⟨y.1.1.2, hcomp_r⟩ ⟨x, hx⟩ := by
                  intro x hx; induction hx with
                  | refl => intro _; exact Relation.ReflTransGen.refl
                  | @tail p q _ hpq ih =>
                    intro hq
                    exact Relation.ReflTransGen.tail (ih ((htree_comp p q hpq).trans hq)) hpq
                exact hlift v.1 hr v.2⟩
            φ_inj := fun a b h => Subtype.ext (hpOf_inj flip (congr_arg Subtype.val h))
            out_free := fun a => by
              rw [outDegree_eq_card_filter]
              have hcard_eq : (Finset.univ.filter fun w : {v : Fin n // compOf y v = 0} =>
                  (treeG y.1.1.1).Adj (pOf flip a.1) w.1).card =
                  (Finset.univ.filter fun w : Fin n => (treeG y.1.1.1).Adj (pOf flip a.1) w).card :=
                    by
                refine Finset.card_bij (fun w _ => w.1)
                  (fun w hw =>
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun w hw => ?_)
                have htw := (Finset.mem_filter.mp hw).2
                have hp0 : compOf y (pOf flip a.1) = 0 := by
                  rw [hpOf_comp]
                  have := (mem_outList_iff H 0 a.1).mp (List.mem_toFinset.mp a.2)
                  cases hb : a.1.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;>
                    exact this
                exact ⟨⟨w, (htree_comp _ w htw).symm.trans hp0⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, htw⟩, rfl⟩
              rw [hcard_eq]
              exact htree_out flip (pOf flip a.1) (hpOf_notret flip a.1) ⟨a.1, rfl⟩
            out_other := fun v hv => by
              rw [outDegree_eq_card_filter]
              have hcard_eq : (Finset.univ.filter fun w : {v : Fin n // compOf y v = 0} =>
                  (treeG y.1.1.1).Adj v.1 w.1).card =
                  (Finset.univ.filter fun w : Fin n => (treeG y.1.1.1).Adj v.1 w).card := by
                refine Finset.card_bij (fun w _ => w.1)
                  (fun w hw =>
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun w hw => ⟨⟨w, (htree_comp v.1 w (Finset.mem_filter.mp hw).2).symm.trans v.2⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩, rfl⟩)
              rw [hcard_eq]
              refine htree_out_other flip v.1 (h0_notret v.1 v.2) fun a ha => ?_
              have ha0 : a ∈ (outList H 0).toFinset := by
                rw [List.mem_toFinset, mem_outList_iff]
                have := hpOf_comp flip a; rw [ha, v.2] at this
                cases hb : a.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;>
                  exact this.symm
              exact hv ⟨a, ha0⟩ (Subtype.ext ha)
            no_forb := fun a b hne hR ht => by
              have hlift : ∀ p q : {v : Fin n // compOf y v = 0},
                  Relation.TransGen (fun x z : {v : Fin n // compOf y v = 0} =>
                    (treeG y.1.1.1).Adj x.1 z.1) p q →
                    Relation.TransGen (treeG y.1.1.1).Adj p.1 q.1 := by
                intro p q h; induction h with
                | single h1 => exact Relation.TransGen.single h1
                | tail _ h1 ih => exact Relation.TransGen.tail ih h1
              exact hno_forb flip a.1 b.1 (fun h => hne (Subtype.ext h)) hR (hlift _ _ ht) }
        let Trest : ∀ i : Fin k, FreeTree {v : Fin n // compOf y v = i.succ ∧ v ≠ y.1.2 i}
            (outList H i.succ).toFinset (fun a b => compRel H isNormal a b = true) := fun i =>
          { G := ⟨fun v w => (treeG y.1.1.1).Adj v.1 w.1⟩
            r := ⟨rRest i, hrRest_comp i⟩
            φ := fun a => ⟨pOf flip a.1, by
              have hc : compOf y (pOf flip a.1) = i.succ := by
                rw [hpOf_comp]
                have := (mem_outList_iff H i.succ a.1).mp (List.mem_toFinset.mp a.2)
                cases hb : a.1.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;>
                  exact this
              exact ⟨hc, fun heq => hpOf_notret flip a.1 (heq ▸ (y.2.2.2.2 _).mpr ⟨i, rfl⟩)⟩⟩
            isTree := ⟨fun v hv => htc.1.1 v.1 (by
                have hlift : ∀ p q : {v : Fin n // compOf y v = i.succ ∧ v ≠ y.1.2 i},
                    Relation.TransGen (fun a b : {v : Fin n // compOf y v = i.succ ∧ v ≠ y.1.2 i} =>
                      (treeG y.1.1.1).Adj a.1 b.1) p q → Relation.TransGen y.1.1.1.Adj p.1 q.1 := by
                  intro p q h; induction h with
                  | single h1 => exact Relation.TransGen.single h1.1
                  | tail _ h1 ih => exact Relation.TransGen.tail ih h1.1
                exact hlift v v hv),
              fun u hu => by
                have hrr : rRest i ≠ y.1.1.2 := fun h => by
                  have := (hrRest_comp i).1; rw [h, hcomp_r] at this
                  exact Fin.succ_ne_zero i this.symm
                have heq := (network_nonretic_unique_parent htc.1 hrr (hrRest_spec i).2.1).unique
                  hu.1 (hrRest_spec i).1
                exact u.2.2 heq,
              fun v hv => by
                have hvr : v.1 ≠ y.1.1.2 := fun h => by
                  have := v.2.1; rw [h, hcomp_r] at this; exact Fin.succ_ne_zero i this.symm
                obtain ⟨p, hp, huniq⟩ := network_nonretic_unique_parent htc.1 hvr
                  (hi_notret i v.1 v.2.1 v.2.2)
                have hptree : (treeG y.1.1.1).Adj p v.1 := ⟨hp, hi_notret i v.1 v.2.1 v.2.2⟩
                have hp_ne : p ≠ y.1.2 i := fun heq => by
                  subst heq
                  exact hv (Subtype.ext ((hrRest_spec i).2.2 v.1 hptree))
                refine ⟨⟨p, (htree_comp p v.1 hptree).trans v.2.1, hp_ne⟩, hptree,
                  fun q hq => Subtype.ext (huniq q.1 hq.1)⟩,
              fun v => by
                have hr := compOf_spec y v.1; rw [v.2.1] at hr
                rcases Relation.ReflTransGen.cases_head hr with heq | ⟨w, huw, hwv⟩
                · exact absurd heq.symm v.2.2
                · have hwr : w = rRest i := (hrRest_spec i).2.2 w huw
                  subst hwr
                  have hlift : ∀ x : Fin n, Relation.ReflTransGen (treeG y.1.1.1).Adj (rRest i) x →
                      ∀ (hx : compOf y x = i.succ ∧ x ≠ y.1.2 i),
                        Relation.ReflTransGen
                          (fun a b : {v : Fin n // compOf y v = i.succ ∧ v ≠ y.1.2 i} =>
                            (treeG y.1.1.1).Adj a.1 b.1) ⟨rRest i, hrRest_comp i⟩ ⟨x, hx⟩ := by
                    intro x hx; induction hx with
                    | refl => intro _; exact Relation.ReflTransGen.refl
                    | @tail p q hrp hpq ih =>
                      intro hq
                      have hp_ne : p ≠ y.1.2 i := fun heq => by
                        subst heq
                        exact htc.1.1 (y.1.2 i) (Relation.TransGen.head' (hrRest_spec i).1
                          (htree_to_G _ _ hrp))
                      exact Relation.ReflTransGen.tail
                        (ih ⟨(htree_comp p q hpq).trans hq.1, hp_ne⟩) hpq
                  exact hlift v.1 hwv v.2⟩
            φ_inj := fun a b h => Subtype.ext (hpOf_inj flip (congr_arg Subtype.val h))
            out_free := fun a => by
              rw [outDegree_eq_card_filter]
              have hcard_eq : (Finset.univ.filter fun w : {v : Fin n // compOf y v = i.succ ∧
                v ≠ y.1.2 i} =>
                  (treeG y.1.1.1).Adj (pOf flip a.1) w.1).card =
                  (Finset.univ.filter fun w : Fin n => (treeG y.1.1.1).Adj (pOf flip a.1) w).card :=
                    by
                refine Finset.card_bij (fun w _ => w.1)
                  (fun w hw =>
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun w hw => ?_)
                have htw := (Finset.mem_filter.mp hw).2
                have hpi : compOf y (pOf flip a.1) = i.succ := by
                  rw [hpOf_comp]
                  have := (mem_outList_iff H i.succ a.1).mp (List.mem_toFinset.mp a.2)
                  cases hb : a.1.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;>
                    exact this
                have hwne : w ≠ y.1.2 i := fun h => htw.2 (h ▸ (y.2.2.2.2 _).mpr ⟨i, rfl⟩)
                exact ⟨⟨w, (htree_comp _ w htw).symm.trans hpi, hwne⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, htw⟩, rfl⟩
              rw [hcard_eq]
              exact htree_out flip (pOf flip a.1) (hpOf_notret flip a.1) ⟨a.1, rfl⟩
            out_other := fun v hv => by
              rw [outDegree_eq_card_filter]
              have hcard_eq : (Finset.univ.filter fun w : {v : Fin n // compOf y v = i.succ ∧
                v ≠ y.1.2 i} =>
                  (treeG y.1.1.1).Adj v.1 w.1).card =
                  (Finset.univ.filter fun w : Fin n => (treeG y.1.1.1).Adj v.1 w).card := by
                refine Finset.card_bij (fun w _ => w.1)
                  (fun w hw =>
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun w hw => ?_)
                have htw := (Finset.mem_filter.mp hw).2
                have hwne : w ≠ y.1.2 i := fun h => htw.2 (h ▸ (y.2.2.2.2 _).mpr ⟨i, rfl⟩)
                exact ⟨⟨w, (htree_comp v.1 w htw).symm.trans v.2.1, hwne⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, htw⟩, rfl⟩
              rw [hcard_eq]
              refine htree_out_other flip v.1 (hi_notret i v.1 v.2.1 v.2.2) fun a ha => ?_
              have hai : a ∈ (outList H i.succ).toFinset := by
                rw [List.mem_toFinset, mem_outList_iff]
                have := hpOf_comp flip a; rw [ha, v.2.1] at this
                cases hb : a.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;>
                  exact this.symm
              exact hv ⟨a, hai⟩ (Subtype.ext ha)
            no_forb := fun a b hne hR ht => by
              have hlift : ∀ p q : {v : Fin n // compOf y v = i.succ ∧ v ≠ y.1.2 i},
                  Relation.TransGen (fun x z : {v : Fin n // compOf y v = i.succ ∧ v ≠ y.1.2 i} =>
                    (treeG y.1.1.1).Adj x.1 z.1) p q →
                    Relation.TransGen (treeG y.1.1.1).Adj p.1 q.1 := by
                intro p q h; induction h with
                | single h1 => exact Relation.TransGen.single h1
                | tail _ h1 ih => exact Relation.TransGen.tail ih h1
              exact hno_forb flip a.1 b.1 (fun h => hne (Subtype.ext h)) hR (hlift _ _ ht) }
        let x : CompDecomp (n := n) H isNormal :=
          { comp := compOf y, u := y.1.2, hu := hcomp_u, T0 := T0, Trest := Trest }
        have hfv_eq : ∀ a : Fin k × Bool, freeVert x a = pOf flip a := by
          intro a
          refine Fin.cases (motive := fun c => (if a.2 then (H a.1).2 else (H a.1).1) = c →
              freeVert x a = pOf flip a)
            (fun hc => by
              have ha : a ∈ (outList H 0).toFinset := by
                rw [List.mem_toFinset, mem_outList_iff]; cases hb : a.2 <;>
                  simp only [hb, Bool.false_eq_true, ↓reduceIte] at hc ⊢ <;> exact hc
              exact freeVert_eq_T0 x a hc ha)
            (fun j hc => by
              have ha : a ∈ (outList H j.succ).toFinset := by
                rw [List.mem_toFinset, mem_outList_iff]; cases hb : a.2 <;>
                  simp only [hb, Bool.false_eq_true, ↓reduceIte] at hc ⊢ <;> exact hc
              exact freeVert_eq_Trest x a j hc ha)
            (if a.2 then (H a.1).2 else (H a.1).1) rfl
        have hG_adj : ∀ v w : Fin n, (assembleDigraph x).Adj v w ↔ y.1.1.1.Adj v w := by
          intro v w
          constructor
          · rintro (⟨_, _, h1⟩ | ⟨i, _, _, h1⟩ | ⟨i, rfl, rfl⟩ | ⟨i, hv, rfl⟩)
            · exact h1.1
            · exact h1.1
            · exact (hrRest_spec i).1
            · rcases hv with rfl | rfl
              · rw [hfv_eq]; exact hpOf_adj flip (i, false)
              · rw [hfv_eq]; exact hpOf_adj flip (i, true)
          · intro hvw
            by_cases hwret : IsReticulation y.1.1.1 w
            · obtain ⟨i, rfl⟩ := (y.2.2.2.2 w).mp hwret
              right; right; right; refine ⟨i, ?_, rfl⟩
              rcases (hp_set i v).mp hvw with rfl | rfl
              · by_cases hd : (H i).1 = (H i).2
                · cases hf : flip ⟨i, hd⟩
                  · left; rw [hfv_eq]; unfold pOf; simp [hd, hf]
                  · right; rw [hfv_eq]; unfold pOf; simp [hd, hf]
                · left; rw [hfv_eq]; unfold pOf; simp [hd]
              · by_cases hd : (H i).1 = (H i).2
                · cases hf : flip ⟨i, hd⟩
                  · right; rw [hfv_eq]; unfold pOf; simp [hd, hf]
                  · left; rw [hfv_eq]; unfold pOf; simp [hd, hf]
                · right; rw [hfv_eq]; unfold pOf; simp [hd]
            · have htw : (treeG y.1.1.1).Adj v w := ⟨hvw, hwret⟩
              have hcvw := htree_comp v w htw
              rcases hcv : compOf y v with ⟨cv, hcv_lt⟩
              cases cv with
              | zero => exact Or.inl ⟨hcv, hcvw.symm.trans hcv, htw⟩
              | succ j =>
                let idx : Fin k := ⟨j, Nat.lt_of_succ_lt_succ hcv_lt⟩
                have hwne : w ≠ y.1.2 idx := fun h => hwret (h ▸ (y.2.2.2.2 _).mpr ⟨idx, rfl⟩)
                by_cases hvu : v = y.1.2 idx
                · subst hvu
                  exact Or.inr (Or.inr (Or.inl ⟨idx, rfl, (hrRest_spec idx).2.2 w htw⟩))
                · exact Or.inr (Or.inl ⟨idx, ⟨hcv, hvu⟩, ⟨hcvw.symm.trans hcv, hwne⟩, htw⟩)
        have hG_eq : assembleDigraph x = y.1.1.1 := by
          rcases y with ⟨⟨⟨G_y, r_y⟩, u_y⟩, hy_p⟩
          cases G_y with | mk adj_y =>
          dsimp only [assembleDigraph]
          congr 1; funext v w; exact propext (hG_adj v w)
        exact ⟨x, Subtype.ext (Prod.ext (Prod.ext hG_eq rfl) rfl)⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        have hcomp_eq : compOf y = x.comp := by rw [← hx]; exact compOf_assemble hk hH x
        have hu_eq : y.1.2 = x.u := by rw [← hx]; rfl
        have hr_eq : y.1.1.2 = x.T0.r.1 := by rw [← hx]; rfl
        have hG_eq : y.1.1.1 = assembleDigraph x := by rw [← hx]; rfl
        have hfv_match : ∀ a : Fin k × Bool,
            pOf (fun i => decide (freeVert x (i.1, false) = pR i.1)) a = freeVert x a := by
          intro a
          have hadj_f : y.1.1.1.Adj (freeVert x (a.1, false)) (y.1.2 a.1) := by
            rw [hG_eq, hu_eq]; exact Or.inr (Or.inr (Or.inr ⟨a.1, Or.inl rfl, rfl⟩))
          have hadj_t : y.1.1.1.Adj (freeVert x (a.1, true)) (y.1.2 a.1) := by
            rw [hG_eq, hu_eq]; exact Or.inr (Or.inr (Or.inr ⟨a.1, Or.inr rfl, rfl⟩))
          have hne_ft : freeVert x (a.1, false) ≠ freeVert x (a.1, true) := fun h => by
            have := freeVert_inj x h; simp at this
          have hcf : compOf y (freeVert x (a.1, false)) = (H a.1).1 := by
            rw [hcomp_eq, freeVert_comp]; rfl
          have hct : compOf y (freeVert x (a.1, true)) = (H a.1).2 := by
            rw [hcomp_eq, freeVert_comp]; rfl
          rcases (hp_set a.1 _).mp hadj_f with hfL | hfR <;>
            rcases (hp_set a.1 _).mp hadj_t with htL | htR
          · exact absurd (hfL.trans htL.symm) hne_ft
          · unfold pOf
            by_cases hd : (H a.1).1 = (H a.1).2
            · simp only [hd, ↓reduceDIte, hfL, (hp_spec a.1).1, decide_false, Bool.xor_false]
              rcases a with ⟨a1, a2⟩; cases a2 <;> simp [hfL, htR]
            · simp only [hd, ↓reduceDIte]
              rcases a with ⟨a1, a2⟩; cases a2 <;> simp [hfL, htR]
          · unfold pOf
            by_cases hd : (H a.1).1 = (H a.1).2
            · simp only [hd, ↓reduceDIte, hfR, decide_true, Bool.xor_true]
              rcases a with ⟨a1, a2⟩; cases a2 <;> simp [hfR, htL]
            · -- Impossible since `compOf y (pR a.1) = (H a.1).2 ≠ (H a.1).1`!
              rw [hfR, (hp_spec a.1).2.2.2.2] at hcf; exact absurd hcf.symm hd
          · exact absurd (hfR.trans htR.symm) hne_ft
        have hrRest_eq : ∀ i : Fin k, rRest i = (x.Trest i).r.1 := by
          intro i
          refine ((hrRest_spec i).2.2 (x.Trest i).r.1 ⟨?_, ?_⟩).symm
          · rw [hG_eq, hu_eq]; exact Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩))
          · rw [hG_eq]; intro hret
            obtain ⟨j, hj⟩ := (assemble_valid hk hH x).2.2.2 _ |>.mp hret
            have hij : j = i := Fin.succ_injective _ ((x.hu j).symm.trans (hj ▸ (x.Trest i).r.2.1))
            subst j; exact (x.Trest i).r.2.2 hj.symm
        -- Compare the two `CompDecomp` structures using a dependent helper.
        have hdecomp_eq : ∀ (comp' : Fin n → Fin (k + 1)) (u' : Fin k → Fin n)
            (hu' : ∀ i, comp' (u' i) = i.succ)
            (T0' : FreeTree {v : Fin n // comp' v = 0} (outList H 0).toFinset
              (fun a b => compRel H isNormal a b = true))
            (Trest' : ∀ i : Fin k, FreeTree {v : Fin n // comp' v = i.succ ∧ v ≠ u' i}
              (outList H i.succ).toFinset (fun a b => compRel H isNormal a b = true))
            (hce : comp' = x.comp) (hue : u' = x.u),
            (∀ v w : {v : Fin n // x.comp v = 0},
              T0'.G.Adj ⟨v.1, by rw [hce]; exact v.2⟩ ⟨w.1, by rw [hce]; exact w.2⟩ ↔
                x.T0.G.Adj v w) →
            T0'.r.1 = x.T0.r.1 →
            (∀ a, (T0'.φ a).1 = (x.T0.φ a).1) →
            (∀ i (v w : {v : Fin n // x.comp v = i.succ ∧ v ≠ x.u i}),
              (Trest' i).G.Adj ⟨v.1, by rw [hce, hue]; exact v.2⟩
                ⟨w.1, by rw [hce, hue]; exact w.2⟩ ↔ (x.Trest i).G.Adj v w) →
            (∀ i, (Trest' i).r.1 = (x.Trest i).r.1) →
            (∀ i a, ((Trest' i).φ a).1 = ((x.Trest i).φ a).1) →
            (⟨comp', u', hu', T0', Trest'⟩ : CompDecomp H isNormal) = x := by
          intro comp' u' hu' T0' Trest' hce hue hG0 hr0 hφ0 hGi hri hφi
          cases x with | mk compx ux hux T0x Trestx =>
          dsimp at hce hue; subst hce; subst hue
          congr 1
          · exact freeTree_ext hG0 (Subtype.ext hr0) (funext fun a => Subtype.ext (hφ0 a))
          · funext i
            exact freeTree_ext (hGi i) (Subtype.ext (hri i)) (funext fun a => Subtype.ext (hφi i a))
        refine hdecomp_eq _ _ _ _ _ hcomp_eq hu_eq ?_ hr_eq ?_ ?_ hrRest_eq ?_
        · intro v w
          dsimp only [treeG]; rw [hG_eq]
          constructor
          · rintro ⟨(⟨_, _, h1⟩ | ⟨i, hi, _, _⟩ | ⟨i, hvi, _⟩ | ⟨i, _, hwi⟩), hnr⟩
            · exact h1
            · exact absurd (hi.1.symm.trans v.2) (Fin.succ_ne_zero i)
            · exact absurd ((x.hu i).symm.trans (hvi ▸ v.2)) (Fin.succ_ne_zero i)
            · exact absurd ((assemble_valid hk hH x).2.2.2 _ |>.mpr ⟨i, hwi.symm⟩) hnr
          · intro h1
            refine ⟨Or.inl ⟨v.2, w.2, h1⟩, fun hret => ?_⟩
            obtain ⟨i, hi⟩ := (assemble_valid hk hH x).2.2.2 _ |>.mp hret
            exact Fin.succ_ne_zero i ((x.hu i).symm.trans (hi ▸ w.2))
        · intro a
          dsimp only; rw [hfv_match a.1]
          have ha0 : (if a.1.2 then (H a.1.1).2 else (H a.1.1).1) = 0 := by
            have := (mem_outList_iff H 0 a.1).mp (List.mem_toFinset.mp a.2)
            cases hb : a.1.2 <;>
              simp only [hb, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;> exact this
          exact freeVert_eq_T0 x a.1 ha0 a.2
        · intro i v w
          dsimp only [treeG]; rw [hG_eq]
          constructor
          · rintro ⟨(⟨h0, _, _⟩ | ⟨j, hj, _, h1⟩ | ⟨j, hvj, _⟩ | ⟨j, _, hwj⟩), hnr⟩
            · exact absurd (h0.symm.trans v.2.1) (Fin.succ_ne_zero i).symm
            · have hji : j = i := Fin.succ_injective _ (hj.1.symm.trans v.2.1)
              subst j; exact h1
            · have hji : j = i := Fin.succ_injective _ ((x.hu j).symm.trans (hvj ▸ v.2.1))
              subst j; exact absurd hvj v.2.2
            · exact absurd ((assemble_valid hk hH x).2.2.2 _ |>.mpr ⟨j, hwj.symm⟩) hnr
          · intro h1
            refine ⟨Or.inr (Or.inl ⟨i, v.2, w.2, h1⟩), fun hret => ?_⟩
            obtain ⟨j, hj⟩ := (assemble_valid hk hH x).2.2.2 _ |>.mp hret
            have hji : j = i := Fin.succ_injective _ ((x.hu j).symm.trans (hj ▸ w.2.1))
            subst hji; exact w.2.2 hj.symm
        · intro i a
          dsimp only; rw [hfv_match a.1]
          have hai : (if a.1.2 then (H a.1.1).2 else (H a.1.1).1) = i.succ := by
            have := (mem_outList_iff H i.succ a.1).mp (List.mem_toFinset.mp a.2)
            cases hb : a.1.2 <;>
              simp only [hb, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;> exact this
          exact freeVert_eq_Trest x a.1 i hai a.2
      right_inv := fun flip => by
        funext i
        dsimp only
        have hfv : ∀ x' : CompDecomp (n := n) H isNormal,
            (∀ ha, (x'.T0.φ ⟨(i.1, false), ha⟩).1 = pOf flip (i.1, false)) →
            (∀ j ha, ((x'.Trest j).φ ⟨(i.1, false), ha⟩).1 = pOf flip (i.1, false)) →
            freeVert x' (i.1, false) = pOf flip (i.1, false) := fun x' h0 hrest =>
          Fin.cases (motive :=
            fun c => (H i.1).1 = c → freeVert x' (i.1, false) = pOf flip (i.1, false))
            (fun hc => by
              have ha : (i.1, false) ∈ (outList H 0).toFinset := by
                rw [List.mem_toFinset, mem_outList_iff]; exact hc
              exact (freeVert_eq_T0 x' (i.1, false) hc ha).trans (h0 ha))
            (fun j hc => by
              have ha : (i.1, false) ∈ (outList H j.succ).toFinset := by
                rw [List.mem_toFinset, mem_outList_iff]; exact hc
              exact (freeVert_eq_Trest x' (i.1, false) j hc ha).trans (hrest j ha))
            (H i.1).1 rfl
        rw [hfv _ (fun _ => rfl) (fun _ _ => rfl)]
        unfold pOf
        simp only [i.2, ↓reduceDIte, Bool.false_xor]
        cases hf : flip i
        · simp [(hp_spec i.1).1]
        · simp }
  rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, hDbl_card]

private lemma card_labNet_eq_sum_compDAG {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (isNormal : Bool) :
    (k.factorial : ℝ) *
      ((if isNormal then vertexLabelledNormalCount k n else vertexLabelledTreeChildCount k n : ℕ) :
        ℝ) =
    ∑ H ∈ (allValidCompDAGs k).toFinset,
      (1 / (2 : ℝ) ^ doubleCount H) * (Nat.card (CompDecomp (n := n) H isNormal) : ℝ) := by
  classical
  have h1 : Nat.card (LabNet k n isNormal) =
      ∑ H ∈ (allValidCompDAGs k).toFinset,
        Nat.card {y : LabNet k n isNormal // compDAGOf y = H} := by
    have : Fintype (LabNet k n isNormal) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := compDAGOf) (t := (allValidCompDAGs k).toFinset)
        (fun y _ => List.mem_toFinset.mpr ((mem_allValidCompDAGs_iff _).mpr (compDAGOf_valid y)))]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have h2 : ∀ H ∈ (allValidCompDAGs k).toFinset,
      Nat.card (CompDecomp (n := n) H isNormal) =
        2 ^ doubleCount H * Nat.card {y : LabNet k n isNormal // compDAGOf y = H} := by
    intro H hH
    have hHvalid : isValidCompDAG H = true :=
      (mem_allValidCompDAGs_iff H).mp (List.mem_toFinset.mp hH)
    have : Fintype (CompDecomp (n := n) H isNormal) := Fintype.ofFinite _
    have : Fintype (LabNet k n isNormal) := Fintype.ofFinite _
    have : Fintype {y : LabNet k n isNormal // compDAGOf y = H} := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise
        (f := fun x : CompDecomp (n := n) H isNormal =>
          (⟨assemble hk hHvalid x, compDAGOf_assemble hk hHvalid x⟩ :
            {y : LabNet k n isNormal // compDAGOf y = H}))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ y : {y : LabNet k n isNormal // compDAGOf y = H},
        (Finset.univ.filter fun x : CompDecomp (n := n) H isNormal =>
          (⟨assemble hk hHvalid x, compDAGOf_assemble hk hHvalid x⟩ :
            {y : LabNet k n isNormal // compDAGOf y = H}) = y).card = 2 ^ doubleCount H := by
      intro ⟨y, hy⟩
      have heq : (Finset.univ.filter fun x : CompDecomp (n := n) H isNormal =>
            (⟨assemble hk hHvalid x, compDAGOf_assemble hk hHvalid x⟩ :
              {y : LabNet k n isNormal // compDAGOf y = H}) = ⟨y, hy⟩).card =
          Nat.card {x : CompDecomp (n := n) H isNormal // assemble hk hHvalid x = y} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        congr 1; ext x; simp [Subtype.ext_iff]
      rw [heq]
      exact card_fiber_assemble hk hHvalid y hy
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
      Nat.card_eq_fintype_card]
  have hcast : ((k.factorial : ℝ) *
      ((if isNormal then vertexLabelledNormalCount k n else vertexLabelledTreeChildCount k n : ℕ) :
        ℝ)) =
      (Nat.card (LabNet k n isNormal) : ℝ) := by
    exact_mod_cast (card_labNet_eq k n isNormal).symm
  rw [hcast, h1]
  push_cast
  refine Finset.sum_congr rfl fun H hH => ?_
  rw [h2 H hH]
  push_cast
  have h2ne : (2 : ℝ) ^ doubleCount H ≠ 0 := by positivity
  field_simp [h2ne]

/-- Unified EGF theorem for `k ≥ 1` reticulations (Tree-Child or Normal) from
  a certified `QUS` target. -/
private lemma hasSum_of_checkSumCompDAGs {k : ℕ} (hk : 1 ≤ k) (isNormal : Bool) (target : QUS)
    (hchk : checkSumCompDAGs k isNormal target = true) {z : ℝ} (hz : 2 * z ^ 2 < 1) :
    HasSum
      (fun n : ℕ =>
        ((if isNormal then vertexLabelledNormalCount k n else vertexLabelledTreeChildCount k n : ℕ)
          : ℝ) *
          z ^ n / n.factorial)
      (target.eval z / (k.factorial : ℝ)) := by
  have hkfact : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hH_sum : ∀ H ∈ (allValidCompDAGs k).toFinset,
      HasSum (fun n : ℕ =>
          (1 / (2 : ℝ) ^ doubleCount H) *
            ((Nat.card (CompDecomp (n := n) H isNormal) : ℝ) / (n.factorial : ℝ) * z ^ n))
        ((1 / (2 : ℝ) ^ doubleCount H) *
          (freeTreeVal (outList H 0).toFinset (fun a b => compRel H isNormal a b = true) z *
            ∏ i : Fin k,
              (z * freeTreeVal (outList H i.succ).toFinset
                (fun a b => compRel H isNormal a b = true) z))) := by
    intro H _
    let f : Fin (k + 1) → ℕ → ℕ := compCount H isNormal
    let v : Fin (k + 1) → ℝ :=
      Fin.cases
        (freeTreeVal (outList H 0).toFinset (fun a b => compRel H isNormal a b = true) z)
        (fun i => z * freeTreeVal (outList H i.succ).toFinset
          (fun a b => compRel H isNormal a b = true) z)
    have hmul := (hasSum_multinomial_egf f v z
      (fun c => Fin.cases (hasSum_freeTreeCount _ _ hz).1
        (fun i => (hasSum_retCompCount _ _ hz).1) c)
      (fun c => Fin.cases (hasSum_freeTreeCount _ _ hz).2
        (fun i => (hasSum_retCompCount _ _ hz).2) c)).2
    rw [Fin.prod_univ_succ] at hmul
    refine (hmul.mul_left (1 / (2 : ℝ) ^ doubleCount H)).congr_fun fun n => ?_
    rw [card_compDecomp_eq]
  have htot := hasSum_sum hH_sum
  rw [← eval_checkSumCompDAGs hk isNormal target hchk hz]
  have htot' : HasSum (fun n : ℕ =>
        (k.factorial : ℝ) *
          (((if isNormal then vertexLabelledNormalCount k n
              else vertexLabelledTreeChildCount k n : ℕ) : ℝ) * z ^ n / n.factorial))
      (∑ H ∈ (allValidCompDAGs k).toFinset,
        (1 / (2 : ℝ) ^ doubleCount H) *
          freeTreeVal (outList H 0).toFinset (fun a b => compRel H isNormal a b = true) z *
          ∏ i : Fin k,
            (z * freeTreeVal (outList H i.succ).toFinset
              (fun a b => compRel H isNormal a b = true) z)) := by
    have heq_sum :
        (∑ H ∈ (allValidCompDAGs k).toFinset,
          (1 / (2 : ℝ) ^ doubleCount H) *
            (freeTreeVal (outList H 0).toFinset (fun a b => compRel H isNormal a b = true) z *
              ∏ i : Fin k,
                (z * freeTreeVal (outList H i.succ).toFinset
                  (fun a b => compRel H isNormal a b = true) z))) =
        (∑ H ∈ (allValidCompDAGs k).toFinset,
          (1 / (2 : ℝ) ^ doubleCount H) *
            freeTreeVal (outList H 0).toFinset (fun a b => compRel H isNormal a b = true) z *
            ∏ i : Fin k,
              (z * freeTreeVal (outList H i.succ).toFinset
                (fun a b => compRel H isNormal a b = true) z)) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [← heq_sum]
    refine htot.congr_fun fun n => ?_
    have hcard := card_labNet_eq_sum_compDAG hk n isNormal
    have hfn : (∑ H ∈ (allValidCompDAGs k).toFinset,
          (1 / (2 : ℝ) ^ doubleCount H) *
            ((Nat.card (CompDecomp (n := n) H isNormal) : ℝ) / (n.factorial : ℝ) * z ^ n)) =
        (k.factorial : ℝ) *
          (((if isNormal then vertexLabelledNormalCount k n
              else vertexLabelledTreeChildCount k n : ℕ) : ℝ) * z ^ n / n.factorial) := by
      calc ∑ H ∈ (allValidCompDAGs k).toFinset,
            (1 / (2 : ℝ) ^ doubleCount H) *
              ((Nat.card (CompDecomp (n := n) H isNormal) : ℝ) / (n.factorial : ℝ) * z ^ n)
          = (∑ H ∈ (allValidCompDAGs k).toFinset,
              (1 / (2 : ℝ) ^ doubleCount H) * (Nat.card (CompDecomp (n := n) H isNormal) : ℝ)) *
            z ^ n / (n.factorial : ℝ) := by
              rw [Finset.sum_mul, Finset.sum_div]
              refine Finset.sum_congr rfl fun _ _ => by ring
        _ = ((k.factorial : ℝ) *
              ((if isNormal then vertexLabelledNormalCount k n
                else vertexLabelledTreeChildCount k n : ℕ) : ℝ)) * z ^ n / (n.factorial : ℝ) := by
              rw [← hcard]
        _ = (k.factorial : ℝ) *
              (((if isNormal then vertexLabelledNormalCount k n
                  else vertexLabelledTreeChildCount k n : ℕ) : ℝ) * z ^ n / n.factorial) := by ring
    exact hfn.symm
  refine (htot'.div_const (k.factorial : ℝ)).congr_fun fun n => ?_
  rw [mul_div_cancel_left₀ _ hkfact]

end Stage3B

/-- **Generating functions of tree-child networks with one, two or three reticulations**
(Fuchs, Gittenberger and Mansouri, Eq. (3) with Theorem 1). For $k = 1, 2, 3$ and every real
$z$ with $2z^2 < 1$, the exponential generating function $T_k(z) = \sum_n T_{k,n} z^n/n!$ of the
vertex-labelled tree-child networks with $k$ reticulation vertices is

$$T_k(z) = z\,\frac{\tilde a_k^{[T]}(z^2) - \tilde b_k^{[T]}(z^2)\sqrt{1 - 2z^2}}
{(1 - 2z^2)^{2k - 1/2}},$$

with $\tilde a_1^{[T]}(z) = \tilde b_1^{[T]}(z) = z$; $\tilde a_2^{[T]}(z) = -z^4 + 8z^3$ and
$\tilde b_2^{[T]}(z) = 8z^3$; $\tilde a_3^{[T]}(z) = -35z^6 + 175z^5$ and
$\tilde b_3^{[T]}(z) = 34z^6 + 175z^5$. The sums converge for such $z$.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Eq. (3) and Theorem 1, whose polynomials for $k = 2, 3$ correct those of the earlier
asymptotic study. -/
theorem hasSum_treeChildGeneratingFunction (z : ℝ) (hz : 2 * z ^ 2 < 1) :
    (HasSum (fun n : ℕ => (vertexLabelledTreeChildCount 1 n : ℝ) * z ^ n / n.factorial)
      (z * (z ^ 2 - z ^ 2 * Real.sqrt (1 - 2 * z ^ 2)) /
        (1 - 2 * z ^ 2) ^ ((3 : ℝ) / 2))) ∧
    (HasSum (fun n : ℕ => (vertexLabelledTreeChildCount 2 n : ℝ) * z ^ n / n.factorial)
      (z * ((-(z ^ 2) ^ 4 + 8 * (z ^ 2) ^ 3) - 8 * (z ^ 2) ^ 3 * Real.sqrt (1 - 2 * z ^ 2)) /
        (1 - 2 * z ^ 2) ^ ((7 : ℝ) / 2))) ∧
    HasSum (fun n : ℕ => (vertexLabelledTreeChildCount 3 n : ℝ) * z ^ n / n.factorial)
      (z * ((-35 * (z ^ 2) ^ 6 + 175 * (z ^ 2) ^ 5) -
          (34 * (z ^ 2) ^ 6 + 175 * (z ^ 2) ^ 5) * Real.sqrt (1 - 2 * z ^ 2)) /
        (1 - 2 * z ^ 2) ^ ((11 : ℝ) / 2)) := by
  have hpos : 0 ≤ 1 - 2 * z ^ 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h := hasSum_of_checkSumCompDAGs (by omega : 1 ≤ 1) false targetTC1 qus_tc1_eq hz
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    convert h using 1
    rw [show ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) / 2 by norm_num, rpow_div_two_eq_sqrt_pow hpos 3]
    simp [targetTC1, QUS.eval, evalPoly]; ring
  · have h := hasSum_of_checkSumCompDAGs (by omega : 1 ≤ 2) false targetTC2 qus_tc2_eq hz
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    convert h using 1
    rw [show ((7 : ℝ) / 2) = ((7 : ℕ) : ℝ) / 2 by norm_num, rpow_div_two_eq_sqrt_pow hpos 7]
    simp [targetTC2, QUS.eval, evalPoly, Nat.factorial]; ring
  · have h := hasSum_of_checkSumCompDAGs (by omega : 1 ≤ 3) false targetTC3 qus_tc3_eq hz
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    convert h using 1
    rw [show ((11 : ℝ) / 2) = ((11 : ℕ) : ℝ) / 2 by norm_num, rpow_div_two_eq_sqrt_pow hpos 11]
    simp [targetTC3, QUS.eval, evalPoly, Nat.factorial]; ring

/-- **Generating functions of normal networks with one, two or three reticulations** (Fuchs,
Gittenberger and Mansouri, Eq. (5) with Theorem 2). For $k = 1, 2, 3$ and every real $z$ with
$2z^2 < 1$, the exponential generating function $N_k(z) = \sum_n N_{k,n} z^n/n!$ of the
vertex-labelled normal networks with $k$ reticulation vertices has the same shape as for
tree-child networks, with $\tilde a_1^{[N]}(z) = 2 - 3z$ and $\tilde b_1^{[N]}(z) = 2 - z$;
$\tilde a_2^{[N]}(z) = 11z^4 - 66z^3 + 50z^2 - 8z$ and
$\tilde b_2^{[N]}(z) = -28z^3 + 42z^2 - 8z$;
$\tilde a_3^{[N]}(z) = 877z^6 - 3065z^5 + 2392z^4 - 628z^3 + 64z^2$ and
$\tilde b_3^{[N]}(z) = 110z^6 - 1455z^5 + 1860z^4 - 564z^3 + 64z^2$.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Eq. (5) and Theorem 2, whose polynomials for $k = 2, 3$ correct those of the earlier
asymptotic study. -/
theorem hasSum_normalGeneratingFunction (z : ℝ) (hz : 2 * z ^ 2 < 1) :
    (HasSum (fun n : ℕ => (vertexLabelledNormalCount 1 n : ℝ) * z ^ n / n.factorial)
      (z * ((2 - 3 * z ^ 2) - (2 - z ^ 2) * Real.sqrt (1 - 2 * z ^ 2)) /
        (1 - 2 * z ^ 2) ^ ((3 : ℝ) / 2))) ∧
    (HasSum (fun n : ℕ => (vertexLabelledNormalCount 2 n : ℝ) * z ^ n / n.factorial)
      (z * ((11 * (z ^ 2) ^ 4 - 66 * (z ^ 2) ^ 3 + 50 * (z ^ 2) ^ 2 - 8 * z ^ 2) -
          (-28 * (z ^ 2) ^ 3 + 42 * (z ^ 2) ^ 2 - 8 * z ^ 2) * Real.sqrt (1 - 2 * z ^ 2)) /
        (1 - 2 * z ^ 2) ^ ((7 : ℝ) / 2))) ∧
    HasSum (fun n : ℕ => (vertexLabelledNormalCount 3 n : ℝ) * z ^ n / n.factorial)
      (z * ((877 * (z ^ 2) ^ 6 - 3065 * (z ^ 2) ^ 5 + 2392 * (z ^ 2) ^ 4 - 628 * (z ^ 2) ^ 3 +
            64 * (z ^ 2) ^ 2) -
          (110 * (z ^ 2) ^ 6 - 1455 * (z ^ 2) ^ 5 + 1860 * (z ^ 2) ^ 4 - 564 * (z ^ 2) ^ 3 +
            64 * (z ^ 2) ^ 2) * Real.sqrt (1 - 2 * z ^ 2)) /
        (1 - 2 * z ^ 2) ^ ((11 : ℝ) / 2)) := by
  have hpos : 0 ≤ 1 - 2 * z ^ 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h := hasSum_of_checkSumCompDAGs (by omega : 1 ≤ 1) true targetN1 qus_n1_eq hz
    simp only [↓reduceIte] at h
    convert h using 1
    rw [show ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) / 2 by norm_num, rpow_div_two_eq_sqrt_pow hpos 3]
    simp [targetN1, QUS.eval, evalPoly]; ring
  · have h := hasSum_of_checkSumCompDAGs (by omega : 1 ≤ 2) true targetN2 qus_n2_eq hz
    simp only [↓reduceIte] at h
    convert h using 1
    rw [show ((7 : ℝ) / 2) = ((7 : ℕ) : ℝ) / 2 by norm_num, rpow_div_two_eq_sqrt_pow hpos 7]
    simp [targetN2, QUS.eval, evalPoly, Nat.factorial]; ring
  · have h := hasSum_of_checkSumCompDAGs (by omega : 1 ≤ 3) true targetN3 qus_n3_eq hz
    simp only [↓reduceIte] at h
    convert h using 1
    rw [show ((11 : ℝ) / 2) = ((11 : ℕ) : ℝ) / 2 by norm_num, rpow_div_two_eq_sqrt_pow hpos 11]
    simp [targetN3, QUS.eval, evalPoly, Nat.factorial]; ring

/-! ### Stage 4: Coefficient extraction (Theorems 4, 5, and 7) -/

section Stage4

/-- Elementary power-series coefficient uniqueness on `(-r, r)`. -/
private lemma powerSeries_coeff_unique {c d : ℕ → ℝ} {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ∀ z : ℝ, |z| < r → HasSum (fun n => c n * z ^ n) (f z))
    (hd : ∀ z : ℝ, |z| < r → HasSum (fun n => d n * z ^ n) (f z)) :
    ∀ n : ℕ, c n = d n := by
  let a : ℕ → ℝ := fun n => c n - d n
  have ha : ∀ z : ℝ, |z| < r → HasSum (fun n => a n * z ^ n) 0 := fun z hz => by
    have h := (hc z hz).sub (hd z hz)
    rw [sub_self] at h
    exact h.congr_fun fun n => by simp [a, sub_mul]
  suffices ∀ n : ℕ, a n = 0 by intro n; linarith [this n]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    -- Bound the tail at `r / 2` to show `a n = 0`.
    have hr2_pos : 0 < r / 2 := half_pos hr
    have hr2_lt : |r / 2| < r := by rw [abs_of_pos hr2_pos]; linarith
    have hsum_r2 : Summable (fun m => a m * (r / 2) ^ m) := (ha (r / 2) hr2_lt).summable
    have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, |a m * (r / 2) ^ m| ≤ M := by
      have htend : Filter.Tendsto (fun m => a m * (r / 2) ^ m) Filter.atTop (nhds 0) :=
        hsum_r2.tendsto_atTop_zero
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
      let M' := max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
        fun m => |a m * (r / 2) ^ m|)
      refine ⟨M', le_trans zero_le_one (le_max_left _ _), fun m => ?_⟩
      by_cases hm : m ≤ N
      · exact le_trans (Finset.le_sup' (fun m => |a m * (r / 2) ^ m|)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))) (le_max_right _ _)
      · have h1 := hN m (by omega)
        rw [Real.dist_eq, sub_zero] at h1
        exact le_trans h1.le (le_max_left _ _)
    obtain ⟨M, hM_nn, hM⟩ := hbdd
    -- For any `0 < z ≤ r / 4`, `|a n| ≤ 2 * (M / (r / 2) ^ (n + 1)) * z`!
    by_contra hane
    have han_pos : 0 < |a n| := abs_pos.mpr hane
    let C : ℝ := 2 * M / (r / 2) ^ (n + 1)
    have hC_nn : 0 ≤ C := by positivity
    let z : ℝ := min (r / 4) (|a n| / (2 * (C + 1)))
    have hz_pos : 0 < z := lt_min (by linarith) (div_pos han_pos (by linarith))
    have hz_le_r4 : z ≤ r / 4 := min_le_left _ _
    have hz_lt_r : |z| < r := by rw [abs_of_pos hz_pos]; linarith
    have hz_div : z / (r / 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ hr2_pos]; linarith
    -- Shift `ha z hz_lt_r` by `n`: since `a k = 0` for `k < n`, we get `HasSum (fun m => a (n + m)
    -- * z ^ (n + m)) 0`.
    have hshift1 : HasSum (fun m => a (n + m) * z ^ (n + m)) 0 := by
      have h1 := (hasSum_nat_add_iff' n (f := fun m => a m * z ^ m)).mpr (ha z hz_lt_r)
      have hzero : ∑ k ∈ Finset.range n, a k * z ^ k = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [ih k (Finset.mem_range.mp hk), zero_mul]
      rw [hzero, sub_zero] at h1
      simpa [add_comm] using h1
    -- Divide by `z ^ n ≠ 0` and peel off `m = 0`:
    have hzn_ne : z ^ n ≠ 0 := pow_ne_zero n hz_pos.ne'
    have hshift2 : HasSum (fun m => a (n + m) * z ^ m) 0 := by
      have h1 := hshift1.div_const (z ^ n)
      rw [zero_div] at h1
      refine h1.congr_fun fun m => ?_
      rw [pow_add]; field_simp [hzn_ne]
    have htail : HasSum (fun m => a (n + 1 + m) * z ^ (m + 1)) (-a n) := by
      have h1 := (hasSum_nat_add_iff' 1 (f := fun m => a (n + m) * z ^ m)).mpr hshift2
      simp only [Finset.sum_range_one, add_zero, pow_zero, mul_one, zero_sub] at h1
      refine h1.congr_fun fun m => ?_
      have : n + (m + 1) = n + 1 + m := by omega
      rw [this]
    -- Bound each term `|a (n + 1 + m) * z ^ (m + 1)| ≤ (M / (r / 2) ^ (n + 1)) * z * (1 / 2) ^ m`.
    have hterm_le : ∀ m : ℕ, ‖a (n + 1 + m) * z ^ (m + 1)‖ ≤
        (M / (r / 2) ^ (n + 1)) * z * (1 / 2 : ℝ) ^ m := by
      intro m
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz_pos]
      have hrm : (r / 2) ^ (n + 1 + m) ≠ 0 := pow_ne_zero _ hr2_pos.ne'
      have h1 : |a (n + 1 + m)| * (r / 2) ^ (n + 1 + m) ≤ M := by
        simpa [abs_mul, abs_pow, abs_of_pos hr2_pos] using hM (n + 1 + m)
      have h2 : |a (n + 1 + m)| ≤ M / (r / 2) ^ (n + 1 + m) :=
        (le_div_iff₀ (pow_pos hr2_pos _)).mpr h1
      have h3 : (z / (r / 2)) ^ m ≤ (1 / 2 : ℝ) ^ m :=
        pow_le_pow_left₀ (by positivity) hz_div m
      calc |a (n + 1 + m)| * z ^ (m + 1)
          ≤ (M / (r / 2) ^ (n + 1 + m)) * z ^ (m + 1) :=
            mul_le_mul_of_nonneg_right h2 (pow_nonneg hz_pos.le _)
        _ = (M / (r / 2) ^ (n + 1)) * z * (z / (r / 2)) ^ m := by
            have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
            have hrne : r ^ m ≠ 0 := pow_ne_zero m hr.ne'
            have hr2 : (r / 2) ^ (n + 1) ≠ 0 := pow_ne_zero _ hr2_pos.ne'
            rw [pow_add, pow_succ, div_pow, div_pow, show (z / (r / 2)) ^ m =
              z ^ m / (r ^ m / 2 ^ m) by
              rw [div_pow, div_pow]]
            field_simp [h2ne, hrne, hr2]
            rw [pow_succ]; ring
        _ ≤ (M / (r / 2) ^ (n + 1)) * z * (1 / 2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
    have hgeom : HasSum (fun m : ℕ => (M / (r / 2) ^ (n + 1)) * z * (1 / 2 : ℝ) ^ m) (C * z) := by
      have h1 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((M / (r / 2) ^ (n + 1)) * z)
      convert h1 using 1
      dsimp only [C]; ring
    have hnorm_sum : Summable (fun m => ‖a (n + 1 + m) * z ^ (m + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom.summable
    have hle_Cz : |a n| ≤ C * z := by
      have h1 : ‖-a n‖ ≤ ∑' m, ‖a (n + 1 + m) * z ^ (m + 1)‖ := by
        rw [← htail.tsum_eq]; exact norm_tsum_le_tsum_norm hnorm_sum
      have h2 : ∑' m, ‖a (n + 1 + m) * z ^ (m + 1)‖ ≤ C * z := by
        rw [← hgeom.tsum_eq]
        exact hnorm_sum.tsum_le_tsum hterm_le hgeom.summable
      simpa [Real.norm_eq_abs] using h1.trans h2
    have hz_le2 : z ≤ |a n| / (2 * (C + 1)) := min_le_right _ _
    have h3 : C * z ≤ C * (|a n| / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hz_le2 hC_nn
    have h4 : C * (|a n| / (2 * (C + 1))) < |a n| := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    linarith

/-- Integer negative-power expansion: `∑' n, (n + m).choose m * 2 ^ n * u ^ n =
  (1 - 2 * u) ^ (-(m + 1))`. -/
private lemma hasSum_inv_one_sub_two_u_pow (m : ℕ) {u : ℝ} (hu : |2 * u| < 1) :
    Summable (fun n : ℕ => ‖((n + m).choose m : ℝ) * (2 : ℝ) ^ n * u ^ n‖) ∧
    HasSum (fun n : ℕ => ((n + m).choose m : ℝ) * (2 : ℝ) ^ n * u ^ n)
      (1 / (1 - 2 * u) ^ (m + 1)) := by
  induction m with
  | zero =>
    have h1 := hasSum_geometric_of_abs_lt_one hu
    have hnorm : Summable (fun n : ℕ => ‖(2 * u) ^ n‖) := by
      have := (hasSum_geometric_of_lt_one (abs_nonneg (2 * u)) hu).summable
      exact this.congr fun n => by rw [Real.norm_eq_abs, abs_pow]
    refine ⟨hnorm.congr fun n => by simp [mul_pow], ?_⟩
    simpa [mul_pow] using h1
  | succ m ih =>
    have h0 := hasSum_geometric_of_abs_lt_one hu
    have h0_norm : Summable (fun n : ℕ => ‖(2 * u) ^ n‖) := by
      have := (hasSum_geometric_of_lt_one (abs_nonneg (2 * u)) hu).summable
      exact this.congr fun n => by rw [Real.norm_eq_abs, abs_pow]
    have hconv_norm := summable_norm_sum_mul_antidiagonal_of_summable_norm ih.1 h0_norm
    have hconv_val : ∑' n, ∑ p ∈ Finset.antidiagonal n,
        (((p.1 + m).choose m : ℝ) * (2 : ℝ) ^ p.1 * u ^ p.1) * (2 * u) ^ p.2 =
        (1 / (1 - 2 * u) ^ (m + 1)) * (1 - 2 * u)⁻¹ := by
      rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ih.1 h0_norm,
        ih.2.tsum_eq, h0.tsum_eq]
    have hhockey : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (k + m).choose m =
      (n + (m + 1)).choose (m + 1) := by
      intro n; induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, ihn, show n + 1 + (m + 1) = (n + (m + 1)) + 1 by omega,
          Nat.choose_succ_succ, add_comm, show n + 1 + m = n + (m + 1) by omega]
    have hterm : ∀ n : ℕ, ∑ p ∈ Finset.antidiagonal n,
        (((p.1 + m).choose m : ℝ) * (2 : ℝ) ^ p.1 * u ^ p.1) * (2 * u) ^ p.2 =
        ((n + (m + 1)).choose (m + 1) : ℝ) * (2 : ℝ) ^ n * u ^ n := by
      intro n
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => (((a + m).choose m : ℝ) * (2 : ℝ) ^ a * u ^ a) * (2 * u) ^ b)]
      have h1 : ∀ k ∈ Finset.range (n + 1),
          (((k + m).choose m : ℝ) * (2 : ℝ) ^ k * u ^ k) * (2 * u) ^ (n - k) =
          ((k + m).choose m : ℝ) * ((2 : ℝ) ^ n * u ^ n) := by
        intro k hk
        have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [mul_pow]
        have h2 : (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) = (2 : ℝ) ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hkle]
        have hu' : u ^ k * u ^ (n - k) = u ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hkle]
        calc (((k + m).choose m : ℝ) * (2 : ℝ) ^ k * u ^ k) * ((2 : ℝ) ^ (n - k) * u ^ (n - k))
            = ((k +
              m).choose m : ℝ) * (((2 : ℝ) ^ k * (2 : ℝ) ^ (n - k)) * (u ^ k * u ^ (n - k))) := by
                ring
          _ = ((k + m).choose m : ℝ) * ((2 : ℝ) ^ n * u ^ n) := by rw [h2, hu']
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Nat.cast_sum, hhockey n, mul_assoc]
    refine ⟨hconv_norm.congr fun n => by rw [hterm n], ?_⟩
    have hgoal : (1 / (1 - 2 * u) ^ (m + 1)) * (1 - 2 * u)⁻¹ = 1 / (1 - 2 * u) ^ (m + 2) := by
      have hne : 1 - 2 * u ≠ 0 := by linarith [abs_lt.mp hu]
      rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]
      field_simp [hne]; ring
    rw [← hgoal, ← hconv_val]
    exact hconv_norm.of_norm.hasSum.congr_fun fun n => (hterm n).symm

/-- Helper for `(1 - 2u)^{-1/2}` via `Mathlib.Analysis.Analytic.Binomial`. -/
private lemma hasSum_inv_sqrt_one_sub_two_u {u : ℝ} (hu : |2 * u| < 1) :
    HasSum (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ)) * ((2 * n).choose n : ℝ) * u ^ n)
      (1 / Real.sqrt (1 - 2 * u)) := by
  have hfp := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -(1 / 2 : ℝ))
  have hmem : (-(2 * u) : ℝ) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_neg, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hu
  have hhas := hfp.hasSum hmem
  have hval : (1 + -(2 * u)) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (1 - 2 * u) := by
    rw [← sub_eq_add_neg, Real.rpow_neg (by linarith [abs_lt.mp hu]), Real.sqrt_eq_rpow, one_div]
    simp [one_div]
  rw [zero_add] at hhas
  rw [hval] at hhas
  -- Identify the `n`-th term: `(-1)^n * (-1/2).choose n * (2u)^n = 2^{-n} * (2n).choose n * u^n`.
  have hcoeff : ∀ n : ℕ, (-1 : ℝ) ^ n * Ring.choose (-(1 / 2 : ℝ)) n * (2 * u) ^ n =
      (2 : ℝ) ^ (-(n : ℤ)) * ((2 * n).choose n : ℝ) * u ^ n := by
    intro n
    rw [mul_pow]
    suffices h : (-1 : ℝ) ^ n * Ring.choose (-(1 / 2 : ℝ)) n * (2 : ℝ) ^ n =
        (2 : ℝ) ^ (-(n : ℤ)) * ((2 * n).choose n : ℝ) by
      calc (-1 : ℝ) ^ n * Ring.choose (-(1 / 2 : ℝ)) n * ((2 : ℝ) ^ n * u ^ n)
          = ((-1 : ℝ) ^ n * Ring.choose (-(1 / 2 : ℝ)) n * (2 : ℝ) ^ n) * u ^ n := by ring
        _ = (2 : ℝ) ^ (-(n : ℤ)) * ((2 * n).choose n : ℝ) * u ^ n := by rw [h]
    induction n with
    | zero => simp
    | succ n ih =>
      have hch_rec : Ring.choose (-(1 / 2 : ℝ)) (n + 1) =
          Ring.choose (-(1 / 2 : ℝ)) n * (-(1 / 2 : ℝ) - n) / (n + 1) := by
        have h1 := Ring.descPochhammer_eq_factorial_smul_choose (-(1 / 2 : ℝ)) (n + 1)
        have h2 := Ring.descPochhammer_eq_factorial_smul_choose (-(1 / 2 : ℝ)) n
        rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
          Polynomial.smeval_X, Polynomial.smeval_natCast, h2] at h1
        simp only [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1
        have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        rw [eq_div_iff hn1]
        have h3 : (n.factorial : ℝ) * (Ring.choose (-(1 / 2 : ℝ)) (n + 1) * ((n : ℝ) + 1)) =
            (n.factorial : ℝ) * (Ring.choose (-(1 / 2 : ℝ)) n * (-(1 / 2 : ℝ) - (n : ℝ))) := by
          linarith
        exact mul_left_cancel₀ hnf h3
      have hbin_rec : ((2 * (n + 1)).choose (n + 1) : ℝ) * (n + 1 : ℝ) =
          2 * (2 * n + 1 : ℝ) * ((2 * n).choose n : ℝ) := by
        have hnat : (2 * (n + 1)).choose (n + 1) * (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n :=
          by
          have h1 := Nat.add_one_mul_choose_eq (2 * n) n
          have h3 : (2 * n + 2).choose (n + 1) =
            (2 * n + 1).choose n + (2 * n + 1).choose (n + 1) :=
            Nat.choose_succ_succ (2 * n + 1) n
          have h4 : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
            rw [← Nat.choose_symm (by omega : n + 1 ≤ 2 * n + 1)]
            congr 1; omega
          have h5 : (2 * (n + 1)).choose (n + 1) = 2 * (2 * n + 1).choose n := by
            have : 2 * (n + 1) = 2 * n + 2 := by omega
            rw [this, h3, h4]; omega
          rw [h5, mul_assoc, ← h4, ← h1]; ring
        exact_mod_cast hnat
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hzpow : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(n : ℤ)) / 2 := by
        rw [Nat.cast_succ, neg_add, zpow_add₀ two_ne_zero, zpow_neg_one, div_eq_mul_inv]
      rw [hch_rec, pow_succ (-1 : ℝ), pow_succ (2 : ℝ), hzpow]
      have hstep : (-1 : ℝ) ^ n * (-1) * (Ring.choose (-(1 / 2 : ℝ)) n * (-(1 / 2) - ↑n) / (↑n +
        1)) *
            ((2 : ℝ) ^ n * 2) =
          ((-1 : ℝ) ^ n * Ring.choose (-(1 / 2 : ℝ)) n * (2 : ℝ) ^ n) * ((2 * ↑n + 1) / (↑n + 1)) :=
            by
        field_simp [hn1]; ring
      rw [hstep, ih]
      field_simp [hn1]
      linarith [hbin_rec]
  refine hhas.congr_fun fun n => ?_
  rw [binomialSeries_apply]
  simp only [List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [show (-(2 * u)) ^ n = (-1 : ℝ) ^ n * (2 * u) ^ n by rw [← mul_pow]; simp]
  rw [← hcoeff n]; ring

/-- Odd double-factorial factor `∏ j < m, (2n + 2j + 1) / (2j + 1)` for `(1 - 2u)^{-(m + 1/2)}`. -/
private noncomputable def halfBinomFactor : ℕ → ℕ → ℝ
  | 0, _ => 1
  | m + 1, n => halfBinomFactor m n * ((2 * (n : ℝ) + 2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 1))

private lemma hasSum_inv_one_sub_two_u_rpow_half (m : ℕ) {u : ℝ} (hu : |2 * u| < 1) :
    HasSum (fun n : ℕ =>
      (2 : ℝ) ^ (-(n : ℤ)) * ((2 * n).choose n : ℝ) * halfBinomFactor m n * u ^ n)
      (1 / (1 - 2 * u) ^ ((2 * m + 1 : ℝ) / 2)) := by
  have h1m2u_pos : 0 < 1 - 2 * u := by linarith [abs_lt.mp hu]
  induction m with
  | zero =>
    have h := hasSum_inv_sqrt_one_sub_two_u hu
    have hrpow : (1 - 2 * u) ^ ((2 * (0 : ℕ) + 1 : ℝ) / 2) = Real.sqrt (1 - 2 * u) := by
      simp [Real.sqrt_eq_rpow]
    rw [hrpow]
    simpa [halfBinomFactor] using h
  | succ m ih =>
    let a : ℕ → ℝ := fun n =>
      (2 : ℝ) ^ (-(n : ℤ)) * ((2 * n).choose n : ℝ) * halfBinomFactor (m + 1) n
    -- Step 1: `a n` is polynomially bounded by `C * (n + m + 1).choose (m + 1) * 2 ^ n`, hence
    -- summable!
    have hbin_le : ∀ n : ℕ, (2 : ℝ) ^ (-(n : ℤ)) * ((2 * n).choose n : ℝ) ≤ (2 : ℝ) ^ n := by
      intro n
      have hch : ((2 * n).choose n : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
        exact_mod_cast Nat.choose_le_two_pow (2 * n) n
      have hpow : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n := by
        rw [zpow_neg, zpow_natCast, show 2 * n = n + n by omega, pow_add]
        have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
        field_simp [h2n]
      calc (2 : ℝ) ^ (-(n : ℤ)) * ((2 * n).choose n : ℝ)
          ≤ (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (2 * n) :=
            mul_le_mul_of_nonneg_left hch (by positivity)
        _ = (2 : ℝ) ^ n := hpow
    have hfac_le : ∀ k n : ℕ, 0 ≤ halfBinomFactor k n ∧
        halfBinomFactor k n ≤ (2 * (k : ℝ) + 1) ^ k * ((n + k).choose k : ℝ) := by
      intro k
      induction k with
      | zero => intro n; simp [halfBinomFactor]
      | succ k ihk =>
        intro n
        obtain ⟨hnn, hle⟩ := ihk n
        have hstep_nn : 0 ≤ (2 * (n : ℝ) + 2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 1) := by positivity
        refine ⟨mul_nonneg hnn hstep_nn, ?_⟩
        -- `(2n + 2k + 1) / (2k + 1) ≤ (2k + 3) * (n + k + 1) / (k + 1)`
        have hchoose_ratio : ((n + (k + 1)).choose (k + 1) : ℝ) * (k + 1 : ℝ) =
            ((n + k).choose k : ℝ) * (n + k + 1 : ℝ) := by
          have hnat : (n + k + 1).choose (k + 1) * (k + 1) = (n + k + 1) * (n + k).choose k :=
            (Nat.add_one_mul_choose_eq (n + k) k).symm
          have : n + (k + 1) = n + k + 1 := by omega
          rw [this]; exact_mod_cast (by linarith : (n + k + 1).choose (k + 1) * (k + 1) =
            (n + k).choose k * (n + k + 1))
        have hrat : (2 * (n : ℝ) + 2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 1) ≤
            (2 * ((k + 1 : ℕ) : ℝ) + 1) * ((n + k + 1 : ℝ) / (k + 1 : ℝ)) := by
          rw [div_le_iff₀ (by positivity)]
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hk1]
          push_cast
          have hdiff : (2 * ((k : ℝ) + 1) + 1) * ((n : ℝ) + (k : ℝ) + 1) * (2 * (k : ℝ) + 1) -
              (2 * (n : ℝ) + 2 * (k : ℝ) + 1) * ((k : ℝ) + 1) =
              (4 * (k : ℝ) ^ 2 + 6 * (k : ℝ) + 1) * (n : ℝ) +
                (4 * (k : ℝ) ^ 3 + 10 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 2) := by ring
          have hnn : 0 ≤ (4 * (k : ℝ) ^ 2 + 6 * (k : ℝ) + 1) * (n : ℝ) +
              (4 * (k : ℝ) ^ 3 + 10 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 2) := by positivity
          linarith
        have hpow_le : (2 * (k : ℝ) + 1) ^ k ≤ (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ k :=
          pow_le_pow_left₀ (by positivity) (by push_cast; linarith) k
        calc halfBinomFactor (k + 1) n
            = halfBinomFactor k n * ((2 * (n : ℝ) + 2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 1)) := rfl
          _ ≤ ((2 * (k : ℝ) + 1) ^ k * ((n + k).choose k : ℝ)) *
                ((2 * ((k + 1 : ℕ) : ℝ) + 1) * ((n + k + 1 : ℝ) / (k + 1 : ℝ))) :=
              mul_le_mul hle hrat hstep_nn (by positivity)
          _ ≤ ((2 * ((k + 1 : ℕ) : ℝ) + 1) ^ k * ((n + k).choose k : ℝ)) *
                ((2 * ((k + 1 : ℕ) : ℝ) + 1) * ((n + k + 1 : ℝ) / (k + 1 : ℝ))) := by
              gcongr
          _ = (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ (k + 1) *
                (((n + k).choose k : ℝ) * (n + k + 1 : ℝ) / (k + 1 : ℝ)) := by
              rw [pow_succ]; ring
          _ = (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ (k + 1) * ((n + (k + 1)).choose (k + 1) : ℝ) := by
              rw [← hchoose_ratio, mul_div_cancel_right₀ _ (by positivity)]
    have hsum_a : Summable (fun n : ℕ => a n * u ^ n) := by
      have hdom := (hasSum_inv_one_sub_two_u_pow (m + 1) hu).1.mul_left
        ((2 * ((m + 1 : ℕ) : ℝ) + 1) ^ (m + 1))
      refine Summable.of_norm_bounded (g := fun n =>
        (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ (m + 1) *
          ‖((n + (m + 1)).choose (m + 1) : ℝ) * (2 : ℝ) ^ n * u ^ n‖) hdom fun n => ?_
      have ha_nn : 0 ≤ a n := mul_nonneg (by positivity) (hfac_le (m + 1) n).1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha_nn, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ((n + (m + 1)).choose (m + 1) : ℝ) * (2 : ℝ) ^ n)]
      have h1 : a n ≤ (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ (m + 1) *
          (((n + (m + 1)).choose (m + 1) : ℝ) * (2 : ℝ) ^ n) := by
        calc a n = ((2 : ℝ) ^ (-(n : ℤ)) * ((2 * n).choose n : ℝ)) * halfBinomFactor (m + 1) n :=
          rfl
          _ ≤ (2 : ℝ) ^ n * ((2 * ((m + 1 : ℕ) : ℝ) + 1) ^ (m + 1) * ((n + (m + 1)).choose (m +
            1) : ℝ)) :=
              mul_le_mul (hbin_le n) (hfac_le (m + 1) n).2 (hfac_le (m + 1) n).1 (by positivity)
          _ = _ := by ring
      calc a n * |u ^ n|
          ≤ ((2 * ((m + 1 : ℕ) : ℝ) + 1) ^ (m + 1) *
              (((n + (m + 1)).choose (m + 1) : ℝ) * (2 : ℝ) ^ n)) * |u ^ n| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = _ := by ring
    -- Step 2: Telescoping identity `a (n + 1) - 2 * a n = prev (n + 1)`!
    let prev : ℕ → ℝ := fun n =>
      (2 : ℝ) ^ (-(n : ℤ)) * ((2 * n).choose n : ℝ) * halfBinomFactor m n
    have htele : ∀ n : ℕ, a (n + 1) - 2 * a n = prev (n + 1) := by
      intro n
      have hfac_shift : ∀ k : ℕ, halfBinomFactor k n * (2 * (n : ℝ) + 2 * (k : ℝ) + 1) =
          halfBinomFactor k (n + 1) * (2 * (n : ℝ) + 1) := by
        intro k; induction k with
        | zero => simp [halfBinomFactor]
        | succ k ihk =>
          simp only [halfBinomFactor]
          have hk1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
          have h1 : halfBinomFactor k n * ((2 * ↑n + 2 * ↑k + 1) / (2 * ↑k + 1)) *
              (2 * ↑n + 2 * ↑(k + 1) + 1) =
              (halfBinomFactor k n * (2 * ↑n + 2 * ↑k + 1)) *
                ((2 * ↑(n + 1) + 2 * ↑k + 1) / (2 * ↑k + 1)) := by
            push_cast; field_simp [hk1]; ring
          rw [h1, ihk]; push_cast; ring
      have hbin_rec : ((2 * (n + 1)).choose (n + 1) : ℝ) * (n + 1 : ℝ) =
          2 * (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) := by
        have hnat : (2 * (n + 1)).choose (n + 1) * (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n :=
          by
          have h1 := Nat.add_one_mul_choose_eq (2 * n) n
          have h3 : (2 * n + 2).choose (n + 1) =
            (2 * n + 1).choose n + (2 * n + 1).choose (n + 1) :=
            Nat.choose_succ_succ (2 * n + 1) n
          have h4 : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
            rw [← Nat.choose_symm (by omega : n + 1 ≤ 2 * n + 1)]; congr 1; omega
          have h5 : (2 * (n + 1)).choose (n + 1) = 2 * (2 * n + 1).choose n := by
            have : 2 * (n + 1) = 2 * n + 2 := by omega
            rw [this, h3, h4]; omega
          rw [h5, mul_assoc, ← h4, ← h1]; ring
        exact_mod_cast hnat
      have hzpow : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(n : ℤ)) / 2 := by
        rw [Nat.cast_succ, neg_add, zpow_add₀ two_ne_zero, zpow_neg_one, div_eq_mul_inv]
      have h2m1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hratio : 2 * a n = a (n + 1) * (2 * ((n : ℝ) + 1) / (2 * (n : ℝ) + 2 * (m : ℝ) + 3)) :=
        by
        dsimp only [a]
        rw [hzpow]
        have hch : ((2 * (n + 1)).choose (n + 1) : ℝ) =
            2 * (2 * (n : ℝ) + 1) / (n + 1 : ℝ) * ((2 * n).choose n : ℝ) := by
          rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hn1]; linarith [hbin_rec]
        rw [hch]
        have hfs : halfBinomFactor (m + 1) n * (2 * (n : ℝ) + 2 * (m : ℝ) + 3) =
            halfBinomFactor (m + 1) (n + 1) * (2 * (n : ℝ) + 1) := by
          have := hfac_shift (m + 1); push_cast at this; linarith
        have h2m3 : (2 * (n : ℝ) + 2 * (m : ℝ) + 3) ≠ 0 := by positivity
        rw [← mul_div_assoc, eq_div_iff h2m3]
        calc 2 * ((2 : ℝ) ^ (-(n : ℤ)) * ((2 * n).choose n : ℝ) * halfBinomFactor (m + 1) n) *
              (2 * (n : ℝ) + 2 * (m : ℝ) + 3)
            = 2 * ((2 : ℝ) ^ (-(n : ℤ)) * ((2 * n).choose n : ℝ)) *
              (halfBinomFactor (m + 1) n * (2 * (n : ℝ) + 2 * (m : ℝ) + 3)) := by ring
          _ = 2 * ((2 : ℝ) ^ (-(n : ℤ)) * ((2 * n).choose n : ℝ)) *
              (halfBinomFactor (m + 1) (n + 1) * (2 * (n : ℝ) + 1)) := by rw [hfs]
          _ = (2 : ℝ) ^ (-(n : ℤ)) / 2 * (2 * (2 * (n : ℝ) + 1) / ((n : ℝ) +
            1) * ((2 * n).choose n : ℝ)) *
              halfBinomFactor (m + 1) (n + 1) * (2 * ((n : ℝ) + 1)) := by
              field_simp [hn1]
      rw [hratio]
      have h2m3 : (2 * (n : ℝ) + 2 * (m : ℝ) + 3) ≠ 0 := by positivity
      dsimp only [a, prev, halfBinomFactor]
      push_cast
      field_simp [h2m1, h2m3]
      ring
    -- Step 3: Multiply `L = ∑' n, a n * u ^ n` by `(1 - 2 * u)` to get `ih`!
    set L := ∑' n, a n * u ^ n
    have hL : HasSum (fun n => a n * u ^ n) L := hsum_a.hasSum
    have h2uL : HasSum (fun n => 2 * a n * u ^ (n + 1)) (2 * u * L) := by
      refine (hL.mul_left (2 * u)).congr_fun fun n => ?_; rw [pow_succ]; ring
    have hL_shift : HasSum (fun n => a (n + 1) * u ^ (n + 1)) (L - a 0) := by
      have h1 := (hasSum_nat_add_iff' 1 (f := fun n => a n * u ^ n)).mpr hL
      simpa using h1
    have hdiff : HasSum (fun n => prev (n + 1) * u ^ (n + 1)) (L - a 0 - 2 * u * L) := by
      refine (hL_shift.sub h2uL).congr_fun fun n => ?_
      rw [← sub_mul, htele n]
    have ha0 : a 0 = prev 0 := by
      simp only [a, prev, halfBinomFactor, Nat.cast_zero, mul_zero, zero_add]
      rw [div_self (by positivity : (2 * (m : ℝ) + 1) ≠ 0), mul_one]
    have hprev_shift : HasSum (fun n => prev (n + 1) * u ^ (n + 1))
        (1 / (1 - 2 * u) ^ ((2 * m + 1 : ℝ) / 2) - prev 0) := by
      have h1 := (hasSum_nat_add_iff' 1 (f := fun n => prev n * u ^ n)).mpr ih
      simpa using h1
    have heq := hdiff.unique hprev_shift
    have hL_eq : L = 1 / (1 - 2 * u) ^ ((2 * (m + 1 : ℕ) + 1 : ℝ) / 2) := by
      have h1 : (1 - 2 * u) * L = 1 / (1 - 2 * u) ^ ((2 * m + 1 : ℝ) / 2) := by linarith [ha0]
      have hpow : (1 - 2 * u) ^ ((2 * (m + 1 : ℕ) + 1 : ℝ) / 2) =
          (1 - 2 * u) * (1 - 2 * u) ^ ((2 * m + 1 : ℝ) / 2) := by
        have hexp : ((2 * ((m + 1 : ℕ) : ℝ) + 1) / 2) = 1 + (2 * (m : ℝ) + 1) / 2 := by
          push_cast; ring
        rw [hexp, Real.rpow_add h1m2u_pos, Real.rpow_one]
      have hne1 : 1 - 2 * u ≠ 0 := h1m2u_pos.ne'
      have hne2 : (1 - 2 * u) ^ ((2 * m + 1 : ℝ) / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos h1m2u_pos _).ne'
      rw [hpow]
      field_simp [hne1, hne2]
      have h1' : (1 - 2 * u) * L * (1 - 2 * u) ^ ((2 * m + 1 : ℝ) / 2) = 1 := by
        rw [h1, one_div_mul_cancel hne2]
      linarith
    rwa [← hL_eq]

/-- Shifted series helper: `HasSum (fun n => f n * u ^ n) S` implies
`HasSum (fun n => (if j ≤ n then f (n - j) else 0) * u ^ n) (u ^ j * S)`. -/
private lemma hasSum_shift_pow {f : ℕ → ℝ} {u S : ℝ} (j : ℕ)
    (h : HasSum (fun n => f n * u ^ n) S) :
    HasSum (fun n => (if j ≤ n then f (n - j) else 0) * u ^ n) (u ^ j * S) := by
  have h1 : HasSum (fun n => f n * u ^ (n + j)) (u ^ j * S) :=
    (h.mul_left (u ^ j)).congr_fun fun n => by rw [pow_add]; ring
  rw [← hasSum_nat_add_iff' j (f := fun n => (if j ≤ n then f (n - j) else 0) * u ^ n)]
  have hzero : ∑ k ∈ Finset.range j, (if j ≤ k then f (k - j) else 0) * u ^ k = 0 :=
    Finset.sum_eq_zero fun k hk => by
      have hlt : ¬ j ≤ k := not_le.mpr (Finset.mem_range.mp hk)
      simp [hlt]
  rw [hzero, sub_zero]
  refine h1.congr_fun fun n => ?_
  have hle : j ≤ n + j := Nat.le_add_left j n
  simp [hle]

/-- Odd power-series lift: `HasSum (fun n => g n * (z ^ 2) ^ n) S` implies
`HasSum (fun k => (if k % 2 = 1 then g (k / 2) else 0) * z ^ k) (z * S)`. -/
private lemma hasSum_odd_lift {g : ℕ → ℝ} {z S : ℝ}
    (h : HasSum (fun n => g n * (z ^ 2) ^ n) S) :
    HasSum (fun k : ℕ => (if k % 2 = 1 then g (k / 2) else 0) * z ^ k) (z * S) := by
  have h1 : HasSum (fun n => g n * z ^ (2 * n + 1)) (z * S) :=
    (h.mul_left z).congr_fun fun n => by rw [pow_succ, pow_mul]; ring
  have hinj : Function.Injective (fun n : ℕ => 2 * n + 1) := fun a b h => by dsimp at h; omega
  have hiff := hinj.hasSum_iff (f := fun k => (if k % 2 = 1 then g (k / 2) else 0) * z ^ k)
    (a := z * S)
    (fun k hk => by
      by_cases hodd : k % 2 = 1
      · exfalso; exact hk ⟨k / 2, by dsimp; omega⟩
      · simp [hodd])
  have h1' : HasSum ((fun k => (if k % 2 = 1 then g (k / 2) else 0) * z ^ k) ∘
      (fun n : ℕ => 2 * n + 1)) (z * S) := by
    refine h1.congr_fun fun n => ?_
    dsimp only [Function.comp_def]
    simp only [show (2 * n + 1) % 2 = 1 by omega, ↓reduceIte, show (2 * n + 1) / 2 = n by omega]
  exact hiff.mp h1'

/-- Step-down ratio for `2^{-n} * (2n).choose n`. -/
private lemma halfBinom_pred {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ (-((n - 1 : ℕ) : ℤ)) * ((2 * (n - 1)).choose (n - 1) : ℝ) =
      (2 : ℝ) ^ (-(n : ℤ)) * ((2 * n).choose n : ℝ) * ((n : ℝ) / (2 * (n : ℝ) - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  have hbin_rec : ((2 * (m + 1)).choose (m + 1) : ℝ) * (m + 1 : ℝ) =
      2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
    have hnat : (2 * (m + 1)).choose (m + 1) * (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
      have h1 := Nat.add_one_mul_choose_eq (2 * m) m
      have h3 : (2 * m + 2).choose (m + 1) = (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) :=
        Nat.choose_succ_succ (2 * m + 1) m
      have h4 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
        rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]; congr 1; omega
      have h5 : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose m := by
        have : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [this, h3, h4]; omega
      rw [h5, mul_assoc, ← h4, ← h1]; ring
    exact_mod_cast hnat
  have hzpow : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(m : ℤ)) / 2 := by
    rw [Nat.cast_succ, neg_add, zpow_add₀ two_ne_zero, zpow_neg_one, div_eq_mul_inv]
  have h2m1 : (2 * ((m + 1 : ℕ) : ℝ) - 1) ≠ 0 := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [hzpow, show (2 : ℝ) ^ (-(m : ℤ)) / 2 * ((2 * (m + 1)).choose (m + 1) : ℝ) *
      (((m + 1 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) - 1)) =
      (2 : ℝ) ^ (-(m : ℤ)) * (((2 * (m + 1)).choose (m + 1) : ℝ) *
        ((m + 1 : ℕ) : ℝ) / (2 * (2 * ((m + 1 : ℕ) : ℝ) - 1))) by field_simp [h2m1]]
  congr 1
  rw [eq_div_iff (by positivity : (2 : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) - 1) ≠ 0)]
  push_cast; linarith [hbin_rec]

/-- Generic coefficient extraction from `HasSum (fun k =>
  cnt k * z^k / k!) (z * (A(z²) - B(z²)√(1-2z²)) / (1-2z²)^{m+1/2})`. -/
private lemma extract_count_eq {cnt : ℕ → ℕ} {m : ℕ} (hm : 1 ≤ m)
    (P Q : List (ℝ × ℕ))
    (hEGF : ∀ z : ℝ, 2 * z ^ 2 < 1 →
      HasSum (fun k : ℕ => (cnt k : ℝ) * z ^ k / (k.factorial : ℝ))
        (z * ((P.map fun p => p.1 * (z ^ 2) ^ p.2).sum -
              (Q.map fun p => p.1 * (z ^ 2) ^ p.2).sum * Real.sqrt (1 - 2 * z ^ 2)) /
          (1 - 2 * z ^ 2) ^ ((2 * m + 1 : ℝ) / 2))) :
    ∀ n : ℕ, (cnt (2 * n + 1) : ℝ) = ((2 * n + 1).factorial : ℝ) *
      ((P.map fun p => p.1 *
          if p.2 ≤ n then (2 : ℝ) ^ (-((n - p.2 : ℕ) : ℤ)) *
            ((2 * (n - p.2)).choose (n - p.2) : ℝ) * halfBinomFactor m (n - p.2) else 0).sum -
       (Q.map fun p => p.1 *
          if p.2 ≤ n then (((n - p.2) + (m - 1)).choose (m - 1) : ℝ) *
            (2 : ℝ) ^ (n - p.2) else 0).sum) := by
  let gP : ℕ → ℝ := fun n => (P.map fun p => p.1 *
    if p.2 ≤ n then (2 : ℝ) ^ (-((n - p.2 : ℕ) : ℤ)) *
      ((2 * (n - p.2)).choose (n - p.2) : ℝ) * halfBinomFactor m (n - p.2) else 0).sum
  let gQ : ℕ → ℝ := fun n => (Q.map fun p => p.1 *
    if p.2 ≤ n then (((n - p.2) + (m - 1)).choose (m - 1) : ℝ) *
      (2 : ℝ) ^ (n - p.2) else 0).sum
  let d : ℕ → ℝ := fun k => if k % 2 = 1 then gP (k / 2) - gQ (k / 2) else 0
  have hd_hasSum : ∀ z : ℝ, |z| < 1 / 2 →
      HasSum (fun k : ℕ => d k * z ^ k)
        (z * ((P.map fun p => p.1 * (z ^ 2) ^ p.2).sum -
              (Q.map fun p => p.1 * (z ^ 2) ^ p.2).sum * Real.sqrt (1 - 2 * z ^ 2)) /
          (1 - 2 * z ^ 2) ^ ((2 * m + 1 : ℝ) / 2)) := by
    intro z hz
    have hu : |2 * z ^ 2| < 1 := by
      have h1 : z ^ 2 < 1 / 4 := by
        have hlt := abs_lt.mp hz
        nlinarith
      rw [abs_of_nonneg (by positivity)]; linarith
    have h1m_pos : 0 < 1 - 2 * z ^ 2 := by linarith [abs_lt.mp hu]
    have hP_sum : HasSum (fun n : ℕ => gP n * (z ^ 2) ^ n)
        ((P.map fun p => p.1 * (z ^ 2) ^ p.2).sum / (1 - 2 * z ^ 2) ^ ((2 * m + 1 : ℝ) / 2)) := by
      have hlist : ∀ L : List (ℝ × ℕ),
          HasSum (fun n : ℕ => (L.map fun p => p.1 *
            if p.2 ≤ n then (2 : ℝ) ^ (-((n - p.2 : ℕ) : ℤ)) *
              ((2 * (n - p.2)).choose (n - p.2) : ℝ) * halfBinomFactor m (n - p.2) else 0).sum *
              (z ^ 2) ^ n)
            ((L.map fun p => p.1 * (z ^ 2) ^ p.2).sum / (1 - 2 * z ^ 2) ^ ((2 * m + 1 : ℝ) / 2)) :=
              by
        intro L; induction L with
        | nil => simp [hasSum_zero]
        | cons p ps ih =>
          have h1 := (hasSum_shift_pow p.2 (hasSum_inv_one_sub_two_u_rpow_half m hu)).mul_left p.1
          have hadd := h1.add ih
          have hsum_eq : p.1 * ((z ^ 2) ^ p.2 * (1 / (1 - 2 * z ^ 2) ^ ((2 * m + 1 : ℝ) / 2))) +
              (ps.map fun p => p.1 * (z ^ 2) ^ p.2).sum / (1 - 2 * z ^ 2) ^ ((2 * m + 1 : ℝ) / 2) =
              ((p :: ps).map fun p => p.1 * (z ^ 2) ^ p.2).sum /
                (1 - 2 * z ^ 2) ^ ((2 * m + 1 : ℝ) / 2) := by
            simp only [List.map_cons, List.sum_cons]; ring
          rw [← hsum_eq]
          refine hadd.congr_fun fun n => ?_
          simp only [List.map_cons, List.sum_cons, add_mul]; ring
      exact hlist P
    have hQ_sum : HasSum (fun n : ℕ => gQ n * (z ^ 2) ^ n)
        ((Q.map fun p => p.1 * (z ^ 2) ^ p.2).sum / (1 - 2 * z ^ 2) ^ m) := by
      have hlist : ∀ L : List (ℝ × ℕ),
          HasSum (fun n : ℕ => (L.map fun p => p.1 *
            if p.2 ≤ n then (((n - p.2) + (m - 1)).choose (m - 1) : ℝ) *
              (2 : ℝ) ^ (n - p.2) else 0).sum * (z ^ 2) ^ n)
            ((L.map fun p => p.1 * (z ^ 2) ^ p.2).sum / (1 - 2 * z ^ 2) ^ m) := by
        intro L; induction L with
        | nil => simp [hasSum_zero]
        | cons p ps ih =>
          have hm1 : (m - 1) + 1 = m := by omega
          have h0 := (hasSum_inv_one_sub_two_u_pow (m - 1) hu).2
          rw [hm1] at h0
          have h1 := (hasSum_shift_pow p.2 h0).mul_left p.1
          have hadd := h1.add ih
          have hsum_eq : p.1 * ((z ^ 2) ^ p.2 * (1 / (1 - 2 * z ^ 2) ^ m)) +
              (ps.map fun p => p.1 * (z ^ 2) ^ p.2).sum / (1 - 2 * z ^ 2) ^ m =
              ((p :: ps).map fun p => p.1 * (z ^ 2) ^ p.2).sum / (1 - 2 * z ^ 2) ^ m := by
            simp only [List.map_cons, List.sum_cons]; ring
          rw [← hsum_eq]
          refine hadd.congr_fun fun n => ?_
          simp only [List.map_cons, List.sum_cons, add_mul]; ring
      exact hlist Q
    have hsub := hasSum_odd_lift ((hP_sum.sub hQ_sum).congr_fun fun n => sub_mul _ _ _)
    convert hsub using 1
    have hrpow : (1 - 2 * z ^ 2) ^ ((2 * m + 1 : ℝ) / 2) =
        (1 - 2 * z ^ 2) ^ m * Real.sqrt (1 - 2 * z ^ 2) := by
      rw [show ((2 * (m : ℝ) + 1) / 2) = ((2 * m + 1 : ℕ) : ℝ) / 2 by push_cast; ring,
        rpow_div_two_eq_sqrt_pow h1m_pos.le (2 * m + 1), pow_succ, pow_mul,
        Real.sq_sqrt h1m_pos.le]
    have hs_ne : Real.sqrt (1 - 2 * z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1m_pos).ne'
    have hm_ne : (1 - 2 * z ^ 2) ^ m ≠ 0 := pow_ne_zero m h1m_pos.ne'
    rw [hrpow]
    set sP := (P.map fun p => p.1 * (z ^ 2) ^ p.2).sum
    set sQ := (Q.map fun p => p.1 * (z ^ 2) ^ p.2).sum
    calc z * (sP - sQ * Real.sqrt (1 - 2 * z ^ 2)) /
          ((1 - 2 * z ^ 2) ^ m * Real.sqrt (1 - 2 * z ^ 2))
        = z * sP / ((1 - 2 * z ^ 2) ^ m * Real.sqrt (1 - 2 * z ^ 2)) -
          (z * sQ * Real.sqrt (1 - 2 * z ^ 2)) / ((1 - 2 * z ^ 2) ^ m * Real.sqrt (1 -
            2 * z ^ 2)) := by ring
      _ = z * (sP / ((1 - 2 * z ^ 2) ^ m * Real.sqrt (1 - 2 * z ^ 2))) -
          z * (sQ / (1 - 2 * z ^ 2) ^ m) := by
            rw [mul_div_mul_right _ _ hs_ne]; ring
      _ = z * (sP / ((1 - 2 * z ^ 2) ^ m * Real.sqrt (1 - 2 * z ^ 2)) -
          sQ / (1 - 2 * z ^ 2) ^ m) := by ring
  have huniq := powerSeries_coeff_unique (c := fun k => (cnt k : ℝ) / (k.factorial : ℝ)) (d := d)
    (r := 1 / 2) (by norm_num)
    (fun z hz => by
      have hz2 : 2 * z ^ 2 < 1 := by have hlt := abs_lt.mp hz; nlinarith
      exact (hEGF z hz2).congr_fun fun k => by ring)
    hd_hasSum
  intro n
  have h := huniq (2 * n + 1)
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp only [d, hmod, ↓reduceIte, hdiv] at h
  have hfact : ((2 * n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact (div_eq_iff hfact).mp h |>.trans (mul_comm _ _)

/-- Helper to cast `choose (n +
  k) k` to `ℝ` as a polynomial in `n` for small `k ∈ {0, 1, 2, 3, 4}`. -/
private lemma choose_add_zero_real (n : ℕ) : ((n + 0).choose 0 : ℝ) = 1 := by simp
private lemma choose_add_two_real (n : ℕ) :
    ((n + 2).choose 2 : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 := by
  have h : (n + 2).choose 2 * 2 = (n + 2) * (n + 1) := by
    rw [Nat.choose_two_right]; have := Nat.div_mul_cancel (Nat.even_mul_pred_self (n + 2)).two_dvd
    simpa [Nat.add_sub_cancel] using this
  have hr : ((n + 2).choose 2 : ℝ) * 2 = ((n : ℝ) + 2) * ((n : ℝ) + 1) := by exact_mod_cast h
  linarith
private lemma choose_add_four_real (n : ℕ) :
    ((n + 4).choose 4 : ℝ) =
      ((n : ℝ) + 4) * ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) / 24 := by
  have h : (n + 4).choose 4 * 24 = (n + 4) * (n + 3) * (n + 2) * (n + 1) := by
    have h4 := Nat.choose_mul_factorial_mul_factorial (by omega : 4 ≤ n + 4)
    have hfact : (n + 4).factorial = (n + 4) * (n + 3) * (n + 2) * (n + 1) * n.factorial := by
      simp only [Nat.factorial_succ]; ring
    rw [Nat.add_sub_cancel, hfact] at h4
    have hpos : 0 < n.factorial := Nat.factorial_pos n
    have h24 : Nat.factorial 4 = 24 := by decide
    rw [h24] at h4
    nlinarith
  have hr : ((n + 4).choose 4 : ℝ) * 24 =
      ((n : ℝ) + 4) * ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) := by exact_mod_cast h
  linarith

private lemma halfBinomFactor_one (n : ℕ) : halfBinomFactor 1 n = 2 * (n : ℝ) + 1 := by
  simp [halfBinomFactor]
private lemma halfBinomFactor_three (n : ℕ) :
    halfBinomFactor 3 n = (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 5) / 15 := by
  simp [halfBinomFactor]; ring
private lemma halfBinomFactor_five (n : ℕ) :
    halfBinomFactor 5 n =
      (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 5) *
        (2 * (n : ℝ) + 7) * (2 * (n : ℝ) + 9) / 945 := by
  simp [halfBinomFactor]; ring

/-- Step-down `2^{-(n - j)} * (2(n - j)).choose (n - j)` for `j = 1..6` in terms of `B n =
  2^{-n} * (2n).choose n`. -/
private lemma halfBinom_sub_two {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ^ (-((n - 2 : ℕ) : ℤ)) * ((2 * (n - 2)).choose (n - 2) : ℝ) =
      (2 : ℝ) ^ (-(n : ℤ)) * ((2 * n).choose n : ℝ) *
        ((n : ℝ) * ((n : ℝ) - 1) / ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3))) := by
  have h1 := halfBinom_pred (n := n - 1) (by omega)
  have h2 := halfBinom_pred (n := n) (by omega)
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub] at h1
  rw [h1, h2, mul_assoc, div_mul_div_comm]
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  rw [hn1]; congr 1; congr 1; ring

private lemma halfBinom_sub_three {n : ℕ} (hn : 3 ≤ n) :
    (2 : ℝ) ^ (-((n - 3 : ℕ) : ℤ)) * ((2 * (n - 3)).choose (n - 3) : ℝ) =
      (2 : ℝ) ^ (-(n : ℤ)) * ((2 * n).choose n : ℝ) *
        ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) /
          ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5))) := by
  have h1 := halfBinom_pred (n := n - 2) (by omega)
  have h2 := halfBinom_sub_two (n := n) (by omega)
  have hsub : n - 2 - 1 = n - 3 := by omega
  rw [hsub] at h1
  rw [h1, h2, mul_assoc, div_mul_div_comm]
  have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_ofNat]
  rw [hn2]; congr 1; congr 1; ring

private lemma halfBinom_sub_four {n : ℕ} (hn : 4 ≤ n) :
    (2 : ℝ) ^ (-((n - 4 : ℕ) : ℤ)) * ((2 * (n - 4)).choose (n - 4) : ℝ) =
      (2 : ℝ) ^ (-(n : ℤ)) * ((2 * n).choose n : ℝ) *
        ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) /
          ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 7))) := by
  have h1 := halfBinom_pred (n := n - 3) (by omega)
  have h2 := halfBinom_sub_three (n := n) (by omega)
  have hsub : n - 3 - 1 = n - 4 := by omega
  rw [hsub] at h1
  rw [h1, h2, mul_assoc, div_mul_div_comm]
  have hn3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
    rw [Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_ofNat]
  rw [hn3]; congr 1; congr 1; ring

private lemma halfBinom_sub_five {n : ℕ} (hn : 5 ≤ n) :
    (2 : ℝ) ^ (-((n - 5 : ℕ) : ℤ)) * ((2 * (n - 5)).choose (n - 5) : ℝ) =
      (2 : ℝ) ^ (-(n : ℤ)) * ((2 * n).choose n : ℝ) *
        ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) /
          ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) *
            (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 9))) := by
  have h1 := halfBinom_pred (n := n - 4) (by omega)
  have h2 := halfBinom_sub_four (n := n) (by omega)
  have hsub : n - 4 - 1 = n - 5 := by omega
  rw [hsub] at h1
  rw [h1, h2, mul_assoc, div_mul_div_comm]
  have hn4 : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by
    rw [Nat.cast_sub (show 4 ≤ n by omega), Nat.cast_ofNat]
  rw [hn4]; congr 1; congr 1; ring

private lemma halfBinom_sub_six {n : ℕ} (hn : 6 ≤ n) :
    (2 : ℝ) ^ (-((n - 6 : ℕ) : ℤ)) * ((2 * (n - 6)).choose (n - 6) : ℝ) =
      (2 : ℝ) ^ (-(n : ℤ)) * ((2 * n).choose n : ℝ) *
        ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * ((n : ℝ) - 5) /
          ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) *
            (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 9) * (2 * (n : ℝ) - 11))) := by
  have h1 := halfBinom_pred (n := n - 5) (by omega)
  have h2 := halfBinom_sub_five (n := n) (by omega)
  have hsub : n - 5 - 1 = n - 6 := by omega
  rw [hsub] at h1
  rw [h1, h2, mul_assoc, div_mul_div_comm]
  have hn5 : ((n - 5 : ℕ) : ℝ) = (n : ℝ) - 5 := by
    rw [Nat.cast_sub (show 5 ≤ n by omega), Nat.cast_ofNat]
  rw [hn5]; congr 1; congr 1; ring

private lemma two_pow_sub_real {n j : ℕ} (h : j ≤ n) :
    (2 : ℝ) ^ (n - j) = (2 : ℝ) ^ n / (2 : ℝ) ^ j := by
  have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
  rw [eq_div_iff h2, ← pow_add, Nat.sub_add_cancel h]

end Stage4

/-- **Explicit counts of tree-child networks with one, two or three reticulations** (Fuchs,
Gittenberger and Mansouri, Eq. (4) with Theorem 3). Extracting the coefficients of the
generating functions,

$$T_{k,2n+1} = (2n+1)!\Bigl(2^{-n}\binom{2n}{n}\tilde r_k^{[T]}(n)
- 2^n\,\tilde p_k^{[T]}(n)\Bigr),$$

with $\tilde r_1^{[T]}(n) = n$ and $\tilde p_1^{[T]}(n) = \tfrac12$;
$\tilde r_2^{[T]}(n) = \frac{n(n-1)(n-2)(3n-1)}{3(2n-1)}$ and
$\tilde p_2^{[T]}(n) = \tfrac12 (n-1)(n-2)$;
$\tilde r_3^{[T]}(n) = \frac{n^2(n-1)(n-2)(n-3)(n-4)}{3(2n-1)}$ and
$\tilde p_3^{[T]}(n) = \tfrac{1}{192}(n-2)(n-3)(n-4)(48n-65)$. The formulas are stated for
$n \ge 1$ when $k = 1, 2$ and for $n \ge 2$ when $k = 3$, where the source prints no range: at
$n = 1$ the $k = 3$ right-hand side is $-\tfrac{17}{16}\cdot 3!$ rather than the count $0$.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Eq. (4) and Theorem 3; the range of $n$ is derived here from the generating functions of
Theorem 1. -/
theorem vertexLabelledTreeChildCount_eq (n : ℕ) (hn : 1 ≤ n) :
    ((vertexLabelledTreeChildCount 1 (2 * n + 1) : ℚ) =
      (2 * n + 1).factorial *
        ((2 : ℚ) ^ (-(n : ℤ)) * (2 * n).choose n * n - 2 ^ n * (1 / 2))) ∧
    ((vertexLabelledTreeChildCount 2 (2 * n + 1) : ℚ) =
      (2 * n + 1).factorial *
        ((2 : ℚ) ^ (-(n : ℤ)) * (2 * n).choose n *
            ((n * (n - 1) * (n - 2) * (3 * n - 1)) / (3 * (2 * n - 1))) -
          2 ^ n * ((1 / 2) * (n - 1) * (n - 2)))) ∧
    (2 ≤ n →
      (vertexLabelledTreeChildCount 3 (2 * n + 1) : ℚ) =
        (2 * n + 1).factorial *
          ((2 : ℚ) ^ (-(n : ℤ)) * (2 * n).choose n *
              ((n ^ 2 * (n - 1) * (n - 2) * (n - 3) * (n - 4)) / (3 * (2 * n - 1))) -
            2 ^ n * ((1 / 192) * (n - 2) * (n - 3) * (n - 4) * (48 * n - 65)))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- k = 1
    apply Rat.cast_injective (α := ℝ)
    push_cast
    have h := extract_count_eq (m := 1) le_rfl [(1, 1)] [(1, 1)] (fun z hz => by
      have h1 := (hasSum_treeChildGeneratingFunction z hz).1
      convert h1 using 1; simp; norm_num) n
    rw [h]
    congr 1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hn, ↓reduceIte,
      one_mul, Nat.sub_self, Nat.choose_zero_right, halfBinomFactor_one]
    rw [halfBinom_pred hn, two_pow_sub_real hn, pow_one, Nat.cast_sub hn, Nat.cast_one]
    have h2n1 : (2 * (n : ℝ) - 1) ≠ 0 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hlin : ((n : ℝ) / (2 * (n : ℝ) - 1)) * (2 * ((n : ℝ) - 1) + 1) = (n : ℝ) := by
      rw [show 2 * ((n : ℝ) - 1) + 1 = 2 * (n : ℝ) - 1 by ring, div_mul_cancel₀ _ h2n1]
    rw [mul_assoc, hlin]; ring
  · -- k = 2
    apply Rat.cast_injective (α := ℝ)
    push_cast
    have h := extract_count_eq (m := 3) (by omega) [(-1, 4), (8, 3)] [(8, 3)] (fun z hz => by
      have h2 := (hasSum_treeChildGeneratingFunction z hz).2.1
      convert h2 using 1; simp; norm_num) n
    rw [h]
    by_cases hn4 : 4 ≤ n
    · congr 1
      have hn3 : 3 ≤ n := by omega
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hn4, hn3,
        ↓reduceIte, Nat.reduceSub, halfBinomFactor_three, choose_add_two_real]
      rw [halfBinom_sub_four hn4, halfBinom_sub_three hn3, two_pow_sub_real hn3,
        Nat.cast_sub hn4, Nat.cast_sub hn3, Nat.cast_ofNat, Nat.cast_ofNat]
      have hn' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have h1 : 0 < 2 * (n : ℝ) - 1 := by linarith
      have h3 : 0 < 2 * (n : ℝ) - 3 := by linarith
      have h5 : 0 < 2 * (n : ℝ) - 5 := by linarith
      have h7 : 0 < 2 * (n : ℝ) - 7 := by linarith
      have hR : (-1 : ℝ) * (((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) /
            ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 7))) *
            ((2 * ((n : ℝ) - 4) + 1) * (2 * ((n : ℝ) - 4) + 3) * (2 * ((n : ℝ) - 4) + 5) / 15)) +
          8 * (((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) /
            ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5))) *
            ((2 * ((n : ℝ) - 3) + 1) * (2 * ((n : ℝ) - 3) + 3) * (2 * ((n : ℝ) - 3) + 5) / 15)) =
          ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (3 * (n : ℝ) - 1)) / (3 * (2 * (n : ℝ) - 1)) :=
            by
        have ht4 : ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) /
              ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 7))) *
              ((2 * ((n : ℝ) - 4) + 1) * (2 * ((n : ℝ) - 4) + 3) * (2 * ((n : ℝ) - 4) + 5) / 15) =
            (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / (15 * (2 * (n : ℝ) - 1)) := by
          have hc : (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 7) ≠ 0 := by positivity
          rw [div_mul_div_comm,
            show (2 * ((n : ℝ) - 4) + 1) * (2 * ((n : ℝ) - 4) + 3) * (2 * ((n : ℝ) - 4) + 5) =
              (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 7) by ring,
            show (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) -
              7) * 15 =
              (15 * (2 * (n : ℝ) - 1)) * ((2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) -
                7)) by ring,
            mul_div_mul_right _ _ hc]
        have ht3 : ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) /
              ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5))) *
              ((2 * ((n : ℝ) - 3) + 1) * (2 * ((n : ℝ) - 3) + 3) * (2 * ((n : ℝ) - 3) + 5) / 15) =
            (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 * (n : ℝ) - 1) / (15 * (2 * (n : ℝ) -
              1)) := by
          have hc : (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) ≠ 0 := by positivity
          rw [div_mul_div_comm,
            show (2 * ((n : ℝ) - 3) + 1) * (2 * ((n : ℝ) - 3) + 3) * (2 * ((n : ℝ) - 3) + 5) =
              (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) by ring,
            show (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * 15 =
              15 * ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5)) by ring,
            mul_div_mul_right _ _ hc,
            show (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 * (n : ℝ) - 1) / (15 * (2 * (n : ℝ) -
              1)) =
              (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 15 from mul_div_mul_right _ _ h1.ne']
        rw [ht4, ht3]
        have h15 : (15 : ℝ) * (2 * (n : ℝ) - 1) = 5 * (3 * (2 * (n : ℝ) - 1)) := by ring
        simp only [h15, ← div_div]
        ring
      linear_combination (2 : ℝ) ^ (-(n : ℤ)) * ((2 * n).choose n : ℝ) * hR
    · interval_cases n
      · simp [halfBinomFactor_three, choose_add_two_real]
      · simp [halfBinomFactor_three, choose_add_two_real]
      · simp [halfBinomFactor_three, choose_add_two_real]
        norm_num [Nat.choose, Nat.factorial]
  · -- k = 3
    intro hn2
    apply Rat.cast_injective (α := ℝ)
    push_cast
    have h := extract_count_eq (m := 5) (by omega) [(-35, 6), (175, 5)] [(34, 6), (175, 5)]
      (fun z hz => by
        have h3 := (hasSum_treeChildGeneratingFunction z hz).2.2
        convert h3 using 1; simp; norm_num) n
    rw [h]
    by_cases hn6 : 6 ≤ n
    · congr 1
      have hn5 : 5 ≤ n := by omega
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hn6, hn5,
        ↓reduceIte, Nat.reduceSub, halfBinomFactor_five, choose_add_four_real]
      rw [halfBinom_sub_six hn6, halfBinom_sub_five hn5, two_pow_sub_real hn6,
        two_pow_sub_real hn5, Nat.cast_sub hn6, Nat.cast_sub hn5, Nat.cast_ofNat, Nat.cast_ofNat]
      have hn' : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
      have h1 : 0 < 2 * (n : ℝ) - 1 := by linarith
      have h3 : 0 < 2 * (n : ℝ) - 3 := by linarith
      have h5 : 0 < 2 * (n : ℝ) - 5 := by linarith
      have h7 : 0 < 2 * (n : ℝ) - 7 := by linarith
      have h9 : 0 < 2 * (n : ℝ) - 9 := by linarith
      have h11 : 0 < 2 * (n : ℝ) - 11 := by linarith
      have hR : (-35 : ℝ) * (((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
            ((n : ℝ) - 4) * ((n : ℝ) - 5) /
            ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) *
              (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 9) * (2 * (n : ℝ) - 11))) *
            ((2 * ((n : ℝ) - 6) + 1) * (2 * ((n : ℝ) - 6) + 3) * (2 * ((n : ℝ) - 6) + 5) *
              (2 * ((n : ℝ) - 6) + 7) * (2 * ((n : ℝ) - 6) + 9) / 945)) +
          175 * (((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) /
            ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) *
              (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 9))) *
            ((2 * ((n : ℝ) - 5) + 1) * (2 * ((n : ℝ) - 5) + 3) * (2 * ((n : ℝ) - 5) + 5) *
              (2 * ((n : ℝ) - 5) + 7) * (2 * ((n : ℝ) - 5) + 9) / 945)) =
          ((n : ℝ) ^ 2 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4)) /
            (3 * (2 * (n : ℝ) - 1)) := by
        have ht6 : ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
              ((n : ℝ) - 4) * ((n : ℝ) - 5) /
              ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) *
                (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 9) * (2 * (n : ℝ) - 11))) *
              ((2 * ((n : ℝ) - 6) + 1) * (2 * ((n : ℝ) - 6) + 3) * (2 * ((n : ℝ) - 6) + 5) *
                (2 * ((n : ℝ) - 6) + 7) * (2 * ((n : ℝ) - 6) + 9) / 945) =
            (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * ((n : ℝ) -
              5) /
              (945 * (2 * (n : ℝ) - 1)) := by
          have hc : (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 7) *
              (2 * (n : ℝ) - 9) * (2 * (n : ℝ) - 11) ≠ 0 := by positivity
          rw [div_mul_div_comm,
            show (2 * ((n : ℝ) - 6) + 1) * (2 * ((n : ℝ) - 6) + 3) * (2 * ((n : ℝ) - 6) + 5) *
              (2 * ((n : ℝ) - 6) + 7) * (2 * ((n : ℝ) - 6) + 9) =
              (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 7) *
                (2 * (n : ℝ) - 9) * (2 * (n : ℝ) - 11) by ring,
            show (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) *
              (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 9) * (2 * (n : ℝ) - 11) * 945 =
              (945 * (2 * (n : ℝ) - 1)) * ((2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) *
                (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 9) * (2 * (n : ℝ) - 11)) by ring,
            mul_div_mul_right _ _ hc]
        have ht5 : ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) /
              ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) *
                (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 9))) *
              ((2 * ((n : ℝ) - 5) + 1) * (2 * ((n : ℝ) - 5) + 3) * (2 * ((n : ℝ) - 5) + 5) *
                (2 * ((n : ℝ) - 5) + 7) * (2 * ((n : ℝ) - 5) + 9) / 945) =
            (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) *
              (2 * (n : ℝ) - 1) / (945 * (2 * (n : ℝ) - 1)) := by
          have hc : (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) *
              (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 9) ≠ 0 := by positivity
          rw [div_mul_div_comm,
            show (2 * ((n : ℝ) - 5) + 1) * (2 * ((n : ℝ) - 5) + 3) * (2 * ((n : ℝ) - 5) + 5) *
              (2 * ((n : ℝ) - 5) + 7) * (2 * ((n : ℝ) - 5) + 9) =
              (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) *
                (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 9) by ring,
            show (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) *
              (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 9) * 945 =
              945 * ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) *
                (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 9)) by ring,
            mul_div_mul_right _ _ hc,
            show (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) *
              (2 * (n : ℝ) - 1) / (945 * (2 * (n : ℝ) - 1)) =
              (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) / 945 from
              mul_div_mul_right _ _ h1.ne']
        rw [ht6, ht5]
        have h945 : (945 : ℝ) * (2 * (n : ℝ) - 1) = 315 * (3 * (2 * (n : ℝ) - 1)) := by ring
        simp only [h945, ← div_div]
        ring
      linear_combination (2 : ℝ) ^ (-(n : ℤ)) * ((2 * n).choose n : ℝ) * hR
    · interval_cases n
      · simp [halfBinomFactor_five, choose_add_four_real]
      · simp [halfBinomFactor_five, choose_add_four_real]
      · simp [halfBinomFactor_five, choose_add_four_real]
      · simp [halfBinomFactor_five, choose_add_four_real]
        norm_num [Nat.choose, Nat.factorial]

/-- **Explicit counts of normal networks with one, two or three reticulations** (Fuchs,
Gittenberger and Mansouri, Eq. (6) with Theorem 4). With the same shape as for tree-child
networks, $\tilde r_1^{[N]}(n) = n + 2$ and $\tilde p_1^{[N]}(n) = \tfrac32$;
$\tilde r_2^{[N]}(n) = \frac{n(3n-7)(n^2+9n-4)}{3(2n-1)}$ and
$\tilde p_2^{[N]}(n) = \tfrac12 (n+1)(3n-7)$;
$\tilde r_3^{[N]}(n) = \frac{n(n-1)(n^4 + 15n^3 - 158n^2 + 324n + 40)}{3(2n-1)}$ and
$\tilde p_3^{[N]}(n) = \tfrac{1}{192}(144n^4 - 751n^3 - 1089n^2 + 9106n - 7080)$, for $n \ge 1$
when $k = 1, 2$ and $n \ge 2$ when $k = 3$: at $n = 1$ the $k = 3$ right-hand side is
$-\tfrac{55}{16}\cdot 3!$ rather than the count $0$.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Eq. (6) and Theorem 4; the range of $n$ is derived here from the generating functions of
Theorem 2. -/
theorem vertexLabelledNormalCount_eq (n : ℕ) (hn : 1 ≤ n) :
    ((vertexLabelledNormalCount 1 (2 * n + 1) : ℚ) =
      (2 * n + 1).factorial *
        ((2 : ℚ) ^ (-(n : ℤ)) * (2 * n).choose n * (n + 2) - 2 ^ n * (3 / 2))) ∧
    ((vertexLabelledNormalCount 2 (2 * n + 1) : ℚ) =
      (2 * n + 1).factorial *
        ((2 : ℚ) ^ (-(n : ℤ)) * (2 * n).choose n *
            ((n * (3 * n - 7) * (n ^ 2 + 9 * n - 4)) / (3 * (2 * n - 1))) -
          2 ^ n * ((1 / 2) * (n + 1) * (3 * n - 7)))) ∧
    (2 ≤ n →
      (vertexLabelledNormalCount 3 (2 * n + 1) : ℚ) =
        (2 * n + 1).factorial *
          ((2 : ℚ) ^ (-(n : ℤ)) * (2 * n).choose n *
              ((n * (n - 1) * (n ^ 4 + 15 * n ^ 3 - 158 * n ^ 2 + 324 * n + 40)) /
                (3 * (2 * n - 1))) -
            2 ^ n * ((1 / 192) *
              (144 * n ^ 4 - 751 * n ^ 3 - 1089 * n ^ 2 + 9106 * n - 7080)))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- k = 1
    apply Rat.cast_injective (α := ℝ)
    push_cast
    have h := extract_count_eq (m := 1) le_rfl [(2, 0), (-3, 1)] [(2, 0), (-1, 1)] (fun z hz => by
      have h1 := (hasSum_normalGeneratingFunction z hz).1
      convert h1 using 1; simp; norm_num; ring) n
    rw [h]
    congr 1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.zero_le,
      hn, ↓reduceIte, Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right, halfBinomFactor_one]
    rw [halfBinom_pred hn, two_pow_sub_real hn, pow_one, Nat.cast_sub hn, Nat.cast_one]
    have h2n1 : (2 * (n : ℝ) - 1) ≠ 0 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    field_simp [h2n1]; ring
  · -- k = 2
    apply Rat.cast_injective (α := ℝ)
    push_cast
    have h := extract_count_eq (m := 3) (by omega)
      [(11, 4), (-66, 3), (50, 2), (-8, 1)] [(-28, 3), (42, 2), (-8, 1)] (fun z hz => by
        have h2 := (hasSum_normalGeneratingFunction z hz).2.1
        convert h2 using 1; simp; norm_num; ring) n
    rw [h]
    by_cases hn4 : 4 ≤ n
    · congr 1
      have hn3 : 3 ≤ n := by omega
      have hn2 : 2 ≤ n := by omega
      have hn1 : 1 ≤ n := by omega
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hn4, hn3,
        hn2, hn1, ↓reduceIte, Nat.reduceSub, halfBinomFactor_three, choose_add_two_real]
      rw [halfBinom_sub_four hn4, halfBinom_sub_three hn3, halfBinom_sub_two hn2,
        halfBinom_pred hn1, two_pow_sub_real hn3, two_pow_sub_real hn2, two_pow_sub_real hn1,
        Nat.cast_sub hn4, Nat.cast_sub hn3, Nat.cast_sub hn2, Nat.cast_sub hn1,
        Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_one]
      have hn' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have h1 : 0 < 2 * (n : ℝ) - 1 := by linarith
      have h3 : 0 < 2 * (n : ℝ) - 3 := by linarith
      have h5 : 0 < 2 * (n : ℝ) - 5 := by linarith
      have h7 : 0 < 2 * (n : ℝ) - 7 := by linarith
      have hR : (11 : ℝ) * (((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) /
            ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 7))) *
            ((2 * ((n : ℝ) - 4) + 1) * (2 * ((n : ℝ) - 4) + 3) * (2 * ((n : ℝ) - 4) + 5) / 15)) +
          (-66 : ℝ) * (((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) /
            ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5))) *
            ((2 * ((n : ℝ) - 3) + 1) * (2 * ((n : ℝ) - 3) + 3) * (2 * ((n : ℝ) - 3) + 5) / 15)) +
          (50 : ℝ) * (((n : ℝ) * ((n : ℝ) - 1) / ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3))) *
            ((2 * ((n : ℝ) - 2) + 1) * (2 * ((n : ℝ) - 2) + 3) * (2 * ((n : ℝ) - 2) + 5) / 15)) +
          (-8 : ℝ) * (((n : ℝ) / (2 * (n : ℝ) - 1)) *
            ((2 * ((n : ℝ) - 1) + 1) * (2 * ((n : ℝ) - 1) + 3) * (2 * ((n : ℝ) - 1) + 5) / 15)) =
          ((n : ℝ) * (3 * (n : ℝ) - 7) * ((n : ℝ) ^ 2 + 9 * (n : ℝ) - 4)) /
            (3 * (2 * (n : ℝ) - 1)) := by
        have ht4 : ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) /
              ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 7))) *
              ((2 * ((n : ℝ) - 4) + 1) * (2 * ((n : ℝ) - 4) + 3) * (2 * ((n : ℝ) - 4) + 5) / 15) =
            (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / (15 * (2 * (n : ℝ) - 1)) := by
          have hc : (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 7) ≠ 0 := by positivity
          rw [div_mul_div_comm,
            show (2 * ((n : ℝ) - 4) + 1) * (2 * ((n : ℝ) - 4) + 3) * (2 * ((n : ℝ) - 4) + 5) =
              (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 7) by ring,
            show (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) -
              7) * 15 =
              (15 * (2 * (n : ℝ) - 1)) * ((2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) -
                7)) by ring,
            mul_div_mul_right _ _ hc]
        have ht3 : ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) /
              ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5))) *
              ((2 * ((n : ℝ) - 3) + 1) * (2 * ((n : ℝ) - 3) + 3) * (2 * ((n : ℝ) - 3) + 5) / 15) =
            (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 * (n : ℝ) - 1) / (15 * (2 * (n : ℝ) -
              1)) := by
          have hc : (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) ≠ 0 := by positivity
          rw [div_mul_div_comm,
            show (2 * ((n : ℝ) - 3) + 1) * (2 * ((n : ℝ) - 3) + 3) * (2 * ((n : ℝ) - 3) + 5) =
              (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) by ring,
            show (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * 15 =
              15 * ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5)) by ring,
            mul_div_mul_right _ _ hc,
            show (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 * (n : ℝ) - 1) / (15 * (2 * (n : ℝ) -
              1)) =
              (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 15 from mul_div_mul_right _ _ h1.ne']
        have ht2 : ((n : ℝ) * ((n : ℝ) - 1) / ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3))) *
              ((2 * ((n : ℝ) - 2) + 1) * (2 * ((n : ℝ) - 2) + 3) * (2 * ((n : ℝ) - 2) + 5) / 15) =
            (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) +
              1) * (2 * (n : ℝ) - 1) / (15 * (2 * (n : ℝ) - 1)) := by
          have hc : (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) ≠ 0 := by positivity
          rw [div_mul_div_comm,
            show (n : ℝ) * ((n : ℝ) - 1) * ((2 * ((n : ℝ) - 2) + 1) * (2 * ((n : ℝ) - 2) + 3) *
              (2 * ((n : ℝ) - 2) + 5)) =
              ((n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) +
                1)) * ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3)) by ring,
            show (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * 15 =
              15 * ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3)) by ring,
            mul_div_mul_right _ _ hc,
            show (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) +
              1) * (2 * (n : ℝ) - 1) / (15 * (2 * (n : ℝ) - 1)) =
              (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) + 1) / 15 from mul_div_mul_right _ _ h1.ne']
        have ht1 : ((n : ℝ) / (2 * (n : ℝ) - 1)) *
              ((2 * ((n : ℝ) - 1) + 1) * (2 * ((n : ℝ) - 1) + 3) * (2 * ((n : ℝ) - 1) + 5) / 15) =
            (n : ℝ) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) +
              3) * (2 * (n : ℝ) - 1) / (15 * (2 * (n : ℝ) - 1)) := by
          rw [div_mul_div_comm,
            show (n : ℝ) * ((2 * ((n : ℝ) - 1) + 1) * (2 * ((n : ℝ) - 1) + 3) * (2 * ((n : ℝ) - 1) +
              5)) =
              (n : ℝ) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) * (2 * (n : ℝ) - 1) by ring,
            show (2 * (n : ℝ) - 1) * 15 = 15 * (2 * (n : ℝ) - 1) by ring]
        rw [ht4, ht3, ht2, ht1]
        have h15 : (15 : ℝ) * (2 * (n : ℝ) - 1) = 5 * (3 * (2 * (n : ℝ) - 1)) := by ring
        simp only [h15, ← div_div]
        ring
      linear_combination (2 : ℝ) ^ (-(n : ℤ)) * ((2 * n).choose n : ℝ) * hR
    · interval_cases n <;>
        (simp [halfBinomFactor_three, choose_add_two_real];
          norm_num [Nat.choose, Nat.factorial])
  · -- k = 3
    intro hn2
    apply Rat.cast_injective (α := ℝ)
    push_cast
    have h := extract_count_eq (m := 5) (by omega)
      [(877, 6), (-3065, 5), (2392, 4), (-628, 3), (64, 2)]
      [(110, 6), (-1455, 5), (1860, 4), (-564, 3), (64, 2)]
      (fun z hz => by
        have h3 := (hasSum_normalGeneratingFunction z hz).2.2
        convert h3 using 1; simp; norm_num; ring) n
    rw [h]
    by_cases hn6 : 6 ≤ n
    · congr 1
      have hn5 : 5 ≤ n := by omega
      have hn4 : 4 ≤ n := by omega
      have hn3 : 3 ≤ n := by omega
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hn6, hn5,
        hn4, hn3, hn2, ↓reduceIte, Nat.reduceSub, halfBinomFactor_five, choose_add_four_real]
      rw [halfBinom_sub_six hn6, halfBinom_sub_five hn5, halfBinom_sub_four hn4,
        halfBinom_sub_three hn3, halfBinom_sub_two hn2,
        two_pow_sub_real hn6, two_pow_sub_real hn5, two_pow_sub_real hn4,
        two_pow_sub_real hn3, two_pow_sub_real hn2,
        Nat.cast_sub hn6, Nat.cast_sub hn5, Nat.cast_sub hn4,
        Nat.cast_sub hn3, Nat.cast_sub hn2,
        Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat]
      have hn' : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
      have h1 : 0 < 2 * (n : ℝ) - 1 := by linarith
      have h3 : 0 < 2 * (n : ℝ) - 3 := by linarith
      have h5 : 0 < 2 * (n : ℝ) - 5 := by linarith
      have h7 : 0 < 2 * (n : ℝ) - 7 := by linarith
      have h9 : 0 < 2 * (n : ℝ) - 9 := by linarith
      have h11 : 0 < 2 * (n : ℝ) - 11 := by linarith
      have hR : (877 : ℝ) * (((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
            ((n : ℝ) - 4) * ((n : ℝ) - 5) /
            ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) *
              (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 9) * (2 * (n : ℝ) - 11))) *
            ((2 * ((n : ℝ) - 6) + 1) * (2 * ((n : ℝ) - 6) + 3) * (2 * ((n : ℝ) - 6) + 5) *
              (2 * ((n : ℝ) - 6) + 7) * (2 * ((n : ℝ) - 6) + 9) / 945)) +
          (-3065 : ℝ) * (((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) /
            ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) *
              (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 9))) *
            ((2 * ((n : ℝ) - 5) + 1) * (2 * ((n : ℝ) - 5) + 3) * (2 * ((n : ℝ) - 5) + 5) *
              (2 * ((n : ℝ) - 5) + 7) * (2 * ((n : ℝ) - 5) + 9) / 945)) +
          (2392 : ℝ) * (((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) /
            ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 7))) *
            ((2 * ((n : ℝ) - 4) + 1) * (2 * ((n : ℝ) - 4) + 3) * (2 * ((n : ℝ) - 4) + 5) *
              (2 * ((n : ℝ) - 4) + 7) * (2 * ((n : ℝ) - 4) + 9) / 945)) +
          (-628 : ℝ) * (((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) /
            ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5))) *
            ((2 * ((n : ℝ) - 3) + 1) * (2 * ((n : ℝ) - 3) + 3) * (2 * ((n : ℝ) - 3) + 5) *
              (2 * ((n : ℝ) - 3) + 7) * (2 * ((n : ℝ) - 3) + 9) / 945)) +
          (64 : ℝ) * (((n : ℝ) * ((n : ℝ) - 1) / ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3))) *
            ((2 * ((n : ℝ) - 2) + 1) * (2 * ((n : ℝ) - 2) + 3) * (2 * ((n : ℝ) - 2) + 5) *
              (2 * ((n : ℝ) - 2) + 7) * (2 * ((n : ℝ) - 2) + 9) / 945)) =
          ((n : ℝ) * ((n : ℝ) - 1) *
            ((n : ℝ) ^ 4 + 15 * (n : ℝ) ^ 3 - 158 * (n : ℝ) ^ 2 + 324 * (n : ℝ) + 40)) /
            (3 * (2 * (n : ℝ) - 1)) := by
        have ht6 : ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
              ((n : ℝ) - 4) * ((n : ℝ) - 5) /
              ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) *
                (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 9) * (2 * (n : ℝ) - 11))) *
              ((2 * ((n : ℝ) - 6) + 1) * (2 * ((n : ℝ) - 6) + 3) * (2 * ((n : ℝ) - 6) + 5) *
                (2 * ((n : ℝ) - 6) + 7) * (2 * ((n : ℝ) - 6) + 9) / 945) =
            (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * ((n : ℝ) -
              5) /
              (945 * (2 * (n : ℝ) - 1)) := by
          have hc : (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 7) *
              (2 * (n : ℝ) - 9) * (2 * (n : ℝ) - 11) ≠ 0 := by positivity
          rw [div_mul_div_comm,
            show (2 * ((n : ℝ) - 6) + 1) * (2 * ((n : ℝ) - 6) + 3) * (2 * ((n : ℝ) - 6) + 5) *
              (2 * ((n : ℝ) - 6) + 7) * (2 * ((n : ℝ) - 6) + 9) =
              (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 7) *
                (2 * (n : ℝ) - 9) * (2 * (n : ℝ) - 11) by ring,
            show (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) *
              (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 9) * (2 * (n : ℝ) - 11) * 945 =
              (945 * (2 * (n : ℝ) - 1)) * ((2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) *
                (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 9) * (2 * (n : ℝ) - 11)) by ring,
            mul_div_mul_right _ _ hc]
        have ht5 : ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) /
              ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) *
                (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 9))) *
              ((2 * ((n : ℝ) - 5) + 1) * (2 * ((n : ℝ) - 5) + 3) * (2 * ((n : ℝ) - 5) + 5) *
                (2 * ((n : ℝ) - 5) + 7) * (2 * ((n : ℝ) - 5) + 9) / 945) =
            (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) *
              (2 * (n : ℝ) - 1) / (945 * (2 * (n : ℝ) - 1)) := by
          have hc : (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) *
              (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 9) ≠ 0 := by positivity
          rw [div_mul_div_comm,
            show (2 * ((n : ℝ) - 5) + 1) * (2 * ((n : ℝ) - 5) + 3) * (2 * ((n : ℝ) - 5) + 5) *
              (2 * ((n : ℝ) - 5) + 7) * (2 * ((n : ℝ) - 5) + 9) =
              (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) *
                (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 9) by ring,
            show (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) *
              (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 9) * 945 =
              945 * ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) *
                (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 9)) by ring,
            mul_div_mul_right _ _ hc,
            show (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) *
              (2 * (n : ℝ) - 1) / (945 * (2 * (n : ℝ) - 1)) =
              (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) / 945 from
              mul_div_mul_right _ _ h1.ne']
        have ht4 : ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) /
              ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 7))) *
              ((2 * ((n : ℝ) - 4) + 1) * (2 * ((n : ℝ) - 4) + 3) * (2 * ((n : ℝ) - 4) + 5) *
                (2 * ((n : ℝ) - 4) + 7) * (2 * ((n : ℝ) - 4) + 9) / 945) =
            (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 * (n : ℝ) + 1) *
              (2 * (n : ℝ) - 1) / (945 * (2 * (n : ℝ) - 1)) := by
          have hc : (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) -
            7) ≠ 0 := by positivity
          rw [div_mul_div_comm,
            show (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
              ((2 * ((n : ℝ) - 4) + 1) * (2 * ((n : ℝ) - 4) + 3) * (2 * ((n : ℝ) - 4) + 5) *
                (2 * ((n : ℝ) - 4) + 7) * (2 * ((n : ℝ) - 4) + 9)) =
              ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 * (n : ℝ) + 1)) *
                ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) -
                  7)) by ring,
            show (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) -
              7) * 945 =
              945 * ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) -
                7)) by ring,
            mul_div_mul_right _ _ hc,
            show (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 * (n : ℝ) + 1) *
              (2 * (n : ℝ) - 1) / (945 * (2 * (n : ℝ) - 1)) =
              (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 * (n : ℝ) + 1) / 945 from
              mul_div_mul_right _ _ h1.ne']
        have ht3 : ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) /
              ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5))) *
              ((2 * ((n : ℝ) - 3) + 1) * (2 * ((n : ℝ) - 3) + 3) * (2 * ((n : ℝ) - 3) + 5) *
                (2 * ((n : ℝ) - 3) + 7) * (2 * ((n : ℝ) - 3) + 9) / 945) =
            (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) *
              (2 * (n : ℝ) - 1) / (945 * (2 * (n : ℝ) - 1)) := by
          have hc : (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) ≠ 0 := by positivity
          rw [div_mul_div_comm,
            show (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) *
              ((2 * ((n : ℝ) - 3) + 1) * (2 * ((n : ℝ) - 3) + 3) * (2 * ((n : ℝ) - 3) + 5) *
                (2 * ((n : ℝ) - 3) + 7) * (2 * ((n : ℝ) - 3) + 9)) =
              ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)) *
                ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5)) by ring,
            show (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5) * 945 =
              945 * ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 5)) by ring,
            mul_div_mul_right _ _ hc,
            show (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) *
              (2 * (n : ℝ) - 1) / (945 * (2 * (n : ℝ) - 1)) =
              (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) +
                3) / 945 from
              mul_div_mul_right _ _ h1.ne']
        have ht2 : ((n : ℝ) * ((n : ℝ) - 1) / ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3))) *
              ((2 * ((n : ℝ) - 2) + 1) * (2 * ((n : ℝ) - 2) + 3) * (2 * ((n : ℝ) - 2) + 5) *
                (2 * ((n : ℝ) - 2) + 7) * (2 * ((n : ℝ) - 2) + 9) / 945) =
            (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 5) *
              (2 * (n : ℝ) - 1) / (945 * (2 * (n : ℝ) - 1)) := by
          have hc : (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) ≠ 0 := by positivity
          rw [div_mul_div_comm,
            show (n : ℝ) * ((n : ℝ) - 1) *
              ((2 * ((n : ℝ) - 2) + 1) * (2 * ((n : ℝ) - 2) + 3) * (2 * ((n : ℝ) - 2) + 5) *
                (2 * ((n : ℝ) - 2) + 7) * (2 * ((n : ℝ) - 2) + 9)) =
              ((n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) * (2 * (n : ℝ) +
                5)) *
                ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3)) by ring,
            show (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) * 945 =
              945 * ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3)) by ring,
            mul_div_mul_right _ _ hc,
            show (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) * (2 * (n : ℝ) +
              5) *
              (2 * (n : ℝ) - 1) / (945 * (2 * (n : ℝ) - 1)) =
              (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) * (2 * (n : ℝ) +
                5) / 945 from
              mul_div_mul_right _ _ h1.ne']
        rw [ht6, ht5, ht4, ht3, ht2]
        have h945 : (945 : ℝ) * (2 * (n : ℝ) - 1) = 315 * (3 * (2 * (n : ℝ) - 1)) := by ring
        simp only [h945, ← div_div]
        ring
      linear_combination (2 : ℝ) ^ (-(n : ℤ)) * ((2 * n).choose n : ℝ) * hR
    · interval_cases n <;>
        (simp [halfBinomFactor_five, choose_add_four_real];
          norm_num [Nat.choose, Nat.factorial])

/-- **Leaf-labelled tree-child networks with one reticulation** (Fuchs, Gittenberger and
Mansouri, Theorem 3(i) with the display after Eq. (4)). For $\ell \ge 1$,

$$\tilde T_{1,\ell} = \ell!\Bigl(\frac{\ell}{2^{\ell}}\binom{2\ell}{\ell}
- 2^{\ell - 1}\Bigr),$$

so that $\tilde T_{1,3} = 21$.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Theorem 3(i) with the display after Eq. (4), as the formula of Zhang that they recover. -/
theorem leafLabelledTreeChildCount_one (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (leafLabelledTreeChildCount 1 ℓ : ℚ) =
      (ℓ.factorial : ℚ) *
        ((ℓ : ℚ) / 2 ^ ℓ * ((2 * ℓ).choose ℓ : ℚ) - 2 ^ (ℓ - 1)) ∧
      leafLabelledTreeChildCount 1 3 = 21 := by
  have hgen : ∀ m : ℕ, 1 ≤ m →
      (leafLabelledTreeChildCount 1 m : ℚ) =
        (m.factorial : ℚ) *
          ((m : ℚ) / 2 ^ m * ((2 * m).choose m : ℚ) - 2 ^ (m - 1)) := by
    intro m hm
    have h1 := (leafLabelledCount_eq 1 m).1
    have h2 := (vertexLabelledTreeChildCount_eq m hm).1
    have hidx : 2 * m + 2 * 1 - 1 = 2 * m + 1 := by omega
    rw [hidx] at h1
    rw [h1, h2]
    have hfact : ((2 * m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2m : (2 : ℚ) ^ (-(m : ℤ)) = 1 / (2 : ℚ) ^ m := by
      rw [zpow_neg, zpow_natCast, one_div]
    have h2m1 : (2 : ℚ) ^ m * (1 / 2) = (2 : ℚ) ^ (m - 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      simp only [Nat.succ_sub_one, pow_succ]; ring
    rw [h2m, h2m1]
    field_simp [hfact]
  refine ⟨hgen ℓ hℓ, ?_⟩
  have h3 := hgen 3 (by omega)
  have h3' : (leafLabelledTreeChildCount 1 3 : ℚ) = (21 : ℚ) := by
    rw [h3]
    have hch : (2 * 3).choose 3 = 20 := by decide
    have hf : (3 : ℕ).factorial = 6 := by decide
    rw [hch, hf]; norm_num
  exact_mod_cast h3'

end WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted
