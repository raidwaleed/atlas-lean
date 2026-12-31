/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import MathlibExt.GroupTheory.HyperbolicGroup
import Mathlib.GroupTheory.Presentation
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Set.Finite.List
import MathlibExt.GroupTheory.HyperbolicGroupFinitelyPresented
import MathlibExt.GroupTheory.InnerAutomorphisms
import MathlibExt.GroupTheory.InnerAutomorphismQuotient
import MathlibExt.GroupTheory.GroupGrowthGenerators

/-!
# Extensions of finitely presented groups and inner automorphisms of hyperbolic groups

## Kourovka 13.12, part 1 of 7: the induction over finite subgroups

The goal is to present the automorphism group of a word-hyperbolic group `G`. In `Basic`,
`isFinitelyPresented_range_conj` treats the inner automorphisms and
`isFinitelyPresented_of_normal` handles extensions. This leaves the outer group. Here and below,
file names refer to the folder `Kourovka13Problem12`; the seven parts group the eleven steps
of the outline in the final file. This part supplies the inputs to steps 1–4.

* `Action` proves `ActionComplex.finitelyPresented` for actions on connected nonempty graphs
  with finitely presented vertex stabilizers, finitely generated edge stabilizers and finitely
  many orbits of triangles, including degenerate triangles. It requires edge labels that multiply
  correctly on triangles to come from vertex labels. `RelativeAction` gives the variant
  `finitelyPresented_of_relative`, where one may first require this on a fixed finite set.
* `Lifts` gives criteria for outer classes acting on a tree. `SplittingStabilizer` applies this
  machinery to the common stabilizer of a nonempty finite system of compatible splittings over
  finite groups. Its `SplittingSystem.finitelyPresented` needs finite presentations of the outer
  groups of the vertex stabilizers of the system tree.
* `Surgery` cuts crossing sides. This leads to `FinSplitting.connected` and
  `FinSplitting.exists_integrableRelativeTo` in `SplittingFinite`. The triangle-orbit bound is
  `finite_compatible_triples` in `CompatibleOrbits`.
* For a splitting over finite groups, `hyperbolic_vertex_stabilizer` in `VertexHyperbolic` and
  `splitComplexity_lt` in `Kappa` let the final part apply the result inductively to the vertex
  stabilizers. Parts 2–7 address the case where there is no such splitting.

## In this file

Extensions of finitely presented groups by finitely presented groups are finitely presented. The
center of a hyperbolic group is finitely generated, and its group of inner automorphisms is finitely
presented.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

universe u

open Subgroup

section Extension

variable {E : Type*} [Group E]

/- Extensions of finitely presented groups by finitely presented groups are finitely
presented. -/
theorem isFinitelyPresented_of_normal (N : Subgroup E) [N.Normal]
    (hN : Group.IsFinitelyPresented N) (hQ : Group.IsFinitelyPresented (E ⧸ N)) :
    Group.IsFinitelyPresented E := by
  classical
  obtain ⟨n, φ, hφ, RN, hRN, hRNeq⟩ := hN.out
  obtain ⟨m, θ, hθ, RQ, hRQ, hRQeq⟩ := hQ.out
  let t : Fin m → E := fun j => Function.surjInv (QuotientGroup.mk_surjective (s := N))
    (θ (FreeGroup.of j))
  have ht (j : Fin m) : (QuotientGroup.mk (t j) : E ⧸ N) = θ (FreeGroup.of j) :=
    Function.surjInv_eq _ _
  let a : Fin n → E := fun i => (φ (FreeGroup.of i) : E)
  let ψ : FreeGroup (Fin n ⊕ Fin m) →* E := FreeGroup.lift (Sum.elim a t)
  let ι₁ : FreeGroup (Fin n) →* FreeGroup (Fin n ⊕ Fin m) := FreeGroup.map Sum.inl
  let ι₂ : FreeGroup (Fin m) →* FreeGroup (Fin n ⊕ Fin m) := FreeGroup.map Sum.inr
  have h₁ : ψ.comp ι₁ = N.subtype.comp φ := by
    apply FreeGroup.ext_hom
    intro i
    simp [ψ, ι₁, a, FreeGroup.map.of, FreeGroup.lift_apply_of]
  have h₁' (v : FreeGroup (Fin n)) : ψ (ι₁ v) = φ v := DFunLike.congr_fun h₁ v
  have h₂ : (QuotientGroup.mk' N).comp (ψ.comp ι₂) = θ := by
    apply FreeGroup.ext_hom
    intro j
    simp [ψ, ι₂, ht, FreeGroup.map.of, FreeGroup.lift_apply_of]
  have h₂' (u : FreeGroup (Fin m)) : (QuotientGroup.mk (ψ (ι₂ u)) : E ⧸ N) = θ u :=
    DFunLike.congr_fun h₂ u
  -- A word in the generators of `N` for each element of `N`.
  let back : E → FreeGroup (Fin n) := fun e =>
    if h : e ∈ N then Function.surjInv hφ ⟨e, h⟩ else 1
  have hback (e : E) (he : e ∈ N) : ψ (ι₁ (back e)) = e := by
    simp only [back, he, ↓reduceDIte, h₁']
    exact congrArg Subtype.val (Function.surjInv_eq hφ ⟨e, he⟩)
  have hψsurj : Function.Surjective ψ := by
    intro e
    obtain ⟨u, hu⟩ := hθ (QuotientGroup.mk e)
    have hmem : (ψ (ι₂ u))⁻¹ * e ∈ N := by
      rw [← QuotientGroup.eq, h₂', hu]
    refine ⟨ι₂ u * ι₁ (back ((ψ (ι₂ u))⁻¹ * e)), ?_⟩
    rw [map_mul, hback _ hmem, mul_inv_cancel_left]
  -- The relators.
  let sgn : Fin m × Bool → FreeGroup (Fin n ⊕ Fin m) := fun p =>
    if p.2 then FreeGroup.of (Sum.inr p.1)
    else (FreeGroup.of (Sum.inr p.1))⁻¹
  let cw : Fin n × (Fin m × Bool) → FreeGroup (Fin n ⊕ Fin m) := fun p =>
    sgn p.2 * FreeGroup.of (Sum.inl p.1) * (sgn p.2)⁻¹
  let R : Set (FreeGroup (Fin n ⊕ Fin m)) :=
    ι₁ '' RN ∪ (fun r => ι₂ r * (ι₁ (back (ψ (ι₂ r))))⁻¹) '' RQ ∪
    Set.range (fun p => cw p * (ι₁ (back (ψ (cw p))))⁻¹)
  have hRfin : R.Finite :=
    ((hRN.image _).union (hRQ.image _)).union (Set.finite_range _)
  have hcwN (p : Fin n × (Fin m × Bool)) : ψ (cw p) ∈ N := by
    have ha : ψ (FreeGroup.of (Sum.inl p.1)) ∈ N := by
      simp [ψ, a, FreeGroup.lift_apply_of]
    simpa [cw] using (inferInstance : N.Normal).conj_mem _ ha (ψ (sgn p.2))
  have hRQN (r : FreeGroup (Fin m)) (hr : r ∈ RQ) : ψ (ι₂ r) ∈ N := by
    have hr' : r ∈ θ.ker := hRQeq ▸ subset_normalClosure hr
    rw [MonoidHom.mem_ker] at hr'
    rw [← QuotientGroup.eq_one_iff, h₂', hr']
  have hRker : R ⊆ ψ.ker := by
    rintro _ ((⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨p, rfl⟩)
    · change ψ (ι₁ r) = 1
      rw [h₁']
      have hr' : r ∈ φ.ker := hRNeq ▸ subset_normalClosure hr
      rw [MonoidHom.mem_ker] at hr'
      simp [hr']
    · change ψ (ι₂ r * (ι₁ (back (ψ (ι₂ r))))⁻¹) = 1
      rw [map_mul, map_inv, hback _ (hRQN r hr), mul_inv_cancel]
    · change ψ (cw p * (ι₁ (back (ψ (cw p))))⁻¹) = 1
      rw [map_mul, map_inv, hback _ (hcwN p), mul_inv_cancel]
  -- The kernel is the normal closure of the relators.
  have hker : ψ.ker = normalClosure R := by
    refine le_antisymm ?_ (normalClosure_le_normal hRker)
    set K := normalClosure R
    let q := QuotientGroup.mk' K
    have hqR (x : FreeGroup (Fin n ⊕ Fin m)) (hx : x ∈ R) : q x = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure hx)
    let M : Subgroup (FreeGroup (Fin n ⊕ Fin m) ⧸ K) := (q.comp ι₁).range
    have hcw (p : Fin n × (Fin m × Bool)) : q (cw p) ∈ M := by
      refine ⟨back (ψ (cw p)), ?_⟩
      have := hqR _ (Or.inr ⟨p, rfl⟩)
      rw [map_mul, map_inv, mul_inv_eq_one] at this
      exact this.symm
    -- Conjugating `M` by a generator stays in `M`.
    have hconj (g : FreeGroup (Fin n ⊕ Fin m))
        (hg : ∀ i : Fin n, q (g * FreeGroup.of (Sum.inl i) * g⁻¹) ∈ M)
        (y : FreeGroup (Fin n ⊕ Fin m) ⧸ K) (hy : y ∈ M) : q g * y * (q g)⁻¹ ∈ M := by
      obtain ⟨v, rfl⟩ := hy
      induction v using FreeGroup.induction_on with
      | one => simp [M]
      | of i => simpa [ι₁, FreeGroup.map.of] using hg i
      | inv_of i ih =>
        have := M.inv_mem ih
        simpa [mul_assoc] using this
      | mul x y hx hy =>
        have := M.mul_mem hx hy
        simpa [mul_assoc] using this
    have hgen : closure (Set.range (fun x => q (FreeGroup.of x))) = ⊤ := by
      rw [eq_top_iff]
      rintro z -
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective z
      induction w using FreeGroup.induction_on with
      | one => exact one_mem _
      | of x => exact subset_closure ⟨x, rfl⟩
      | inv_of x ih =>
        have := inv_mem ih
        simpa using this
      | mul x y hx hy =>
        have := mul_mem hx hy
        simpa using this
    have hMnorm : M.Normal := by
      have htop : normalizer (M : Set (FreeGroup (Fin n ⊕ Fin m) ⧸ K)) = ⊤ := by
        rw [eq_top_iff, ← hgen, closure_le]
        rintro _ ⟨x, rfl⟩
        rcases x with i | j
        · exact le_normalizer ⟨FreeGroup.of i, by simp [ι₁, FreeGroup.map.of]⟩
        · rw [SetLike.mem_coe, mem_normalizer_iff]
          intro y
          constructor
          · intro hy
            exact hconj (FreeGroup.of (Sum.inr j)) (fun i => hcw (i, j, true)) y hy
          · intro hy
            have := hconj (FreeGroup.of (Sum.inr j))⁻¹ (fun i => by
              simpa [cw, sgn] using hcw (i, j, false)) _ hy
            simpa [mul_assoc] using this
      exact normalizer_eq_top_iff.mp htop
    have hsup : (q.comp ι₂).range ⊔ M = ⊤ := by
      rw [eq_top_iff, ← hgen, closure_le]
      rintro _ ⟨x, rfl⟩
      rcases x with i | j
      · exact mem_sup_right ⟨FreeGroup.of i, by simp [ι₁, FreeGroup.map.of]⟩
      · exact mem_sup_left ⟨FreeGroup.of j, by simp [ι₂, FreeGroup.map.of]⟩
    have hK : K ≤ ψ.ker := normalClosure_le_normal hRker
    have hψq (x y : FreeGroup (Fin n ⊕ Fin m)) (h : q x = q y) : ψ x = ψ y := by
      have h' : x⁻¹ * y ∈ K := QuotientGroup.eq.mp h
      have := hK h'
      rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at this
      exact this
    have hRQM (u : FreeGroup (Fin m)) (hu : u ∈ normalClosure RQ) : q (ι₂ u) ∈ M := by
      have : normalClosure RQ ≤ M.comap (q.comp ι₂) := by
        apply normalClosure_le_normal
        intro r hr
        refine ⟨back (ψ (ι₂ r)), ?_⟩
        have := hqR _ (Or.inl (Or.inr ⟨r, hr, rfl⟩))
        rw [map_mul, map_inv, mul_inv_eq_one] at this
        exact this.symm
      exact this hu
    have hRNK (v : FreeGroup (Fin n)) (hv : v ∈ normalClosure RN) : q (ι₁ v) = 1 := by
      have : normalClosure RN ≤ K.comap ι₁ := by
        apply normalClosure_le_normal
        intro r hr
        exact subset_normalClosure (Or.inl (Or.inl ⟨r, hr, rfl⟩))
      exact (QuotientGroup.eq_one_iff _).mpr (this hv)
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    have hx' : q x ∈ (((q.comp ι₂).range ⊔ M : Subgroup _) : Set _) := by
      rw [hsup]; trivial
    rw [mul_normal] at hx'
    obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, huv⟩ := hx'
    simp only [MonoidHom.comp_apply, ← map_mul] at huv
    have h1 := hψq _ _ huv
    rw [hx, map_mul, h₁'] at h1
    have hθu : θ u = 1 := by
      have := congrArg (QuotientGroup.mk (s := N)) h1
      rw [QuotientGroup.mk_mul, h₂', QuotientGroup.mk_one,
        (QuotientGroup.eq_one_iff _).mpr (φ v).2, mul_one] at this
      exact this
    obtain ⟨v', hv'⟩ := hRQM u (hRQeq ▸ hθu)
    simp only [MonoidHom.comp_apply] at hv'
    have hq : q x = q (ι₁ (v' * v)) := by
      rw [← huv, map_mul, map_mul, map_mul, hv']
    have h2 := hψq _ _ hq
    rw [hx, h₁', eq_comm, OneMemClass.coe_eq_one, ← MonoidHom.mem_ker, ← hRNeq] at h2
    apply (QuotientGroup.eq_one_iff (N := K) x).mp
    change q x = 1
    rw [hq]
    exact hRNK _ h2
  exact (Group.Presentation.ofFreeGroupHom ψ hψsurj R hker).isFinitelyPresented hRfin

end Extension

section Center

variable {G ι : Type*} [Group G] (P : Group.Generators G ι)

/- The word distance `|x⁻¹ * y|` as a natural number. -/
noncomputable def wd (x y : G) : ℕ := P.wordLength (x⁻¹ * y)

/- The word distance is symmetric. -/
lemma wd_comm (x y : G) : wd P x y = wd P y x := by
  rw [wd, wd, ← P.wordLength_inv]
  simp

/- The word distance satisfies the triangle inequality. -/
lemma wd_triangle (x y z : G) : wd P x z ≤ wd P x y + wd P y z := by
  have := P.wordLength_mul_le (x⁻¹ * y) (y⁻¹ * z)
  simpa [wd, mul_assoc] using this

/- Left multiplication preserves the word distance. -/
lemma wd_mul_left (g x y : G) : wd P (g * x) (g * y) = wd P x y := by
  simp [wd, mul_assoc]

/- A central element moves every element by its word length. -/
private lemma wd_central {w : G} (hw : w ∈ center G) (x : G) : wd P x (w * x) = P.wordLength w := by
  rw [wd, ← (mem_center_iff.mp hw x), inv_mul_cancel_left]

/- The four-point condition with integer slack `c ≥ 2δ`. -/
lemma four_point {δ : ℝ}
    (hδ : @Metric.IsDeltaHyperbolic G P.normedGroup.toPseudoMetricSpace δ) {c : ℕ}
    (hc : 2 * δ ≤ c) (p a b e : G) :
    wd P a e + wd P p b ≤ wd P a b + wd P p e + c ∨
      wd P a e + wd P p b ≤ wd P p a + wd P b e + c := by
  let _ := P.normedGroup
  have hd (x y : G) : dist x y = (wd P x y : ℝ) := by
    rw [dist_eq_norm_inv_mul]
    rfl
  have h := hδ.four_point p a b e
  simp only [Metric.gromovProduct_eq, hd] at h
  rcases le_total (wd P p a + wd P p b - wd P a b : ℝ) (wd P p b + wd P p e - wd P b e) with
    h' | h'
  · left
    rw [min_eq_left (by linarith)] at h
    exact_mod_cast (show (wd P a e + wd P p b : ℝ) ≤ wd P a b + wd P p e + c by linarith)
  · right
    rw [min_eq_right (by linarith)] at h
    exact_mod_cast (show (wd P a e + wd P p b : ℝ) ≤ wd P p a + wd P b e + c by linarith)

/- Word geodesics: a path of points at unit steps realising the word distance. -/
lemma exists_geodesic (x y : G) : ∃ σ : ℕ → G, σ 0 = x ∧ σ (wd P x y) = y ∧
    ∀ i j, i ≤ j → j ≤ wd P x y → wd P (σ i) (σ j) = j - i := by
  obtain ⟨l, hl, hprod⟩ := P.exists_isGeodesic (x⁻¹ * y)
  have hlen : wd P x y = l.length := by rw [wd, ← hprod, hl.eq]
  have up (i j : ℕ) (hij : i ≤ j) :
      wd P (x * P.wordProd (l.take i)) (x * P.wordProd (l.take j)) ≤ j - i := by
    rw [wd_mul_left]
    have e : l.take j = l.take i ++ (l.drop i).take (j - i) := by
      rw [← List.take_add, Nat.add_sub_cancel' hij]
    rw [wd, e, P.wordProd_append, inv_mul_cancel_left]
    exact (P.wordLength_wordProd_le _).trans (List.length_take_le _ _)
  have e0 : x * P.wordProd (l.take 0) = x := by simp
  have e1 : x * P.wordProd (l.take l.length) = y := by
    rw [List.take_length, hprod, mul_inv_cancel_left]
  refine ⟨fun i => x * P.wordProd (l.take i), e0, ?_, ?_⟩
  · change x * P.wordProd (l.take (wd P x y)) = y
    rw [hlen, e1]
  intro i j hij hj
  apply le_antisymm (up i j hij)
  have t1 := wd_triangle P x (x * P.wordProd (l.take i)) y
  have t2 := wd_triangle P (x * P.wordProd (l.take i)) (x * P.wordProd (l.take j)) y
  have u1 := up 0 i (Nat.zero_le _)
  have u2 := up j l.length (by omega)
  rw [e0] at u1
  rw [e1] at u2
  omega

/- Balls of a finite generating family are finite. -/
lemma ball_finite [Finite ι] (R : ℕ) : {g : G | P.wordLength g ≤ R}.Finite :=
  Set.finite_coe_iff.mp (P.finite_wordLength_le R)

/- A central element of finite order in a hyperbolic group has length at most `2c + 1`. -/
private lemma center_torsion_bound {δ : ℝ}
    (hδ : @Metric.IsDeltaHyperbolic G P.normedGroup.toPseudoMetricSpace δ) {c : ℕ}
    (hc : 2 * δ ≤ c) {z : G} (hz : z ∈ center G) {k : ℕ} (hk : 0 < k) (hzk : z ^ k = 1) :
    P.wordLength z ≤ 2 * c + 1 := by
  classical
  let f : G → ℕ := fun p => (Finset.range k).sup (fun i => wd P p (z ^ i))
  have hf (p : G) {i : ℕ} (hi : i < k) : wd P p (z ^ i) ≤ f p :=
    Finset.le_sup (f := fun i => wd P p (z ^ i)) (Finset.mem_range.mpr hi)
  have hex : ∃ n, ∃ p, f p = n := ⟨_, 1, rfl⟩
  obtain ⟨p, hp⟩ := Nat.find_spec hex
  have hmin (q : G) : Nat.find hex ≤ f q := Nat.find_min' hex ⟨q, rfl⟩
  have hzp : f (z * p) ≤ f p := by
    apply Finset.sup_le
    intro i hi
    have hzinv : z⁻¹ = z ^ (k - 1) := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt hk),
        hzk]
    have hmod (n : ℕ) : z ^ n = z ^ (n % k) := by
      conv_lhs => rw [← Nat.mod_add_div n k, pow_add, pow_mul, hzk, one_pow, mul_one]
    have e : z⁻¹ * z ^ i = z ^ ((i + (k - 1)) % k) := by
      rw [← hmod, hzinv, ← pow_add, Nat.add_comm]
    calc wd P (z * p) (z ^ i) = wd P p (z⁻¹ * z ^ i) := by
          rw [← wd_mul_left P z⁻¹]
          simp
      _ = wd P p (z ^ ((i + (k - 1)) % k)) := by rw [e]
      _ ≤ f p := hf p (Nat.mod_lt _ hk)
  obtain ⟨σ, h0, h1, hσ⟩ := exists_geodesic P p (z * p)
  have hD := wd_central P hz p
  set D := wd P p (z * p)
  have hm1 : wd P p (σ (D / 2)) = D / 2 := by
    have := hσ 0 (D / 2) (Nat.zero_le _) (Nat.div_le_self _ _)
    rwa [h0, Nat.sub_zero] at this
  have hm2 : wd P (σ (D / 2)) (z * p) = D - D / 2 := by
    have := hσ (D / 2) D (Nat.div_le_self _ _) le_rfl
    rwa [h1] at this
  have key (i : ℕ) (hi : i < k) : wd P (σ (D / 2)) (z ^ i) + D / 2 ≤ Nat.find hex + c := by
    have a1 := hf (z * p) hi
    have a2 := hf p hi
    have := four_point P hδ hc (z ^ i) p (σ (D / 2)) (z * p)
    rw [wd_comm P (z ^ i) (z * p), wd_comm P (z ^ i) p, wd_comm P (z ^ i) (σ (D / 2))] at this
    omega
  have hfm : f (σ (D / 2)) ≤ Nat.find hex + c - D / 2 :=
    Finset.sup_le fun i hi => by have := key i (Finset.mem_range.mp hi); omega
  have := hmin (σ (D / 2))
  have := key 0 hk
  omega

/- Closest points on word geodesics: if `τ 0` is a point of a geodesic `τ` closest to `x`, then
`x`, `τ 0` and every `τ j` are almost aligned. -/
private lemma proj {δ : ℝ}
    (hδ : @Metric.IsDeltaHyperbolic G P.normedGroup.toPseudoMetricSpace δ) {c : ℕ}
    (hc : 2 * δ ≤ c) {n : ℕ} (τ : ℕ → G)
    (hτ : ∀ a b, a ≤ b → b ≤ n → wd P (τ a) (τ b) = b - a) (x : G)
    (hclose : ∀ j ≤ n, wd P x (τ 0) ≤ wd P x (τ j)) (j : ℕ) (hj : j ≤ n) :
    wd P x (τ 0) + j ≤ wd P x (τ j) + 4 * c + 1 := by
  obtain ⟨ρ, h0, h1, hρ⟩ := exists_geodesic P (τ 0) x
  have hh : wd P (τ 0) x = wd P x (τ 0) := wd_comm P _ _
  have hj0 : wd P (τ 0) (τ j) = j := by simpa using hτ 0 j (Nat.zero_le _) hj
  have t1 := wd_triangle P x (τ 0) (τ j)
  have t2 := wd_triangle P (τ 0) x (τ j)
  have t3 := wd_triangle P x (τ j) (τ 0)
  rw [wd_comm P (τ j) (τ 0), hj0] at t3
  rw [hh, hj0] at t2
  rw [hj0] at t1
  obtain ⟨u, hu⟩ : ∃ u, u + wd P x (τ j) = wd P x (τ 0) + j :=
    ⟨wd P x (τ 0) + j - wd P x (τ j), by omega⟩
  obtain ⟨s, hs⟩ : ∃ s, s = u / 2 := ⟨_, rfl⟩
  have hsj : s ≤ j := by omega
  have hsh : s ≤ wd P x (τ 0) := by omega
  have q1 : wd P (τ 0) (τ s) = s := by simpa using hτ 0 s (Nat.zero_le _) (hsj.trans hj)
  have q2 : wd P (τ s) (τ j) = j - s := hτ s j hsj hj
  have q3 : wd P (τ 0) (ρ s) = s := by
    have := hρ 0 s (Nat.zero_le _) (by omega)
    rwa [h0, Nat.sub_zero] at this
  have q4 : wd P (ρ s) x = wd P x (τ 0) - s := by
    have := hρ s (wd P (τ 0) x) (by omega) le_rfl
    rwa [h1, hh] at this
  have fA := four_point P hδ hc (τ 0) (τ s) (τ j) x
  have fB := four_point P hδ hc (τ 0) (τ s) x (ρ s)
  have tr := wd_triangle P x (ρ s) (τ s)
  have cl := hclose s (hsj.trans hj)
  rw [hj0, q2, hh, q1, wd_comm P (τ j) x] at fA
  rw [hh, q3, q1, wd_comm P x (ρ s), q4] at fB
  rw [wd_comm P x (ρ s), q4, wd_comm P (ρ s) (τ s)] at tr
  rw [wd_comm P x (τ s)] at cl tr
  omega

/- The path from `σ i` to `w * σ i` along the geodesic `σ` from `1` to a central `w`. -/
private lemma path_through {w : G} (hw : w ∈ center G) {σ : ℕ → G} {D : ℕ} (h0 : σ 0 = 1)
    (h1 : σ D = w) (hσ : ∀ a b, a ≤ b → b ≤ D → wd P (σ a) (σ b) = b - a)
    (hDw : P.wordLength w = D) {i : ℕ} (hi : i ≤ D) (τ : ℕ → G)
    (hτ : ∀ j, τ j = if j ≤ D - i then σ (i + j) else w * σ (j - (D - i))) :
    τ 0 = σ i ∧ τ D = w * σ i ∧ ∀ a b, a ≤ b → b ≤ D → wd P (τ a) (τ b) = b - a := by
  have t0 : τ 0 = σ i := by simp [hτ]
  have tD : τ D = w * σ i := by
    rw [hτ]
    split_ifs with h
    · obtain rfl : i = 0 := by omega
      simp [h1, h0]
    · congr 2
      omega
  have up (a b : ℕ) (hab : a ≤ b) (hb : b ≤ D) : wd P (τ a) (τ b) ≤ b - a := by
    rw [hτ a, hτ b]
    split_ifs with ha hb'
    · rw [hσ _ _ (by omega) (by omega)]
      omega
    · have t := wd_triangle P (σ (i + a)) (σ D) (w * σ (b - (D - i)))
      rw [hσ _ _ (by omega) le_rfl, h1, ← mul_one w, mul_assoc, wd_mul_left, one_mul, ← h0,
        hσ _ _ (Nat.zero_le _) (by omega)] at t
      omega
    · omega
    · rw [wd_mul_left, hσ _ _ (by omega) (by omega)]
      omega
  refine ⟨t0, tD, fun a b hab hb => le_antisymm (up a b hab hb) ?_⟩
  have e := wd_central P hw (σ i)
  rw [← tD, ← t0, hDw] at e
  have t1 := wd_triangle P (τ 0) (τ a) (τ D)
  have t2 := wd_triangle P (τ a) (τ b) (τ D)
  have u1 := up 0 a (Nat.zero_le _) (by omega)
  have u2 := up b D hb le_rfl
  omega

/- If a central element `w` is long enough, every element is close to a power of `w`. -/
private lemma near_powers {δ : ℝ}
    (hδ : @Metric.IsDeltaHyperbolic G P.normedGroup.toPseudoMetricSpace δ) {c : ℕ}
    (hc : 2 * δ ≤ c) {w : G} (hw : w ∈ center G) (hD : 5 * c + 1 < P.wordLength w) (x : G) :
    ∃ k : ℤ, P.wordLength ((w ^ k)⁻¹ * x) ≤ 5 * c + 1 + P.wordLength w := by
  classical
  obtain ⟨σ, h0, h1, hσ⟩ := exists_geodesic P 1 w
  have hDw : P.wordLength w = wd P 1 w := by simp [wd]
  generalize wd P 1 w = D at h1 hσ hDw
  let A : Set G := {g | ∃ k : ℤ, ∃ i ≤ D, g = w ^ k * σ i}
  have hA (m : ℤ) (g : G) (hg : g ∈ A) : w ^ m * g ∈ A := by
    obtain ⟨k, i, hi, rfl⟩ := hg
    exact ⟨m + k, i, hi, by rw [zpow_add, mul_assoc]⟩
  have hex : ∃ n, ∃ g ∈ A, wd P x g = n := ⟨_, 1, ⟨0, 0, Nat.zero_le _, by simp [h0]⟩, rfl⟩
  obtain ⟨_, ⟨k, i, hi, rfl⟩, hp⟩ := Nat.find_spec hex
  have hmin (g : G) (hg : g ∈ A) : Nat.find hex ≤ wd P x g := Nat.find_min' hex ⟨g, hg, rfl⟩
  have hshift (g : G) : wd P ((w ^ k)⁻¹ * x) g = wd P x (w ^ k * g) := by
    rw [← wd_mul_left P (w ^ k)]
    simp
  have hy (g : G) (hg : g ∈ A) : wd P ((w ^ k)⁻¹ * x) (σ i) ≤ wd P ((w ^ k)⁻¹ * x) g := by
    rw [hshift, hshift, hp]
    exact hmin _ (hA k g hg)
  set y := (w ^ k)⁻¹ * x
  let τ : ℕ → G := fun j => if j ≤ D - i then σ (i + j) else w * σ (j - (D - i))
  obtain ⟨t0, tD, hτ⟩ := path_through P hw h0 h1 hσ hDw hi τ (fun j => rfl)
  have hτA (j : ℕ) (hj : j ≤ D) : τ j ∈ A := by
    change (if j ≤ D - i then σ (i + j) else w * σ (j - (D - i))) ∈ A
    split_ifs with h
    · exact ⟨0, i + j, by omega, by simp⟩
    · exact ⟨1, j - (D - i), by omega, by simp⟩
  have p1 := proj P hδ hc τ hτ y (fun j hj => by rw [t0]; exact hy _ (hτA j hj)) D le_rfl
  have hτ' : ∀ a b, a ≤ b → b ≤ D → wd P (τ (D - a)) (τ (D - b)) = b - a := by
    intro a b hab hb
    rw [wd_comm, hτ _ _ (by omega) (by omega)]
    omega
  have p2 := proj P hδ hc (fun j => τ (D - j)) hτ' (w * y) (fun j hj => by
    simp only [Nat.sub_zero, tD, wd_mul_left]
    have := hy _ (hA (-1) _ (hτA (D - j) (by omega)))
    rwa [zpow_neg, zpow_one, ← wd_mul_left P w y (w⁻¹ * τ (D - j)), mul_inv_cancel_left]
      at this) D le_rfl
  simp only [Nat.sub_zero, Nat.sub_self, tD, t0, wd_mul_left] at p1 p2
  have f := four_point P hδ hc (w * y) y (σ i) (w * σ i)
  rw [wd_mul_left, wd_comm P (w * y) y, wd_central P hw, wd_central P hw, hDw] at f
  refine ⟨k, ?_⟩
  have t := wd_triangle P (w ^ k) (w ^ k * σ i) x
  have e1 : wd P (w ^ k) (w ^ k * σ i) = i := by
    have := hσ 0 i (Nat.zero_le _) hi
    rw [h0] at this
    simpa [wd] using this
  have e2 : wd P (w ^ k * σ i) x = wd P y (σ i) := by rw [wd_comm, hshift]
  rw [e1, e2] at t
  change wd P (w ^ k) x ≤ _
  rw [hDw]
  omega

end Center

/- The center of a word-hyperbolic group is finitely generated. -/
private theorem fg_center_of_isHyperbolic {G : Type*} [Group G] (hG : Group.IsHyperbolic G) :
    Group.FG (Subgroup.center G) := by
  classical
  obtain ⟨ι, hι, P, δ, hδ⟩ := hG
  obtain ⟨c, hc⟩ : ∃ c : ℕ, 2 * δ ≤ c := exists_nat_ge _
  apply (Group.fg_iff_subgroup_fg (center G)).mpr
  rw [Subgroup.fg_iff]
  by_cases hinf : ∃ z ∈ center G, ¬ IsOfFinOrder z
  · obtain ⟨z, hz, hzinf⟩ := hinf
    obtain ⟨N, hN⟩ : ∃ N : ℕ, 5 * c + 1 < P.wordLength (z ^ N) := by
      by_contra! H
      exact (Set.infinite_range_of_injective (injective_pow_iff_not_isOfFinOrder.mpr hzinf))
        ((ball_finite P (5 * c + 1)).subset (by rintro _ ⟨n, rfl⟩; exact H n))
    have hw : z ^ N ∈ center G := pow_mem hz N
    let S : Set G := insert (z ^ N)
      ({g | P.wordLength g ≤ 5 * c + 1 + P.wordLength (z ^ N)} ∩ center G)
    have hSfin : S.Finite := ((ball_finite P _).inter_of_left _).insert _
    have hS : S ⊆ center G := by
      rintro g (rfl | ⟨-, hg⟩)
      exacts [hw, hg]
    refine ⟨S, le_antisymm ?_ ?_, hSfin⟩
    · rw [closure_le]
      exact hS
    · intro g hg
      obtain ⟨k, hk⟩ := near_powers P hδ hc hw hN g
      have e : g = (z ^ N) ^ k * (((z ^ N) ^ k)⁻¹ * g) := by group
      rw [e]
      refine mul_mem (zpow_mem (subset_closure (Set.mem_insert _ _)) k) (subset_closure ?_)
      exact Or.inr ⟨hk, mul_mem (inv_mem (zpow_mem hw k)) hg⟩
  · push Not at hinf
    have hsub : (center G : Set G) ⊆ {g | P.wordLength g ≤ 2 * c + 1} := by
      intro z hz
      obtain ⟨k, hk, hzk⟩ := (isOfFinOrder_iff_pow_eq_one.mp (hinf z hz))
      exact center_torsion_bound P hδ hc hz hk hzk
    have hfin := (ball_finite P _).subset hsub
    exact ⟨_, closure_eq _, hfin⟩

/- The inner automorphism group of a word-hyperbolic group is finitely presented. -/
theorem isFinitelyPresented_range_conj {G : Type*} [Group G] (hG : Group.IsHyperbolic G) :
    Group.IsFinitelyPresented (MulAut.conj (G := G)).range := by
  obtain ⟨-, e, -⟩ := ker_conj_and_quotient_center_equiv_range_conj G
  have := HyperbolicGroupWanted.isFinitelyPresented_of_isHyperbolic hG
  have := fg_center_of_isHyperbolic hG
  have := Group.IsFinitelyPresented.quotient (Subgroup.center G)
    (Subgroup.IsFinitelyNormallyGenerated.of_FG _)
  exact Group.IsFinitelyPresented.equiv e

/- The inner automorphisms form a normal subgroup. -/
theorem normalConj {G : Type*} [Group G] : (MulAut.conj (G := G)).range.Normal :=
  (conj_mul_inv_eq_and_range_conj_normal G).2

attribute [local instance] normalConj

/- A virtually cyclic group has finite outer automorphism group. -/
theorem finite_outerAut_of_finiteIndex_zpowers {G : Type*} [Group G] (g : G)
    (hg : (zpowers g).FiniteIndex) : Finite (MulAut G ⧸ (MulAut.conj (G := G)).range) := by
  classical
  by_cases hfin : Finite G
  · have : Finite (MulAut G) := Finite.of_injective (fun f : MulAut G => (f : G → G))
      (fun f f' h => MulEquiv.ext (congrFun h))
    infer_instance
  have hginf : ¬ IsOfFinOrder g := by
    intro h
    apply hfin
    have h1 := Subgroup.card_mul_index (zpowers g)
    rw [Nat.card_zpowers] at h1
    exact Nat.finite_of_card_ne_zero (by rw [← h1]; exact mul_ne_zero h.orderOf_pos.ne' hg.1)
  -- A characteristic subgroup `K`, generated by the `M`-th powers.
  set M := (zpowers g).normalCore.index with hMdef
  have hM : M ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  set K := closure (Set.range fun x : G => x ^ M) with hKdef
  have hKH : K ≤ zpowers g := (closure_le _).mpr (by
    rintro _ ⟨x, rfl⟩
    exact normalCore_le _ ((zpowers g).normalCore.pow_index_mem x))
  have hgM : g ^ M ∈ K := subset_closure ⟨g, rfl⟩
  have hchar (φ : MulAut G) (x : G) (hx : x ∈ K) : φ x ∈ K := by
    have : K.map (φ : G →* G) ≤ K := by
      rw [MonoidHom.map_closure, closure_le]
      rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      exact subset_closure ⟨φ y, by simp⟩
    exact this ⟨x, hx, rfl⟩
  have hKnormal : K.Normal := ⟨fun n hn y => by
    simpa [MulAut.conj_apply] using hchar (MulAut.conj y) n hn⟩
  obtain ⟨k0, hk0⟩ : ∃ k0 : G, zpowers k0 = K := by
    have : IsCyclic K :=
      isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe hKH) (MulEquiv.surjective _)
    exact (Subgroup.isCyclic_iff_exists_zpowers_eq K).mp this
  have hk0K : k0 ∈ K := hk0 ▸ mem_zpowers k0
  have hmemK (x : G) : x ∈ K ↔ ∃ n : ℤ, k0 ^ n = x := by rw [← hk0, mem_zpowers_iff]
  have hk0inf : ¬ IsOfFinOrder k0 := by
    intro h
    obtain ⟨n, hn⟩ := (hmemK _).mp hgM
    exact hginf ((hn ▸ (h.zpow (i := n)) : IsOfFinOrder (g ^ M)).of_pow hM)
  have hinj : Function.Injective fun n : ℤ => k0 ^ n :=
    injective_zpow_iff_not_isOfFinOrder.mpr hk0inf
  have hpm (φ : MulAut G) : φ k0 = k0 ∨ φ k0 = k0⁻¹ := by
    obtain ⟨a, ha⟩ := (hmemK _).mp (hchar φ k0 hk0K)
    obtain ⟨b, hb⟩ := (hmemK _).mp (hchar φ⁻¹ k0 hk0K)
    have e : k0 ^ (a * b) = k0 ^ (1 : ℤ) := by
      rw [zpow_mul, ha, ← map_zpow, hb, zpow_one]
      simp
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (hinj e) with rfl | rfl
    · left
      simpa using ha.symm
    · right
      simpa using ha.symm
  -- The automorphisms fixing `k0` and acting trivially on `G ⧸ K`.
  let A1 : Subgroup (MulAut G) :=
    { carrier := {φ | φ k0 = k0 ∧ ∀ x, x⁻¹ * φ x ∈ K}
      mul_mem' := by
        rintro φ ψ ⟨hφ1, hφ2⟩ ⟨hψ1, hψ2⟩
        refine ⟨by simp [hψ1, hφ1], fun x => ?_⟩
        have := K.mul_mem (hψ2 x) (hφ2 (ψ x))
        simpa [mul_assoc] using this
      one_mem' := ⟨rfl, fun x => by simp⟩
      inv_mem' := by
        rintro φ ⟨hφ1, hφ2⟩
        refine ⟨?_, fun x => ?_⟩
        · conv_lhs => rw [← hφ1]
          simp
        · have := K.inv_mem (hφ2 (φ⁻¹ x))
          simpa using this }
  have hKfin : K.FiniteIndex := by
    have e1 := Subgroup.card_mul_index ((zpowers g).map (QuotientGroup.mk' K))
    have e2 := Subgroup.index_map_dvd (H := zpowers g) (QuotientGroup.mk'_surjective K)
    rw [MonoidHom.map_zpowers, Nat.card_zpowers] at e1
    rw [MonoidHom.map_zpowers] at e2
    have ho : orderOf (QuotientGroup.mk' K g) ≠ 0 := by
      refine (IsOfFinOrder.orderOf_pos ?_).ne'
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨M, Nat.pos_of_ne_zero hM, ?_⟩
      rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hgM
    have hi : (zpowers (QuotientGroup.mk' K g)).index ≠ 0 := fun h =>
      hg.1 (Nat.eq_zero_of_zero_dvd (h ▸ e2))
    have : Finite (G ⧸ K) := Nat.finite_of_card_ne_zero (by rw [← e1]; exact mul_ne_zero ho hi)
    exact Subgroup.finiteIndex_of_finite_quotient
  have hfixK (φ : MulAut G) (hφ : φ ∈ A1) (y : G) (hy : y ∈ K) : φ y = y := by
    obtain ⟨n, rfl⟩ := (hmemK y).mp hy
    rw [map_zpow, hφ.1]
  have hfixC (φ : MulAut G) (hφ : φ ∈ A1) (x : G) (hx : ∀ y ∈ K, x * y = y * x) : φ x = x := by
    obtain ⟨n, hn⟩ := (hmemK _).mp (hφ.2 x)
    have hKfin' : K.index ≠ 0 := hKfin.index_ne_zero
    have hφx : φ x = x * k0 ^ n := by rw [hn]; group
    have hcomm : Commute x (k0 ^ n) := hx _ (zpow_mem hk0K n)
    have e := hfixK φ hφ _ (K.pow_index_mem x)
    rw [map_pow, hφx, hcomm.mul_pow, mul_eq_left, ← zpow_natCast, ← zpow_mul] at e
    have : n * K.index = 0 := hinj (by simpa using e)
    have hn0 : n = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd (by exact_mod_cast h) hKfin'
    rw [hφx, hn0, zpow_zero, mul_one]
  -- `A1` has finite index.
  have hmap (φ : MulAut G) : K.map (φ : G →* G) = K := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hchar φ x hx
    · intro x hx
      exact ⟨φ⁻¹ x, hchar φ⁻¹ x hx, by simp⟩
  let ρ : MulAut G →* MulAut (G ⧸ K) :=
    { toFun := fun φ => QuotientGroup.congr K K φ (hmap φ)
      map_one' := by
        ext x
        induction x using QuotientGroup.induction_on
        simp [QuotientGroup.congr_mk]
      map_mul' := by
        intro φ ψ
        ext x
        induction x using QuotientGroup.induction_on
        simp [QuotientGroup.congr_mk] }
  have hA1 : ρ.ker ⊓ MulAction.stabilizer (MulAut G) k0 ≤ A1 := by
    rintro φ ⟨hφ1, hφ2⟩
    refine ⟨hφ2, fun x => ?_⟩
    have h1 : ρ φ (QuotientGroup.mk x) = QuotientGroup.mk x := by
      rw [MonoidHom.mem_ker.mp hφ1]
      rfl
    simp only [ρ, MonoidHom.coe_mk, OneHom.coe_mk, QuotientGroup.congr_mk] at h1
    have h2 := K.inv_mem (QuotientGroup.eq.mp h1)
    simpa using h2
  have hfinAut : Finite (MulAut (G ⧸ K)) :=
    Finite.of_injective (fun f : MulAut (G ⧸ K) => (f : G ⧸ K → G ⧸ K))
      (fun f f' h => MulEquiv.ext (congrFun h))
  have hker : ρ.ker.FiniteIndex := ⟨by rw [Subgroup.index_ker]; exact Nat.card_pos.ne'⟩
  have hstab : (MulAction.stabilizer (MulAut G) k0).FiniteIndex := by
    refine ⟨?_⟩
    rw [MulAction.index_stabilizer]
    have hsub : MulAction.orbit (MulAut G) k0 ⊆ {k0, k0⁻¹} := by
      rintro _ ⟨φ, rfl⟩
      rcases hpm φ with h | h
      · exact Or.inl h
      · exact Or.inr h
    exact ((Set.ncard_pos ((Set.toFinite _).subset hsub)).mpr
      ⟨k0, MulAction.mem_orbit_self k0⟩).ne'
  have hAfin : A1.FiniteIndex := Subgroup.finiteIndex_of_le hA1
  -- Each element centralizes or inverts `K`.
  have hdich (x : G) : (∀ y ∈ K, x * y = y * x) ∨ (∀ y ∈ K, x * y * x⁻¹ = y⁻¹) := by
    rcases hpm (MulAut.conj x) with h | h
    · left
      intro y hy
      obtain ⟨n, rfl⟩ := (hmemK y).mp hy
      have h' : x * k0 * x⁻¹ = k0 := by simpa [MulAut.conj_apply] using h
      have hc : Commute x k0 := by
        rw [Commute, SemiconjBy, ← mul_inv_eq_iff_eq_mul, h']
      exact (hc.zpow_right n).eq
    · right
      intro y hy
      obtain ⟨n, rfl⟩ := (hmemK y).mp hy
      have h' : x * k0 * x⁻¹ = k0⁻¹ := by simpa [MulAut.conj_apply] using h
      rw [← conj_zpow, h', inv_zpow]
  have hconjA (k : G) (hk : k ∈ K) : MulAut.conj k ∈ A1 := by
    refine ⟨?_, fun x => ?_⟩
    · obtain ⟨n, rfl⟩ := (hmemK k).mp hk
      rw [MulAut.conj_apply, ((Commute.refl k0).zpow_left n).eq, mul_inv_cancel_right]
    · have := K.mul_mem (hKnormal.conj_mem _ hk x⁻¹) (K.inv_mem hk)
      simpa [MulAut.conj_apply, mul_assoc] using this
  -- The image of `A1` in the outer automorphism group has at most two elements.
  let π := QuotientGroup.mk' (MulAut.conj (G := G)).range
  have hπconj (k : G) : π (MulAut.conj k) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨k, rfl⟩
  have himg : (A1.map π : Set (MulAut G ⧸ (MulAut.conj (G := G)).range)).Finite := by
    by_cases hC : ∀ x : G, ∀ y ∈ K, x * y = y * x
    · apply (Set.finite_singleton (1 : MulAut G ⧸ (MulAut.conj (G := G)).range)).subset
      rintro _ ⟨φ, hφ, rfl⟩
      have : φ = 1 := MulEquiv.ext fun x => hfixC φ hφ x (hC x)
      simp [this]
    push Not at hC
    obtain ⟨s, y0, hy0, hsy⟩ := hC
    have hs : ∀ y ∈ K, s * y * s⁻¹ = y⁻¹ := (hdich s).resolve_left (fun h => hsy (h y0 hy0))
    have hs' : ∀ y ∈ K, s⁻¹ * y⁻¹ * s = y := fun y hy => by rw [← hs y hy]; group
    have hinjA (φ χ : MulAut G) (hφ : φ ∈ A1) (hχ : χ ∈ A1) (h : φ s = χ s) : φ = χ := by
      ext x
      rcases hdich x with hx | hx
      · rw [hfixC φ hφ x hx, hfixC χ hχ x hx]
      · have hsx : ∀ y ∈ K, (s⁻¹ * x) * y = y * (s⁻¹ * x) := by
          intro y hy
          calc s⁻¹ * x * y = s⁻¹ * (x * y * x⁻¹) * x := by group
            _ = s⁻¹ * y⁻¹ * s * (s⁻¹ * x) := by rw [hx y hy]; group
            _ = y * (s⁻¹ * x) := by rw [hs' y hy]
        calc φ x = φ s * φ (s⁻¹ * x) := by rw [← map_mul, mul_inv_cancel_left]
          _ = χ s * χ (s⁻¹ * x) := by rw [h, hfixC φ hφ _ hsx, hfixC χ hχ _ hsx]
          _ = χ x := by rw [← map_mul, mul_inv_cancel_left]
    have hk0s (j : ℤ) : k0 ^ j * s = s * k0 ^ (-j) := by
      have := hs _ (zpow_mem hk0K (-j))
      rw [zpow_neg, inv_inv] at this
      rw [← this]
      group
    have hkey (φ ψ : MulAut G) (hφ : φ ∈ A1) (hψ : ψ ∈ A1) (n : ℤ)
        (h : s⁻¹ * φ s = k0 ^ (2 * n) * (s⁻¹ * ψ s)) : π φ = π ψ := by
      have e : φ = MulAut.conj (k0 ^ (-n)) * ψ := by
        apply hinjA φ _ hφ (A1.mul_mem (hconjA _ (zpow_mem hk0K _)) hψ)
        obtain ⟨m, hm⟩ := (hmemK _).mp (hψ.2 s)
        have hψs : ψ s = s * k0 ^ m := by rw [hm]; group
        have hφs : φ s = s * k0 ^ (2 * n + m) := by
          rw [zpow_add, hm, ← h, mul_inv_cancel_left]
        rw [MulAut.mul_apply, MulAut.conj_apply, hψs, hφs, ← mul_assoc, hk0s, neg_neg,
          mul_assoc, mul_assoc, ← zpow_neg, neg_neg, ← zpow_add, ← zpow_add]
        congr 2
        ring
      rw [e, map_mul, hπconj, one_mul]
    by_cases hodd : ∃ ψ0 ∈ A1, ∃ m : ℤ, s⁻¹ * ψ0 s = k0 ^ (2 * m + 1)
    · obtain ⟨ψ0, hψ0, m0, hm0⟩ := hodd
      apply (({1, π ψ0} : Set (MulAut G ⧸ (MulAut.conj (G := G)).range)).toFinite).subset
      rintro _ ⟨φ, hφ, rfl⟩
      obtain ⟨m, hm⟩ := (hmemK _).mp (hφ.2 s)
      rcases Int.even_or_odd' m with ⟨n, rfl | rfl⟩
      · left
        have := hkey φ 1 hφ A1.one_mem n (by simp [← hm])
        simpa using this
      · right
        exact hkey φ ψ0 hφ hψ0 (n - m0) (by
          rw [← hm, hm0, ← zpow_add]
          congr 1
          ring)
    · push Not at hodd
      apply (Set.finite_singleton (1 : MulAut G ⧸ (MulAut.conj (G := G)).range)).subset
      rintro _ ⟨φ, hφ, rfl⟩
      obtain ⟨m, hm⟩ := (hmemK _).mp (hφ.2 s)
      rcases Int.even_or_odd' m with ⟨n, rfl | rfl⟩
      · have := hkey φ 1 hφ A1.one_mem n (by simp [← hm])
        simpa using this
      · exact absurd hm.symm (hodd φ hφ n)
  have : Finite (A1.map π) := himg.to_subtype
  have hidx : (A1.map π).index ≠ 0 := fun h => hAfin.index_ne_zero
    (Nat.eq_zero_of_zero_dvd
      (h ▸ Subgroup.index_map_dvd (H := A1) (QuotientGroup.mk'_surjective _)))
  have e := Subgroup.card_mul_index (A1.map π)
  exact Nat.finite_of_card_ne_zero (by rw [← e]; exact mul_ne_zero Nat.card_pos.ne' hidx)

/- If an element translates the indices of a family of points, its powers do so too. -/
theorem zpow_smul_line {G X : Type*} [Group G] [MulAction G X] {g : G} {p : ℤ → X} {r : ℤ}
    (h : ∀ i, g • p i = p (r + i)) (n i : ℤ) : g ^ n • p i = p (n * r + i) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one, mul_smul, ih, h]
    congr 1; ring
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, mul_smul, ih, inv_smul_eq_iff, h]
    congr 1; ring

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
