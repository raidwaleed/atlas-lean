/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import PhyslibExt.Chemistry.VariationalPerturbationHuckel

/-! # The honeycomb nearest-neighbour tight-binding model

The one-particle operator `-t` times the adjacency operator of the honeycomb lattice in the plane,
with two sites per unit cell and real hopping energy `t`, on the complex Hilbert space of
square-summable wave functions on the sites. It is bounded with norm at most `3 |t|` and
self-adjoint, and its compressions to finite sets of sites are Hückel matrices with `α = 0` and
`β = -t`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Physics

open PhyslibExt.Chemistry.VariationalPerturbationHuckel
open scoped lp InnerProductSpace

/-- The triangular Bravais lattice `Λ = {m a₁ + n a₂ | m n : ℤ}` of the honeycomb lattice with
nearest-neighbour distance `a`, spanned by `a₁ = (a / 2) (3, √3)` and `a₂ = (a / 2) (3, -√3)`. -/
noncomputable def honeycombBravais (a : ℝ) : Set (ℝ × ℝ) :=
  {x | ∃ m n : ℤ, x = (m : ℝ) • ((a / 2) • ((3 : ℝ), √3)) + (n : ℝ) • ((a / 2) • ((3 : ℝ), -√3))}

/-- The nearest-neighbour vectors `δ₁ = (a / 2) (1, √3)`, `δ₂ = (a / 2) (1, -√3)` and
`δ₃ = -a (1, 0)` of the honeycomb lattice, indexed by `0`, `1`, `2`. -/
noncomputable def honeycombBond (a : ℝ) : Fin 3 → ℝ × ℝ :=
  ![(a / 2) • ((1 : ℝ), √3), (a / 2) • ((1 : ℝ), -√3), -a • ((1 : ℝ), 0)]

/-- The sites `A ∪ B` of the honeycomb lattice, with sublattices `A = Λ` and `B = Λ + δ₃`. -/
noncomputable def honeycombSites (a : ℝ) : Set (ℝ × ℝ) :=
  honeycombBravais a ∪ (· + honeycombBond a 2) '' honeycombBravais a

/-- The nearest-neighbour bonds of the honeycomb lattice: each `A` site `R` is joined to the
three `B` sites `R + δⱼ`, and the relation is symmetrised. -/
noncomputable def honeycombGraph (a : ℝ) : SimpleGraph (honeycombSites a) :=
  SimpleGraph.fromRel fun u v =>
    (u : ℝ × ℝ) ∈ honeycombBravais a ∧ ∃ j, (v : ℝ × ℝ) = (u : ℝ × ℝ) + honeycombBond a j

section Helpers

private lemma bravais_add_bond_mem_B {a : ℝ} {x : ℝ × ℝ} (hx : x ∈ honeycombBravais a)
    (j : Fin 3) :
    x + honeycombBond a j ∈ (· + honeycombBond a 2) '' honeycombBravais a := by
  rcases hx with ⟨m, n, rfl⟩
  fin_cases j
  · refine ⟨((m + 1 : ℤ) : ℝ) • ((a / 2) • ((3 : ℝ), √3)) +
        (n : ℝ) • ((a / 2) • ((3 : ℝ), -√3)), ⟨m + 1, n, rfl⟩, ?_⟩
    ext <;> simp [honeycombBond] <;> ring
  · refine ⟨(m : ℝ) • ((a / 2) • ((3 : ℝ), √3)) +
        ((n + 1 : ℤ) : ℝ) • ((a / 2) • ((3 : ℝ), -√3)), ⟨m, n + 1, rfl⟩, ?_⟩
    ext <;> simp [honeycombBond] <;> ring
  · exact ⟨_, ⟨m, n, rfl⟩, rfl⟩

private lemma sub_bond_mem_bravais_of_mem_B {a : ℝ} {x : ℝ × ℝ}
    (hx : x ∈ (· + honeycombBond a 2) '' honeycombBravais a) (j : Fin 3) :
    x - honeycombBond a j ∈ honeycombBravais a := by
  rcases hx with ⟨r, ⟨m, n, rfl⟩, rfl⟩
  fin_cases j
  · refine ⟨m - 1, n, ?_⟩
    ext <;> simp [honeycombBond] <;> ring
  · refine ⟨m, n - 1, ?_⟩
    ext <;> simp [honeycombBond] <;> ring
  · exact ⟨m, n, by simp⟩

private lemma bravais_disjoint_B {a : ℝ} (ha : 0 < a) {x : ℝ × ℝ}
    (hA : x ∈ honeycombBravais a)
    (hB : x ∈ (· + honeycombBond a 2) '' honeycombBravais a) : False := by
  rcases hA with ⟨m, n, rfl⟩
  rcases hB with ⟨r, ⟨m', n', rfl⟩, heq⟩
  have h1 : (m' : ℝ) * (a / 2 * 3) + (n' : ℝ) * (a / 2 * 3) + -a =
      (m : ℝ) * (a / 2 * 3) + (n : ℝ) * (a / 2 * 3) := by
    simpa [honeycombBond] using congrArg Prod.fst heq
  have hmul : a * ((3 * (m' + n') - 2 : ℤ) : ℝ) = a * ((3 * (m + n) : ℤ) : ℝ) := by
    push_cast
    linarith
  have hcast : ((3 * (m' + n') - 2 : ℤ) : ℝ) = ((3 * (m + n) : ℤ) : ℝ) :=
    mul_left_cancel₀ ha.ne' hmul
  have hint : (3 * (m' + n') - 2 : ℤ) = 3 * (m + n) := Int.cast_injective hcast
  omega

private lemma honeycombBond_injective {a : ℝ} (ha : 0 < a) :
    Function.Injective (honeycombBond a) := by
  intro i j hij
  have hsqrt : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    have h1 := congrArg Prod.fst hij
    have h2 := congrArg Prod.snd hij
    simp [honeycombBond] at h1 h2
    nlinarith

private lemma honeycombBond_ne_zero {a : ℝ} (ha : 0 < a) (j : Fin 3) :
    honeycombBond a j ≠ 0 := by
  intro h0
  have h1 := congrArg Prod.fst h0
  fin_cases j <;>
    simp [honeycombBond] at h1 <;>
    linarith

private noncomputable def bondShift {a : ℝ} (j : Fin 3) (v : honeycombSites a) :
    honeycombSites a :=
  letI := Classical.propDecidable
  if hA : (v : ℝ × ℝ) ∈ honeycombBravais a then
    ⟨(v : ℝ × ℝ) + honeycombBond a j, Or.inr (bravais_add_bond_mem_B hA j)⟩
  else
    ⟨(v : ℝ × ℝ) - honeycombBond a j,
      Or.inl (sub_bond_mem_bravais_of_mem_B (v.2.resolve_left hA) j)⟩

private lemma bondShift_involutive {a : ℝ} (ha : 0 < a) (j : Fin 3) (v : honeycombSites a) :
    bondShift j (bondShift j v) = v := by
  classical
  by_cases hA : (v : ℝ × ℝ) ∈ honeycombBravais a
  · have hnotA : (v : ℝ × ℝ) + honeycombBond a j ∉ honeycombBravais a := fun h =>
      bravais_disjoint_B ha h (bravais_add_bond_mem_B hA j)
    apply Subtype.ext
    simp [bondShift, hA, hnotA]
  · have hB : (v : ℝ × ℝ) ∈ (· + honeycombBond a 2) '' honeycombBravais a := v.2.resolve_left hA
    have hA' : (v : ℝ × ℝ) - honeycombBond a j ∈ honeycombBravais a :=
      sub_bond_mem_bravais_of_mem_B hB j
    apply Subtype.ext
    simp [bondShift, hA, hA']

private noncomputable def bondEquiv {a : ℝ} (ha : 0 < a) (j : Fin 3) :
    honeycombSites a ≃ honeycombSites a where
  toFun := bondShift j
  invFun := bondShift j
  left_inv := bondShift_involutive ha j
  right_inv := bondShift_involutive ha j

private lemma bondShift_injective_dir {a : ℝ} (ha : 0 < a) (v : honeycombSites a) :
    Function.Injective (fun j : Fin 3 => bondShift j v) := by
  classical
  intro i j hij
  have hv := congrArg Subtype.val hij
  by_cases hA : (v : ℝ × ℝ) ∈ honeycombBravais a
  · simp only [bondShift, dite_eq_left hA] at hv
    exact honeycombBond_injective ha (add_left_cancel hv)
  · simp only [bondShift, dite_eq_right hA] at hv
    exact honeycombBond_injective ha (sub_right_inj.mp hv)

private lemma adj_iff_exists_bondShift {a : ℝ} (ha : 0 < a) (v u : honeycombSites a) :
    (honeycombGraph a).Adj v u ↔ ∃ j : Fin 3, u = bondShift j v := by
  classical
  simp only [honeycombGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, ⟨hA, j, hvu⟩ | ⟨hAu, j, huv⟩⟩
    · refine ⟨j, Subtype.ext ?_⟩
      simp [bondShift, hA, hvu]
    · have hnotA : (u : ℝ × ℝ) + honeycombBond a j ∉ honeycombBravais a := fun h =>
        bravais_disjoint_B ha h (bravais_add_bond_mem_B hAu j)
      refine ⟨j, Subtype.ext ?_⟩
      simp [bondShift, huv, hnotA]
  · rintro ⟨j, rfl⟩
    by_cases hA : (v : ℝ × ℝ) ∈ honeycombBravais a
    · refine ⟨?_, Or.inl ⟨hA, j, by simp [bondShift, hA]⟩⟩
      intro heq
      have hval := congrArg Subtype.val heq
      simp only [bondShift, dite_eq_left hA] at hval
      exact honeycombBond_ne_zero ha j (add_left_cancel (hval.symm.trans (add_zero _).symm))
    · have hB := v.2.resolve_left hA
      have hA' : (bondShift j v : ℝ × ℝ) ∈ honeycombBravais a := by
        simpa [bondShift, hA] using sub_bond_mem_bravais_of_mem_B hB j
      refine ⟨?_, Or.inr ⟨hA', j, by simp [bondShift, hA]⟩⟩
      intro heq
      have hval := congrArg Subtype.val heq
      simp only [bondShift, dite_eq_right hA] at hval
      exact honeycombBond_ne_zero ha j (sub_eq_self.mp hval.symm)

private lemma neighborSet_eq_range_bondShift {a : ℝ} (ha : 0 < a) (v : honeycombSites a) :
    (honeycombGraph a).neighborSet v = Set.range (fun j : Fin 3 => bondShift j v) := by
  ext u
  simp only [SimpleGraph.mem_neighborSet, Set.mem_range, adj_iff_exists_bondShift ha v u, eq_comm]

private lemma neighborSet_ncard {a : ℝ} (ha : 0 < a) (v : honeycombSites a) :
    ((honeycombGraph a).neighborSet v).ncard = 3 := by
  rw [neighborSet_eq_range_bondShift ha v,
    Set.ncard_range_of_injective (bondShift_injective_dir ha v), Nat.card_fin]

private lemma memℓp_comp_equiv {α : Type*} (e : α ≃ α) (ψ : ℓ²(α, ℂ)) :
    Memℓp (fun v => ψ (e v)) 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  exact ((memℓp_gen_iff hp).mp ψ.2).comp_injective e.injective

private lemma norm_comp_equiv {α : Type*} (e : α ≃ α) (ψ : ℓ²(α, ℂ)) :
    ‖(⟨fun v => ψ (e v), memℓp_comp_equiv e ψ⟩ : ℓ²(α, ℂ))‖ = ‖ψ‖ := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
  congr 1
  exact Equiv.tsum_eq e (fun v => ‖ψ v‖ ^ (2 : ENNReal).toReal)

private noncomputable def permOp {α : Type*} (e : α ≃ α) : ℓ²(α, ℂ) →L[ℂ] ℓ²(α, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ⟨fun v => ψ (e v), memℓp_comp_equiv e ψ⟩
      map_add' := fun φ ψ => by ext v; rfl
      map_smul' := fun c ψ => by ext v; rfl }
    1
    (fun ψ => by rw [one_mul]; exact le_of_eq (norm_comp_equiv e ψ))

private lemma permOp_apply {α : Type*} (e : α ≃ α) (ψ : ℓ²(α, ℂ)) (v : α) :
    permOp e ψ v = ψ (e v) := rfl

private lemma permOp_norm_le_one {α : Type*} (e : α ≃ α) : ‖permOp e‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma permOp_isSelfAdjoint {α : Type*} (e : α ≃ α) (he : ∀ x, e (e x) = x) :
    IsSelfAdjoint (permOp e) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro φ ψ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  calc ∑' v, ⟪permOp e φ v, ψ v⟫_ℂ
      = ∑' v, ⟪φ (e v), ψ v⟫_ℂ := rfl
    _ = ∑' v, ⟪φ (e (e v)), ψ (e v)⟫_ℂ :=
        (Equiv.tsum_eq e (fun v => ⟪φ (e v), ψ v⟫_ℂ)).symm
    _ = ∑' v, ⟪φ v, permOp e ψ v⟫_ℂ := by simp_rw [he, permOp_apply]

end Helpers

/-- **The honeycomb nearest-neighbour tight-binding model.** Let `a > 0`, let `Λ` be the
triangular lattice spanned by `a₁ = (a / 2) (3, √3)` and `a₂ = (a / 2) (3, -√3)`
(`honeycombBravais`), let `δ₁ = (a / 2) (1, √3)`, `δ₂ = (a / 2) (1, -√3)`, `δ₃ = -a (1, 0)`
(`honeycombBond`), and let the honeycomb lattice have sites `A ∪ B` with `A = Λ` and
`B = Λ + δ₃` (`honeycombSites`), each `A` site `R` being joined to the three `B` sites `R + δⱼ`
(`honeycombGraph`). Then every site has exactly three nearest neighbours, and for every real
hopping energy `t` there is a bounded operator `H` on `ℓ²(A ∪ B; ℂ)` with
`(H ψ)(v) = -t ∑_{u ∼ v} ψ(u)`, the sum running over the three nearest neighbours `u` of `v`,
such that `‖H‖ ≤ 3 |t|`, `H` is self-adjoint, and for every finite family of distinct sites
`e : Fin n ↪ A ∪ B` the matrix `⟪δ_{e i}, H δ_{e j}⟫` of the compression of `H` to their span is
the Hückel matrix `huckelMatrix 0 (-t) G` of the induced graph `G` on those sites, that is
`α = 0` and `β = -t`. The formula determines `H`, which is the nearest-neighbour model for one
spin.

Source: A. H. Castro Neto, F. Guinea, N. M. R. Peres, K. S. Novoselov and A. K. Geim, *The
electronic properties of graphene*, Reviews of Modern Physics 81 (2009), 109–162,
doi:10.1103/RevModPhys.81.109, Eqs. (1)–(5) of arXiv:0709.1163v2 with `t' = 0`, and Fig. 2.
The description of graphene analogues follows D. Sheberla et al., *High electrical conductivity in
Ni₃(2,3,6,7,10,11-hexaiminotriphenylene)₂, a semiconducting metal–organic graphene analogue*,
Journal of the American Chemical Society 136 (2014), doi:10.1021/ja502765n. -/
public theorem honeycomb_tightBinding {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (∀ v : honeycombSites a, ((honeycombGraph a).neighborSet v).ncard = 3) ∧
    ∃ H : ℓ²(honeycombSites a, ℂ) →L[ℂ] ℓ²(honeycombSites a, ℂ),
      (∀ (ψ : ℓ²(honeycombSites a, ℂ)) (v : honeycombSites a),
        H ψ v = -(t : ℂ) * ∑' u : (honeycombGraph a).neighborSet v, ψ u) ∧
      ‖H‖ ≤ 3 * |t| ∧ IsSelfAdjoint H ∧
      ∀ (n : ℕ) (e : Fin n ↪ honeycombSites a) (i j : Fin n),
        haveI := Classical.decRel ((honeycombGraph a).comap e).Adj
        ⟪lp.single 2 (e i) (1 : ℂ), H (lp.single 2 (e j) 1)⟫_ℂ =
          (huckelMatrix 0 (-t) ((honeycombGraph a).comap e) i j : ℂ) := by
  refine ⟨neighborSet_ncard ha, ?_⟩
  let U : Fin 3 → ℓ²(honeycombSites a, ℂ) →L[ℂ] ℓ²(honeycombSites a, ℂ) :=
    fun j => permOp (bondEquiv ha j)
  let H : ℓ²(honeycombSites a, ℂ) →L[ℂ] ℓ²(honeycombSites a, ℂ) :=
    (-(t : ℂ)) • (U 0 + U 1 + U 2)
  have hH_apply : ∀ (ψ : ℓ²(honeycombSites a, ℂ)) (v : honeycombSites a),
      H ψ v = -(t : ℂ) * ∑' u : (honeycombGraph a).neighborSet v, ψ u := by
    intro ψ v
    let f : Fin 3 → (honeycombGraph a).neighborSet v :=
      fun j => ⟨bondShift j v, (adj_iff_exists_bondShift ha v _).mpr ⟨j, rfl⟩⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun i j hij => bondShift_injective_dir ha v (congrArg Subtype.val hij), ?_⟩
      rintro ⟨u, hu⟩
      rcases (adj_iff_exists_bondShift ha v u).mp hu with ⟨j, rfl⟩
      exact ⟨j, rfl⟩
    let eqv : Fin 3 ≃ (honeycombGraph a).neighborSet v := Equiv.ofBijective f hf_bij
    have htsum : (∑' u : (honeycombGraph a).neighborSet v, ψ u) =
        ∑ j : Fin 3, ψ (bondShift j v) := by
      rw [← Equiv.tsum_eq eqv (fun u => ψ u), tsum_fintype]
      rfl
    rw [htsum, Fin.sum_univ_three]
    change (-(t : ℂ)) * (U 0 ψ v + U 1 ψ v + U 2 ψ v) = _
    rfl
  have hH_norm : ‖H‖ ≤ 3 * |t| := by
    calc ‖H‖ = ‖-(t : ℂ)‖ * ‖U 0 + U 1 + U 2‖ := norm_smul _ _
      _ = |t| * ‖U 0 + U 1 + U 2‖ := by simp
      _ ≤ |t| * (‖U 0‖ + ‖U 1‖ + ‖U 2‖) := by
          gcongr
          calc ‖U 0 + U 1 + U 2‖ ≤ ‖U 0 + U 1‖ + ‖U 2‖ := norm_add_le _ _
            _ ≤ ‖U 0‖ + ‖U 1‖ + ‖U 2‖ := by gcongr; exact norm_add_le _ _
      _ ≤ |t| * (1 + 1 + 1) := by
          gcongr
          · exact permOp_norm_le_one _
          · exact permOp_norm_le_one _
          · exact permOp_norm_le_one _
      _ = 3 * |t| := by ring
  have hH_sa : IsSelfAdjoint H := by
    have hU : ∀ j : Fin 3, IsSelfAdjoint (U j) :=
      fun j => permOp_isSelfAdjoint (bondEquiv ha j) (bondShift_involutive ha j)
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro φ ψ
    have hsym : ∀ j : Fin 3, ⟪U j φ, ψ⟫_ℂ = ⟪φ, U j ψ⟫_ℂ := fun j =>
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hU j) φ ψ
    change ⟪(-(t : ℂ)) • (U 0 φ + U 1 φ + U 2 φ), ψ⟫_ℂ =
      ⟪φ, (-(t : ℂ)) • (U 0 ψ + U 1 ψ + U 2 ψ)⟫_ℂ
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      map_neg, Complex.conj_ofReal, hsym]
  refine ⟨H, hH_apply, hH_norm, hH_sa, ?_⟩
  intro n e i j
  classical
  have hinner : ⟪lp.single 2 (e i) (1 : ℂ), H (lp.single 2 (e j) 1)⟫_ℂ =
      H (lp.single 2 (e j) 1) (e i) := by
    rw [lp.inner_eq_tsum, tsum_eq_single (e i)]
    · simp [lp.single_apply]
    · intro v hv
      simp [lp.single_apply, hv]
  rw [hinner, hH_apply]
  have hsum :
      (∑' u : (honeycombGraph a).neighborSet (e i),
        (lp.single 2 (e j) (1 : ℂ) : ℓ²(honeycombSites a, ℂ)) u) =
      if (honeycombGraph a).Adj (e i) (e j) then (1 : ℂ) else 0 := by
    by_cases hadj : (honeycombGraph a).Adj (e i) (e j)
    · rw [ite_eq_left hadj, tsum_eq_single (⟨e j, hadj⟩ : (honeycombGraph a).neighborSet (e i))]
      · simp [lp.single_apply]
      · rintro ⟨u, hu⟩ hne
        have hne' : u ≠ e j := fun h => hne (Subtype.ext h)
        simp [lp.single_apply, hne']
    · rw [ite_eq_right hadj]
      have hzero : ∀ u : (honeycombGraph a).neighborSet (e i),
          (lp.single 2 (e j) (1 : ℂ) : ℓ²(honeycombSites a, ℂ)) u = 0 := by
        rintro ⟨u, hu⟩
        have hne : u ≠ e j := fun h => hadj (h ▸ hu)
        simp [lp.single_apply, hne]
      simp_rw [hzero]
      simp
  rw [hsum]
  simp only [huckelMatrix, Matrix.add_apply, Matrix.smul_apply, zero_smul,
    SimpleGraph.adjMatrix_apply, SimpleGraph.comap_adj, smul_eq_mul]
  split_ifs <;> simp

end WantedExt.Physics
