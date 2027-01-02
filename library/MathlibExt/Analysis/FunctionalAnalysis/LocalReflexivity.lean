/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.RingTheory.Finiteness.Bilinear

@[expose] public section

namespace MathlibExt.Analysis.FunctionalAnalysis.LocalReflexivityWanted

variable {𝕜 : Type*} [RCLike 𝕜]

section

variable {F X Y Z : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- **Helly's lemma** for an affine map. Let `L : Z → Y` be a bounded linear map of normed spaces,
`y₀ ∈ Y`, `B` an element of the bidual `Z**` and `r` a real number such that
`‖Ψ y₀ + B (Ψ ∘ L)‖ < r` for every `Ψ` in the dual `Y*` with `‖Ψ‖ ≤ 1`. Then for every finitely
generated subspace `W` of the dual `Z*` there is `z ∈ Z` with `‖y₀ + L z‖ < r` and `ψ z = B ψ` for
all `ψ ∈ W`. -/
private theorem exists_helly (B : StrongDual 𝕜 (StrongDual 𝕜 Z)) (L : Z →L[𝕜] Y) (y₀ : Y) {r : ℝ}
    (hB : ∀ Ψ : StrongDual 𝕜 Y, ‖Ψ‖ ≤ 1 → ‖Ψ y₀ + B (Ψ.comp L)‖ < r)
    {W : Submodule 𝕜 (StrongDual 𝕜 Z)} (hW : W.FG) :
    ∃ z, ‖y₀ + L z‖ < r ∧ ∀ ψ ∈ W, ψ z = B ψ := by
  -- on a finitely generated space of functionals, `B` is the evaluation at some point
  have hev {V : Submodule 𝕜 (StrongDual 𝕜 Z)} (hV : V.FG) : ∃ z, ∀ ψ ∈ V, ψ z = B ψ := by
    have := Module.Finite.iff_fg.2 hV
    have hinj : Function.Injective ((ContinuousLinearMap.coeLM 𝕜).domRestrict V) :=
      ContinuousLinearMap.coe_injective.comp Subtype.val_injective
    obtain ⟨z, hz⟩ :=
      (LinearMap.flip_surjective_iff₁ (V₁ := V)).2 hinj (B.toLinearMap.domRestrict V)
    exact ⟨z, fun ψ hψ => LinearMap.congr_fun hz ⟨ψ, hψ⟩⟩
  obtain ⟨z₀, hz₀⟩ := hev hW
  -- let `g` norm `y₀ + L z₀` modulo the image `K` of the common kernel of `W`, and let `z₁` be a
  -- point at which `B` evaluates both `W` and `g ∘ L`; then `L z₁ = L z₀` modulo `K`, and the
  -- hypothesis on `B` shows that `y₀ + L z₀` has norm `< r` modulo `K`
  let K : Submodule 𝕜 Y := (⨅ ψ ∈ W, LinearMap.ker (ψ : Z →ₗ[𝕜] 𝕜)).map (L : Z →ₗ[𝕜] Y)
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' 𝕜 (K.mkQ (y₀ + L z₀))
  obtain ⟨z₁, hz₁⟩ := hev (hW.sup (Submodule.fg_span_singleton ((g.comp K.mkQL).comp L)))
  have h01 : K.mkQ (L z₁) = K.mkQ (L z₀) := (Submodule.Quotient.eq K).2 ⟨z₁ - z₀, by
    simp +contextual [hz₀, hz₁ _ (Submodule.mem_sup_left _)], map_sub L z₁ z₀⟩
  have h := hB (g.comp K.mkQL) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y =>
    g.le_of_opNorm_le_of_le hg (Submodule.Quotient.norm_mk_le K y))
  rw [← hz₁ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))] at h
  change ‖g (K.mkQ y₀) + g (K.mkQ (L z₁))‖ < r at h
  rw [h01, ← map_add, ← map_add, hgx, RCLike.norm_ofReal, abs_norm] at h
  -- correct `z₀` by an element of the common kernel of `W`
  obtain ⟨y, hy, hyr⟩ := QuotientAddGroup.norm_lt_iff.1 h
  obtain ⟨z, hz, hzy⟩ := (Submodule.Quotient.eq K).1 hy
  replace hz : ∀ ψ ∈ W, ψ z = 0 := by simpa using hz
  refine ⟨z₀ + z, ?_, fun ψ hψ => by rw [map_add, hz₀ ψ hψ, hz ψ hψ, add_zero]⟩
  rwa [map_add, show L z = y - (y₀ + L z₀) from hzy, ← add_assoc, add_sub_cancel]

/-- Let `i : F → Y` be a linear map on a finite-dimensional normed space and `J : X → Y` a linear
isometry of normed spaces. Then there are a linear map `S : F → X`, finitely many vectors `b j ∈ Y`
and linear functionals `Q j` on `F` with `i m = J (S m) + ∑ j, Q j m • b j` for all `m ∈ F`, and
with `S m = x` and `Q j m = 0` for all `j` whenever `i m = J x`. -/
private theorem exists_decomposition [FiniteDimensional 𝕜 F] (i : F →ₗ[𝕜] Y) (J : X →ₗᵢ[𝕜] Y) :
    ∃ (S : F →ₗ[𝕜] X) (d : ℕ) (b : Fin d → Y) (Q : Fin d → F →ₗ[𝕜] 𝕜),
      (∀ m, i m = J (S m) + ∑ j, Q j m • b j) ∧ ∀ m x, i m = J x → S m = x ∧ ∀ j, Q j m = 0 := by
  let S : Y →ₗ[𝕜] X := J.toLinearMap.leftInverse
  have hS x : S (J x) = x :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.2 J.injective) x
  let R : F →ₗ[𝕜] Y := i - J.toLinearMap ∘ₗ S ∘ₗ i
  let b := Module.finBasis 𝕜 (LinearMap.range R)
  refine ⟨S ∘ₗ i, _, fun j => b j, fun j => b.coord j ∘ₗ R.rangeRestrict, fun m => ?_,
    fun m x h => ⟨by simp [h, hS], fun j => ?_⟩⟩
  · have h := congrArg Subtype.val (b.sum_repr (R.rangeRestrict m))
    rw [Submodule.coe_sum] at h
    exact eq_add_of_sub_eq' h.symm
  · have h1 : R.rangeRestrict m = 0 := Subtype.ext (by simp [R, h, hS])
    simp [h1]

/-- Let `i : F → X**` be a linear isometry from a finite-dimensional normed space into the bidual of
a normed space `X`, `N` a finitely generated subspace of the dual `X*`, `p a` finitely many vectors
of `F` with `‖p a‖ ≤ 1`, and `r > 1`. Then some bounded linear map `T : F → X` satisfies
`‖T (p a)‖ < r` for all `a`, `φ (T m) = i m φ` for all `φ ∈ N` and `m ∈ F`, and `T m = x` whenever
`i m` is the canonical image of `x` in `X**`. -/
private theorem exists_operator [FiniteDimensional 𝕜 F] {ι : Type*} [Finite ι]
    (i : F →ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X)) {N : Submodule 𝕜 (StrongDual 𝕜 X)} (hN : N.FG)
    (p : ι → F) (hp : ∀ a, ‖p a‖ ≤ 1) {r : ℝ} (hr : 1 < r) :
    ∃ T : F →L[𝕜] X, (∀ a, ‖T (p a)‖ < r) ∧ (∀ φ ∈ N, ∀ m, φ (T m) = i m φ) ∧
      ∀ m x, i m = NormedSpace.inclusionInDoubleDual 𝕜 X x → T m = x := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨S, d, b, Q, hdec, hfix⟩ := exists_decomposition (𝕜 := 𝕜) (X := X)
    (Y := StrongDual 𝕜 (StrongDual 𝕜 X)) i.toLinearMap (NormedSpace.inclusionInDoubleDualLi 𝕜)
  replace hdec m : i m = NormedSpace.inclusionInDoubleDual 𝕜 X (S m) + ∑ j, Q j m • b j := hdec m
  -- `T m` will be `S m + U m y` for some `y ∈ Xᵈ`; with the tuple `b`, seen as an element `B` of
  -- the bidual of `Xᵈ`, in place of `y`, the value is `i m`
  let U : F →ₗ[𝕜] (Fin d → X) →L[𝕜] X := ∑ j, (Q j).smulRight (.proj j)
  let B : StrongDual 𝕜 (StrongDual 𝕜 (Fin d → X)) :=
    ∑ j, (b j).comp ((ContinuousLinearMap.single 𝕜 (fun _ => X) j).precomp 𝕜)
  have hB (φ : StrongDual 𝕜 X) m : φ (S m) + B (φ.comp (U m)) = i m φ := by
    have h j : (φ.comp (U m)).comp (.single 𝕜 (fun _ => X) j) = Q j m • φ := by
      ext x
      simp [U, Pi.single_apply]
    have h1 : B (φ.comp (U m)) = ∑ j, b j (Q j m • φ) :=
      (sum_apply ..).trans (Finset.sum_congr rfl fun j _ => congrArg (b j) (h j))
    simp [h1, hdec]
  -- Helly's lemma for one functional `φ`: it takes the value `i (p a) φ` at some `x` with `‖x‖ < r`
  have hx (φ : StrongDual 𝕜 X) a : ∃ x, ‖x‖ < r ∧ φ x = i (p a) φ := by
    obtain ⟨x, hx, hxφ⟩ := exists_helly (i (p a)) (.id 𝕜 X) 0 (r := r) (fun ψ hψ => by
      rw [map_zero, zero_add]
      exact ((i (p a)).le_of_opNorm_le_of_le ((i.norm_map _).trans_le (hp a)) hψ).trans_lt
        (by rwa [one_mul])) (Submodule.fg_span_singleton φ)
    exact ⟨x, by simpa using hx, hxφ φ (Submodule.mem_span_singleton_self φ)⟩
  -- the hypothesis of Helly's lemma for the affine map `y ↦ (S (p a) + U (p a) y)ₐ`
  have hL (Ψ : StrongDual 𝕜 (ι → X)) (hΨ : ‖Ψ‖ ≤ 1) :
      ‖Ψ (fun a => S (p a)) + B (Ψ.comp (.pi fun a => U (p a)))‖ < r := by
    let ψ a := Ψ.comp (.single 𝕜 (fun _ => X) a)
    choose x hxr hxψ using fun a => hx (ψ a) a
    have h : Ψ.comp (.pi fun a => U (p a)) = ∑ a, (ψ a).comp (U (p a)) := by
      ext y
      simpa [ψ] using (ContinuousLinearMap.sum_comp_single 𝕜 _ Ψ fun a => U (p a) y).symm
    have h1 : Ψ (fun a => S (p a)) + B (Ψ.comp (.pi fun a => U (p a))) = Ψ x := by
      rw [h, map_sum, ← ContinuousLinearMap.sum_comp_single 𝕜 _ Ψ (fun a => S (p a)),
        ← Finset.sum_add_distrib, ← ContinuousLinearMap.sum_comp_single 𝕜 _ Ψ x]
      exact Finset.sum_congr rfl fun a _ => (hB _ _).trans (hxψ a).symm
    rw [h1]
    refine (Ψ.le_of_opNorm_le hΨ x).trans_lt ?_
    rwa [one_mul, pi_norm_lt_iff (zero_lt_one.trans hr)]
  -- the functionals `φ ∘ U m` with `φ ∈ N` and `m ∈ F` span a finitely generated space
  let β : StrongDual 𝕜 X →ₗ[𝕜] F →ₗ[𝕜] StrongDual 𝕜 (Fin d → X) :=
    (ContinuousLinearMap.compL 𝕜 (Fin d → X) X 𝕜).toLinearMap₁₂.compl₂ U
  obtain ⟨y, hy, hW⟩ := exists_helly B _ _ hL (hN.map₂ β Module.Finite.fg_top)
  refine ⟨(S + (ContinuousLinearMap.apply 𝕜 X y).toLinearMap ∘ₗ U).toContinuousLinearMap,
    fun a => (norm_le_pi_norm _ a).trans_lt hy, fun φ hφ m => ?_,
    fun m x h => by simp [U, hfix m x h]⟩
  rw [← hB, ← hW (φ.comp (U m)) (Submodule.apply_mem_map₂ β hφ (Submodule.mem_top (x := m)))]
  exact map_add φ (S m) (U m y)

/-- **Local reflexivity for an isometric embedding.** Let `i : F → X**` be a linear isometry from a
finite-dimensional normed space into the bidual of a normed space `X`, `N` a finitely generated
subspace of the dual `X*` and `ε > 0`. Then some bounded linear map `T : F → X` satisfies
`(1 + ε)⁻¹ * ‖m‖ ≤ ‖T m‖ ≤ (1 + ε) * ‖m‖` for all `m ∈ F`, `φ (T m) = i m φ` for all `φ ∈ N` and
`m ∈ F`, and `T m = x` whenever `i m` is the canonical image of `x` in `X**`. -/
private theorem exists_almost_isometry [FiniteDimensional 𝕜 F]
    (i : F →ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X)) {N : Submodule 𝕜 (StrongDual 𝕜 X)} (hN : N.FG)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : F →L[𝕜] X, (∀ m, (1 + ε)⁻¹ * ‖m‖ ≤ ‖T m‖ ∧ ‖T m‖ ≤ (1 + ε) * ‖m‖) ∧
      (∀ φ ∈ N, ∀ m, φ (T m) = i m φ) ∧
      ∀ m x, i m = NormedSpace.inclusionInDoubleDual 𝕜 X x → T m = x := by
  have : ProperSpace F := FiniteDimensional.proper_rclike 𝕜 F
  let δ := ε / (2 * (1 + ε))
  have hδ : 0 < δ := by positivity
  have hδε : 2 * δ * (1 + ε) = ε := by
    simp only [δ]
    field_simp
  -- a finite `δ`-net `t` of the unit sphere, and functionals `g k` that almost norm its points
  obtain ⟨t, hts, htf, hcover⟩ := (isCompact_sphere (0 : F) 1).finite_cover_balls hδ
  have := htf.to_subtype
  have ht (k : t) : ‖(k : F)‖ = 1 := by simpa using hts k.2
  have hnet (m : F) (hm : ‖m‖ = 1) : ∃ k : t, ‖m - k‖ ≤ δ := by
    obtain ⟨k, hk, hmk⟩ := Set.mem_iUnion₂.1 (hcover (by simpa using hm))
    exact ⟨⟨k, hk⟩, by simpa [dist_eq_norm] using (Metric.mem_ball.1 hmk).le⟩
  have hg (k : t) : ∃ g : StrongDual 𝕜 X, ‖g‖ ≤ 1 ∧ 1 - δ ≤ ‖i k g‖ := by
    obtain ⟨g, h1, h2⟩ := (i k).exists_lt_apply_of_lt_opNorm
      (show 1 - δ < ‖i k‖ by rw [i.norm_map, ht]; linarith)
    exact ⟨g, h1.le, h2.le⟩
  choose g hg1 hgk using hg
  obtain ⟨T, hTk, hTN, hTJ⟩ := exists_operator i (hN.sup (Submodule.fg_span (Set.finite_range g)))
    (fun k : t => (k : F)) (fun k => (ht k).le) (r := 1 + δ) (by linarith)
  -- the bounds on the net give the bounds on the unit sphere
  have hup : ‖T‖ ≤ 1 + ε := by
    have h : ‖T‖ ≤ 1 + δ + ‖T‖ * δ := T.opNorm_le_of_unit_norm (by positivity) fun m hm => by
      obtain ⟨k, hk⟩ := hnet m hm
      have h1 := norm_add_le (T k) (T (m - k))
      rw [← map_add, add_sub_cancel] at h1
      linarith [T.le_opNorm_of_le hk, hTk k]
    nlinarith [norm_nonneg T]
  have hlow (m : F) (hm : ‖m‖ = 1) : 1 ≤ (1 + ε) * ‖T m‖ := by
    obtain ⟨k, hk⟩ := hnet m hm
    have h1 : ‖i m (g k)‖ ≤ ‖T m‖ := by
      rw [← hTN (g k) (Submodule.mem_sup_right (Submodule.subset_span ⟨k, rfl⟩))]
      exact ((g k).le_of_opNorm_le (hg1 k) _).trans_eq (one_mul _)
    have h2 : ‖i (m - k) (g k)‖ ≤ δ * 1 :=
      (i (m - k)).le_of_opNorm_le_of_le ((i.norm_map _).trans_le hk) (hg1 k)
    have h3 := norm_sub_le (i m (g k)) (i (m - k) (g k))
    rw [i.map_sub, sub_apply] at h2 h3
    rw [sub_sub_cancel] at h3
    nlinarith [hgk k]
  refine ⟨T, fun m => ⟨?_, T.le_of_opNorm_le hup m⟩,
    fun φ hφ => hTN φ (Submodule.mem_sup_left hφ), hTJ⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  exact T.bound_of_antilipschitz
    (antilipschitz_of_bound_of_norm_one (𝕜 := 𝕜) (K := ⟨1 + ε, by positivity⟩) T hlow) m

end

/--
**Principle of local reflexivity.** Let $E$ be a normed space (not necessarily complete) over
$\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, with dual $E^*$, bidual $E^{**}$ and canonical
embedding $J \colon E \to E^{**}$.
Let $M$ and $N$ be finite-dimensional normed spaces over $\mathbb{K}$ with bounded linear maps
(not necessarily injective) $i_M \colon M \to E^{**}$ and $i_N \colon N \to E^*$, and let
$\varepsilon > 0$. Then
there is a bounded linear map $T \colon M \to E$ such that for all $m \in M$, $n \in N$ and
$x \in E$ we have
$(1 + \varepsilon)^{-1} \|i_M(m)\| \le \|T m\| \le (1 + \varepsilon) \|i_M(m)\|$,
$i_N(n)(T m) = i_M(m)(i_N(n))$, and $T m = x$ whenever $i_M(m) = J x$.
The classical statement, for a Banach space $E$ and finite-dimensional subspaces
$M \subseteq E^{**}$ and $N \subseteq E^*$ (injective $i_M$ and $i_N$), is the special case.

Proof: Helly's lemma applied to finitely many linear conditions plus one norm bound, then a finite
$\delta$-net of the unit sphere of $i_M(M)$ turns net-point bounds into the $(1+\varepsilon)$
bounds (the elementary proof in Albiac–Kalton, *Topics in Banach Space Theory*).

Proves `Wanted` entry `principle_of_local_reflexivity`.

Source: J.
Lindenstrauss and H. Rosenthal, Israel J. Math. 7 (1969) 325-349, principle of local reflexivity;
Johnson-Rosenthal-Zippin 1971 refinements; Albiac and Kalton, Topics in Banach Space Theory; Lean
states the `RCLike` normed-space version with finite-dimensional `M, N` and arbitrary bounded
`iM, iN`, with `(1+ε)`-isometry and pairing preservation; the Banach-space version with
injective `iM, iN` is the special case.
-/
public theorem principle_of_local_reflexivity
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {M : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M] [FiniteDimensional 𝕜 M]
    {N : Type*} [NormedAddCommGroup N] [NormedSpace 𝕜 N] [FiniteDimensional 𝕜 N]
    (iM : M →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E))
    (iN : N →L[𝕜] StrongDual 𝕜 E)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (T : M →L[𝕜] E),
      (∀ m : M, (1 + ε)⁻¹ * ‖iM m‖ ≤ ‖T m‖ ∧ ‖T m‖ ≤ (1 + ε) * ‖iM m‖)
      ∧ (∀ (m : M) (n : N), (iN n) (T m) = (iM m) (iN n))
      ∧ (∀ (m : M) (x : E), iM m = NormedSpace.inclusionInDoubleDual 𝕜 E x → T m = x) := by
  let F := LinearMap.range iM.toLinearMap
  let _ : NormedAddCommGroup F :=
    Submodule.normedAddCommGroup (E := StrongDual 𝕜 (StrongDual 𝕜 E)) F
  let _ : NormedSpace 𝕜 F := Submodule.normedSpace (E := StrongDual 𝕜 (StrongDual 𝕜 E)) F
  let i : F →ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) := ⟨F.subtype, fun _ => rfl⟩
  obtain ⟨T, h1, h2, h3⟩ := exists_almost_isometry i
    (N := LinearMap.range iN.toLinearMap) (Module.Finite.iff_fg.1 inferInstance) hε
  let e : M →ₗ[𝕜] F := iM.toLinearMap.rangeRestrict
  exact ⟨T.comp e.toContinuousLinearMap, fun m => h1 (e m), fun m n => h2 _ ⟨n, rfl⟩ (e m),
    fun m => h3 (e m)⟩

end MathlibExt.Analysis.FunctionalAnalysis.LocalReflexivityWanted
