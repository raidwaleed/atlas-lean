/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic

/-!
# Hilbert's Theorem 90 for the Krull topology, in cocycle form

Let `L/K` be any field extension, finite or infinite, and give `Gal(L/K)` the Krull topology. Every
multiplicative `1`-cocycle `f : Gal(L/K) → Lˣ` that is locally constant, that is, continuous for
the discrete topology on `Lˣ`, is a coboundary
(`groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_isLocallyConstant`). For a Galois extension
`L/K`, finite or infinite, this is the classical statement, the cocycle form of
`H¹(Gal(L/K), Lˣ) = 1` for the cohomology of the profinite group `Gal(L/K)` with coefficients in
the discrete module `Lˣ`; it is the special case in which `L/K` is Galois.

The cocycle is `1` on the open subgroup `Gal(L/E)` of a finite subextension `E/K`, so it is
constant on the fibres of the restriction map to the finite set of `K`-embeddings `E →ₐ[K] L`.
Dedekind's independence of characters then gives `c ∈ E` for which the Hilbert 90 sum
`y = ∑ f(σ) σ(c)`, over representatives `σ` of the restrictions, is nonzero, and
`f σ = σ(y⁻¹) / y⁻¹`. No normality, separability or algebraicity of `L/K` is used.

## Main results

* `groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_isLocallyConstant`
-/

@[expose] public section

namespace groupCohomology

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

-- A `1`-cocycle that is `1` on a subgroup `N` is constant on the left cosets of `N`.
private lemma eq_of_inv_mul_mem {f : Gal(L/K) → Lˣ} (hf : IsMulCocycle₁ f)
    {N : Subgroup Gal(L/K)} (h1 : ∀ n ∈ N, f n = 1) {σ τ : Gal(L/K)} (h : σ⁻¹ * τ ∈ N) :
    f τ = f σ := by
  have := hf σ (σ⁻¹ * τ)
  rw [mul_inv_cancel_left, h1 _ h, smul_one, one_mul] at this
  exact this

/-- **Hilbert's Theorem 90 in cocycle form, for any field extension.** Let `L/K` be a field
extension, finite or infinite, with the Krull topology on `Gal(L/K)`. Every locally constant
multiplicative `1`-cocycle `f : Gal(L/K) → Lˣ` is a coboundary: `f σ = σ x / x` for some
`x : Lˣ`. The classical Hilbert 90 for Galois extensions, finite or infinite, is the special case
in which `L/K` is Galois. -/
theorem isMulCoboundary₁_of_isMulCocycle₁_of_isLocallyConstant
    (f : Gal(L/K) → Lˣ) (hf : IsMulCocycle₁ f) (hlc : IsLocallyConstant f) :
    IsMulCoboundary₁ f := by
  classical
  have hopen : {σ : Gal(L/K) | f σ = 1} ∈ nhds (1 : Gal(L/K)) :=
    (hlc.isOpen_fiber 1).mem_nhds (map_one_of_isMulCocycle₁ hf)
  obtain ⟨E, hEfin, hEsub⟩ := (krullTopology_mem_nhds_one_iff K L _).1 hopen
  have : FiniteDimensional K E := hEfin
  let _ : Fintype (E →ₐ[K] L) := minpoly.AlgHom.fintype K E L
  -- restriction of automorphisms to `E`
  let r : Gal(L/K) → (E →ₐ[K] L) := fun σ => (σ : L →ₐ[K] L).comp E.val
  have hr : ∀ σ (x : E), r σ x = σ (x : L) := fun _ _ => rfl
  have hfib : ∀ σ τ : Gal(L/K), r σ = r τ → f σ = f τ := by
    intro σ τ h
    refine (eq_of_inv_mul_mem hf (N := E.fixingSubgroup)
      (fun n hn => hEsub hn) ?_).symm
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have := congrArg (fun φ : E →ₐ[K] L => φ ⟨x, hx⟩) h
    simp only [hr] at this
    rw [AlgEquiv.mul_apply, ← this, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  let S : Finset (E →ₐ[K] L) := Finset.univ.filter (fun φ => φ ∈ Set.range r)
  have hS : ∀ φ, φ ∈ S ↔ ∃ σ, r σ = φ := fun φ => by simp [S]
  let s : (E →ₐ[K] L) → Gal(L/K) := fun φ => if h : ∃ σ, r σ = φ then h.choose else 1
  have hs : ∀ φ ∈ S, r (s φ) = φ := fun φ hφ => by
    have h := (hS φ).1 hφ
    simp only [s, h, ↓reduceDIte]
    exact h.choose_spec
  -- the Hilbert-90 sum
  let y : E → L := fun c => ∑ φ ∈ S, (f (s φ) : L) * φ c
  -- Dedekind: some `y c` is nonzero
  have hne : ∃ c, y c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hli : LinearIndependent L (fun φ : E →ₐ[K] L => (φ : E → L)) :=
      (linearIndependent_monoidHom E L).comp (fun φ : E →ₐ[K] L => (φ : E →* L))
        (fun φ ψ h => AlgHom.ext fun x => DFunLike.congr_fun h x)
    have hsum : ∑ φ ∈ S, (f (s φ) : L) • (φ : E → L) = 0 := by
      funext c
      simpa [Finset.sum_apply, y] using hcon c
    have h0 := linearIndependent_iff'.mp hli S (fun φ => (f (s φ) : L)) hsum (r 1)
      ((hS _).2 ⟨1, rfl⟩)
    exact (f (s (r 1))).ne_zero h0
  obtain ⟨c, hc⟩ := hne
  -- the Galois action on `y c`
  have hact : ∀ σ : Gal(L/K), σ (y c) = ((f σ)⁻¹ : Lˣ) * y c := by
    intro σ
    let comp : (E →ₐ[K] L) → (E →ₐ[K] L) := fun φ => (σ : L →ₐ[K] L).comp φ
    let comp' : (E →ₐ[K] L) → (E →ₐ[K] L) := fun φ => ((σ⁻¹ : Gal(L/K)) : L →ₐ[K] L).comp φ
    have hcomp : ∀ φ ∈ S, comp φ ∈ S := fun φ hφ => by
      obtain ⟨τ, rfl⟩ := (hS φ).1 hφ
      exact (hS _).2 ⟨σ * τ, rfl⟩
    have hcomp' : ∀ φ ∈ S, comp' φ ∈ S := fun φ hφ => by
      obtain ⟨τ, rfl⟩ := (hS φ).1 hφ
      exact (hS _).2 ⟨σ⁻¹ * τ, rfl⟩
    have hterm : ∀ φ ∈ S, σ ((f (s φ) : L) * φ c) =
        ((f σ)⁻¹ : Lˣ) * ((f (s (comp φ)) : L) * comp φ c) := by
      intro φ hφ
      have hcoc := congrArg Units.val (hf σ (s φ))
      have hfe : f (σ * s φ) = f (s (comp φ)) := hfib _ _ (by
        rw [hs _ (hcomp φ hφ)]
        apply AlgHom.ext
        intro x
        change (σ * s φ) (x : L) = σ (φ x)
        rw [AlgEquiv.mul_apply, ← hr (s φ) x, hs φ hφ])
      rw [Units.val_mul, hfe] at hcoc
      rw [map_mul]
      have hsm : ((σ • f (s φ) : Lˣ) : L) = σ ((f (s φ) : L)) := rfl
      rw [← hsm]
      have hinv : ((f σ)⁻¹ : Lˣ) * (f σ : L) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [hcoc]
      change _ = _ * (_ * σ (φ c))
      calc ((σ • f (s φ) : Lˣ) : L) * σ (φ c)
          = (((f σ)⁻¹ : Lˣ) * (f σ : L)) * (((σ • f (s φ) : Lˣ) : L) * σ (φ c)) := by
            rw [hinv, one_mul]
        _ = ((f σ)⁻¹ : Lˣ) * ((((σ • f (s φ) : Lˣ) : L) * (f σ : L)) * σ (φ c)) := by ring
    calc σ (y c) = ∑ φ ∈ S, σ ((f (s φ) : L) * φ c) := map_sum _ _ _
      _ = ∑ φ ∈ S, ((f σ)⁻¹ : Lˣ) * ((f (s (comp φ)) : L) * comp φ c) :=
          Finset.sum_congr rfl hterm
      _ = ((f σ)⁻¹ : Lˣ) * ∑ φ ∈ S, ((f (s (comp φ)) : L) * comp φ c) := by
          rw [Finset.mul_sum]
      _ = ((f σ)⁻¹ : Lˣ) * y c := by
          congr 1
          refine Finset.sum_nbij' comp comp' hcomp hcomp' ?_ ?_ (fun _ _ => rfl)
          · intro φ _
            apply AlgHom.ext
            intro x
            change σ⁻¹ (σ (φ x)) = φ x
            rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
          · intro φ _
            apply AlgHom.ext
            intro x
            change σ (σ⁻¹ (φ x)) = φ x
            rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  refine ⟨(Units.mk0 (y c) hc)⁻¹, fun σ => ?_⟩
  apply Units.ext
  have hsm : (((σ • (Units.mk0 (y c) hc)⁻¹ : Lˣ)) : L) = σ ((y c)⁻¹) := by
    change σ (((Units.mk0 (y c) hc)⁻¹ : Lˣ) : L) = _
    rw [Units.val_inv_eq_inv_val, Units.val_mk0]
  rw [Units.val_div_eq_div_val, hsm, map_inv₀, hact]
  have hfσ : (f σ : L) ≠ 0 := (f σ).ne_zero
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
  field_simp

end groupCohomology
