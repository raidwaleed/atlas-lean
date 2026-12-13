/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.GMMDSZeroPatterns
public import CSLibExt.Coding.LinearCode
public import CSLibExt.Coding.GMMDSGenericMinor
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The zero-pattern criterion for MDS generators

Necessity concerns an arbitrary generator matrix $G \in F^{k \times n}$ over any field $F$
($0 < k \le n$): if $G$ vanishes at every prescribed position in $Z_i$ and generates a
$[n, k, n - k + 1]_F$ MDS code, then $Z$ satisfies Lovett's GM-MDS admissibility condition
$|\bigcap_{i \in I} Z_i| + |I| \le k$ for every nonempty row subset $I \subseteq \{1, \dots, k\}$.

## References

* S. Lovett, *MDS matrices over small fields: a proof of the GM-MDS conjecture*, FOCS 2018,
  §1 (the MDS condition and generic realization), <https://arxiv.org/abs/1803.02523>.
-/

public section

namespace Cslib.CodingTheory.GMMDS

open Matrix

/-- **MDS generators satisfy the GM-MDS condition.** Let `0 < k ≤ n`, let `F` be any field, and
prescribe a set `Z i` of zero columns in each of the `k` rows. If a generator matrix over `F` is
zero at every prescribed entry and its row code has dimension `k` and minimum distance
`n - k + 1`, then `Z` satisfies the GM-MDS condition.

Source: S. Lovett, *MDS matrices over small fields: a proof of the GM-MDS conjecture*, §1,
<https://arxiv.org/abs/1803.02523>. -/
theorem admissible_of_mds_generator {F : Type*} [Field F] [DecidableEq F]
    {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) (Z : Fin k → Finset (Fin n))
    (G : Matrix (Fin k) (Fin n) F) (hZ : ∀ i, ∀ j ∈ Z i, G i j = 0)
    (hdim : Module.finrank F (LinearCode.ofGenerator G) = k)
    (hdist : (LinearCode.ofGenerator G).minDist = ((n - k + 1 : ℕ) : ℕ∞)) :
    IsAdmissible Z := by
  have _ := hk
  -- Since `finrank F (range G.vecMulLinear) = k = finrank F (Fin k → F)`, `G.vecMulLinear` is
  -- injective.
  have hinj : Function.Injective G.vecMulLinear := by
    rw [← LinearMap.ker_eq_bot]
    have hrn := LinearMap.finrank_range_add_finrank_ker G.vecMulLinear
    have hdom : Module.finrank F (Fin k → F) = k := by simp
    change Module.finrank F (LinearCode.ofGenerator G) +
      Module.finrank F (LinearMap.ker G.vecMulLinear) = Module.finrank F (Fin k → F) at hrn
    have hker0 : Module.finrank F (LinearMap.ker G.vecMulLinear) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hker0
  -- Every nonzero codeword `m ᵥ* G` has Hamming weight at least `n - k + 1`.
  have hwt : ∀ m : Fin k → F, m ≠ 0 → n - k + 1 ≤ hammingNorm (m ᵥ* G) := by
    intro m hm
    have hcmem : m ᵥ* G ∈ LinearCode.ofGenerator G := LinearCode.encode_mem_ofGenerator G m
    have hcne : m ᵥ* G ≠ 0 := by
      intro h0
      apply hm
      exact hinj (by simpa [Matrix.vecMulLinear_apply] using h0)
    have hle := LinearCode.le_minDist_iff.mp hdist.ge (m ᵥ* G) hcmem 0 (Submodule.zero_mem _) hcne
    rw [hammingDist_zero_right] at hle
    exact_mod_cast hle
  intro I hI
  let C : Finset (Fin n) := Finset.univ.filter fun j ↦ ∀ i ∈ I, j ∈ Z i
  change C.card + I.card ≤ k
  by_contra hlt
  have hgt : k + 1 ≤ C.card + I.card := by omega
  -- Helper: any nonzero message supported in `I` vanishes on `C` and has weight `≥ n - k + 1`.
  have hvanish_C : ∀ m : Fin k → F, (∀ i, i ∉ I → m i = 0) →
      ∀ j ∈ C, (m ᵥ* G) j = 0 := by
    intro m hsupp j hj
    have hjZ : ∀ i ∈ I, j ∈ Z i := (Finset.mem_filter.mp hj).2
    simp only [Matrix.vecMul, dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ I
    · rw [hZ i j (hjZ i hi), mul_zero]
    · rw [hsupp i hi, zero_mul]
  by_cases hCk : k ≤ C.card
  · -- Already `|C| ≥ k`: pick any single row `i₀ ∈ I`.
    obtain ⟨i₀, hi₀⟩ := hI
    let m : Fin k → F := Pi.single i₀ 1
    have hmne : m ≠ 0 := fun h ↦ one_ne_zero (α := F) (by simpa [m] using congr_fun h i₀)
    have hsupp : ∀ i, i ∉ I → m i = 0 := fun i hi ↦
      Pi.single_eq_of_ne (by rintro rfl; exact hi hi₀) 1
    have hsub : (Finset.univ.filter fun j ↦ (m ᵥ* G) j ≠ 0) ⊆ Cᶜ := by
      intro j hj
      simp only [Finset.mem_compl]
      intro hjC
      exact (Finset.mem_filter.mp hj).2 (hvanish_C m hsupp j hjC)
    have hcard : hammingNorm (m ᵥ* G) ≤ Cᶜ.card := Finset.card_le_card hsub
    rw [Finset.card_compl, Fintype.card_fin] at hcard
    have hge := hwt m hmne
    omega
  · -- `|C| < k`: pick `D ⊆ Cᶜ` of size `k - |C| < |I|` and find a nonzero `u : I → F`
    -- whose codeword vanishes on `D` as well as `C`.
    have hCcompl : k - C.card ≤ Cᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]; omega
    obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hCcompl
    let extend : (↥I → F) →ₗ[F] (Fin k → F) :=
      { toFun := fun u i ↦ if hi : i ∈ I then u ⟨i, hi⟩ else 0
        map_add' := fun u v ↦ by ext i; by_cases hi : i ∈ I <;> simp [hi]
        map_smul' := fun c u ↦ by ext i; by_cases hi : i ∈ I <;> simp [hi] }
    let proj : (Fin n → F) →ₗ[F] (↥D → F) :=
      { toFun := fun w j ↦ w j.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let φ : (↥I → F) →ₗ[F] (↥D → F) := proj.comp (G.vecMulLinear.comp extend)
    have hdim_lt : Module.finrank F (↥D → F) < Module.finrank F (↥I → F) := by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
      omega
    have hker_ne : LinearMap.ker φ ≠ ⊥ := by
      intro hbot
      have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
      omega
    obtain ⟨u, huker, hune⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    let m : Fin k → F := extend u
    have hmne : m ≠ 0 := by
      intro hm0
      apply hune
      ext ⟨i, hi⟩
      have := congr_fun hm0 i
      simpa [m, extend, hi] using this
    have hsupp : ∀ i, i ∉ I → m i = 0 := fun i hi ↦ by simp [m, extend, hi]
    have hvanish_D : ∀ j ∈ D, (m ᵥ* G) j = 0 := by
      intro j hj
      have h0 := congr_fun (LinearMap.mem_ker.mp huker) ⟨j, hj⟩
      simpa [φ, proj, m, Matrix.vecMulLinear_apply] using h0
    have hdisj : Disjoint C D :=
      Finset.disjoint_left.mpr fun j hjC hjD ↦ (Finset.mem_compl.mp (hDsub hjD)) hjC
    have hsub : (Finset.univ.filter fun j ↦ (m ᵥ* G) j ≠ 0) ⊆ (C ∪ D)ᶜ := by
      intro j hj
      simp only [Finset.mem_compl, Finset.mem_union, not_or]
      have hne := (Finset.mem_filter.mp hj).2
      exact ⟨fun hjC ↦ hne (hvanish_C m hsupp j hjC), fun hjD ↦ hne (hvanish_D j hjD)⟩
    have hcard : hammingNorm (m ᵥ* G) ≤ (C ∪ D)ᶜ.card := Finset.card_le_card hsub
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj, hDcard] at hcard
    have hge := hwt m hmne
    omega

end Cslib.CodingTheory.GMMDS
