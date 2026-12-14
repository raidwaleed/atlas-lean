/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Monotone.Defs

/-!
# Combinatorial diversity of immunoglobulin gene rearrangement

A heavy-chain choice uses one V, one D and one J gene, giving $v_H d_H j_H$ combinations. A
light-chain choice uses one V and one J gene from the same locus, either kappa or lambda, giving
$v_\kappa j_\kappa + v_\lambda j_\lambda$ combinations. Heavy–light pairings are counted by the
product of the two counts.

This module proves `card_combinations`, establishing the exact cardinalities, strict monotonicity
in every gene count over positive integers, the single-gene heavy-chain V increment, and the
human IGH/IGK combinatorial repertoire bounds.
-/

namespace WantedExt.Biology.Biochemistry.ImmunoglobulinGeneRearrangement

/-- In one haploid genome, let the positive integers `vH`, `dH`, `jH` count usable heavy-chain
V, D and J genes, and let `vK`, `jK` and `vL`, `jL` count usable V and J genes at the kappa and
lambda loci. Count each choice of one gene of each required kind once, ignoring junctional
diversity, somatic hypermutation, pseudogenes and differences between haplotypes. All such
choices are allowed. A light-chain choice is tagged by its locus and never mixes the two loci.

The heavy-chain count is `vH * dH * jH`, the light-chain count is `vK * jK + vL * jL`, and the
number of heavy–light pairings is the product of the two counts. Each of these three counts is
strictly increasing when any one of its input counts ranges over positive integers with all
others fixed. Adding one heavy-chain V gene adds `dH * jH` heavy-chain choices.

For `38 ≤ vH ≤ 46`, `dH = 23` and `jH = 6`, the heavy-chain count is between 5,244 and 6,348.
For `31 ≤ vK ≤ 35` and `jK = 5`, the kappa count is between 155 and 175. With both sets of
ranges, the heavy–kappa pairing count is between 812,820 and 1,110,900. All bounds are inclusive.

Human gene counts: M.-P. Lefranc and G. Lefranc, *Immunoglobulins or antibodies: IMGT® bridging
genes, structures and functions*, Biomedicines 8(9) (2020), 319, §2.5 and the potential genomic
IGH and IGK repertoires, <https://doi.org/10.3390/biomedicines8090319>. The product-of-counts
convention is discussed by K. J. L. Jackson, M. J. Kidd, Y. Wang and A. M. Collins, *The shape of
the lymphocyte receptor repertoire: lessons from the B cell receptor*, Frontiers in Immunology 4
(2013), 263, section “Biases in combinatorial diversity and the shaping of the repertoire”,
<https://doi.org/10.3389/fimmu.2013.00263>. The conclusions are derived from this counting model;
the sources do not prove the combined statement. -/
public theorem card_combinations (vH dH jH vK jK vL jL : ℕ)
    (hvH : 0 < vH) (hdH : 0 < dH) (hjH : 0 < jH) (hvK : 0 < vK) (hjK : 0 < jK)
    (hvL : 0 < vL) (hjL : 0 < jL) :
    let heavy := fun (v d j : ℕ) => Fin v × Fin d × Fin j
    let lightAtLocus := fun (v j : ℕ) => Fin v × Fin j
    let light := fun vK jK vL jL => lightAtLocus vK jK ⊕ lightAtLocus vL jL
    let heavyCount := fun v d j => Fintype.card (heavy v d j)
    let lightCount := fun vK jK vL jL => Fintype.card (light vK jK vL jL)
    let pairingCount := fun vH dH jH vK jK vL jL =>
      Fintype.card (heavy vH dH jH × light vK jK vL jL)
    let H := heavyCount vH dH jH
    let L := lightCount vK jK vL jL
    let positive : Set ℕ := Set.Ioi 0
    let humanHeavy := 38 ≤ vH ∧ vH ≤ 46 ∧ dH = 23 ∧ jH = 6
    let humanKappa := 31 ≤ vK ∧ vK ≤ 35 ∧ jK = 5
    H = vH * dH * jH ∧
    L = vK * jK + vL * jL ∧
    pairingCount vH dH jH vK jK vL jL = H * L ∧
    StrictMonoOn (fun v => heavyCount v dH jH) positive ∧
    StrictMonoOn (fun d => heavyCount vH d jH) positive ∧
    StrictMonoOn (fun j => heavyCount vH dH j) positive ∧
    StrictMonoOn (fun v => lightCount v jK vL jL) positive ∧
    StrictMonoOn (fun j => lightCount vK j vL jL) positive ∧
    StrictMonoOn (fun v => lightCount vK jK v jL) positive ∧
    StrictMonoOn (fun j => lightCount vK jK vL j) positive ∧
    StrictMonoOn (fun v => pairingCount v dH jH vK jK vL jL) positive ∧
    StrictMonoOn (fun d => pairingCount vH d jH vK jK vL jL) positive ∧
    StrictMonoOn (fun j => pairingCount vH dH j vK jK vL jL) positive ∧
    StrictMonoOn (fun v => pairingCount vH dH jH v jK vL jL) positive ∧
    StrictMonoOn (fun j => pairingCount vH dH jH vK j vL jL) positive ∧
    StrictMonoOn (fun v => pairingCount vH dH jH vK jK v jL) positive ∧
    StrictMonoOn (fun j => pairingCount vH dH jH vK jK vL j) positive ∧
    heavyCount (vH + 1) dH jH = H + dH * jH ∧
    (humanHeavy → 5244 ≤ H ∧ H ≤ 6348) ∧
    (humanKappa →
      let K := Fintype.card (lightAtLocus vK jK)
      155 ≤ K ∧ K ≤ 175) ∧
    (humanHeavy → humanKappa →
      let HK := Fintype.card (heavy vH dH jH × lightAtLocus vK jK)
      812820 ≤ HK ∧ HK ≤ 1110900) := by
  intro heavy lightAtLocus light heavyCount lightCount pairingCount H L positive humanHeavy
    humanKappa
  have hHeavy : ∀ v d j, heavyCount v d j = v * d * j := fun v d j => by
    simp only [heavyCount, heavy, Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc]
  have hLight : ∀ a b c d, lightCount a b c d = a * b + c * d := fun a b c d => by
    simp only [lightCount, light, lightAtLocus, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin]
  have hPair : ∀ a b c d e f g,
      pairingCount a b c d e f g = heavyCount a b c * lightCount d e f g :=
    fun a b c d e f g => Fintype.card_prod _ _
  have hH : H = vH * dH * jH := hHeavy vH dH jH
  have hL : L = vK * jK + vL * jL := hLight vK jK vL jL
  have hHpos : 0 < H := by
    rw [hH]
    exact Nat.mul_pos (Nat.mul_pos hvH hdH) hjH
  have hLpos : 0 < L := by
    rw [hL]
    exact Nat.add_pos_left (Nat.mul_pos hvK hjK) _
  have hH_v : StrictMonoOn (fun v => heavyCount v dH jH) positive := by
    intro a _ b _ hab
    simp only [hHeavy, Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hab (Nat.mul_pos hdH hjH)
  have hH_d : StrictMonoOn (fun d => heavyCount vH d jH) positive := by
    intro a _ b _ hab
    simp only [hHeavy]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hab hvH) hjH
  have hH_j : StrictMonoOn (fun j => heavyCount vH dH j) positive := by
    intro a _ b _ hab
    simp only [hHeavy]
    exact Nat.mul_lt_mul_of_pos_left hab (Nat.mul_pos hvH hdH)
  have hL_vK : StrictMonoOn (fun v => lightCount v jK vL jL) positive := by
    intro a _ b _ hab
    simp only [hLight]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hab hjK) _
  have hL_jK : StrictMonoOn (fun j => lightCount vK j vL jL) positive := by
    intro a _ b _ hab
    simp only [hLight]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hab hvK) _
  have hL_vL : StrictMonoOn (fun v => lightCount vK jK v jL) positive := by
    intro a _ b _ hab
    simp only [hLight]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hab hjL) _
  have hL_jL : StrictMonoOn (fun j => lightCount vK jK vL j) positive := by
    intro a _ b _ hab
    simp only [hLight]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hab hvL) _
  have hHumanH : humanHeavy → 5244 ≤ H ∧ H ≤ 6348 := by
    rintro ⟨h1, h2, rfl, rfl⟩
    rw [hH]
    omega
  have hHumanK : humanKappa →
      let K := Fintype.card (lightAtLocus vK jK)
      155 ≤ K ∧ K ≤ 175 := by
    rintro ⟨h1, h2, rfl⟩
    have hK : Fintype.card (lightAtLocus vK 5) = vK * 5 := by
      simp only [lightAtLocus, Fintype.card_prod, Fintype.card_fin]
    dsimp only
    rw [hK]
    omega
  refine ⟨hH, hL, hPair vH dH jH vK jK vL jL, hH_v, hH_d, hH_j, hL_vK, hL_jK, hL_vL, hL_jL,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hHumanH, hHumanK, ?_⟩
  · intro a ha b hb hab
    simpa only [hPair] using Nat.mul_lt_mul_of_pos_right (hH_v ha hb hab) hLpos
  · intro a ha b hb hab
    simpa only [hPair] using Nat.mul_lt_mul_of_pos_right (hH_d ha hb hab) hLpos
  · intro a ha b hb hab
    simpa only [hPair] using Nat.mul_lt_mul_of_pos_right (hH_j ha hb hab) hLpos
  · intro a ha b hb hab
    simpa only [hPair] using Nat.mul_lt_mul_of_pos_left (hL_vK ha hb hab) hHpos
  · intro a ha b hb hab
    simpa only [hPair] using Nat.mul_lt_mul_of_pos_left (hL_jK ha hb hab) hHpos
  · intro a ha b hb hab
    simpa only [hPair] using Nat.mul_lt_mul_of_pos_left (hL_vL ha hb hab) hHpos
  · intro a ha b hb hab
    simpa only [hPair] using Nat.mul_lt_mul_of_pos_left (hL_jL ha hb hab) hHpos
  · rw [hHeavy, hH, Nat.mul_assoc, Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
  · intro hHH hHK
    have ⟨hHlo, hHhi⟩ := hHumanH hHH
    have ⟨hKlo, hKhi⟩ := hHumanK hHK
    dsimp only
    rw [Fintype.card_prod]
    exact ⟨Nat.mul_le_mul hHlo hKlo, Nat.mul_le_mul hHhi hKhi⟩

end WantedExt.Biology.Biochemistry.ImmunoglobulinGeneRearrangement
