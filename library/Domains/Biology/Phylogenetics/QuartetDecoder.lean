/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.AlignmentRecovery
import all Domains.Biology.Phylogenetics.AlignmentRecovery
import all Domains.Biology.Phylogenetics.ClockSpeciesGeometry
import all Domains.Biology.Phylogenetics.MetalEdgeLengths

/-!
**Tree-valued quartet reconstruction.** The nonroot clades of a rooted species tree give
compatible unrooted splits. Every four distinct labels are separated into two pairs by one
of those splits. A tree fitting the strict four-point comparisons is therefore unique up
to label-preserving isomorphism on the simultaneous reconstruction event.

Source: G. Dasarathy, R. Nowak and S. Roch, *Data requirement for phylogenetic inference from
multiple loci: a new distance method*, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorems 3–4.
-/

public noncomputable section

open Finset Real MeasureTheory
open Cslib.Bioinformatics.Phylogenetics.Splits
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open MathlibExt.Biology.Phylogenetics.JukesCantor (jcDistance)
open Domains.Biology.Phylogenetics.StochasticFarris (Alignment SpeciesPhylogeny)
open Domains.Biology.Phylogenetics.MetalEdgeLengths
open Domains.Biology.Phylogenetics.CoalescentPairPaths
open Domains.Biology.Phylogenetics.ClockSpeciesGeometry
open Domains.Biology.Phylogenetics.AlignmentRecovery
open Domains.Biology.Phylogenetics.AlignmentExpectation
open Domains.Biology.Phylogenetics.MultilocusSignalBounds
open _root_.Phylogenetics.Metal (distance)

namespace Domains.Biology.Phylogenetics.QuartetDecoder

private def side {n : ℕ} (S : SpeciesPhylogeny n) (a b c d : Fin n) : Prop :=
  ∃ K ∈ S.tree.clusters, a ∈ K ∧ b ∈ K ∧ c ∉ K ∧ d ∉ K

private def split {n : ℕ} (S : SpeciesPhylogeny n) (a b c d : Fin n) : Prop :=
  side S a b c d ∨ side S c d a b

private theorem side_swap {n : ℕ} {S : SpeciesPhylogeny n} {a b c d : Fin n}
    (h : side S a b c d) : side S b a c d ∧ side S a b d c := by
  obtain ⟨K, hk, ha, hb, hc, hd⟩ := h
  exact ⟨⟨K, hk, hb, ha, hc, hd⟩, ⟨K, hk, ha, hb, hd, hc⟩⟩

private theorem refine_trip {n : ℕ} (S : SpeciesPhylogeny n) (hlab : S.tree.shape.leaves = univ.val)
    {a b c d : Fin n} (hab : a ≠ b) (h : DisplaysTriplet S.tree.clusters ⟨a, b, c⟩) :
    side S a b c d ∨ side S a d b c ∨ side S b d a c := by
  obtain ⟨K, hK, ha, hb, hc⟩ := h
  by_cases hd : d ∈ K
  · have hall (v : Fin n) := (S.tree.mem_taxa_iff_mem_leaves v).mpr (hlab ▸ mem_univ v)
    have hlam := (clusters_binary S.tree (hlab ▸ univ.nodup)).2.2.2.1
    have hsub {x y z : Fin n} (hx : x ∈ K) (hz : z ∈ K)
        (ht : DisplaysTriplet S.tree.clusters ⟨x, y, z⟩) : side S x y z c := by
      obtain ⟨U, hU, hX, hY, hZ⟩ := ht
      rcases hlam K hK U hU with hin | hin | hdis
      · exact (hZ (hin hz)).elim
      · exact ⟨U, hU, hX, hY, hZ, fun hC ↦ hc (hin hC)⟩
      · exact (disjoint_left.mp hdis hx hX).elim
    rcases triple_resolved S.tree (hlab ▸ univ.nodup) hab (hall a) (hall b) (hall d) with
    ht | ht | ht
    · exact Or.inl (side_swap (hsub ha hd ht)).2
    · exact Or.inr (Or.inl (hsub ha hb ht))
    · exact Or.inr (Or.inr (hsub hb ha ht))
  · exact Or.inl ⟨K, hK, ha, hb, hc, hd⟩

private theorem resolves {n : ℕ} (S : SpeciesPhylogeny n) (hlab : S.tree.shape.leaves = univ.val)
    {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    split S a b c d ∨ split S a c b d ∨ split S a d b c := by
  have hall (v : Fin n) := (S.tree.mem_taxa_iff_mem_leaves v).mpr (hlab ▸ mem_univ v)
  rcases triple_resolved S.tree (hlab ▸ univ.nodup) hab (hall a) (hall b) (hall c) with
    ht | ht | ht
  · rcases refine_trip (d := d) S hlab hab ht with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr h))
  · rcases refine_trip (d := d) S hlab hac ht with h | h | h
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inr (Or.inl (side_swap h).2))
    · exact Or.inl (Or.inr h)
  · rcases refine_trip (d := d) S hlab hbc ht with h | h | h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl (Or.inr (side_swap h).2))
    · exact Or.inl (Or.inr (side_swap h).2)

/-- **Unrooted realization of a species phylogeny.** For a species tree $S$ on leaf set $L$,
the labelled unrooted binary tree $U$ realizes $S$ when
$\mathcal C(S)\setminus\{L\}\subseteq\mathcal E(U)$, where $\mathcal C(S)$ is the set of species
clades and $\mathcal E(U)$ contains both sides of every edge split of $U$. Thus the degree-two
root is suppressed and no ordering of the leaves in a cherry is retained.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], Theorem 4. -/
def Realizes {n : ℕ} (S : SpeciesPhylogeny n) (U : UnrootedBinaryTree (Fin n)) : Prop :=
  S.tree.clusters.erase univ ⊆ edgeSplits U

private theorem exists_realization {n : ℕ} (S : SpeciesPhylogeny n) (hn : 2 ≤ n)
    (hlab : S.tree.shape.leaves = univ.val) : ∃ U, Realizes S U := by
  have hH := clusters_binary S.tree (hlab ▸ univ.nodup)
  apply (splits_equivalence (by simpa using (show 1 < n by omega))
    (S.tree.clusters.erase univ) ?_).2
  · intro A hA B hB
    rcases hH.2.2.2.1 _ (mem_of_mem_erase hA) _ (mem_of_mem_erase hB) with h | h | h
    · exact Or.inr (Or.inl (disjoint_left.mpr (fun _ ha hb ↦ (mem_compl.mp hb) (h ha))))
    · exact Or.inr (Or.inr (Or.inl (disjoint_right.mpr (fun _ hb ha ↦ (mem_compl.mp ha) (h hb)))))
    · exact Or.inl h
  · intro A hA
    exact ⟨(hH.2.1 _ (mem_of_mem_erase hA)).1, by
      by_contra h
      exact (ne_of_mem_erase hA) (by simpa using Finset.not_nonempty_iff_eq_empty.mp h)⟩

private theorem flip_edge {n : ℕ} (U : UnrootedBinaryTree (Fin n)) {K : Finset (Fin n)}
    (a : Fin n) (h : K ∈ edgeSplits U) : Kᶜ ∈ edgeSplits U := by
  rw [← splitSet_eq_edgeSplits U a] at h ⊢
  rcases mem_union.mp h with hin | hin
  · exact mem_union_right _ (mem_image_of_mem _ hin)
  · obtain ⟨C, hC, rfl⟩ := mem_image.mp hin
    rw [compl_compl]
    exact mem_union_left _ hC

private theorem displayed {n : ℕ} {S : SpeciesPhylogeny n} {U : UnrootedBinaryTree (Fin n)}
    (hr : Realizes S U) {a b c d : Fin n} (h : split S a b c d) : DisplaysQuartet U a b c d := by
  rcases h with ⟨K, hk, ha, hb, hc, hd⟩ | ⟨K, hk, hc, hd, ha, hb⟩
  · exact ⟨K, hr (mem_erase.mpr ⟨fun e ↦ hc (e ▸ mem_univ _), hk⟩), ha, hb, hc, hd⟩
  · exact ⟨Kᶜ, flip_edge U a (hr (mem_erase.mpr ⟨fun e ↦ ha (e ▸ mem_univ _), hk⟩)),
      mem_compl.mpr ha, mem_compl.mpr hb, fun h ↦ mem_compl.mp h hc, fun h ↦ mem_compl.mp h hd⟩

private theorem not_cross {n : ℕ} (U : UnrootedBinaryTree (Fin n)) {a b c d : Fin n}
    (h : DisplaysQuartet U a b c d) :
    ¬ DisplaysQuartet U a c b d ∧ ¬ DisplaysQuartet U a d b c := by
  obtain ⟨K, hk, ha, hb, hc, hd⟩ := h
  have hno {v w : Fin n} (hv : v ∉ K) (hw : w ∉ K) (h : DisplaysQuartet U a v b w) : False := by
    obtain ⟨C, hC, ha', hv', hb', hw'⟩ := h
    rcases compatible_of_mem_edgeSplits hk hC with hD | hD | hD | hD
    · exact disjoint_left.mp hD ha ha'
    · exact disjoint_left.mp hD hb (mem_compl.mpr hb')
    · exact disjoint_left.mp hD (mem_compl.mpr hv) hv'
    · exact disjoint_left.mp hD (mem_compl.mpr hw) (mem_compl.mpr hw')
  exact ⟨hno hc hd, hno hd hc⟩

private def corrected {m k n : ℕ} (χ : Alignment m k n) (a b : Fin n) :=
  jcDistance (distance (a, b) χ)

private def wins {m k n : ℕ} (χ : Alignment m k n) (a b c d : Fin n) : Prop :=
  corrected χ a b + corrected χ c d < min (corrected χ a c + corrected χ b d)
    (corrected χ a d + corrected χ b c)

private theorem win {m k n : ℕ} {S : SpeciesPhylogeny n} {χ : Alignment m k n}
    (h : RecoversQuartets S χ) {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d)
    (hs : split S a b c d) : wins χ a b c d := by
  rcases hs with ⟨K, hK, ha, hb, hc, hd⟩ | ⟨K, hK, hc, hd, ha, hb⟩
  · exact h.2 a b c d hab hcd K hK ha hb hc hd
  · have hw := h.2 c d a b hcd hab K hK hc hd ha hb
    delta wins corrected
    rw [symmetric χ c a, symmetric χ d b, symmetric χ c b, symmetric χ d a] at hw
    rwa [add_comm (jcDistance (distance (c, d) χ)), add_comm (jcDistance (distance (b, c) χ))] at hw

private theorem cross_wins {m k n : ℕ} (χ : Alignment m k n) {a b c d : Fin n}
    (h : wins χ a b c d) : ¬ wins χ a c b d ∧ ¬ wins χ a d b c := by
  have hcd : corrected χ d c = corrected χ c d := congrArg jcDistance (symmetric χ d c)
  delta wins at *
  exact ⟨fun w ↦ (not_lt_of_ge (lt_min_iff.mp h).1.le) (lt_min_iff.mp w).1, fun w ↦
    (not_lt_of_ge (lt_min_iff.mp h).2.le) (hcd ▸ (lt_min_iff.mp w).1)⟩

private def fits {m k n : ℕ} (χ : Alignment m k n) (U : UnrootedBinaryTree (Fin n)) : Prop :=
  ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (DisplaysQuartet U a b c d ↔ wins χ a b c d)

private theorem fits_realization {n m k : ℕ} {S : SpeciesPhylogeny n}
    (hlab : S.tree.shape.leaves = univ.val) {U : UnrootedBinaryTree (Fin n)}
    (hU : Realizes S U) {χ : Alignment m k n}
    (hχ : RecoversQuartets S χ) : fits χ U := by
  intro a b c d hab hac had hbc hbd hcd
  rcases resolves (d := d) S hlab hab hac hbc with h | h | h
  · exact iff_of_true (displayed hU h) (win hχ hab hcd h)
  · exact iff_of_false (fun hD ↦ (not_cross U hD).1 (displayed hU h))
      (fun hW ↦ (cross_wins χ hW).1 (win hχ hac hbd h))
  · exact iff_of_false (fun hD ↦ (not_cross U hD).2 (displayed hU h))
      (fun hW ↦ (cross_wins χ hW).2 (win hχ had hbc h))

private theorem singleton_edge {n : ℕ} (U : UnrootedBinaryTree (Fin n)) {x y : Fin n}
    (h : x ≠ y) : {x} ∈ edgeSplits U := by
  rw [← splitSet_eq_edgeSplits U y]
  exact mem_union_left _ ((isBinaryHierarchy_clusterSet U y).2.2.1 x
    (mem_erase.mpr ⟨h, mem_univ _⟩))

private theorem fits_iso {n m k : ℕ} {χ : Alignment m k n} (a : Fin n)
    {U V : UnrootedBinaryTree (Fin n)} (hu : fits χ U) (hv : fits χ V) : U.Iso V := by
  apply iso_of_displaysQuartet_iff a
  intro x y z
  have transfer (P Q : UnrootedBinaryTree (Fin n)) (hP : fits χ P) (hQ : fits χ Q)
      (hD : DisplaysQuartet P x y z a) : DisplaysQuartet Q x y z a := by
    obtain ⟨A, hA, hx, hy, hz, ha⟩ := hD
    have hxz : x ≠ z := fun e ↦ hz (e ▸ hx)
    have hxa : x ≠ a := fun e ↦ ha (e ▸ hx)
    have hyz : y ≠ z := fun e ↦ hz (e ▸ hy)
    have hya : y ≠ a := fun e ↦ ha (e ▸ hy)
    by_cases hxy : x = y
    · subst y
      exact ⟨{x}, singleton_edge Q hxz, mem_singleton_self _, mem_singleton_self _,
        fun h ↦ hxz (mem_singleton.mp h).symm, fun h ↦ hxa (mem_singleton.mp h).symm⟩
    by_cases hza : z = a
    · subst z
      exact ⟨{a}ᶜ, flip_edge Q a (singleton_edge Q hxa.symm), by simpa using hxa,
        by simpa using hya, by simp, by simp⟩
    exact (hQ x y z a hxy hxz hxa hyz hya hza).mpr ((hP x y z a hxy hxz hxa hyz hya hza).mp
      ⟨A, hA, hx, hy, hz, ha⟩)
  exact ⟨transfer U V hu hv, transfer V U hv hu⟩

/-- **Quartet-based METAL decoder.** With $\hat d_{xy}=-\tfrac34\log(1-4\hat p_{xy}/3)$,
return a labelled unrooted binary tree whose displayed quartets are precisely the strict
four-point winners. Return no tree if some correction is undefined or no tree fits. When a
fit exists it is unique up to labelled isomorphism on at least four taxa.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], Theorem 4;
choice of a representative for quartet decoding. -/
def metal {m k n : ℕ} (χ : Alignment m k n) : Option (UnrootedBinaryTree (Fin n)) := by
  classical
  exact if h : (∀ a b, 0 < 1 - 4 / 3 * distance (a, b) χ) ∧ ∃ U, fits χ U then
    some h.2.choose else none

private theorem unique_decode {n k m : ℕ} (S : SpeciesPhylogeny n) (hn : 4 ≤ n)
    (hlab : S.tree.shape.leaves = univ.val) (χ : Alignment m k n) (hχ : RecoversQuartets S χ) :
    ∃ T, metal χ = some T ∧ Realizes S T ∧ ∀ U, Realizes S U → T.Iso U := by
  obtain ⟨U, hU⟩ := exists_realization S (by omega) hlab
  have hfit := fits_realization hlab hU hχ
  have he : (∀ a b, 0 < 1 - 4 / 3 * distance (a, b) χ) ∧ ∃ T, fits χ T := ⟨hχ.1, U, hfit⟩
  have hiso (V : UnrootedBinaryTree (Fin n)) (hV : Realizes S V) :=
    fits_iso (⟨0, by omega⟩ : Fin n) he.2.choose_spec (fits_realization hlab hV hχ)
  refine ⟨he.2.choose, by simp [metal, he], ?_, hiso⟩
  have ha : Fin n := ⟨0, by omega⟩
  change S.tree.clusters.erase univ ⊆ edgeSplits he.2.choose
  rw [← splitSet_eq_edgeSplits _ ha]
  delta splitSet
  rw [clusterSet_eq_of_iso (hiso U hU) ha]
  change S.tree.clusters.erase univ ⊆ splitSet U ha
  rw [splitSet_eq_edgeSplits]
  exact hU

/-- **Labelled unrooted topology recovered by METAL.** Suppose $n\ge4$, $k\ge1$, all finite
branch durations are at least $f>0$, mutation rates obey $0<b\le\mu_e\le u$, and total species
paths are at most $\Delta$. Put $\alpha=\tfrac34\log(1+\tfrac83 b(1-e^{-f}))$. For
$0<\epsilon<1$, if the number of independent loci satisfies
$$m\ge\frac{e^{8u\Delta/3}(8u+3)^2(24+8\alpha)^2}{162\alpha^2}
\log\!\left(\frac{16\binom{n}{4}}{\epsilon}\right),$$
then with probability at least $1-\epsilon$ the decoder returns a species-tree realization
isomorphic to every realization. It uses neither the species tree nor the population distances.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], Theorem 4. -/
theorem metal_recovers_unrooted {n k m : ℕ} (S : SpeciesPhylogeny n) (hn : 4 ≤ n)
    (hlab : S.tree.shape.leaves = univ.val) {f b u Δ ε α : ℝ} (hf : 0 < f) (hb : 0 < b)
    (hu : 0 < u) (hS : boundedBelow S f b) (hμ : ∀ U ∈ S.tree.clusters, S.mutationRate U ≤ u)
    (hroot : S.mutationRate univ ≤ u) (hd : ∀ x y, speciesPath S (fun _ ↦ 1) x y ≤ Δ)
    (hα : α = 3 / 4 * log (1 + (8 * b / 3) * (1 - exp (-f)))) (hk : 0 < k)
    (hε : 0 < ε) (hε' : ε < 1) (hm : exp (8 * u * Δ / 3) * (8 * u + 3) ^ 2 *
      (24 + 8 * α) ^ 2 / (162 * α ^ 2) * log (16 * n.choose 4 / ε) ≤ m) :
    1 - ε ≤ (Measure.pi (fun _ : Fin m ↦ (locusLaw S hlab (boundedBelow_nonneg S hf.le hb.le hS) k
      ).toMeasure)).real {χ | ∃ T, metal χ = some T ∧ Realizes S T ∧ ∀ U, Realizes S U → T.Iso U} :=
  (metal_recovery_probability S hn hlab hf hb hu hS hμ hroot hd hα hk hε hε' hm).trans
    (measureReal_mono (fun _ hχ ↦ unique_decode S hn hlab _ hχ))

end Domains.Biology.Phylogenetics.QuartetDecoder
