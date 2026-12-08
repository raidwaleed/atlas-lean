/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Dehn–Sommerville equations for simplicial spheres

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Combinatorics.DehnSommerville` —
dehn_sommerville (manifest `manifests/problems/dehn_sommerville.toml`, rev 1, submitter Kim
Morrison, status archived) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: proved `dehn_sommerville` in
`MathlibExt.Combinatorics.DehnSommervilleWanted` namespace.
Mathematical
statements are unchanged. Source: M. Dehn (1905); D. M. Y. Sommerville (1927); see
Stanley, *Combinatorics and Commutative Algebra*. Knill, *Some fundamental theorems in mathematics*,
§142.
-/
module

public import MathlibExt.Combinatorics.SimplicialSphereShared
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathlibExt.AlgebraicTopology.SingularHomology.IntegerTheory
import MathlibExt.AlgebraicTopology.EilenbergSteenrod.MayerVietorisExact
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
import MathlibExt.Topology.Sphere.StandardCover

@[expose] public section

open MathlibExt.Combinatorics.SimplicialSphereShared

namespace MathlibExt.Combinatorics.DehnSommervilleWanted
namespace Combinatorics.DehnSommerville

/-!
# The Dehn–Sommerville equations for simplicial spheres

We prove `dehn_sommerville`: the h-vector of a finite simplicial `(d-1)`-sphere is
symmetric, `h_j = h_{d-j}`.

The proof has three modular parts:
1. **Binomial algebra**: the Dehn–Sommerville equations `h_j = h_{d-j}` follow from the
   Klee–Euler link identities `∑_{G ⊇ F} (-1)^{|G|-1} = (-1)^{d-1}` and `|G| ≤ d`.
2. **Mod-2 singular Euler characteristic**: using `singularHomologyIntTheory (ZMod 2)` and
   its exact Mayer–Vietoris sequence, we define the Euler characteristic via alternating
   products of finite homology cardinalities in `ℚ` and prove homotopy invariance,
   sphere values, and Mayer–Vietoris additivity.
3. **Geometric simplicial complex topology**: via global barycentric coordinates on a finite
   geometric simplicial complex, we prove by induction on faces that the singular Euler
   characteristic equals the combinatorial Euler characteristic, then apply Mayer–Vietoris
   to `(K.space \ {b_F}, openStar F)` to deduce both `|G| ≤ d` and the Klee–Euler link
   identities for every face `F`.
-/

section BinomialAlgebra

open Polynomial

/-- Binomial inversion identity:
`∑_{i=0}^k (-1)^i C(k, i) C(d - i, j) = if k ≤ j then C(d - k, j - k) else 0`. -/
private lemma sum_neg_one_pow_mul_choose_mul_choose {d j k : ℕ} (hk : k ≤ d) :
    ∑ i ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ i * (Nat.choose k i : ℤ) * (Nat.choose (d - i) j : ℤ) =
    if k ≤ j then (Nat.choose (d - k) (j - k) : ℤ) else 0 := by
  have hpoly :
      ∑ i ∈ Finset.range (k + 1),
        ((-1 : ℤ) ^ i * (Nat.choose k i : ℤ)) • ((1 + (X : ℤ[X])) ^ (d - i)) =
      (1 + (X : ℤ[X])) ^ (d - k) * (X : ℤ[X]) ^ k := by
    have h1 : ((1 + (X : ℤ[X])) - 1) ^ k = (X : ℤ[X]) ^ k := by ring
    rw [← h1, sub_eq_add_neg, add_pow (1 + (X : ℤ[X])) (-1) k]
    rw [Finset.mul_sum]
    have hrev := Finset.sum_range_reflect
      (fun i => (1 + (X : ℤ[X])) ^ (d - k) *
        ((1 + (X : ℤ[X])) ^ i * (-1 : ℤ[X]) ^ (k - i) * (Nat.choose k i : ℤ[X]))) (k + 1)
    rw [← hrev]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : k + 1 - 1 - i = k - i := by omega
    rw [hsub]
    have hsub2 : k - (k - i) = i := by omega
    rw [hsub2, Nat.choose_symm hik]
    have hexp : d - k + (k - i) = d - i := by omega
    rw [← mul_assoc, ← mul_assoc, ← pow_add, hexp, zsmul_eq_mul]
    simp [mul_comm, mul_assoc]
  have hcoeff := congrArg (fun p : ℤ[X] => p.coeff j) hpoly
  have hsum_coeff :
      (∑ i ∈ Finset.range (k + 1),
        ((-1 : ℤ) ^ i * (Nat.choose k i : ℤ)) • (1 + (X : ℤ[X])) ^ (d - i)).coeff j =
      ∑ i ∈ Finset.range (k + 1),
        (((-1 : ℤ) ^ i * (Nat.choose k i : ℤ)) • (1 + (X : ℤ[X])) ^ (d - i)).coeff j := by
    exact map_sum (Polynomial.lcoeff ℤ j) _ _
  rw [hsum_coeff] at hcoeff
  have hlhs :
      ∑ i ∈ Finset.range (k + 1),
        (((-1 : ℤ) ^ i * (Nat.choose k i : ℤ)) • (1 + (X : ℤ[X])) ^ (d - i)).coeff j =
      ∑ i ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ i * (Nat.choose k i : ℤ) * (Nat.choose (d - i) j : ℤ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, add_comm (1 : ℤ[X]) X,
      Polynomial.coeff_X_add_one_pow]
  have hrhs : ((1 + (X : ℤ[X])) ^ (d - k) * (X : ℤ[X]) ^ k).coeff j =
      if k ≤ j then (Nat.choose (d - k) (j - k) : ℤ) else 0 := by
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs with hkj
    · rw [add_comm (1 : ℤ[X]) X, Polynomial.coeff_X_add_one_pow]
    · rfl
  rw [← hlhs, hcoeff, hrhs]

/-- Pure algebraic deduction of `h_j = h_{d - j}` from the Klee–Euler identity
`∑_{k=i}^d (-1)^k C(k, i) F_k = (-1)^d F_i` for all `i ≤ d`. -/
private lemma hVector_symm_of_klee_euler {d j : ℕ} (X : FiniteSimplicialSphere d) (hj : j ≤ d)
    (hklee : ∀ i ≤ d,
      ∑ k ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ k * (Nat.choose k i : ℤ) * (extendedFaceCount X k : ℤ) =
      (-1 : ℤ) ^ d * (extendedFaceCount X i : ℤ)) :
    hVector X j = hVector X (d - j) := by
  have hdj : d - j ≤ d := Nat.sub_le d j
  have h1 : hVector X (d - j) =
      ∑ i ∈ Finset.range (d - j + 1),
        (-1 : ℤ) ^ (d - j - i) * (Nat.choose (d - i) j : ℤ) *
          (extendedFaceCount X i : ℤ) := by
    unfold hVector
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ d - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : d - i - (d - j - i) = j := by omega
    rw [← Nat.choose_symm (by omega : d - j - i ≤ d - i), hsub]
  have h2 : hVector X (d - j) =
      ∑ i ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ (d + j + i) * (Nat.choose (d - i) j : ℤ) *
          (extendedFaceCount X i : ℤ) := by
    rw [h1]
    have hsub : Finset.range (d - j + 1) ⊆ Finset.range (d + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ d - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpar : (-1 : ℤ) ^ (d - j - i) = (-1 : ℤ) ^ (d + j + i) := by
        have : d + j + i = (d - j - i) + 2 * (j + i) := by omega
        rw [this, pow_add, pow_mul]; norm_num
      rw [hpar]
    · intro i hi hnot
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hi' : d - j < i := by
        simp only [Finset.mem_range] at hi hnot; omega
      have hzero : Nat.choose (d - i) j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hzero]
  rw [h2]
  have hsubst :
      ∑ i ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ (d + j + i) * (Nat.choose (d - i) j : ℤ) *
          (extendedFaceCount X i : ℤ) =
      ∑ i ∈ Finset.range (d + 1),
        ∑ k ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ (j + i + k) * (Nat.choose (d - i) j : ℤ) *
            (Nat.choose k i : ℤ) * (extendedFaceCount X k : ℤ) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hF : (extendedFaceCount X i : ℤ) =
        (-1 : ℤ) ^ d * ∑ k ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ k * (Nat.choose k i : ℤ) * (extendedFaceCount X k : ℤ) := by
      rw [hklee i hi', ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hF, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpow : (-1 : ℤ) ^ (d + j + i) * (-1 : ℤ) ^ d * (-1 : ℤ) ^ k =
        (-1 : ℤ) ^ (j + i + k) := by
      rw [← pow_add, ← pow_add]
      have : d + j + i + d + k = (j + i + k) + 2 * d := by omega
      rw [this, pow_add, pow_mul]; norm_num
    calc
      (-1 : ℤ) ^ (d + j + i) * (Nat.choose (d - i) j : ℤ) *
          ((-1 : ℤ) ^ d * ((-1 : ℤ) ^ k * (Nat.choose k i : ℤ) *
            (extendedFaceCount X k : ℤ)))
        = ((-1 : ℤ) ^ (d + j + i) * (-1 : ℤ) ^ d * (-1 : ℤ) ^ k) *
            (Nat.choose (d - i) j : ℤ) * (Nat.choose k i : ℤ) *
            (extendedFaceCount X k : ℤ) := by ring
      _ = (-1 : ℤ) ^ (j + i + k) * (Nat.choose (d - i) j : ℤ) *
            (Nat.choose k i : ℤ) * (extendedFaceCount X k : ℤ) := by rw [hpow]
  rw [hsubst, Finset.sum_comm]
  have hinner :
      ∑ k ∈ Finset.range (d + 1),
        ∑ i ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ (j + i + k) * (Nat.choose (d - i) j : ℤ) *
            (Nat.choose k i : ℤ) * (extendedFaceCount X k : ℤ) =
      ∑ k ∈ Finset.range (d + 1),
        if k ≤ j then
          (-1 : ℤ) ^ (j - k) * (Nat.choose (d - k) (j - k) : ℤ) *
            (extendedFaceCount X k : ℤ)
        else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpull :
        ∑ i ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ (j + i + k) * (Nat.choose (d - i) j : ℤ) *
            (Nat.choose k i : ℤ) * (extendedFaceCount X k : ℤ) =
        ((-1 : ℤ) ^ (j + k) * (extendedFaceCount X k : ℤ)) *
          ∑ i ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ i * (Nat.choose k i : ℤ) * (Nat.choose (d - i) j : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpow : (-1 : ℤ) ^ (j + i + k) = (-1 : ℤ) ^ (j + k) * (-1 : ℤ) ^ i := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]; ring
    rw [hpull]
    have htrunc :
        ∑ i ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ i * (Nat.choose k i : ℤ) * (Nat.choose (d - i) j : ℤ) =
        ∑ i ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ i * (Nat.choose k i : ℤ) * (Nat.choose (d - i) j : ℤ) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro i hi hnot
      have hik : k < i := by simp only [Finset.mem_range] at hi hnot; omega
      simp [Nat.choose_eq_zero_of_lt hik]
    rw [htrunc, sum_neg_one_pow_mul_choose_mul_choose hk']
    split_ifs with hkj
    · have hpar : (-1 : ℤ) ^ (j + k) = (-1 : ℤ) ^ (j - k) := by
        have : j + k = (j - k) + 2 * k := by omega
        rw [this, pow_add, pow_mul]; norm_num
      rw [hpar]; ring
    · ring
  rw [hinner]
  symm
  unfold hVector
  rw [← Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ d + 1))]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp [hkj]
  · intro k hk hnot
    have hkj : ¬ k ≤ j := by simp only [Finset.mem_range] at hk hnot; omega
    simp [hkj]

/-- Reduce the Klee–Euler binomial identity to the combinatorial face-link Euler identities
and the dimension bound `|G| ≤ d`. -/
private lemma klee_euler_of_link_identities {d : ℕ} (X : FiniteSimplicialSphere d) (hd : 1 ≤ d)
    (hdim : ∀ s ∈ X.K.faces, s.card ≤ d)
    (heuler : ∑ G ∈ X.finite_faces.toFinset, (-1 : ℤ) ^ (G.card - 1) =
      1 + (-1 : ℤ) ^ (d - 1))
    (hlink : ∀ F ∈ X.K.faces,
      ∑ G ∈ X.finite_faces.toFinset.filter (fun G => F ⊆ G),
        (-1 : ℤ) ^ (G.card - 1) = (-1 : ℤ) ^ (d - 1)) :
    ∀ i ≤ d,
      ∑ k ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ k * (Nat.choose k i : ℤ) * (extendedFaceCount X k : ℤ) =
      (-1 : ℤ) ^ d * (extendedFaceCount X i : ℤ) := by
  have hface : ∀ k : ℕ, 1 ≤ k →
      (extendedFaceCount X k : ℤ) =
        ((X.finite_faces.toFinset.filter (fun s => s.card = k)).card : ℤ) := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    simp only [extendedFaceCount, hk0, ↓reduceIte, faceCount]
    congr 1
    have hsub : k - 1 + 1 = k := by omega
    rw [hsub]
    have hset : {s : Finset (EuclideanSpace ℝ (Fin d)) | s ∈ X.K.faces ∧ s.card = k} =
        ((X.finite_faces.toFinset.filter (fun s => s.card = k) : Finset _) : Set _) := by
      ext s; simp [Set.Finite.mem_toFinset]
    rw [hset, Set.ncard_coe_finset]
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0
    rw [Finset.sum_range_succ']
    have h0 : extendedFaceCount X 0 = 1 := by simp [extendedFaceCount]
    rw [h0]
    have hsum :
        ∑ k ∈ Finset.range d,
          (-1 : ℤ) ^ (k + 1) * (Nat.choose (k + 1) 0 : ℤ) *
            (extendedFaceCount X (k + 1) : ℤ) =
        -(∑ G ∈ X.finite_faces.toFinset, (-1 : ℤ) ^ (G.card - 1)) := by
      have hpart :
          ∑ G ∈ X.finite_faces.toFinset, (-1 : ℤ) ^ (G.card - 1) =
          ∑ k ∈ Finset.range d,
            ∑ G ∈ X.finite_faces.toFinset.filter (fun s => s.card = k + 1),
              (-1 : ℤ) ^ (G.card - 1) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : Finset _ => s.card - 1)
          (t := Finset.range d)]
        · refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext s
          simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
          constructor
          · rintro ⟨hs, hcard⟩
            have hne : 1 ≤ s.card := Finset.card_pos.mpr (X.K.nonempty_of_mem_faces hs)
            exact ⟨hs, by omega⟩
          · rintro ⟨hs, hcard⟩
            exact ⟨hs, by omega⟩
        · intro s hs
          have hmem : s ∈ X.K.faces := X.finite_faces.mem_toFinset.mp hs
          have hne : 1 ≤ s.card := Finset.card_pos.mpr (X.K.nonempty_of_mem_faces hmem)
          have hle : s.card ≤ d := hdim s hmem
          simp only [Finset.mem_range]; omega
      rw [hpart, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hconst :
          ∑ G ∈ X.finite_faces.toFinset.filter (fun s => s.card = k + 1),
            (-1 : ℤ) ^ (G.card - 1) =
          ((X.finite_faces.toFinset.filter (fun s => s.card = k + 1)).card : ℤ) *
            (-1 : ℤ) ^ k := by
        rw [Finset.sum_congr rfl (fun G hG => by
          rw [(Finset.mem_filter.mp hG).2])]
        simp [Finset.sum_const]
      rw [hconst, hface (k + 1) (by omega), Nat.choose_zero_right, pow_succ]
      ring
    rw [hsum, heuler]
    have hd1 : (-1 : ℤ) ^ d = -((-1 : ℤ) ^ (d - 1)) := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    rw [hd1]; simp
  · have hi1 : 1 ≤ i := by omega
    have hdouble :
        ∑ F ∈ X.finite_faces.toFinset.filter (fun s => s.card = i),
          ∑ G ∈ X.finite_faces.toFinset.filter (fun G => F ⊆ G),
            (-1 : ℤ) ^ (G.card - 1) =
        ∑ G ∈ X.finite_faces.toFinset,
          (-1 : ℤ) ^ (G.card - 1) * (Nat.choose G.card i : ℤ) := by
      trans ∑ F ∈ X.finite_faces.toFinset.filter (fun s => s.card = i),
        ∑ G ∈ X.finite_faces.toFinset,
          if F ⊆ G then (-1 : ℤ) ^ (G.card - 1) else 0
      · refine Finset.sum_congr rfl fun F _ => by rw [Finset.sum_filter]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun G hG => ?_
        have hGmem : G ∈ X.K.faces := X.finite_faces.mem_toFinset.mp hG
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 2
        have hpow :
            (X.finite_faces.toFinset.filter (fun s => s.card = i)).filter (fun F => F ⊆ G) =
            G.powersetCard i := by
          ext F
          simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨_, hcard⟩, hsub⟩; exact ⟨hsub, hcard⟩
          · rintro ⟨hsub, hcard⟩
            have hne : F.Nonempty := Finset.card_pos.mp (by omega)
            exact ⟨⟨X.K.down_closed hGmem hsub hne, hcard⟩, hsub⟩
        rw [hpow, Finset.card_powersetCard]
    have hlhs_val :
        ∑ F ∈ X.finite_faces.toFinset.filter (fun s => s.card = i),
          ∑ G ∈ X.finite_faces.toFinset.filter (fun G => F ⊆ G),
            (-1 : ℤ) ^ (G.card - 1) =
        (extendedFaceCount X i : ℤ) * (-1 : ℤ) ^ (d - 1) := by
      rw [Finset.sum_congr rfl (fun F hF => hlink F
        (X.finite_faces.mem_toFinset.mp (Finset.mem_filter.mp hF).1))]
      rw [Finset.sum_const, nsmul_eq_mul, hface i hi1]
    have hrhs_val :
        ∑ G ∈ X.finite_faces.toFinset,
          (-1 : ℤ) ^ (G.card - 1) * (Nat.choose G.card i : ℤ) =
        -(∑ k ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ k * (Nat.choose k i : ℤ) * (extendedFaceCount X k : ℤ)) := by
      rw [Finset.sum_range_succ']
      have h0 : Nat.choose 0 i = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp only [h0, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      have hpart :
          ∑ G ∈ X.finite_faces.toFinset,
            (-1 : ℤ) ^ (G.card - 1) * (Nat.choose G.card i : ℤ) =
          ∑ k ∈ Finset.range d,
            ∑ G ∈ X.finite_faces.toFinset.filter (fun s => s.card = k + 1),
              (-1 : ℤ) ^ (G.card - 1) * (Nat.choose G.card i : ℤ) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : Finset _ => s.card - 1)
          (t := Finset.range d)]
        · refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext s
          simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
          constructor
          · rintro ⟨hs, hcard⟩
            have hne : 1 ≤ s.card := Finset.card_pos.mpr (X.K.nonempty_of_mem_faces hs)
            exact ⟨hs, by omega⟩
          · rintro ⟨hs, hcard⟩
            exact ⟨hs, by omega⟩
        · intro s hs
          have hmem : s ∈ X.K.faces := X.finite_faces.mem_toFinset.mp hs
          have hne : 1 ≤ s.card := Finset.card_pos.mpr (X.K.nonempty_of_mem_faces hmem)
          have hle : s.card ≤ d := hdim s hmem
          simp only [Finset.mem_range]; omega
      rw [hpart, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hconst :
          ∑ G ∈ X.finite_faces.toFinset.filter (fun s => s.card = k + 1),
            (-1 : ℤ) ^ (G.card - 1) * (Nat.choose G.card i : ℤ) =
          ((X.finite_faces.toFinset.filter (fun s => s.card = k + 1)).card : ℤ) *
            ((-1 : ℤ) ^ k * (Nat.choose (k + 1) i : ℤ)) := by
        rw [Finset.sum_congr rfl (fun G hG => by
          rw [(Finset.mem_filter.mp hG).2])]
        simp [Finset.sum_const]
      rw [hconst, hface (k + 1) (by omega), pow_succ]
      ring
    have heq : (extendedFaceCount X i : ℤ) * (-1 : ℤ) ^ (d - 1) =
        -(∑ k ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ k * (Nat.choose k i : ℤ) * (extendedFaceCount X k : ℤ)) := by
      rw [← hlhs_val, hdouble, hrhs_val]
    have hd1 : (-1 : ℤ) ^ d = -((-1 : ℤ) ^ (d - 1)) := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    rw [hd1]
    linarith

end BinomialAlgebra

section Mod2EulerChar

open CategoryTheory CategoryTheory.Limits AlgebraicTopology TopPair

private noncomputable abbrev Z2 : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 2)

private noncomputable abbrev H2 : TopPair.OrdinaryHomologyTheory AddCommGrpCat.{0} :=
  singularHomologyIntTheory Z2

private lemma natCard_Z2 : Nat.card Z2 = 2 := by
  change Nat.card (ZMod 2) = 2
  exact Nat.card_zmod 2

private lemma natCard_of_isZero {A : AddCommGrpCat.{0}} (hA : IsZero A) : Nat.card A = 1 := by
  have : Subsingleton A := by
    refine ⟨fun x y => ?_⟩
    have h1 : (𝟙 A : A ⟶ A) = 0 := hA.eq_of_src _ _
    have hx : x = 0 := by simpa using ConcreteCategory.congr_hom h1 x
    have hy : y = 0 := by simpa using ConcreteCategory.congr_hom h1 y
    rw [hx, hy]
  exact Nat.card_unique

private lemma finite_of_isZero {A : AddCommGrpCat.{0}} (hA : IsZero A) : Finite A := by
  have : Subsingleton A := by
    refine ⟨fun x y => ?_⟩
    have h1 : (𝟙 A : A ⟶ A) = 0 := hA.eq_of_src _ _
    have hx : x = 0 := by simpa using ConcreteCategory.congr_hom h1 x
    have hy : y = 0 := by simpa using ConcreteCategory.congr_hom h1 y
    rw [hx, hy]
  infer_instance

private def equivOfIso {A B : AddCommGrpCat.{0}} (e : A ≅ B) : A ≃ B where
  toFun := e.hom
  invFun := e.inv
  left_inv x := ConcreteCategory.congr_hom e.hom_inv_id x
  right_inv y := ConcreteCategory.congr_hom e.inv_hom_id y

private lemma natCard_iso {A B : AddCommGrpCat.{0}} (e : A ≅ B) :
    Nat.card A = Nat.card B :=
  Nat.card_congr (equivOfIso e)

private lemma finite_of_iso {A B : AddCommGrpCat.{0}} (e : A ≅ B) (hB : Finite B) : Finite A :=
  Finite.of_equiv B (equivOfIso e).symm

private noncomputable def biprodEquivProd (A B : AddCommGrpCat.{0}) :
    ↑(A ⊞ B : AddCommGrpCat.{0}) ≃ A × B where
  toFun x := ((biprod.fst : (A ⊞ B : AddCommGrpCat.{0}) ⟶ A) x,
    (biprod.snd : (A ⊞ B : AddCommGrpCat.{0}) ⟶ B) x)
  invFun p := (biprod.inl : A ⟶ (A ⊞ B : AddCommGrpCat.{0})) p.1 +
    (biprod.inr : B ⟶ (A ⊞ B : AddCommGrpCat.{0})) p.2
  left_inv x := by
    have h := ConcreteCategory.congr_hom (biprod.total (X := A) (Y := B)) x
    simpa only [AddCommGrpCat.hom_add, AddCommGrpCat.hom_comp, AddCommGrpCat.hom_id,
      AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.id_apply] using h
  right_inv p := by
    ext
    · have h1 : ((biprod.inl : A ⟶ (A ⊞ B : AddCommGrpCat.{0})) ≫
          (biprod.fst : (A ⊞ B : AddCommGrpCat.{0}) ⟶ A)) = 𝟙 A := biprod.inl_fst
      have h2 : ((biprod.inr : B ⟶ (A ⊞ B : AddCommGrpCat.{0})) ≫
          (biprod.fst : (A ⊞ B : AddCommGrpCat.{0}) ⟶ A)) = 0 := biprod.inr_fst
      change (biprod.fst : (A ⊞ B : AddCommGrpCat.{0}) ⟶ A)
        ((biprod.inl : A ⟶ (A ⊞ B : AddCommGrpCat.{0})) p.1 +
         (biprod.inr : B ⟶ (A ⊞ B : AddCommGrpCat.{0})) p.2) = p.1
      rw [map_add]
      have h1' : (biprod.fst : (A ⊞ B : AddCommGrpCat.{0}) ⟶ A)
          ((biprod.inl : A ⟶ (A ⊞ B : AddCommGrpCat.{0})) p.1) = p.1 :=
        ConcreteCategory.congr_hom h1 p.1
      have h2' : (biprod.fst : (A ⊞ B : AddCommGrpCat.{0}) ⟶ A)
          ((biprod.inr : B ⟶ (A ⊞ B : AddCommGrpCat.{0})) p.2) = 0 :=
        ConcreteCategory.congr_hom h2 p.2
      rw [h1', h2', add_zero]
    · have h1 : ((biprod.inl : A ⟶ (A ⊞ B : AddCommGrpCat.{0})) ≫
          (biprod.snd : (A ⊞ B : AddCommGrpCat.{0}) ⟶ B)) = 0 := biprod.inl_snd
      have h2 : ((biprod.inr : B ⟶ (A ⊞ B : AddCommGrpCat.{0})) ≫
          (biprod.snd : (A ⊞ B : AddCommGrpCat.{0}) ⟶ B)) = 𝟙 B := biprod.inr_snd
      change (biprod.snd : (A ⊞ B : AddCommGrpCat.{0}) ⟶ B)
        ((biprod.inl : A ⟶ (A ⊞ B : AddCommGrpCat.{0})) p.1 +
         (biprod.inr : B ⟶ (A ⊞ B : AddCommGrpCat.{0})) p.2) = p.2
      rw [map_add]
      have h1' : (biprod.snd : (A ⊞ B : AddCommGrpCat.{0}) ⟶ B)
          ((biprod.inl : A ⟶ (A ⊞ B : AddCommGrpCat.{0})) p.1) = 0 :=
        ConcreteCategory.congr_hom h1 p.1
      have h2' : (biprod.snd : (A ⊞ B : AddCommGrpCat.{0}) ⟶ B)
          ((biprod.inr : B ⟶ (A ⊞ B : AddCommGrpCat.{0})) p.2) = p.2 :=
        ConcreteCategory.congr_hom h2 p.2
      rw [h1', h2', zero_add]

private lemma natCard_biprod (A B : AddCommGrpCat.{0}) :
    Nat.card (↑(A ⊞ B : AddCommGrpCat.{0})) = Nat.card A * Nat.card B := by
  rw [Nat.card_congr (biprodEquivProd A B)]
  exact Nat.card_prod A B

private lemma finite_biprod (A B : AddCommGrpCat.{0}) (hA : Finite A) (hB : Finite B) :
    Finite (↑(A ⊞ B : AddCommGrpCat.{0})) :=
  Finite.of_equiv (A × B) (biprodEquivProd A B).symm

/-- In an exact short complex `A —f→ B —g→ C` of finite abelian groups,
`|B| = |range f| * |range g|`. -/
private lemma natCard_exact {A B C : AddCommGrpCat.{0}} (f : A ⟶ B) (g : B ⟶ C)
    (hfg : f ≫ g = 0) (hExact : (ShortComplex.mk f g hfg).Exact) :
    Nat.card B = Nat.card f.hom.range * Nat.card g.hom.range := by
  have hker : g.hom.ker = f.hom.range := by
    ext x
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    constructor
    · intro hx
      exact (ShortComplex.ab_exact_iff (ShortComplex.mk f g hfg)).mp hExact x hx
    · rintro ⟨a, rfl⟩
      have := ConcreteCategory.congr_hom hfg a
      simpa using this
  have hquot : Nat.card (B ⧸ g.hom.ker) = Nat.card g.hom.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange g.hom).toEquiv
  have hlag := AddSubgroup.card_mul_index g.hom.ker
  rw [← hker, ← hquot]
  simpa [AddSubgroup.index] using hlag.symm

/-- If `A —f→ B —g→ C` is exact and `A`, `C` are finite, then `B` is finite. -/
private lemma finite_of_exact {A B C : AddCommGrpCat.{0}} (f : A ⟶ B) (g : B ⟶ C)
    (hfg : f ≫ g = 0) (hExact : (ShortComplex.mk f g hfg).Exact)
    (hA : Finite A) (hC : Finite C) : Finite B := by
  have hker : g.hom.ker = f.hom.range := by
    ext x
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    constructor
    · intro hx
      exact (ShortComplex.ab_exact_iff (ShortComplex.mk f g hfg)).mp hExact x hx
    · rintro ⟨a, rfl⟩
      have := ConcreteCategory.congr_hom hfg a
      simpa using this
  have hfinKer : Finite g.hom.ker := by
    rw [hker]
    exact Set.finite_range f.hom
  have hfinQuot : Finite (B ⧸ g.hom.ker) :=
    Finite.of_equiv g.hom.range (QuotientAddGroup.quotientKerEquivRange g.hom).symm.toEquiv
  refine Finite.of_surjective (f := fun p : g.hom.ker × (B ⧸ g.hom.ker) =>
    (p.1 : B) + Quotient.out p.2) ?_
  intro b
  let q : B ⧸ g.hom.ker := QuotientAddGroup.mk b
  have hmem : b - Quotient.out q ∈ g.hom.ker := by
    have hq : QuotientAddGroup.mk (Quotient.out q) = QuotientAddGroup.mk b := Quotient.out_eq q
    have hrel := QuotientAddGroup.eq.mp hq
    simpa [sub_eq_add_neg, add_comm] using hrel
  exact ⟨(⟨b - Quotient.out q, hmem⟩, q), sub_add_cancel b _⟩

/-- If `A —f→ B —g→ C` is exact and `A`, `C` are zero, then `B` is zero. -/
private lemma isZero_of_exact {A B C : AddCommGrpCat.{0}} (f : A ⟶ B) (g : B ⟶ C)
    (hfg : f ≫ g = 0) (hExact : (ShortComplex.mk f g hfg).Exact)
    (hA : IsZero A) (hC : IsZero C) : IsZero B := by
  rw [IsZero.iff_id_eq_zero]
  ext x
  have hgx : g x = 0 := by
    have h1 : g = 0 := hC.eq_of_tgt _ _
    simp [h1]
  obtain ⟨a, ha⟩ := (ShortComplex.ab_exact_iff (ShortComplex.mk f g hfg)).mp hExact x hgx
  have hf0 : f = 0 := hA.eq_of_src _ _
  have hfa : f a = 0 := by simp [hf0]
  have hx : x = 0 := by
    change f a = x at ha
    exact ha.symm.trans hfa
  change x = 0
  exact hx

private lemma natCard_range_eq_one_of_zero {A B : AddCommGrpCat.{0}} {f : A ⟶ B} (hf : f = 0) :
    Nat.card f.hom.range = 1 := by
  have : Subsingleton f.hom.range := by
    refine ⟨fun ⟨u, x, hx⟩ ⟨v, y, hy⟩ => Subtype.ext ?_⟩
    have hfx : f.hom x = 0 := by rw [hf]; rfl
    have hfy : f.hom y = 0 := by rw [hf]; rfl
    exact hx.symm.trans (hfx.trans (hfy.symm.trans hy))
  exact Nat.card_unique

private lemma natCard_range_pos {A B : AddCommGrpCat.{0}} (f : A ⟶ B) (hA : Finite A) :
    0 < Nat.card f.hom.range := by
  have : Finite f.hom.range := Set.finite_range f.hom
  exact Nat.card_pos

/-- Mod-2 singular Euler characteristic packaged as an alternating product of finite
homology cardinalities in `ℚ`. -/
private def HasEulerChar (X : TopCat.{0}) (χ : ℤ) : Prop :=
  ∃ N : ℕ,
    (∀ k : ℤ, k < 0 ∨ (N : ℤ) < k → IsZero ((H2.H k).obj X)) ∧
    (∀ k : ℕ, Finite ((H2.H (k : ℤ)).obj X)) ∧
    (∏ k ∈ Finset.range (N + 1),
      ((Nat.card ((H2.H (k : ℤ)).obj X) : ℚ) ^ ((-1 : ℤ) ^ k))) = (2 : ℚ) ^ χ

private lemma hasEulerChar_extend {X : TopCat.{0}} {χ : ℤ} {N M : ℕ} (hNM : N ≤ M)
    (hzero : ∀ k : ℤ, k < 0 ∨ (N : ℤ) < k → IsZero ((H2.H k).obj X))
    (hprod : (∏ k ∈ Finset.range (N + 1),
      ((Nat.card ((H2.H (k : ℤ)).obj X) : ℚ) ^ ((-1 : ℤ) ^ k))) = (2 : ℚ) ^ χ) :
    (∏ k ∈ Finset.range (M + 1),
      ((Nat.card ((H2.H (k : ℤ)).obj X) : ℚ) ^ ((-1 : ℤ) ^ k))) = (2 : ℚ) ^ χ := by
  rw [← hprod]
  symm
  apply Finset.prod_subset (Finset.range_mono (by omega))
  intro k hk hnot
  have hNk : (N : ℤ) < (k : ℤ) := by
    simp only [Finset.mem_range] at hk hnot; omega
  have hc : Nat.card ((H2.H (k : ℤ)).obj X) = 1 := natCard_of_isZero (hzero (k : ℤ) (Or.inr hNk))
  change ((Nat.card ((H2.H (k : ℤ)).obj X) : ℚ) ^ ((-1 : ℤ) ^ k)) = 1
  rw [hc]; simp

private lemma hasEulerChar_unique {X : TopCat.{0}} {χ₁ χ₂ : ℤ}
    (h₁ : HasEulerChar X χ₁) (h₂ : HasEulerChar X χ₂) : χ₁ = χ₂ := by
  rcases h₁ with ⟨N₁, hz₁, _, hp₁⟩
  rcases h₂ with ⟨N₂, hz₂, _, hp₂⟩
  let M := max N₁ N₂
  have hM₁ := hasEulerChar_extend (le_max_left N₁ N₂) hz₁ hp₁
  have hM₂ := hasEulerChar_extend (le_max_right N₁ N₂) hz₂ hp₂
  have heq : (2 : ℚ) ^ χ₁ = (2 : ℚ) ^ χ₂ := by rw [← hM₁, hM₂]
  have hinj : Function.Injective (fun z : ℤ => (2 : ℚ) ^ z) := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (zpow_lt_zpow_right₀ (by norm_num : (1 : ℚ) < 2) hlt) hab
    · exact ne_of_gt (zpow_lt_zpow_right₀ (by norm_num : (1 : ℚ) < 2) hgt) hab
  exact hinj heq

/-- Homotopy equivalence induces isomorphisms on all `H2` groups. -/
private noncomputable def h2IsoOfHomotopyEquiv {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (k : ℤ) :
    (H2.H k).obj (TopCat.of X) ≅ (H2.H k).obj (TopCat.of Y) :=
  H2.obj.absoluteIsoOfHomotopyEquiv (X := TopCat.of X) (Y := TopCat.of Y) e k

private lemma hasEulerChar_of_homotopyEquiv {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) {χ : ℤ}
    (hY : HasEulerChar (TopCat.of Y) χ) : HasEulerChar (TopCat.of X) χ := by
  rcases hY with ⟨N, hz, hfin, hp⟩
  refine ⟨N, ?_, ?_, ?_⟩
  · intro k hk
    exact (hz k hk).of_iso (h2IsoOfHomotopyEquiv e k)
  · intro k
    exact finite_of_iso (h2IsoOfHomotopyEquiv e (k : ℤ)) (hfin k)
  · rw [← hp]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [natCard_iso (h2IsoOfHomotopyEquiv e (k : ℤ))]

private lemma hasEulerChar_of_homeomorph {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {χ : ℤ}
    (hY : HasEulerChar (TopCat.of Y) χ) : HasEulerChar (TopCat.of X) χ :=
  hasEulerChar_of_homotopyEquiv e.toHomotopyEquiv hY

private lemma hasEulerChar_empty {X : Type} [TopologicalSpace X] [IsEmpty X] :
    HasEulerChar (TopCat.of X) 0 := by
  let e : X ≃ₜ PEmpty :=
    { toFun := fun x => (IsEmpty.false x).elim
      invFun := fun x => PEmpty.elim x
      left_inv := fun x => (IsEmpty.false x).elim
      right_inv := fun x => PEmpty.elim x
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  refine hasEulerChar_of_homeomorph e ?_
  refine ⟨0, ?_, ?_, ?_⟩
  · intro k _
    exact TopPair.OrdinaryHomologyTheory.isZero_absolute_pempty H2 k
  · intro k
    exact finite_of_isZero (TopPair.OrdinaryHomologyTheory.isZero_absolute_pempty H2 (k : ℤ))
  · have hc : Nat.card ((H2.H 0).obj (TopCat.of PEmpty)) = 1 :=
      natCard_of_isZero (TopPair.OrdinaryHomologyTheory.isZero_absolute_pempty H2 0)
    rw [Finset.prod_range_one]
    change ((Nat.card ((H2.H 0).obj (TopCat.of PEmpty)) : ℚ) ^ ((-1 : ℤ) ^ 0)) = (2 : ℚ) ^ (0 : ℤ)
    rw [hc]; norm_num

private lemma hasEulerChar_contractible (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    HasEulerChar (TopCat.of X) 1 := by
  have e0 : (H2.H 0).obj (TopCat.of X) ≅ Z2 :=
    H2.contractibleIsoCoefficientObject X 0 ≪≫
      singularHomologyIntPUnitZeroIso AddCommGrpCat.{0} Z2
  refine ⟨0, ?_, ?_, ?_⟩
  · intro k hk
    have hk0 : k ≠ 0 := by omega
    exact H2.isZero_of_contractible k hk0 X
  · intro k
    by_cases hk0 : k = 0
    · subst hk0
      exact finite_of_iso e0 inferInstance
    · exact finite_of_isZero (H2.isZero_of_contractible (k : ℤ) (by omega) X)
  · rw [Finset.prod_range_one]
    change ((Nat.card ((H2.H 0).obj (TopCat.of X)) : ℚ) ^ ((-1 : ℤ) ^ 0)) = (2 : ℚ) ^ (1 : ℤ)
    rw [natCard_iso e0, natCard_Z2]
    norm_num

private lemma hasEulerChar_sphere (m : ℕ) :
    HasEulerChar (TopCat.sphere.{0} m) (1 + (-1 : ℤ) ^ m) := by
  refine ⟨m, ?_, ?_, ?_⟩
  · intro k hk
    rcases hk with hneg | hgt
    · exact isZero_singularHomologyIntFunctor_of_neg AddCommGrpCat.{0} Z2 k hneg
        (TopCat.sphere.{0} m)
    · have hk0 : 0 ≤ k := by omega
      have hne0 : k.toNat ≠ 0 := by omega
      have hnem : k.toNat ≠ m := by omega
      have hnat := isZero_sphereHomology_of_ne Z2 m k.toNat hne0 hnem
      have hkeq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
      rw [← hkeq]
      exact hnat.of_iso ((singularHomologyNatToIntIso AddCommGrpCat.{0} Z2 k.toNat).app
        (TopCat.sphere.{0} m))
  · intro k
    by_cases hk0 : k = 0
    · subst hk0
      by_cases hm0 : m = 0
      · subst hm0
        have e : (H2.H 0).obj (TopCat.sphere.{0} 0) ≅ Z2 ⊞ Z2 :=
          ((singularHomologyNatToIntIso AddCommGrpCat.{0} Z2 0).app (TopCat.sphere.{0} 0)) ≪≫
            sphereZeroH0Iso Z2
        exact finite_of_iso e (finite_biprod Z2 Z2 inferInstance inferInstance)
      · have e : (H2.H 0).obj (TopCat.sphere.{0} m) ≅ Z2 :=
          ((singularHomologyNatToIntIso AddCommGrpCat.{0} Z2 0).app (TopCat.sphere.{0} m)) ≪≫
            spherePositiveH0Iso Z2 m hm0
        exact finite_of_iso e inferInstance
    · by_cases hkm : k = m
      · subst hkm
        have e : (H2.H (k : ℤ)).obj (TopCat.sphere.{0} k) ≅ Z2 :=
          ((singularHomologyNatToIntIso AddCommGrpCat.{0} Z2 k).app (TopCat.sphere.{0} k)) ≪≫
            sphereHomologyDiagonalIso Z2 k hk0
        exact finite_of_iso e inferInstance
      · have hnat := isZero_sphereHomology_of_ne Z2 m k hk0 hkm
        exact finite_of_isZero (hnat.of_iso
          ((singularHomologyNatToIntIso AddCommGrpCat.{0} Z2 k).app (TopCat.sphere.{0} m)))
  · by_cases hm0 : m = 0
    · subst hm0
      have e : (H2.H 0).obj (TopCat.sphere.{0} 0) ≅ Z2 ⊞ Z2 :=
        ((singularHomologyNatToIntIso AddCommGrpCat.{0} Z2 0).app (TopCat.sphere.{0} 0)) ≪≫
          sphereZeroH0Iso Z2
      rw [Finset.prod_range_one]
      change ((Nat.card ((H2.H 0).obj (TopCat.sphere.{0} 0)) : ℚ) ^ ((-1 : ℤ) ^ 0)) =
        (2 : ℚ) ^ (1 + (-1 : ℤ) ^ 0)
      rw [natCard_iso e, natCard_biprod, natCard_Z2]
      norm_num
    · have h0 : Nat.card ((H2.H 0).obj (TopCat.sphere.{0} m)) = 2 := by
        have e : (H2.H 0).obj (TopCat.sphere.{0} m) ≅ Z2 :=
          ((singularHomologyNatToIntIso AddCommGrpCat.{0} Z2 0).app (TopCat.sphere.{0} m)) ≪≫
            spherePositiveH0Iso Z2 m hm0
        rw [natCard_iso e, natCard_Z2]
      have hm : Nat.card ((H2.H (m : ℤ)).obj (TopCat.sphere.{0} m)) = 2 := by
        have e : (H2.H (m : ℤ)).obj (TopCat.sphere.{0} m) ≅ Z2 :=
          ((singularHomologyNatToIntIso AddCommGrpCat.{0} Z2 m).app (TopCat.sphere.{0} m)) ≪≫
            sphereHomologyDiagonalIso Z2 m hm0
        rw [natCard_iso e, natCard_Z2]
      have hpair : ({0, m} : Finset ℕ) ⊆ Finset.range (m + 1) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Finset.mem_range]
        omega
      rw [← Finset.prod_subset hpair]
      · rw [Finset.prod_pair (Ne.symm hm0)]
        simp only [Nat.cast_zero, pow_zero, zpow_one, h0, hm, Nat.cast_ofNat]
        rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
      · intro k hk hnot
        have hk0 : k ≠ 0 := fun h => hnot (by simp [h])
        have hkm : k ≠ m := fun h => hnot (by simp [h])
        have hz : IsZero ((H2.H (k : ℤ)).obj (TopCat.sphere.{0} m)) :=
          (isZero_sphereHomology_of_ne Z2 m k hk0 hkm).of_iso
            ((singularHomologyNatToIntIso AddCommGrpCat.{0} Z2 k).app (TopCat.sphere.{0} m))
        have hc : Nat.card ((H2.H (k : ℤ)).obj (TopCat.sphere.{0} m)) = 1 := natCard_of_isZero hz
        change ((Nat.card ((H2.H (k : ℤ)).obj (TopCat.sphere.{0} m)) : ℚ) ^ ((-1 : ℤ) ^ k)) = 1
        rw [hc]; simp

private lemma hasEulerChar_metricSphere (m : ℕ) :
    HasEulerChar (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))
      (1 + (-1 : ℤ) ^ m) :=
  hasEulerChar_of_homeomorph Homeomorph.ulift.symm (hasEulerChar_sphere m)

/-- Algebraic telescoping identity for an alternating product of consecutive ratios. -/
private lemma prod_alternating_mul_succ (r : ℕ → ℚ) (hr : ∀ k, r k ≠ 0) :
    ∀ n : ℕ, r 0 = 1 →
      (∏ k ∈ Finset.range n, (r (k + 1) * r k) ^ ((-1 : ℤ) ^ k)) =
      (r n) ^ ((-1 : ℤ) ^ (n - 1)) := by
  intro n hr0
  induction n with
  | zero => simp [hr0]
  | succ m ih =>
    cases m with
    | zero => simp [hr0]
    | succ m' =>
      rw [Finset.prod_range_succ, ih, mul_zpow]
      have hne : r (m' + 1) ≠ 0 := hr (m' + 1)
      have hpow : (-1 : ℤ) ^ (m' + 1) = -((-1 : ℤ) ^ m') := by rw [pow_succ]; ring
      have hsub1 : m' + 1 - 1 = m' := by omega
      have hsub2 : m' + 1 + 1 - 1 = m' + 1 := by omega
      rw [hsub1, hsub2, hpow]
      simp only [zpow_neg]
      field_simp [hne]

/-- Mayer–Vietoris additivity of the mod-2 singular Euler characteristic. -/
private lemma hasEulerChar_mayerVietoris (U : OrderedTwoSetCover.{0}) {χL χR χI : ℤ}
    (hL : HasEulerChar (TopCat.of U.left) χL)
    (hR : HasEulerChar (TopCat.of U.right) χR)
    (hI : HasEulerChar (TopCat.of (U.left ∩ U.right : Set U.X)) χI) :
    HasEulerChar U.X (χL + χR - χI) := by
  rcases hL with ⟨NL, hzL, hfinL, hpL⟩
  rcases hR with ⟨NR, hzR, hfinR, hpR⟩
  rcases hI with ⟨NI, hzI, hfinI, hpI⟩
  let M := max (max NL NR) NI + 1
  have hzX : ∀ k : ℤ, k < 0 ∨ (M : ℤ) < k → IsZero ((H2.H k).obj U.X) := by
    intro k hk
    have hEx := HomologyTheoryData.IsExact.exact_mayerVietorisSequence H2.obj k U
    have hEx2 := hEx.exact 1 (by omega)
    have hPL : IsZero ((H2.H k).obj (TopCat.of U.left)) :=
      hzL k (Or.imp id (fun h => by omega) hk)
    have hPR : IsZero ((H2.H k).obj (TopCat.of U.right)) :=
      hzR k (Or.imp id (fun h => by omega) hk)
    have hP : IsZero ((H2.H k).obj (TopCat.of U.left) ⊞ (H2.H k).obj (TopCat.of U.right)) :=
      (biprod_isZero_iff _ _).mpr ⟨hPL, hPR⟩
    have hI0 : IsZero ((H2.H (k - 1)).obj (TopCat.of (U.left ∩ U.right : Set U.X))) :=
      hzI (k - 1) (Or.imp (fun h => by omega) (fun h => by omega) hk)
    exact isZero_of_exact _ _ _ hEx2 hP hI0
  have hfinX : ∀ k : ℕ, Finite ((H2.H (k : ℤ)).obj U.X) := by
    intro k
    have hEx := HomologyTheoryData.IsExact.exact_mayerVietorisSequence H2.obj (k : ℤ) U
    have hEx2 := hEx.exact 1 (by omega)
    have hP : Finite (↑((H2.H (k : ℤ)).obj (TopCat.of U.left) ⊞
        (H2.H (k : ℤ)).obj (TopCat.of U.right) : AddCommGrpCat.{0})) :=
      finite_biprod _ _ (hfinL k) (hfinR k)
    have hIk : Finite ((H2.H ((k : ℤ) - 1)).obj (TopCat.of (U.left ∩ U.right : Set U.X))) := by
      cases k with
      | zero =>
        have h0 : ((0 : ℕ) : ℤ) - 1 = (-1 : ℤ) := by norm_num
        rw [h0]
        exact finite_of_isZero (hzI (-1) (Or.inl (by omega)))
      | succ k' =>
        have h1 : ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) := by omega
        rw [h1]
        exact hfinI k'
    exact finite_of_exact _ _ _ hEx2 hP hIk
  refine ⟨M, hzX, hfinX, ?_⟩
  let rB : ℕ → ℚ := fun k =>
    (Nat.card (((H2.obj.mayerVietorisBoundaryNatTrans (k : ℤ)).app U).hom.range) : ℚ)
  have hrB_ne : ∀ k : ℕ, rB k ≠ 0 := fun k =>
    Nat.cast_ne_zero.mpr (ne_of_gt (natCard_range_pos _ (hfinX k)))
  have hstep : ∀ k : ℕ,
      (Nat.card ((H2.H (k : ℤ)).obj U.X) : ℚ) *
        (Nat.card ((H2.H (k : ℤ)).obj (TopCat.of (U.left ∩ U.right : Set U.X))) : ℚ) /
      ((Nat.card ((H2.H (k : ℤ)).obj (TopCat.of U.left)) : ℚ) *
        (Nat.card ((H2.H (k : ℤ)).obj (TopCat.of U.right)) : ℚ)) =
      rB (k + 1) * rB k := by
    intro k
    have hExk := HomologyTheoryData.IsExact.exact_mayerVietorisSequence H2.obj (k : ℤ) U
    have hExk1 := HomologyTheoryData.IsExact.exact_mayerVietorisSequence H2.obj ((k + 1 : ℕ) : ℤ) U
    have h1 := natCard_exact
      ((H2.obj.mayerVietorisToPiecesNatTrans (C := AddCommGrpCat.{0}) (k : ℤ)).app U)
      ((H2.obj.mayerVietorisToUnionNatTrans (C := AddCommGrpCat.{0}) (k : ℤ)).app U)
      (hExk.sc' 0 1 2).zero (hExk.exact 0 (by omega))
    have h2 := natCard_exact
      ((H2.obj.mayerVietorisToUnionNatTrans (C := AddCommGrpCat.{0}) (k : ℤ)).app U)
      ((H2.obj.mayerVietorisBoundaryNatTrans (k : ℤ)).app U)
      (hExk.sc' 1 2 3).zero (hExk.exact 1 (by omega))
    have h3_raw := natCard_exact
      ((H2.obj.mayerVietorisBoundaryNatTrans ((k + 1 : ℕ) : ℤ)).app U)
      ((H2.obj.mayerVietorisToPiecesNatTrans (C := AddCommGrpCat.{0})
        (((k + 1 : ℕ) : ℤ) - 1)).app U)
      (hExk1.sc' 2 3 4).zero (hExk1.exact 2 (by omega))
    have h3 : Nat.card ((H2.H (k : ℤ)).obj (TopCat.of (U.left ∩ U.right : Set U.X))) =
        Nat.card (((H2.obj.mayerVietorisBoundaryNatTrans ((k + 1 : ℕ) : ℤ)).app U).hom.range) *
        Nat.card (((H2.obj.mayerVietorisToPiecesNatTrans (C := AddCommGrpCat.{0})
          (k : ℤ)).app U).hom.range) := by
      have hcardL : Nat.card ((H2.H (((k + 1 : ℕ) : ℤ) - 1)).obj
          (TopCat.of (U.left ∩ U.right : Set U.X))) =
          Nat.card ((H2.H (k : ℤ)).obj (TopCat.of (U.left ∩ U.right : Set U.X))) := by
        have : ∀ a b : ℤ, a = b →
            Nat.card ((H2.H a).obj (TopCat.of (U.left ∩ U.right : Set U.X))) =
            Nat.card ((H2.H b).obj (TopCat.of (U.left ∩ U.right : Set U.X))) := by
          rintro a _ rfl; rfl
        exact this _ _ (by omega)
      have hcardR : Nat.card (((H2.obj.mayerVietorisToPiecesNatTrans (C := AddCommGrpCat.{0})
          (((k + 1 : ℕ) : ℤ) - 1)).app U).hom.range) =
          Nat.card (((H2.obj.mayerVietorisToPiecesNatTrans (C := AddCommGrpCat.{0})
            (k : ℤ)).app U).hom.range) := by
        have : ∀ a b : ℤ, a = b →
            Nat.card (((H2.obj.mayerVietorisToPiecesNatTrans (C := AddCommGrpCat.{0})
              a).app U).hom.range) =
            Nat.card (((H2.obj.mayerVietorisToPiecesNatTrans (C := AddCommGrpCat.{0})
              b).app U).hom.range) := by
          rintro a _ rfl; rfl
        exact this _ _ (by omega)
      rw [← hcardL, ← hcardR]
      exact h3_raw
    have hbp : Nat.card (↑((H2.H (k : ℤ)).obj (TopCat.of U.left) ⊞
        (H2.H (k : ℤ)).obj (TopCat.of U.right) : AddCommGrpCat.{0})) =
      Nat.card ((H2.H (k : ℤ)).obj (TopCat.of U.left)) *
        Nat.card ((H2.H (k : ℤ)).obj (TopCat.of U.right)) := natCard_biprod _ _
    have ha_ne : (Nat.card (((H2.obj.mayerVietorisToPiecesNatTrans (C := AddCommGrpCat.{0})
        (k : ℤ)).app U).hom.range) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (natCard_range_pos _ (hfinI k)))
    have hb_ne : (Nat.card (((H2.obj.mayerVietorisToUnionNatTrans (C := AddCommGrpCat.{0})
        (k : ℤ)).app U).hom.range) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (natCard_range_pos _
        (finite_biprod _ _ (hfinL k) (hfinR k))))
    have h1q : (Nat.card ((H2.H (k : ℤ)).obj (TopCat.of U.left)) : ℚ) *
        (Nat.card ((H2.H (k : ℤ)).obj (TopCat.of U.right)) : ℚ) =
        (Nat.card (((H2.obj.mayerVietorisToPiecesNatTrans (C := AddCommGrpCat.{0})
          (k : ℤ)).app U).hom.range) : ℚ) *
        (Nat.card (((H2.obj.mayerVietorisToUnionNatTrans (C := AddCommGrpCat.{0})
          (k : ℤ)).app U).hom.range) : ℚ) := by
      exact_mod_cast (hbp.symm.trans h1)
    have h2q : (Nat.card ((H2.H (k : ℤ)).obj U.X) : ℚ) =
        (Nat.card (((H2.obj.mayerVietorisToUnionNatTrans (C := AddCommGrpCat.{0})
          (k : ℤ)).app U).hom.range) : ℚ) * rB k := by
      change (Nat.card ((H2.H (k : ℤ)).obj U.X) : ℚ) =
        (Nat.card (((H2.obj.mayerVietorisToUnionNatTrans (C := AddCommGrpCat.{0})
          (k : ℤ)).app U).hom.range) : ℚ) *
        (Nat.card (((H2.obj.mayerVietorisBoundaryNatTrans (k : ℤ)).app U).hom.range) : ℚ)
      exact_mod_cast h2
    have h3q : (Nat.card ((H2.H (k : ℤ)).obj (TopCat.of (U.left ∩ U.right : Set U.X))) : ℚ) =
        rB (k + 1) * (Nat.card (((H2.obj.mayerVietorisToPiecesNatTrans (C := AddCommGrpCat.{0})
          (k : ℤ)).app U).hom.range) : ℚ) := by
      change (Nat.card ((H2.H (k : ℤ)).obj (TopCat.of (U.left ∩ U.right : Set U.X))) : ℚ) =
        (Nat.card (((H2.obj.mayerVietorisBoundaryNatTrans
            ((k + 1 : ℕ) : ℤ)).app U).hom.range) : ℚ) *
        (Nat.card (((H2.obj.mayerVietorisToPiecesNatTrans (C := AddCommGrpCat.{0})
          (k : ℤ)).app U).hom.range) : ℚ)
      exact_mod_cast h3
    rw [h1q, h2q, h3q]
    field_simp [ha_ne, hb_ne]
  have hrB0 : rB 0 = 1 := by
    have h0 : IsZero ((H2.H ((0 : ℤ) - 1)).obj (TopCat.of (U.left ∩ U.right : Set U.X))) :=
      hzI _ (Or.inl (by omega))
    have hmap : (H2.obj.mayerVietorisBoundaryNatTrans (0 : ℤ)).app U = 0 := h0.eq_of_tgt _ _
    change (Nat.card (((H2.obj.mayerVietorisBoundaryNatTrans (0 : ℤ)).app U).hom.range) : ℚ) = 1
    rw [natCard_range_eq_one_of_zero hmap]; norm_num
  have hrBM : rB (M + 1) = 1 := by
    have h0 : IsZero ((H2.H ((M + 1 : ℕ) : ℤ)).obj U.X) := hzX _ (Or.inr (by omega))
    have hmap : (H2.obj.mayerVietorisBoundaryNatTrans ((M + 1 : ℕ) : ℤ)).app U = 0 :=
      h0.eq_of_src _ _
    change (Nat.card (((H2.obj.mayerVietorisBoundaryNatTrans
      ((M + 1 : ℕ) : ℤ)).app U).hom.range) : ℚ) = 1
    rw [natCard_range_eq_one_of_zero hmap]; norm_num
  have hprod_eq :
      (∏ k ∈ Finset.range (M + 1),
        ((Nat.card ((H2.H (k : ℤ)).obj U.X) : ℚ) ^ ((-1 : ℤ) ^ k))) *
      (∏ k ∈ Finset.range (M + 1),
        ((Nat.card ((H2.H (k : ℤ)).obj (TopCat.of (U.left ∩ U.right : Set U.X))) : ℚ) ^
          ((-1 : ℤ) ^ k))) /
      ((∏ k ∈ Finset.range (M + 1),
        ((Nat.card ((H2.H (k : ℤ)).obj (TopCat.of U.left)) : ℚ) ^ ((-1 : ℤ) ^ k))) *
       (∏ k ∈ Finset.range (M + 1),
        ((Nat.card ((H2.H (k : ℤ)).obj (TopCat.of U.right)) : ℚ) ^ ((-1 : ℤ) ^ k)))) = 1 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    have hcongr :
        ∏ k ∈ Finset.range (M + 1),
          ((Nat.card ((H2.H (k : ℤ)).obj U.X) : ℚ) ^ ((-1 : ℤ) ^ k) *
           (Nat.card ((H2.H (k : ℤ)).obj (TopCat.of (U.left ∩ U.right : Set U.X))) : ℚ) ^
             ((-1 : ℤ) ^ k)) /
          ((Nat.card ((H2.H (k : ℤ)).obj (TopCat.of U.left)) : ℚ) ^ ((-1 : ℤ) ^ k) *
           (Nat.card ((H2.H (k : ℤ)).obj (TopCat.of U.right)) : ℚ) ^ ((-1 : ℤ) ^ k)) =
        ∏ k ∈ Finset.range (M + 1), (rB (k + 1) * rB k) ^ ((-1 : ℤ) ^ k) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← mul_zpow, ← mul_zpow, ← div_zpow, hstep k]
    rw [hcongr, prod_alternating_mul_succ rB hrB_ne (M + 1) hrB0, hrBM, one_zpow]
  have hML := hasEulerChar_extend (by omega : NL ≤ M) hzL hpL
  have hMR := hasEulerChar_extend (by omega : NR ≤ M) hzR hpR
  have hMI := hasEulerChar_extend (by omega : NI ≤ M) hzI hpI
  rw [hML, hMR, hMI] at hprod_eq
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  have hLR : (2 : ℚ) ^ χL * (2 : ℚ) ^ χR ≠ 0 := by positivity
  have hI0 : (2 : ℚ) ^ χI ≠ 0 := by positivity
  have hmul :
      (∏ k ∈ Finset.range (M + 1),
        ((Nat.card ((H2.H (k : ℤ)).obj U.X) : ℚ) ^ ((-1 : ℤ) ^ k))) * (2 : ℚ) ^ χI =
      (2 : ℚ) ^ χL * (2 : ℚ) ^ χR := by
    exact (div_eq_one_iff_eq hLR).mp hprod_eq
  calc
    (∏ k ∈ Finset.range (M + 1),
        ((Nat.card ((H2.H (k : ℤ)).obj U.X) : ℚ) ^ ((-1 : ℤ) ^ k)))
      = ((2 : ℚ) ^ χL * (2 : ℚ) ^ χR) / (2 : ℚ) ^ χI := eq_div_of_mul_eq hI0 hmul
    _ = (2 : ℚ) ^ (χL + χR - χI) := by
        rw [← zpow_add₀ h2ne, ← zpow_sub₀ h2ne]

end Mod2EulerChar

section SimplicialComplexTopology

open CategoryTheory CategoryTheory.Limits AlgebraicTopology TopPair

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Finite pasting lemma: a function continuous on each member of a finite closed cover is
continuous on the union. -/
private lemma continuous_of_continuousOn_finset_biUnion {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {ι : Type*} (S : Finset ι) (A : ι → Set X) (f : X → Y)
    (hcover : ∀ x : X, ∃ i ∈ S, x ∈ A i)
    (hclosed : ∀ i ∈ S, IsClosed (A i))
    (hcont : ∀ i ∈ S, ContinuousOn f (A i)) : Continuous f := by
  classical
  have hsub : ∀ T : Finset ι, (∀ i ∈ T, IsClosed (A i)) → (∀ i ∈ T, ContinuousOn f (A i)) →
      ContinuousOn f (⋃ i ∈ T, A i) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ _; simp
    | @insert a T ha ih =>
      intro hcl hct
      have hU : (⋃ i ∈ insert a T, A i) = A a ∪ ⋃ i ∈ T, A i := by
        ext x; simp
      rw [hU]
      refine ContinuousOn.union_of_isClosed (hct a (Finset.mem_insert_self a T))
        (ih (fun i hi => hcl i (Finset.mem_insert_of_mem hi))
            (fun i hi => hct i (Finset.mem_insert_of_mem hi)))
        (hcl a (Finset.mem_insert_self a T))
        (T.finite_toSet.isClosed_biUnion fun i hi => hcl i (Finset.mem_insert_of_mem hi))
  have huniv : (⋃ i ∈ S, A i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases hcover x with ⟨i, hi, hx⟩
    exact ⟨i, hi, hx⟩
  rw [← continuousOn_univ, ← huniv]
  exact hsub S hclosed hcont

/-- Standard simplex on a finite vertex set `s`, as a compact subtype of `s → ℝ`. -/
private abbrev SimplexWeights {d : ℕ} (s : Finset (Euc d)) : Set (s → ℝ) :=
  {w : s → ℝ | (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1}

private lemma isCompact_simplexWeights {d : ℕ} (s : Finset (Euc d)) :
    IsCompact (SimplexWeights s) := by
  have hsub : SimplexWeights s ⊆ Set.pi Set.univ (fun _ : s => Set.Icc (0 : ℝ) 1) := by
    intro w hw v _
    refine ⟨hw.1 v, ?_⟩
    calc w v ≤ ∑ u : s, w u :=
          Finset.single_le_sum (fun u _ => hw.1 u) (Finset.mem_univ v)
      _ = 1 := hw.2
  have hcl : IsClosed (SimplexWeights s) := by
    have h1 : IsClosed {w : s → ℝ | ∀ v, 0 ≤ w v} := by
      have : {w : s → ℝ | ∀ v, 0 ≤ w v} = ⋂ v : s, {w : s → ℝ | 0 ≤ w v} := by
        ext w; simp
      rw [this]
      exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
    have h2 : IsClosed {w : s → ℝ | ∑ v, w v = 1} := by
      have hsum_cont : ∀ T : Finset s, Continuous (fun w : s → ℝ => ∑ v ∈ T, w v) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp [continuous_const]
        | @insert a T ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (continuous_apply a).add ih
      exact isClosed_eq (hsum_cont Finset.univ) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub

/-- Every simplex `convexHull ℝ s` of an affinely independent finite set `s` is homeomorphic to
`SimplexWeights s`. -/
private noncomputable def simplexHomeo {d : ℕ} (s : Finset (Euc d))
    (hind : AffineIndependent ℝ ((↑) : s → Euc d)) :
    SimplexWeights s ≃ₜ convexHull ℝ (s : Set (Euc d)) := by
  let toF : SimplexWeights s → convexHull ℝ (s : Set (Euc d)) := fun w =>
    ⟨∑ v : s, w.1 v • (v : Euc d), by
      have hwsum : ∑ v : s, w.1 v = 1 := w.2.2
      have hcm : Finset.univ.centerMass w.1 (fun v : s => (v : Euc d)) =
          ∑ v : s, w.1 v • (v : Euc d) := by
        rw [Finset.centerMass, hwsum, inv_one, one_smul]
      rw [← hcm]
      exact Finset.centerMass_mem_convexHull Finset.univ (fun v _ => w.2.1 v)
        (by rw [hwsum]; exact zero_lt_one) (fun v _ => by simp)⟩
  have hcont : Continuous toF := by
    refine Continuous.subtype_mk ?_ _
    have hsum : ∀ T : Finset s,
        Continuous (fun w : SimplexWeights s => ∑ v ∈ T, w.1 v • (v : Euc d)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a T ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (((continuous_apply a).comp continuous_subtype_val).smul continuous_const).add ih
    exact hsum Finset.univ
  have hinj : Function.Injective toF := by
    intro w₁ w₂ h
    have heq : Finset.univ.affineCombination ℝ (fun v : s => (v : Euc d)) w₁.1 =
        Finset.univ.affineCombination ℝ (fun v : s => (v : Euc d)) w₂.1 := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ w₁.2.2,
          Finset.affineCombination_eq_linear_combination _ _ _ w₂.2.2]
      exact congrArg Subtype.val h
    have hw := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ
      (fun v : s => (v : Euc d))).mp hind w₁.1 w₂.1 w₁.2.2 w₂.2.2 heq
    exact Subtype.ext hw
  have hsurj : Function.Surjective toF := by
    rintro ⟨x, hx⟩
    rw [Finset.convexHull_eq] at hx
    rcases hx with ⟨w, hw0, hw1, hwx⟩
    have hw1' : ∑ v : s, w v.1 = 1 := by
      rw [Finset.sum_coe_sort]; exact hw1
    refine ⟨⟨fun v => w v.1, fun v => hw0 v.1 v.2, hw1'⟩, ?_⟩
    apply Subtype.ext
    change ∑ v : s, w v.1 • (v : Euc d) = x
    rw [Finset.sum_coe_sort (f := fun u => w u • u)]
    simpa [Finset.centerMass, hw1] using hwx
  have : CompactSpace (SimplexWeights s) :=
    isCompact_iff_compactSpace.mp (isCompact_simplexWeights s)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toF ⟨hinj, hsurj⟩) hcont

/-- Barycentric coordinate of `x ∈ convexHull ℝ s` at vertex `v`. -/
private noncomputable def faceBary {d : ℕ} (s : Finset (Euc d))
    (hind : AffineIndependent ℝ ((↑) : s → Euc d))
    (x : convexHull ℝ (s : Set (Euc d))) (v : Euc d) : ℝ :=
  if hv : v ∈ s then ((simplexHomeo s hind).symm x).1 ⟨v, hv⟩ else 0

private lemma continuous_faceBary {d : ℕ} (s : Finset (Euc d))
    (hind : AffineIndependent ℝ ((↑) : s → Euc d)) (v : Euc d) :
    Continuous (fun x : convexHull ℝ (s : Set (Euc d)) => faceBary s hind x v) := by
  unfold faceBary
  split_ifs with hv
  · exact (continuous_apply ⟨v, hv⟩).comp
      (continuous_subtype_val.comp (simplexHomeo s hind).symm.continuous)
  · exact continuous_const

private lemma faceBary_nonneg {d : ℕ} (s : Finset (Euc d))
    (hind : AffineIndependent ℝ ((↑) : s → Euc d))
    (x : convexHull ℝ (s : Set (Euc d))) (v : Euc d) : 0 ≤ faceBary s hind x v := by
  unfold faceBary
  split_ifs with hv
  · exact ((simplexHomeo s hind).symm x).2.1 ⟨v, hv⟩
  · exact le_rfl

private lemma faceBary_sum {d : ℕ} (s : Finset (Euc d))
    (hind : AffineIndependent ℝ ((↑) : s → Euc d))
    (x : convexHull ℝ (s : Set (Euc d))) : ∑ v ∈ s, faceBary s hind x v = 1 := by
  have h := ((simplexHomeo s hind).symm x).2.2
  rw [← Finset.sum_attach s]
  simpa [faceBary] using h

private lemma faceBary_comb {d : ℕ} (s : Finset (Euc d))
    (hind : AffineIndependent ℝ ((↑) : s → Euc d))
    (x : convexHull ℝ (s : Set (Euc d))) : ∑ v ∈ s, faceBary s hind x v • v = x.1 := by
  have h := congrArg Subtype.val ((simplexHomeo s hind).apply_symm_apply x)
  rw [← Finset.sum_attach s]
  change ∑ v : s, ((simplexHomeo s hind).symm x).1 v • (v : Euc d) = x.1 at h
  simpa [faceBary] using h

private lemma faceBary_eq_of_weights {d : ℕ} (s : Finset (Euc d))
    (hind : AffineIndependent ℝ ((↑) : s → Euc d))
    (x : convexHull ℝ (s : Set (Euc d))) (w : Euc d → ℝ)
    (hsupp : ∀ v, v ∉ s → w v = 0) (_hw0 : ∀ v ∈ s, 0 ≤ w v)
    (hw1 : ∑ v ∈ s, w v = 1) (hwx : ∑ v ∈ s, w v • v = x.1) :
    ∀ v, faceBary s hind x v = w v := by
  have h1 : ∑ v : s, faceBary s hind x v.1 = 1 := by
    rw [Finset.sum_coe_sort (f := fun u => faceBary s hind x u)]
    exact faceBary_sum s hind x
  have h2 : ∑ v : s, w v.1 = 1 := by
    rw [Finset.sum_coe_sort (f := w)]
    exact hw1
  have heq : Finset.univ.affineCombination ℝ (fun v : s => (v : Euc d))
        (fun v : s => faceBary s hind x v.1) =
      Finset.univ.affineCombination ℝ (fun v : s => (v : Euc d)) (fun v : s => w v.1) := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ h1,
        Finset.affineCombination_eq_linear_combination _ _ _ h2]
    have hc1 : ∑ v : s, faceBary s hind x v.1 • (v : Euc d) = x.1 := by
      rw [Finset.sum_coe_sort (f := fun u => faceBary s hind x u • u)]
      exact faceBary_comb s hind x
    have hc2 : ∑ v : s, w v.1 • (v : Euc d) = x.1 := by
      rw [Finset.sum_coe_sort (f := fun u => w u • u)]
      exact hwx
    rw [hc1, hc2]
  have huniq := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ
    (fun v : s => (v : Euc d))).mp hind _ _ h1 h2 heq
  intro v
  by_cases hv : v ∈ s
  · exact congrFun huniq ⟨v, hv⟩
  · simp [faceBary, hv, hsupp v hv]

private lemma faceBary_agree {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc d))
    {s t : Finset (Euc d)} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    {x : Euc d} (hxs : x ∈ convexHull ℝ (s : Set (Euc d)))
    (hxt : x ∈ convexHull ℝ (t : Set (Euc d))) (v : Euc d) :
    faceBary s (K.indep hs) ⟨x, hxs⟩ v = faceBary t (K.indep ht) ⟨x, hxt⟩ v := by
  have hxst : x ∈ convexHull ℝ ((s ∩ t : Finset (Euc d)) : Set (Euc d)) := by
    have h := K.inter_subset_convexHull hs ht ⟨hxs, hxt⟩
    simpa [Finset.coe_inter] using h
  rw [Finset.convexHull_eq] at hxst
  rcases hxst with ⟨w, hw0, hw1, hwx⟩
  let w' : Euc d → ℝ := fun u => if u ∈ s ∩ t then w u else 0
  have hws : ∀ u, faceBary s (K.indep hs) ⟨x, hxs⟩ u = w' u := by
    refine faceBary_eq_of_weights s (K.indep hs) ⟨x, hxs⟩ w'
      (fun u hu => by simp [w', hu])
      (fun u _ => by
        simp only [w']
        split_ifs with h
        · exact hw0 u h
        · exact le_rfl)
      ?_ ?_
    · trans ∑ u ∈ s ∩ t, w u
      · rw [← Finset.sum_subset (Finset.inter_subset_left (s₁ := s) (s₂ := t))
          (fun u _ hu => by simp only [w', hu, ↓reduceIte])]
        refine Finset.sum_congr rfl fun u hu => by simp only [w', hu, ↓reduceIte]
      · exact hw1
    · trans ∑ u ∈ s ∩ t, w u • u
      · rw [← Finset.sum_subset (Finset.inter_subset_left (s₁ := s) (s₂ := t))
          (fun u _ hu => by simp only [w', hu, ↓reduceIte, zero_smul])]
        refine Finset.sum_congr rfl fun u hu => by simp only [w', hu, ↓reduceIte]
      · simpa [Finset.centerMass, hw1] using hwx
  have hwt : ∀ u, faceBary t (K.indep ht) ⟨x, hxt⟩ u = w' u := by
    refine faceBary_eq_of_weights t (K.indep ht) ⟨x, hxt⟩ w'
      (fun u hu => by simp [w', hu])
      (fun u _ => by
        simp only [w']
        split_ifs with h
        · exact hw0 u h
        · exact le_rfl)
      ?_ ?_
    · trans ∑ u ∈ s ∩ t, w u
      · rw [← Finset.sum_subset (Finset.inter_subset_right (s₁ := s) (s₂ := t))
          (fun u _ hu => by simp only [w', hu, ↓reduceIte])]
        refine Finset.sum_congr rfl fun u hu => by simp only [w', hu, ↓reduceIte]
      · exact hw1
    · trans ∑ u ∈ s ∩ t, w u • u
      · rw [← Finset.sum_subset (Finset.inter_subset_right (s₁ := s) (s₂ := t))
          (fun u _ hu => by simp only [w', hu, ↓reduceIte, zero_smul])]
        refine Finset.sum_congr rfl fun u hu => by simp only [w', hu, ↓reduceIte]
      · simpa [Finset.centerMass, hw1] using hwx
  rw [hws v, hwt v]

/-- Global barycentric coordinate of `x ∈ K.space` at `v`. -/
private noncomputable def bary {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc d))
    (x : K.space) (v : Euc d) : ℝ :=
  let s := Classical.choose (K.mem_space_iff.mp x.2)
  let h := Classical.choose_spec (K.mem_space_iff.mp x.2)
  faceBary s (K.indep h.1) ⟨x.1, h.2⟩ v

private lemma bary_eq_faceBary {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc d))
    {s : Finset (Euc d)} (hs : s ∈ K.faces) (x : K.space)
    (hx : x.1 ∈ convexHull ℝ (s : Set (Euc d))) (v : Euc d) :
    bary K x v = faceBary s (K.indep hs) ⟨x.1, hx⟩ v := by
  unfold bary
  set t := Classical.choose (K.mem_space_iff.mp x.2)
  set ht := Classical.choose_spec (K.mem_space_iff.mp x.2)
  exact faceBary_agree K ht.1 hs ht.2 hx v

private lemma bary_nonneg {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc d))
    (x : K.space) (v : Euc d) : 0 ≤ bary K x v := by
  rcases K.mem_space_iff.mp x.2 with ⟨s, hs, hx⟩
  rw [bary_eq_faceBary K hs x hx v]
  exact faceBary_nonneg s (K.indep hs) ⟨x.1, hx⟩ v

private lemma continuous_bary {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc d))
    (hfin : K.faces.Finite) (v : Euc d) : Continuous (fun x : K.space => bary K x v) := by
  refine continuous_of_continuousOn_finset_biUnion hfin.toFinset
    (fun s => {x : K.space | x.1 ∈ convexHull ℝ (s : Set (Euc d))}) (fun x => bary K x v) ?_ ?_ ?_
  · intro x
    rcases K.mem_space_iff.mp x.2 with ⟨s, hs, hx⟩
    exact ⟨s, hfin.mem_toFinset.mpr hs, hx⟩
  · intro s _
    exact ((s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed).preimage continuous_subtype_val
  · intro s hs
    have hsmem : s ∈ K.faces := hfin.mem_toFinset.mp hs
    rw [continuousOn_iff_continuous_domRestrict]
    let g : {x : K.space | x.1 ∈ convexHull ℝ (s : Set (Euc d))} →
        convexHull ℝ (s : Set (Euc d)) := fun x => ⟨x.1.1, x.2⟩
    have hg : Continuous g := Continuous.subtype_mk
      (continuous_subtype_val.comp continuous_subtype_val) _
    have hfun : Set.domRestrict {x : K.space | x.1 ∈ convexHull ℝ (s : Set (Euc d))}
        (fun x => bary K x v) = (fun y => faceBary s (K.indep hsmem) y v) ∘ g := by
      ext ⟨x, hx⟩
      exact bary_eq_faceBary K hsmem x hx v
    rw [hfun]
    exact (continuous_faceBary s (K.indep hsmem) v).comp hg

/-- The unique minimal face (carrier) of `x ∈ K.space`, consisting of vertices with positive
barycentric coordinate. -/
private noncomputable def carrier {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc d))
    (x : K.space) : Finset (Euc d) :=
  (Classical.choose (K.mem_space_iff.mp x.2)).filter (fun v => 0 < bary K x v)

private lemma mem_carrier_iff {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc d))
    (x : K.space) (v : Euc d) : v ∈ carrier K x ↔ 0 < bary K x v := by
  unfold carrier
  set s := Classical.choose (K.mem_space_iff.mp x.2)
  set hs := Classical.choose_spec (K.mem_space_iff.mp x.2)
  simp only [Finset.mem_filter, and_iff_right_iff_imp]
  intro hpos
  by_contra hnot
  have h0 : bary K x v = 0 := by
    rw [bary_eq_faceBary K hs.1 x hs.2 v]
    change faceBary s (K.indep hs.1) ⟨x.1, hs.2⟩ v = 0
    simp [faceBary, hnot]
  linarith

private lemma carrier_mem_faces {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc d))
    (x : K.space) : carrier K x ∈ K.faces := by
  set s := Classical.choose (K.mem_space_iff.mp x.2)
  set hs := Classical.choose_spec (K.mem_space_iff.mp x.2)
  have hsub : carrier K x ⊆ s := Finset.filter_subset _ _
  have hne : (carrier K x).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsum : ∑ v ∈ s, bary K x v = 1 := by
      have := faceBary_sum s (K.indep hs.1) ⟨x.1, hs.2⟩
      simpa [bary_eq_faceBary K hs.1 x hs.2] using this
    have hzero : ∑ v ∈ s, bary K x v = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      have hle : bary K x v ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have : v ∈ carrier K x := (mem_carrier_iff K x v).mpr hpos
        rw [hemp] at this; exact Finset.notMem_empty v this
      exact le_antisymm hle (bary_nonneg K x v)
    linarith
  exact K.down_closed hs.1 hsub hne

private lemma mem_convexHull_carrier {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc d))
    (x : K.space) : x.1 ∈ convexHull ℝ ((carrier K x : Finset (Euc d)) : Set (Euc d)) := by
  set s := Classical.choose (K.mem_space_iff.mp x.2)
  set hs := Classical.choose_spec (K.mem_space_iff.mp x.2)
  have hsum : ∑ v ∈ carrier K x, bary K x v = 1 := by
    have h1 : ∑ v ∈ s, bary K x v = 1 := by
      have := faceBary_sum s (K.indep hs.1) ⟨x.1, hs.2⟩
      simpa [bary_eq_faceBary K hs.1 x hs.2] using this
    rw [← h1]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnot => ?_
    have hle : bary K x v ≤ 0 := by
      by_contra hpos; push Not at hpos
      exact hnot ((mem_carrier_iff K x v).mpr hpos)
    exact le_antisymm hle (bary_nonneg K x v)
  have hcomb : ∑ v ∈ carrier K x, bary K x v • v = x.1 := by
    have h1 : ∑ v ∈ s, bary K x v • v = x.1 := by
      have := faceBary_comb s (K.indep hs.1) ⟨x.1, hs.2⟩
      simpa [bary_eq_faceBary K hs.1 x hs.2] using this
    rw [← h1]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnot => ?_
    have hle : bary K x v ≤ 0 := by
      by_contra hpos; push Not at hpos
      exact hnot ((mem_carrier_iff K x v).mpr hpos)
    rw [le_antisymm hle (bary_nonneg K x v), zero_smul]
  have hcm : (carrier K x).centerMass (fun v => bary K x v) id = x.1 := by
    simp [Finset.centerMass, hsum, hcomb]
  rw [← hcm]
  exact Finset.centerMass_mem_convexHull (carrier K x) (fun v _ => bary_nonneg K x v)
    (by rw [hsum]; exact zero_lt_one) (fun v hv => hv)

private lemma carrier_subset_of_mem_convexHull {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc d))
    {t : Finset (Euc d)} (ht : t ∈ K.faces) (x : K.space)
    (hx : x.1 ∈ convexHull ℝ (t : Set (Euc d))) : carrier K x ⊆ t := by
  intro v hv
  have hpos : 0 < bary K x v := (mem_carrier_iff K x v).mp hv
  by_contra hnot
  rw [bary_eq_faceBary K ht x hx v] at hpos
  simp [faceBary, hnot] at hpos

/-- Barycenter of a nonempty face `F`. -/
private noncomputable def barycenter {d : ℕ} (F : Finset (Euc d)) : Euc d :=
  (F.card : ℝ)⁻¹ • ∑ v ∈ F, v

private lemma barycenter_mem_convexHull {d : ℕ} {F : Finset (Euc d)} (hF : F.Nonempty) :
    barycenter F ∈ convexHull ℝ (F : Set (Euc d)) := by
  have hcard : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hF)
  have hcm : F.centerMass (fun _ => (F.card : ℝ)⁻¹) id = barycenter F := by
    have hsum : ∑ _ ∈ F, (F.card : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hcard)]
    simp [Finset.centerMass, hsum, barycenter, Finset.smul_sum]
  rw [← hcm]
  exact Finset.centerMass_mem_convexHull F (fun _ _ => inv_nonneg.mpr (le_of_lt hcard))
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hcard)]; exact zero_lt_one)
    (fun _ hv => hv)

private lemma bary_barycenter {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc d))
    {F : Finset (Euc d)} (hF : F ∈ K.faces) (v : Euc d) :
    bary K ⟨barycenter F, K.convexHull_subset_space hF
      (barycenter_mem_convexHull (K.nonempty_of_mem_faces hF))⟩ v =
    if v ∈ F then (F.card : ℝ)⁻¹ else 0 := by
  have hne := K.nonempty_of_mem_faces hF
  have hcard : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hmem := barycenter_mem_convexHull hne
  rw [bary_eq_faceBary K hF _ hmem v]
  refine faceBary_eq_of_weights F (K.indep hF) ⟨barycenter F, hmem⟩
    (fun u => if u ∈ F then (F.card : ℝ)⁻¹ else 0)
    (fun u hu => by simp [hu])
    (fun u hu => by simp [hu, inv_nonneg.mpr (le_of_lt hcard)])
    ?_ ?_ v
  · trans ∑ _ ∈ F, (F.card : ℝ)⁻¹
    · refine Finset.sum_congr rfl fun u hu => by simp [hu]
    · rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hcard)]
  · trans ∑ u ∈ F, (F.card : ℝ)⁻¹ • u
    · refine Finset.sum_congr rfl fun u hu => by simp [hu]
    · rw [← Finset.smul_sum]; rfl

/-- Open star of a face `F` in `K.space`: points whose barycentric coordinates on `F` are all
strictly positive. -/
private def openStar {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc d))
    (F : Finset (Euc d)) : Set K.space :=
  {x | ∀ v ∈ F, 0 < bary K x v}

private lemma isOpen_openStar {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc d))
    (hfin : K.faces.Finite) (F : Finset (Euc d)) : IsOpen (openStar K F) := by
  have hEq : openStar K F = ⋂ v ∈ F, {x : K.space | 0 < bary K x v} := by
    ext x; simp [openStar]
  rw [hEq]
  exact F.finite_toSet.isOpen_biInter fun v _ =>
    isOpen_lt continuous_const (continuous_bary K hfin v)

private lemma barycenter_mem_openStar {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc d))
    {F : Finset (Euc d)} (hF : F ∈ K.faces) :
    (⟨barycenter F, K.convexHull_subset_space hF
      (barycenter_mem_convexHull (K.nonempty_of_mem_faces hF))⟩ : K.space) ∈ openStar K F := by
  intro v hv
  rw [bary_barycenter K hF v]
  simp only [hv, ↓reduceIte]
  exact inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr (K.nonempty_of_mem_faces hF)))

/-- Barycentric coordinates of a convex combination `(1 - t) • x + t • y` inside a common face. -/
private lemma bary_convex_comb {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc d))
    {s : Finset (Euc d)} (hs : s ∈ K.faces) (x y : K.space)
    (hx : x.1 ∈ convexHull ℝ (s : Set (Euc d))) (hy : y.1 ∈ convexHull ℝ (s : Set (Euc d)))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (v : Euc d) :
    bary K ⟨(1 - t) • x.1 + t • y.1, K.convexHull_subset_space hs
      ((convex_convexHull ℝ (s : Set (Euc d))) hx hy (by linarith) ht0 (by linarith))⟩ v =
    (1 - t) * bary K x v + t * bary K y v := by
  have hmem : (1 - t) • x.1 + t • y.1 ∈ convexHull ℝ (s : Set (Euc d)) :=
    (convex_convexHull ℝ (s : Set (Euc d))) hx hy (by linarith) ht0 (by linarith)
  rw [bary_eq_faceBary K hs _ hmem v]
  refine faceBary_eq_of_weights s (K.indep hs) ⟨_, hmem⟩
    (fun u => (1 - t) * bary K x u + t * bary K y u)
    (fun u hu => by
      rw [bary_eq_faceBary K hs x hx u, bary_eq_faceBary K hs y hy u]
      simp [faceBary, hu])
    (fun u _ => add_nonneg (mul_nonneg (by linarith) (bary_nonneg K x u))
      (mul_nonneg ht0 (bary_nonneg K y u)))
    ?_ ?_ v
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : ∑ u ∈ s, bary K x u = 1 := by
      have := faceBary_sum s (K.indep hs) ⟨x.1, hx⟩
      simpa [bary_eq_faceBary K hs x hx] using this
    have h2 : ∑ u ∈ s, bary K y u = 1 := by
      have := faceBary_sum s (K.indep hs) ⟨y.1, hy⟩
      simpa [bary_eq_faceBary K hs y hy] using this
    rw [h1, h2]; ring
  · have h1 : ∑ u ∈ s, bary K x u • u = x.1 := by
      have := faceBary_comb s (K.indep hs) ⟨x.1, hx⟩
      simpa [bary_eq_faceBary K hs x hx] using this
    have h2 : ∑ u ∈ s, bary K y u • u = y.1 := by
      have := faceBary_comb s (K.indep hs) ⟨y.1, hy⟩
      simpa [bary_eq_faceBary K hs y hy] using this
    simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, h1, h2]

private lemma bary_midpoint {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc d))
    {s : Finset (Euc d)} (hs : s ∈ K.faces) (x y : K.space)
    (hx : x.1 ∈ convexHull ℝ (s : Set (Euc d))) (hy : y.1 ∈ convexHull ℝ (s : Set (Euc d)))
    (v : Euc d) :
    bary K ⟨(1 / 2 : ℝ) • x.1 + (1 / 2 : ℝ) • y.1, K.convexHull_subset_space hs
      ((convex_convexHull ℝ (s : Set (Euc d))) hx hy (by norm_num) (by norm_num) (by norm_num))⟩
      v = (1 / 2 : ℝ) * bary K x v + (1 / 2 : ℝ) * bary K y v := by
  have hcb := bary_convex_comb K hs x y hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) v
  have hpt : (⟨(1 / 2 : ℝ) • x.1 + (1 / 2 : ℝ) • y.1, K.convexHull_subset_space hs
      ((convex_convexHull ℝ (s : Set (Euc d))) hx hy (by norm_num) (by norm_num) (by norm_num))⟩ :
      K.space) =
      ⟨(1 - (1 / 2 : ℝ)) • x.1 + (1 / 2 : ℝ) • y.1, K.convexHull_subset_space hs
      ((convex_convexHull ℝ (s : Set (Euc d))) hx hy
        (by norm_num) (by norm_num) (by norm_num))⟩ := by
    apply Subtype.ext; norm_num
  rw [hpt, hcb]; norm_num

private lemma contractibleSpace_openStar {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc d))
    {F : Finset (Euc d)} (hF : F ∈ K.faces) : ContractibleSpace (openStar K F) := by
  let b : K.space := ⟨barycenter F, K.convexHull_subset_space hF
    (barycenter_mem_convexHull (K.nonempty_of_mem_faces hF))⟩
  let bStar : openStar K F := ⟨b, barycenter_mem_openStar K hF⟩
  have hmem : ∀ (t : unitInterval) (x : openStar K F),
      ((1 - (t : ℝ)) • x.1.1 + (t : ℝ) • b.1) ∈ K.space := by
    intro t x
    have hFsub : F ⊆ carrier K x.1 := fun v hv => (mem_carrier_iff K x.1 v).mpr (x.2 v hv)
    have hbmem : b.1 ∈ convexHull ℝ ((carrier K x.1 : Finset (Euc d)) : Set (Euc d)) :=
      convexHull_mono (by exact_mod_cast hFsub)
        (barycenter_mem_convexHull (K.nonempty_of_mem_faces hF))
    exact K.convexHull_subset_space (carrier_mem_faces K x.1)
      ((convex_convexHull ℝ _) (mem_convexHull_carrier K x.1) hbmem
        (by linarith [t.2.2]) t.2.1 (by ring))
  have hstar : ∀ (t : unitInterval) (x : openStar K F),
      (⟨(1 - (t : ℝ)) • x.1.1 + (t : ℝ) • b.1, hmem t x⟩ : K.space) ∈ openStar K F := by
    intro t x v hv
    have hFsub : F ⊆ carrier K x.1 := fun u hu => (mem_carrier_iff K x.1 u).mpr (x.2 u hu)
    have hbmem : b.1 ∈ convexHull ℝ ((carrier K x.1 : Finset (Euc d)) : Set (Euc d)) :=
      convexHull_mono (by exact_mod_cast hFsub)
        (barycenter_mem_convexHull (K.nonempty_of_mem_faces hF))
    rw [bary_convex_comb K (carrier_mem_faces K x.1) x.1 b
      (mem_convexHull_carrier K x.1) hbmem t.2.1 t.2.2 v]
    have hxpos : 0 < bary K x.1 v := x.2 v hv
    have hbpos : 0 < bary K b v := barycenter_mem_openStar K hF v hv
    by_cases ht : (t : ℝ) = 0
    · rw [ht]; linarith
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
      have h1 : 0 ≤ (1 - (t : ℝ)) * bary K x.1 v :=
        mul_nonneg (by linarith [t.2.2]) (le_of_lt hxpos)
      have h2 : 0 < (t : ℝ) * bary K b v := mul_pos htpos hbpos
      linarith
  exact ContractibleSpace.mk ⟨{
    toFun := ContinuousMap.const _ ()
    invFun := ContinuousMap.const _ bStar
    left_inv := Nonempty.intro
      { toFun := fun p => ⟨⟨(1 - (p.1 : ℝ)) • b.1 + (p.1 : ℝ) • p.2.1.1, by
            have := hmem ⟨1 - (p.1 : ℝ), by linarith [p.1.2.2], by linarith [p.1.2.1]⟩ p.2
            simpa [sub_sub_cancel, add_comm] using this⟩, by
            have := hstar ⟨1 - (p.1 : ℝ), by linarith [p.1.2.2], by linarith [p.1.2.1]⟩ p.2
            simpa [sub_sub_cancel, add_comm] using this⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
          exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            continuous_const).add
            ((continuous_subtype_val.comp continuous_fst).smul
              (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
        map_zero_left := fun x => by apply Subtype.ext; apply Subtype.ext; simp [bStar]
        map_one_left := fun x => by apply Subtype.ext; apply Subtype.ext; simp }
    right_inv := Nonempty.intro (ContinuousMap.Homotopy.refl _)
  }⟩

/-- Closed star subcomplex of a face `F` in `K`: faces `G ∈ K.faces` with `G ∪ F ∈ K.faces`. -/
private def closedStarComplex {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc d))
    (F : Finset (Euc d)) : Geometry.SimplicialComplex ℝ (Euc d) where
  faces := {G ∈ K.faces | G ∪ F ∈ K.faces}
  isRelLowerSet_faces := by
    intro G hG
    refine ⟨K.nonempty_of_mem_faces hG.1, fun {H} hsub hne => ?_⟩
    exact ⟨K.down_closed hG.1 hsub hne,
      K.down_closed hG.2 (Finset.union_subset_union_left hsub) (hne.mono Finset.subset_union_left)⟩
  indep hG := K.indep hG.1
  inter_subset_convexHull hG hH := K.inter_subset_convexHull hG.1 hH.1

/-- Boundary of the closed star of `F`: faces `G` of the closed star not containing `F`. -/
private def boundaryStarComplex {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc d))
    (F : Finset (Euc d)) : Geometry.SimplicialComplex ℝ (Euc d) where
  faces := {G ∈ K.faces | G ∪ F ∈ K.faces ∧ ¬ F ⊆ G}
  isRelLowerSet_faces := by
    intro G hG
    refine ⟨K.nonempty_of_mem_faces hG.1, fun {H} hsub hne => ?_⟩
    exact ⟨K.down_closed hG.1 hsub hne,
      K.down_closed hG.2.1 (Finset.union_subset_union_left hsub)
        (hne.mono Finset.subset_union_left),
      fun hFG => hG.2.2 (hFG.trans hsub)⟩
  indep hG := K.indep hG.1
  inter_subset_convexHull hG hH := K.inter_subset_convexHull hG.1 hH.1

private lemma contractibleSpace_closedStarComplex {d : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Euc d)) {F : Finset (Euc d)} (hF : F ∈ K.faces) :
    ContractibleSpace (closedStarComplex K F).space := by
  have hFst : F ∈ (closedStarComplex K F).faces := ⟨hF, by simpa using hF⟩
  let b : (closedStarComplex K F).space :=
    ⟨barycenter F, (closedStarComplex K F).convexHull_subset_space hFst
      (barycenter_mem_convexHull (K.nonempty_of_mem_faces hF))⟩
  have hmem : ∀ (t : unitInterval) (x : (closedStarComplex K F).space),
      ((1 - (t : ℝ)) • b.1 + (t : ℝ) • x.1) ∈ (closedStarComplex K F).space := by
    intro t x
    rcases (closedStarComplex K F).mem_space_iff.mp x.2 with ⟨G, hG, hxG⟩
    have hGF : G ∪ F ∈ (closedStarComplex K F).faces :=
      ⟨hG.2, by simpa [Finset.union_assoc, Finset.union_idempotent] using hG.2⟩
    have hxGF : x.1 ∈ convexHull ℝ ((G ∪ F : Finset (Euc d)) : Set (Euc d)) :=
      convexHull_mono (by exact_mod_cast Finset.subset_union_left) hxG
    have hbGF : b.1 ∈ convexHull ℝ ((G ∪ F : Finset (Euc d)) : Set (Euc d)) :=
      convexHull_mono (by exact_mod_cast Finset.subset_union_right)
        (barycenter_mem_convexHull (K.nonempty_of_mem_faces hF))
    exact (closedStarComplex K F).convexHull_subset_space hGF
      ((convex_convexHull ℝ _) hbGF hxGF (by linarith [t.2.2]) t.2.1 (by ring))
  exact ContractibleSpace.mk ⟨{
    toFun := ContinuousMap.const _ ()
    invFun := ContinuousMap.const _ b
    left_inv := Nonempty.intro
      { toFun := fun p => ⟨(1 - (p.1 : ℝ)) • b.1 + (p.1 : ℝ) • p.2.1, hmem p.1 p.2⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            continuous_const).add
            ((continuous_subtype_val.comp continuous_fst).smul
              (continuous_subtype_val.comp continuous_snd))
        map_zero_left := fun x => by apply Subtype.ext; simp
        map_one_left := fun x => by apply Subtype.ext; simp }
    right_inv := Nonempty.intro (ContinuousMap.Homotopy.refl _)
  }⟩

/-- Minimum scaled barycentric weight on `F`: `m_F(x) = min_{v ∈ F} |F| * bary K x v`. -/
private noncomputable def minWeight {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc d))
    {F : Finset (Euc d)} (hF : F ∈ K.faces) (x : K.space) : ℝ :=
  F.inf' (K.nonempty_of_mem_faces hF) (fun v => (F.card : ℝ) * bary K x v)

private lemma continuous_minWeight {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc d))
    (hfin : K.faces.Finite) {F : Finset (Euc d)} (hF : F ∈ K.faces) :
    Continuous (minWeight K hF) := by
  unfold minWeight
  have haux : ∀ (S : Finset (Euc d)) (hS : S.Nonempty) (c : ℝ),
      Continuous (fun x : K.space => S.inf' hS (fun v => c * bary K x v)) := by
    intro S hS c
    induction hS using Finset.Nonempty.cons_induction with
    | singleton a =>
      simp only [Finset.inf'_singleton]
      exact continuous_const.mul (continuous_bary K hfin a)
    | cons a s ha hs ih =>
      have hEq : (fun x : K.space => (Finset.cons a s ha).inf' (Finset.cons_nonempty ha)
          (fun v => c * bary K x v)) =
          (fun x : K.space => min (c * bary K x a) (s.inf' hs (fun v => c * bary K x v))) := by
        ext x
        exact Finset.inf'_cons hs (fun v => c * bary K x v)
      rw [hEq]
      exact (continuous_const.mul (continuous_bary K hfin a)).min ih
  exact haux F (K.nonempty_of_mem_faces hF) (F.card : ℝ)

private lemma minWeight_lt_one {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc d))
    {F : Finset (Euc d)} (hF : F ∈ K.faces) (x : K.space) (hne : x.1 ≠ barycenter F) :
    minWeight K hF x < 1 := by
  have hFne := K.nonempty_of_mem_faces hF
  have hcard : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hFne)
  by_contra hge
  push Not at hge
  have hle : ∀ v ∈ F, (F.card : ℝ)⁻¹ ≤ bary K x v := fun v hv => by
    have h1 : 1 ≤ (F.card : ℝ) * bary K x v := hge.trans (Finset.inf'_le _ hv)
    exact (inv_le_iff_one_le_mul₀' hcard).mpr h1
  rcases K.mem_space_iff.mp x.2 with ⟨s, hs, hxs⟩
  have hFsub : F ⊆ s := by
    intro v hv
    have hpos : 0 < bary K x v := lt_of_lt_of_le (inv_pos.mpr hcard) (hle v hv)
    exact carrier_subset_of_mem_convexHull K hs x hxs ((mem_carrier_iff K x v).mpr hpos)
  have hsum_s : ∑ v ∈ s, bary K x v = 1 := by
    have := faceBary_sum s (K.indep hs) ⟨x.1, hxs⟩
    simpa [bary_eq_faceBary K hs x hxs] using this
  have hsum_F : ∑ v ∈ F, bary K x v ≥ 1 := by
    calc ∑ v ∈ F, bary K x v ≥ ∑ _ ∈ F, (F.card : ℝ)⁻¹ := Finset.sum_le_sum hle
      _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hcard)]
  have hsum_F_le : ∑ v ∈ F, bary K x v ≤ ∑ v ∈ s, bary K x v :=
    Finset.sum_le_sum_of_subset_of_nonneg hFsub (fun v _ _ => bary_nonneg K x v)
  have hsum_eq : ∑ v ∈ F, bary K x v = 1 := le_antisymm (hsum_F_le.trans hsum_s.le) hsum_F
  have hzero_out : ∀ v ∈ s, v ∉ F → bary K x v = 0 := by
    have hdiff : ∑ v ∈ s \ F, bary K x v = 0 := by
      have := Finset.sum_sdiff hFsub (f := fun v => bary K x v)
      linarith
    intro v hv hnot
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => bary_nonneg K x u)).mp hdiff v
      (Finset.mem_sdiff.mpr ⟨hv, hnot⟩)
  have heq_in : ∀ v ∈ F, bary K x v = (F.card : ℝ)⁻¹ := by
    have hdiff : ∑ v ∈ F, (bary K x v - (F.card : ℝ)⁻¹) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ (ne_of_gt hcard), sub_self]
    intro v hv
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun u hu => sub_nonneg.mpr (hle u hu))).mp hdiff v hv
    linarith
  have hxcomb : ∑ v ∈ s, bary K x v • v = x.1 := by
    have := faceBary_comb s (K.indep hs) ⟨x.1, hxs⟩
    simpa [bary_eq_faceBary K hs x hxs] using this
  apply hne
  rw [← hxcomb, ← Finset.sum_subset hFsub (fun v hv hnot => by rw [hzero_out v hv hnot, zero_smul])]
  rw [Finset.sum_congr rfl (fun v hv => by rw [heq_in v hv]), ← Finset.smul_sum]
  rfl

/-- Properties of the radial projection `r_F(x) = (1 - m_F(x))⁻¹ • (x - m_F(x) • b_F)`:
it lies in `convexHull ℝ (carrier K x)` and in `(boundaryStarComplex K F).space`, with explicit
barycentric coordinates. -/
private lemma radialProj_props {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc d))
    {F : Finset (Euc d)} (hF : F ∈ K.faces) (x : K.space) (hx : x ∈ openStar K F)
    (hne : x.1 ≠ barycenter F) :
    let m := minWeight K hF x
    let p := (1 - m)⁻¹ • (x.1 - m • barycenter F)
    p ∈ convexHull ℝ ((carrier K x : Finset (Euc d)) : Set (Euc d)) ∧
    p ∈ (boundaryStarComplex K F).space ∧
    ∀ v : Euc d, bary K ⟨p, K.convexHull_subset_space (carrier_mem_faces K x)
        (by
          have hm_lt := minWeight_lt_one K hF x hne
          have h1m : 0 < 1 - m := sub_pos.mpr hm_lt
          have hFne := K.nonempty_of_mem_faces hF
          have hcard : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hFne)
          let s := carrier K x
          have hs := carrier_mem_faces K x
          have hFsub : F ⊆ s := fun u hu => (mem_carrier_iff K x u).mpr (hx u hu)
          let w : Euc d → ℝ := fun u =>
            (1 - m)⁻¹ * (bary K x u - m * (if u ∈ F then (F.card : ℝ)⁻¹ else 0))
          have hw0 : ∀ u ∈ s, 0 ≤ w u := fun u _ => by
            refine mul_nonneg (inv_nonneg.mpr (le_of_lt h1m)) ?_
            split_ifs with huF
            · have hle : m ≤ (F.card : ℝ) * bary K x u := Finset.inf'_le _ huF
              have : m * (F.card : ℝ)⁻¹ ≤ bary K x u := (mul_inv_le_iff₀ hcard).mpr (by linarith)
              linarith
            · simp [bary_nonneg K x u]
          have hsum_s : ∑ u ∈ s, bary K x u = 1 := by
            have := faceBary_sum s (K.indep hs) ⟨x.1, mem_convexHull_carrier K x⟩
            simpa [bary_eq_faceBary K hs x (mem_convexHull_carrier K x)] using this
          have hcomb_s : ∑ u ∈ s, bary K x u • u = x.1 := by
            have := faceBary_comb s (K.indep hs) ⟨x.1, mem_convexHull_carrier K x⟩
            simpa [bary_eq_faceBary K hs x (mem_convexHull_carrier K x)] using this
          have hw1 : ∑ u ∈ s, w u = 1 := by
            simp only [w, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_s]
            have hFsum : ∑ u ∈ s, (if u ∈ F then (F.card : ℝ)⁻¹ else 0) = 1 := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hFsub,
                Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hcard)]
            rw [hFsum, mul_one, inv_mul_cancel₀ (ne_of_gt h1m)]
          have hcomb : ∑ u ∈ s, w u • u = p := by
            have hFcomb : ∑ u ∈ s, (if u ∈ F then (F.card : ℝ)⁻¹ else 0) • u = barycenter F := by
              have hstep : ∑ u ∈ s, (if u ∈ F then (F.card : ℝ)⁻¹ else 0) • u =
                  ∑ u ∈ F, (F.card : ℝ)⁻¹ • u := by
                rw [← Finset.sum_subset hFsub]
                · refine Finset.sum_congr rfl fun u hu => by simp [hu]
                · intro u _ hu; simp [hu]
              rw [hstep, ← Finset.smul_sum]; rfl
            simp only [w, mul_smul, sub_smul, ← Finset.smul_sum, Finset.sum_sub_distrib, hcomb_s,
              hFcomb, p]
          have hcm : s.centerMass w id = p := by simp [Finset.centerMass, hw1, hcomb]
          exact hcm ▸ Finset.centerMass_mem_convexHull s hw0 (by rw [hw1]; exact zero_lt_one)
            (fun _ hu => hu))⟩ v =
      (1 - m)⁻¹ * (bary K x v - m * (if v ∈ F then (F.card : ℝ)⁻¹ else 0)) := by
  intro m p
  have hm_lt := minWeight_lt_one K hF x hne
  have h1m : 0 < 1 - m := sub_pos.mpr hm_lt
  have hFne := K.nonempty_of_mem_faces hF
  have hcard : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hFne)
  let s := carrier K x
  have hs := carrier_mem_faces K x
  have hFsub : F ⊆ s := fun u hu => (mem_carrier_iff K x u).mpr (hx u hu)
  let w : Euc d → ℝ := fun u =>
    (1 - m)⁻¹ * (bary K x u - m * (if u ∈ F then (F.card : ℝ)⁻¹ else 0))
  have hw_out : ∀ u, u ∉ s → w u = 0 := fun u hu => by
    have huF : u ∉ F := fun h => hu (hFsub h)
    have hbu : bary K x u = 0 := by
      have hle : bary K x u ≤ 0 := by
        by_contra hpos; push Not at hpos
        exact hu ((mem_carrier_iff K x u).mpr hpos)
      exact le_antisymm hle (bary_nonneg K x u)
    simp [w, huF, hbu]
  have hw0 : ∀ u ∈ s, 0 ≤ w u := fun u _ => by
    refine mul_nonneg (inv_nonneg.mpr (le_of_lt h1m)) ?_
    split_ifs with huF
    · have hle : m ≤ (F.card : ℝ) * bary K x u := Finset.inf'_le _ huF
      have : m * (F.card : ℝ)⁻¹ ≤ bary K x u := (mul_inv_le_iff₀ hcard).mpr (by linarith)
      linarith
    · simp [bary_nonneg K x u]
  have hsum_s : ∑ u ∈ s, bary K x u = 1 := by
    have := faceBary_sum s (K.indep hs) ⟨x.1, mem_convexHull_carrier K x⟩
    simpa [bary_eq_faceBary K hs x (mem_convexHull_carrier K x)] using this
  have hcomb_s : ∑ u ∈ s, bary K x u • u = x.1 := by
    have := faceBary_comb s (K.indep hs) ⟨x.1, mem_convexHull_carrier K x⟩
    simpa [bary_eq_faceBary K hs x (mem_convexHull_carrier K x)] using this
  have hw1 : ∑ u ∈ s, w u = 1 := by
    simp only [w, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_s]
    have hFsum : ∑ u ∈ s, (if u ∈ F then (F.card : ℝ)⁻¹ else 0) = 1 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hFsub,
        Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hcard)]
    rw [hFsum, mul_one, inv_mul_cancel₀ (ne_of_gt h1m)]
  have hcomb : ∑ u ∈ s, w u • u = p := by
    have hFcomb : ∑ u ∈ s, (if u ∈ F then (F.card : ℝ)⁻¹ else 0) • u = barycenter F := by
      have hstep : ∑ u ∈ s, (if u ∈ F then (F.card : ℝ)⁻¹ else 0) • u =
          ∑ u ∈ F, (F.card : ℝ)⁻¹ • u := by
        rw [← Finset.sum_subset hFsub]
        · refine Finset.sum_congr rfl fun u hu => by simp [hu]
        · intro u _ hu; simp [hu]
      rw [hstep, ← Finset.smul_sum]; rfl
    simp only [w, mul_smul, sub_smul, ← Finset.smul_sum, Finset.sum_sub_distrib, hcomb_s,
      hFcomb, p]
  have hp_s : p ∈ convexHull ℝ ((s : Finset (Euc d)) : Set (Euc d)) := by
    have hcm : s.centerMass w id = p := by simp [Finset.centerMass, hw1, hcomb]
    exact hcm ▸ Finset.centerMass_mem_convexHull s hw0 (by rw [hw1]; exact zero_lt_one)
      (fun _ hu => hu)
  refine ⟨hp_s, ?_, ?_⟩
  · obtain ⟨v0, hv0F, hv0eq⟩ := Finset.exists_mem_eq_inf' hFne
      (fun v => (F.card : ℝ) * bary K x v)
    let G := s.erase v0
    have hGF_sub : G ∪ F = s := by
      ext u; simp only [G, Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (⟨_, hu⟩ | hu)
        · exact hu
        · exact hFsub hu
      · intro hu
        by_cases huv : u = v0
        · right; rwa [huv]
        · left; exact ⟨huv, hu⟩
    have hw_v0 : w v0 = 0 := by
      simp only [w, hv0F, ↓reduceIte]
      have : m = (F.card : ℝ) * bary K x v0 := hv0eq
      rw [this, mul_comm (F.card : ℝ), mul_assoc, mul_inv_cancel₀ (ne_of_gt hcard), mul_one,
        sub_self, mul_zero]
    have hGne : G.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : ∑ u ∈ s, w u = 0 := by
        rw [← Finset.insert_erase (hFsub hv0F), Finset.sum_insert (Finset.notMem_erase v0 s),
          hw_v0, zero_add]
        change ∑ u ∈ G, w u = 0
        rw [hemp, Finset.sum_empty]
      linarith
    have hGmem : G ∈ (boundaryStarComplex K F).faces :=
      ⟨K.down_closed hs (Finset.erase_subset v0 s) hGne,
       by rw [hGF_sub]; exact hs,
       fun hsub => (Finset.notMem_erase v0 s) (hsub hv0F)⟩
    have hw_sum_G : ∑ u ∈ G, w u = 1 := by
      have := Finset.add_sum_erase s w (hFsub hv0F)
      rw [hw_v0, zero_add] at this
      exact this.trans hw1
    have hw_comb_G : ∑ u ∈ G, w u • u = p := by
      have := Finset.add_sum_erase s (fun u => w u • u) (hFsub hv0F)
      rw [hw_v0, zero_smul, zero_add] at this
      exact this.trans hcomb
    have hcm : G.centerMass w id = p := by simp [Finset.centerMass, hw_sum_G, hw_comb_G]
    exact (boundaryStarComplex K F).convexHull_subset_space hGmem
      (hcm ▸ Finset.centerMass_mem_convexHull G (fun u hu => hw0 u (Finset.erase_subset _ _ hu))
        (by rw [hw_sum_G]; exact zero_lt_one) (fun _ hu => hu))
  · intro v
    rw [bary_eq_faceBary K hs _ hp_s v]
    exact faceBary_eq_of_weights s (K.indep hs) ⟨p, hp_s⟩ w hw_out hw0 hw1 hcomb v

/-- Radial projection from `barycenter F` onto `(boundaryStarComplex K F).space` on
`openStar K F \ {barycenter F}`, yielding a homotopy equivalence. -/
private noncomputable def openStarComplBarycenterHomotopyEquiv {d : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Euc d)) (hfin : K.faces.Finite)
    {F : Finset (Euc d)} (hF : F ∈ K.faces) :
    ContinuousMap.HomotopyEquiv
      {x : K.space | x ∈ openStar K F ∧ x.1 ≠ barycenter F}
      (boundaryStarComplex K F).space := by
  have hFne := K.nonempty_of_mem_faces hF
  have hcard : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hFne)
  let b : Euc d := barycenter F
  let bK : K.space := ⟨b, K.convexHull_subset_space hF (barycenter_mem_convexHull hFne)⟩
  let projVec : K.space → Euc d := fun x =>
    (1 - minWeight K hF x)⁻¹ • (x.1 - minWeight K hF x • b)
  have hinv_mem : ∀ y : (boundaryStarComplex K F).space,
      ((1 / 2 : ℝ) • y.1 + (1 / 2 : ℝ) • b) ∈ K.space := by
    intro y
    rcases (boundaryStarComplex K F).mem_space_iff.mp y.2 with ⟨G, hG, hyG⟩
    have hyGF : y.1 ∈ convexHull ℝ ((G ∪ F : Finset (Euc d)) : Set (Euc d)) :=
      convexHull_mono (by exact_mod_cast Finset.subset_union_left) hyG
    have hbGF : b ∈ convexHull ℝ ((G ∪ F : Finset (Euc d)) : Set (Euc d)) :=
      convexHull_mono (by exact_mod_cast Finset.subset_union_right)
        (barycenter_mem_convexHull hFne)
    exact K.convexHull_subset_space hG.2.1
      ((convex_convexHull ℝ _) hyGF hbGF (by norm_num) (by norm_num) (by norm_num))
  have hinv_props : ∀ y : (boundaryStarComplex K F).space,
      (⟨(1 / 2 : ℝ) • y.1 + (1 / 2 : ℝ) • b, hinv_mem y⟩ : K.space) ∈ openStar K F ∧
      ((1 / 2 : ℝ) • y.1 + (1 / 2 : ℝ) • b) ≠ b := by
    intro y
    rcases (boundaryStarComplex K F).mem_space_iff.mp y.2 with ⟨G, hG, hyG⟩
    have hyK : y.1 ∈ K.space := K.convexHull_subset_space hG.1 hyG
    have hyGF : y.1 ∈ convexHull ℝ ((G ∪ F : Finset (Euc d)) : Set (Euc d)) :=
      convexHull_mono (by exact_mod_cast Finset.subset_union_left) hyG
    have hbGF : b ∈ convexHull ℝ ((G ∪ F : Finset (Euc d)) : Set (Euc d)) :=
      convexHull_mono (by exact_mod_cast Finset.subset_union_right)
        (barycenter_mem_convexHull hFne)
    have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    constructor
    · intro v hv
      rw [bary_midpoint K hG.2.1 ⟨y.1, hyK⟩ bK hyGF hbGF v, bary_barycenter K hF v]
      simp only [hv, ↓reduceIte]
      have hy0 : 0 ≤ bary K ⟨y.1, hyK⟩ v := bary_nonneg K _ v
      have hpos : 0 < (1 / 2 : ℝ) * (F.card : ℝ)⁻¹ := mul_pos (by norm_num) (inv_pos.mpr hcard)
      linarith
    · intro heq
      have hyb : y.1 = b := by
        have h1 : (1 / 2 : ℝ) • y.1 + (1 / 2 : ℝ) • b = (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • b := by
          rw [← add_smul]
          have hhalf1 : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
          rw [hhalf1, one_smul]
          exact heq
        have h2 : (1 / 2 : ℝ) • y.1 = (1 / 2 : ℝ) • b := add_right_cancel h1
        have h3 : (1 / 2 : ℝ) • (y.1 - b) = 0 := by rw [smul_sub, h2, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_left (by norm_num))
      have hnotF : ∃ v ∈ F, v ∉ G := by
        by_contra hall; push Not at hall; exact hG.2.2 hall
      rcases hnotF with ⟨v, hvF, hvG⟩
      have h0 : bary K ⟨y.1, hyK⟩ v = 0 := by
        rw [bary_eq_faceBary K hG.1 ⟨y.1, hyK⟩ hyG v]; simp [faceBary, hvG]
      have h1 : bary K ⟨y.1, hyK⟩ v = (F.card : ℝ)⁻¹ := by
        have : (⟨y.1, hyK⟩ : K.space) = bK := Subtype.ext hyb
        rw [this, bary_barycenter K hF v]
        simp only [hvF, ↓reduceIte]
      exact (ne_of_gt (inv_pos.mpr hcard)) (h1.symm.trans h0)
  let toF : C({x : K.space | x ∈ openStar K F ∧ x.1 ≠ b}, (boundaryStarComplex K F).space) :=
    { toFun := fun x => ⟨projVec x.1, (radialProj_props K hF x.1 x.2.1 x.2.2).2.1⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hm : Continuous (fun x : {x : K.space | x ∈ openStar K F ∧ x.1 ≠ b} =>
            minWeight K hF x.1) := (continuous_minWeight K hfin hF).comp continuous_subtype_val
        have hinv : Continuous (fun x : {x : K.space | x ∈ openStar K F ∧ x.1 ≠ b} =>
            (1 - minWeight K hF x.1)⁻¹) :=
          (continuous_const.sub hm).inv₀ fun x =>
            ne_of_gt (sub_pos.mpr (minWeight_lt_one K hF x.1 x.2.2))
        have hdiff : Continuous (fun x : {x : K.space | x ∈ openStar K F ∧ x.1 ≠ b} =>
            x.1.1 - minWeight K hF x.1 • b) :=
          (continuous_subtype_val.comp continuous_subtype_val).sub (hm.smul continuous_const)
        exact hinv.smul hdiff }
  let invF : C((boundaryStarComplex K F).space, {x : K.space | x ∈ openStar K F ∧ x.1 ≠ b}) :=
    { toFun := fun y => ⟨⟨(1 / 2 : ℝ) • y.1 + (1 / 2 : ℝ) • b, hinv_mem y⟩, hinv_props y⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact (Continuous.const_smul continuous_subtype_val (1 / 2 : ℝ)).add continuous_const }
  have hright : ∀ y : (boundaryStarComplex K F).space, toF (invF y) = y := by
    intro y
    rcases (boundaryStarComplex K F).mem_space_iff.mp y.2 with ⟨G, hG, hyG⟩
    have hyK : y.1 ∈ K.space := K.convexHull_subset_space hG.1 hyG
    have hyGF : y.1 ∈ convexHull ℝ ((G ∪ F : Finset (Euc d)) : Set (Euc d)) :=
      convexHull_mono (by exact_mod_cast Finset.subset_union_left) hyG
    have hbGF : b ∈ convexHull ℝ ((G ∪ F : Finset (Euc d)) : Set (Euc d)) :=
      convexHull_mono (by exact_mod_cast Finset.subset_union_right)
        (barycenter_mem_convexHull hFne)
    have hnotF : ∃ v ∈ F, v ∉ G := by
      by_contra hall; push Not at hall; exact hG.2.2 hall
    rcases hnotF with ⟨v0, hv0F, hv0G⟩
    have hm_half : minWeight K hF (invF y).1 = 1 / 2 := by
      apply le_antisymm
      · calc minWeight K hF (invF y).1 ≤ (F.card : ℝ) * bary K (invF y).1 v0 :=
            Finset.inf'_le _ hv0F
          _ = 1 / 2 := by
            change (F.card : ℝ) * bary K ⟨(1 / 2 : ℝ) • y.1 + (1 / 2 : ℝ) • b, _⟩ v0 = 1 / 2
            rw [bary_midpoint K hG.2.1 ⟨y.1, hyK⟩ bK hyGF hbGF v0,
              bary_eq_faceBary K hG.1 ⟨y.1, hyK⟩ hyG v0, bary_barycenter K hF v0]
            simp only [hv0F, ↓reduceIte, faceBary, hv0G, ↓reduceDIte, mul_zero, zero_add]
            field_simp [ne_of_gt hcard]
      · refine Finset.le_inf' hFne _ fun v hv => ?_
        change 1 / 2 ≤ (F.card : ℝ) * bary K ⟨(1 / 2 : ℝ) • y.1 + (1 / 2 : ℝ) • b, _⟩ v
        rw [bary_midpoint K hG.2.1 ⟨y.1, hyK⟩ bK hyGF hbGF v, bary_barycenter K hF v]
        simp only [hv, ↓reduceIte]
        have hy0 : 0 ≤ (1 / 2 : ℝ) * bary K ⟨y.1, hyK⟩ v :=
          mul_nonneg (by norm_num) (bary_nonneg K _ v)
        have hmul : (F.card : ℝ) * ((1 / 2 : ℝ) * (F.card : ℝ)⁻¹) = 1 / 2 := by
          field_simp [ne_of_gt hcard]
        nlinarith [hcard]
    apply Subtype.ext
    change (1 - minWeight K hF (invF y).1)⁻¹ •
      (((1 / 2 : ℝ) • y.1 + (1 / 2 : ℝ) • b) - minWeight K hF (invF y).1 • b) = y.1
    rw [hm_half]
    have h1 : ((1 / 2 : ℝ) • y.1 + (1 / 2 : ℝ) • b) - (1 / 2 : ℝ) • b = (1 / 2 : ℝ) • y.1 := by
      abel
    rw [h1, smul_smul]
    norm_num
  have hleft_mem : ∀ (t : unitInterval) (x : {x : K.space | x ∈ openStar K F ∧ x.1 ≠ b}),
      ((1 - (t : ℝ)) • (invF (toF x)).1.1 + (t : ℝ) • x.1.1) ∈ K.space := by
    intro t x
    have hs := carrier_mem_faces K x.1
    have hx_s := mem_convexHull_carrier K x.1
    have hFsub : F ⊆ carrier K x.1 := fun v hv => (mem_carrier_iff K x.1 v).mpr (x.2.1 v hv)
    have hb_s : b ∈ convexHull ℝ ((carrier K x.1 : Finset (Euc d)) : Set (Euc d)) :=
      convexHull_mono (by exact_mod_cast hFsub) (barycenter_mem_convexHull hFne)
    have hproj_s := (radialProj_props K hF x.1 x.2.1 x.2.2).1
    have hinv_s : (invF (toF x)).1.1 ∈
        convexHull ℝ ((carrier K x.1 : Finset (Euc d)) : Set (Euc d)) :=
      (convex_convexHull ℝ _) hproj_s hb_s (by norm_num) (by norm_num) (by norm_num)
    exact K.convexHull_subset_space hs
      ((convex_convexHull ℝ _) hinv_s hx_s (by linarith [t.2.2]) t.2.1 (by ring))
  have hleft_props : ∀ (t : unitInterval) (x : {x : K.space | x ∈ openStar K F ∧ x.1 ≠ b}),
      (⟨(1 - (t : ℝ)) • (invF (toF x)).1.1 + (t : ℝ) • x.1.1, hleft_mem t x⟩ : K.space) ∈
        openStar K F ∧
      ((1 - (t : ℝ)) • (invF (toF x)).1.1 + (t : ℝ) • x.1.1) ≠ b := by
    intro t x
    have hs := carrier_mem_faces K x.1
    have hx_s := mem_convexHull_carrier K x.1
    have hFsub : F ⊆ carrier K x.1 := fun v hv => (mem_carrier_iff K x.1 v).mpr (x.2.1 v hv)
    have hb_s : b ∈ convexHull ℝ ((carrier K x.1 : Finset (Euc d)) : Set (Euc d)) :=
      convexHull_mono (by exact_mod_cast hFsub) (barycenter_mem_convexHull hFne)
    have hrp := radialProj_props K hF x.1 x.2.1 x.2.2
    have hinv_s : (invF (toF x)).1.1 ∈
        convexHull ℝ ((carrier K x.1 : Finset (Euc d)) : Set (Euc d)) :=
      (convex_convexHull ℝ _) hrp.1 hb_s (by norm_num) (by norm_num) (by norm_num)
    constructor
    · intro v hv
      rw [bary_convex_comb K hs (invF (toF x)).1 x.1 hinv_s hx_s t.2.1 t.2.2 v]
      have h1pos : 0 < bary K (invF (toF x)).1 v := (invF (toF x)).2.1 v hv
      have h2pos : 0 < bary K x.1 v := x.2.1 v hv
      by_cases ht : (t : ℝ) = 0
      · rw [ht]; linarith
      · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
        have ha : 0 ≤ (1 - (t : ℝ)) * bary K (invF (toF x)).1 v :=
          mul_nonneg (by linarith [t.2.2]) (le_of_lt h1pos)
        have hb : 0 < (t : ℝ) * bary K x.1 v := mul_pos htpos h2pos
        linarith
    · intro heq
      obtain ⟨v0, hv0F, hv0eq⟩ := Finset.exists_mem_eq_inf' hFne
        (fun v => (F.card : ℝ) * bary K x.1 v)
      have hm_lt := minWeight_lt_one K hF x.1 x.2.2
      have hx_lt : bary K x.1 v0 < (F.card : ℝ)⁻¹ := by
        have h1 : bary K x.1 v0 * (F.card : ℝ) < 1 := by
          have : (F.card : ℝ) * bary K x.1 v0 < 1 := hv0eq ▸ hm_lt
          linarith
        rw [inv_eq_one_div]
        exact (lt_div_iff₀ hcard).mpr h1
      have hinv_eq : (1 - (t : ℝ)) * bary K (invF (toF x)).1 v0 + (t : ℝ) * bary K x.1 v0 =
          (F.card : ℝ)⁻¹ := by
        have hcb := bary_convex_comb K hs (invF (toF x)).1 x.1 hinv_s hx_s t.2.1 t.2.2 v0
        have hpt : (⟨(1 - (t : ℝ)) • (invF (toF x)).1.1 + (t : ℝ) • x.1.1,
            hleft_mem t x⟩ : K.space) = bK := Subtype.ext heq
        rw [hpt, bary_barycenter K hF v0] at hcb
        simp only [hv0F, ↓reduceIte] at hcb
        exact hcb.symm
      have hinv_lt : bary K (invF (toF x)).1 v0 < (F.card : ℝ)⁻¹ := by
        change bary K ⟨(1 / 2 : ℝ) • projVec x.1 + (1 / 2 : ℝ) • b, _⟩ v0 < (F.card : ℝ)⁻¹
        rw [bary_midpoint K hs ⟨projVec x.1, K.convexHull_subset_space hs hrp.1⟩ bK hrp.1 hb_s v0,
          hrp.2.2 v0, bary_barycenter K hF v0]
        simp only [hv0F, ↓reduceIte]
        have h0 : bary K x.1 v0 - minWeight K hF x.1 * (F.card : ℝ)⁻¹ = 0 := by
          have : minWeight K hF x.1 = (F.card : ℝ) * bary K x.1 v0 := hv0eq
          rw [this, mul_comm (F.card : ℝ), mul_assoc, mul_inv_cancel₀ (ne_of_gt hcard), mul_one,
            sub_self]
        rw [h0, mul_zero, mul_zero, zero_add]
        have hpos : 0 < (F.card : ℝ)⁻¹ := inv_pos.mpr hcard
        linarith
      have hstrict : (1 - (t : ℝ)) * bary K (invF (toF x)).1 v0 + (t : ℝ) * bary K x.1 v0 <
          (1 - (t : ℝ)) * (F.card : ℝ)⁻¹ + (t : ℝ) * (F.card : ℝ)⁻¹ := by
        rcases eq_or_lt_of_le t.2.1 with ht0 | htpos
        · rw [← ht0]; linarith
        · have h1 : (1 - (t : ℝ)) * bary K (invF (toF x)).1 v0 ≤
              (1 - (t : ℝ)) * (F.card : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (le_of_lt hinv_lt) (by linarith [t.2.2])
          have h2 : (t : ℝ) * bary K x.1 v0 < (t : ℝ) * (F.card : ℝ)⁻¹ :=
            mul_lt_mul_of_pos_left hx_lt htpos
          linarith
      linarith
  exact
    { toFun := toF
      invFun := invF
      left_inv := Nonempty.intro
        { toFun := fun p => ⟨⟨(1 - (p.1 : ℝ)) • (invF (toF p.2)).1.1 + (p.1 : ℝ) • p.2.1.1,
            hleft_mem p.1 p.2⟩, hleft_props p.1 p.2⟩
          continuous_toFun := by
            refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
            exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
              (continuous_subtype_val.comp (continuous_subtype_val.comp
                ((invF.comp toF).continuous.comp continuous_snd)))).add
              ((continuous_subtype_val.comp continuous_fst).smul
                (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
          map_zero_left := fun x => by apply Subtype.ext; apply Subtype.ext; simp
          map_one_left := fun x => by apply Subtype.ext; apply Subtype.ext; simp }
      right_inv := Nonempty.intro
        { toFun := fun p => p.2
          continuous_toFun := continuous_snd
          map_zero_left := fun y => (hright y).symm
          map_one_left := fun _ => rfl } }

/-- Subcomplex obtained by removing a maximal face `σ`. -/
private def eraseFacetComplex {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc d))
    (σ : Finset (Euc d)) (hmax : ∀ τ ∈ K.faces, σ ⊆ τ → τ = σ) :
    Geometry.SimplicialComplex ℝ (Euc d) where
  faces := K.faces \ {σ}
  isRelLowerSet_faces := by
    intro G hG
    refine ⟨K.nonempty_of_mem_faces hG.1, fun {H} hsub hne => ?_⟩
    refine ⟨K.down_closed hG.1 hsub hne, fun hHσ => ?_⟩
    exact hG.2 (hmax G hG.1 (hHσ ▸ hsub))
  indep hG := K.indep hG.1
  inter_subset_convexHull hG hH := K.inter_subset_convexHull hG.1 hH.1

/-- On a maximal face `σ`, `K.space \ {barycenter σ}` deformation retracts onto
`(eraseFacetComplex K σ hmax).space`. -/
private noncomputable def complBarycenterFacetHomotopyEquiv {d : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Euc d)) (hfin : K.faces.Finite)
    {σ : Finset (Euc d)} (hσ : σ ∈ K.faces) (hmax : ∀ τ ∈ K.faces, σ ⊆ τ → τ = σ) :
    ContinuousMap.HomotopyEquiv
      {x : K.space | x.1 ≠ barycenter σ}
      (eraseFacetComplex K σ hmax).space := by
  let K' := eraseFacetComplex K σ hmax
  let b : Euc d := barycenter σ
  have hσne := K.nonempty_of_mem_faces hσ
  have hsub_space : ∀ y : K'.space, y.1 ∈ K.space ∧ y.1 ≠ b := by
    intro y
    rcases K'.mem_space_iff.mp y.2 with ⟨τ, hτ, hyτ⟩
    refine ⟨K.convexHull_subset_space hτ.1 hyτ, fun hyb => ?_⟩
    have hcar_sub : carrier K ⟨y.1, K.convexHull_subset_space hτ.1 hyτ⟩ ⊆ τ :=
      carrier_subset_of_mem_convexHull K hτ.1 _ hyτ
    have hσ_sub : σ ⊆ carrier K ⟨y.1, K.convexHull_subset_space hτ.1 hyτ⟩ := by
      intro v hv
      rw [mem_carrier_iff]
      have hpt : (⟨y.1, K.convexHull_subset_space hτ.1 hyτ⟩ : K.space) =
          ⟨b, K.convexHull_subset_space hσ (barycenter_mem_convexHull hσne)⟩ := Subtype.ext hyb
      rw [hpt, bary_barycenter K hσ v]
      have hpos : (0 : ℝ) < (σ.card : ℝ)⁻¹ :=
        inv_pos.mpr (Nat.cast_pos (α := ℝ).mpr (Finset.card_pos.mpr hσne))
      simp [hv, hpos]
    exact hτ.2 (hmax τ hτ.1 (hσ_sub.trans hcar_sub))
  have hnotstar_min0 : ∀ x : K.space, x ∉ openStar K σ → minWeight K hσ x = 0 := by
    intro x hnot
    simp only [openStar, Set.mem_ofPred_eq, not_forall, not_lt] at hnot
    rcases hnot with ⟨v, hvσ, hle⟩
    have hv0 : bary K x v = 0 := le_antisymm hle (bary_nonneg K x v)
    apply le_antisymm
    · calc minWeight K hσ x ≤ (σ.card : ℝ) * bary K x v := Finset.inf'_le _ hvσ
        _ = 0 := by rw [hv0, mul_zero]
    · exact Finset.le_inf' hσne _ fun u _ =>
        mul_nonneg (Nat.cast_nonneg _) (bary_nonneg K x u)
  let rVec : K.space → Euc d := fun x =>
    (1 - minWeight K hσ x)⁻¹ • (x.1 - minWeight K hσ x • b)
  have hr_mem : ∀ x : K.space, x.1 ≠ b → rVec x ∈ K'.space := by
    intro x hne
    by_cases hst : x ∈ openStar K σ
    · have hbd := (radialProj_props K hσ x hst hne).2.1
      rcases (boundaryStarComplex K σ).mem_space_iff.mp hbd with ⟨G, hG, hxG⟩
      exact K'.convexHull_subset_space ⟨hG.1, fun hGσ => hG.2.2 (hGσ ▸ Finset.Subset.rfl)⟩ hxG
    · have hm0 := hnotstar_min0 x hst
      have hr_eq : rVec x = x.1 := by simp [rVec, hm0]
      rw [hr_eq]
      have hcar_ne : carrier K x ≠ σ := by
        intro heq
        apply hst
        intro v hv
        exact (mem_carrier_iff K x v).mp (heq.symm ▸ hv)
      exact K'.convexHull_subset_space ⟨carrier_mem_faces K x, hcar_ne⟩ (mem_convexHull_carrier K x)
  have hr_id : ∀ y : K'.space, rVec ⟨y.1, (hsub_space y).1⟩ = y.1 := by
    intro y
    have hnot : (⟨y.1, (hsub_space y).1⟩ : K.space) ∉ openStar K σ := by
      intro hst
      rcases K'.mem_space_iff.mp y.2 with ⟨τ, hτ, hyτ⟩
      have hcar := carrier_subset_of_mem_convexHull K hτ.1 ⟨y.1, (hsub_space y).1⟩ hyτ
      have hσsub : σ ⊆ carrier K ⟨y.1, (hsub_space y).1⟩ :=
        fun v hv => (mem_carrier_iff K _ v).mpr (hst v hv)
      exact hτ.2 (hmax τ hτ.1 (hσsub.trans hcar))
    simp [rVec, hnotstar_min0 _ hnot]
  let toF : C({x : K.space | x.1 ≠ b}, K'.space) :=
    { toFun := fun x => ⟨rVec x.1, hr_mem x.1 x.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hm : Continuous (fun x : {x : K.space | x.1 ≠ b} => minWeight K hσ x.1) :=
          (continuous_minWeight K hfin hσ).comp continuous_subtype_val
        have hinv : Continuous (fun x : {x : K.space | x.1 ≠ b} => (1 - minWeight K hσ x.1)⁻¹) :=
          (continuous_const.sub hm).inv₀ fun x =>
            ne_of_gt (sub_pos.mpr (minWeight_lt_one K hσ x.1 x.2))
        have hdiff : Continuous (fun x : {x : K.space | x.1 ≠ b} =>
            x.1.1 - minWeight K hσ x.1 • b) :=
          (continuous_subtype_val.comp continuous_subtype_val).sub (hm.smul continuous_const)
        exact hinv.smul hdiff }
  let invF : C(K'.space, {x : K.space | x.1 ≠ b}) :=
    { toFun := fun y => ⟨⟨y.1, (hsub_space y).1⟩, (hsub_space y).2⟩
      continuous_toFun := Continuous.subtype_mk
        (Continuous.subtype_mk continuous_subtype_val _) _ }
  have hleft_mem : ∀ (t : unitInterval) (x : {x : K.space | x.1 ≠ b}),
      ((1 - (t : ℝ)) • rVec x.1 + (t : ℝ) • x.1.1) ∈ K.space ∧
      ((1 - (t : ℝ)) • rVec x.1 + (t : ℝ) • x.1.1) ≠ b := by
    intro t x
    by_cases hst : x.1 ∈ openStar K σ
    · have hrp := radialProj_props K hσ x.1 hst x.2
      have hs := carrier_mem_faces K x.1
      have hx_s := mem_convexHull_carrier K x.1
      have hconv : ((1 - (t : ℝ)) • rVec x.1 + (t : ℝ) • x.1.1) ∈
          convexHull ℝ ((carrier K x.1 : Finset (Euc d)) : Set (Euc d)) :=
        (convex_convexHull ℝ _) hrp.1 hx_s (by linarith [t.2.2]) t.2.1 (by ring)
      refine ⟨K.convexHull_subset_space hs hconv, fun heq => ?_⟩
      obtain ⟨v0, hv0σ, hv0eq⟩ := Finset.exists_mem_eq_inf' hσne
        (fun v => (σ.card : ℝ) * bary K x.1 v)
      have hcard : (0 : ℝ) < (σ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hσne)
      have hm_lt := minWeight_lt_one K hσ x.1 x.2
      have hx_lt : bary K x.1 v0 < (σ.card : ℝ)⁻¹ := by
        have h1 : bary K x.1 v0 * (σ.card : ℝ) < 1 := by
          have : (σ.card : ℝ) * bary K x.1 v0 < 1 := hv0eq ▸ hm_lt
          linarith
        rw [inv_eq_one_div]; exact (lt_div_iff₀ hcard).mpr h1
      have hr0 : bary K ⟨rVec x.1, K.convexHull_subset_space hs hrp.1⟩ v0 = 0 := by
        rw [hrp.2.2 v0]
        simp only [hv0σ, ↓reduceIte]
        have : minWeight K hσ x.1 = (σ.card : ℝ) * bary K x.1 v0 := hv0eq
        rw [this, mul_comm (σ.card : ℝ), mul_assoc, mul_inv_cancel₀ (ne_of_gt hcard), mul_one,
          sub_self, mul_zero]
      have hcb := bary_convex_comb K hs ⟨rVec x.1, K.convexHull_subset_space hs hrp.1⟩ x.1
        hrp.1 hx_s t.2.1 t.2.2 v0
      have hpt : (⟨(1 - (t : ℝ)) • rVec x.1 + (t : ℝ) • x.1.1,
          K.convexHull_subset_space hs hconv⟩ : K.space) =
          ⟨b, K.convexHull_subset_space hσ (barycenter_mem_convexHull hσne)⟩ := Subtype.ext heq
      rw [hpt, bary_barycenter K hσ v0, hr0, mul_zero, zero_add] at hcb
      simp only [hv0σ, ↓reduceIte] at hcb
      have hle : (t : ℝ) * bary K x.1 v0 < (σ.card : ℝ)⁻¹ := by
        rcases eq_or_lt_of_le t.2.1 with ht0 | htpos
        · rw [← ht0, zero_mul]; exact inv_pos.mpr hcard
        · calc (t : ℝ) * bary K x.1 v0 < (t : ℝ) * (σ.card : ℝ)⁻¹ :=
              mul_lt_mul_of_pos_left hx_lt htpos
            _ ≤ 1 * (σ.card : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right t.2.2 (inv_nonneg.mpr (le_of_lt hcard))
            _ = (σ.card : ℝ)⁻¹ := one_mul _
      linarith
    · have hm0 := hnotstar_min0 x.1 hst
      have hr_eq : rVec x.1 = x.1.1 := by simp [rVec, hm0]
      have hcomb : (1 - (t : ℝ)) • rVec x.1 + (t : ℝ) • x.1.1 = x.1.1 := by
        rw [hr_eq, ← add_smul, sub_add_cancel, one_smul]
      rw [hcomb]
      exact ⟨x.1.2, x.2⟩
  exact
    { toFun := toF
      invFun := invF
      left_inv := Nonempty.intro
        { toFun := fun p => ⟨⟨(1 - (p.1 : ℝ)) • rVec p.2.1 + (p.1 : ℝ) • p.2.1.1,
            (hleft_mem p.1 p.2).1⟩, (hleft_mem p.1 p.2).2⟩
          continuous_toFun := by
            refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
            have hr_cont : Continuous (fun p : unitInterval × {x : K.space | x.1 ≠ b} =>
                rVec p.2.1) :=
              continuous_subtype_val.comp (toF.continuous.comp continuous_snd)
            exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
              hr_cont).add ((continuous_subtype_val.comp continuous_fst).smul
                (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
          map_zero_left := fun x => by apply Subtype.ext; apply Subtype.ext; simp [toF, invF]
          map_one_left := fun x => by apply Subtype.ext; apply Subtype.ext; simp }
      right_inv := Nonempty.intro
        { toFun := fun p => p.2
          continuous_toFun := continuous_snd
          map_zero_left := fun y => by apply Subtype.ext; exact (hr_id y).symm
          map_one_left := fun _ => rfl } }

/-- Alternating sum over proper nonempty subsets of a nonempty finset `σ`. -/
private lemma sum_proper_nonempty_subsets_neg_one_pow {α : Type*} [DecidableEq α]
    {σ : Finset α} (hσ : σ.Nonempty) :
    ∑ τ ∈ (σ.powerset.erase ∅).erase σ, (-1 : ℤ) ^ (τ.card - 1) =
    1 - (-1 : ℤ) ^ (σ.card - 1) := by
  have hpow : ∑ τ ∈ σ.powerset, (-1 : ℤ) ^ τ.card = 0 := by
    have hbin : ((-1 : ℤ) + 1) ^ σ.card = 0 := by
      rw [neg_add_cancel, zero_pow (ne_of_gt (Finset.card_pos.mpr hσ))]
    rw [← hbin, add_pow]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (σ.card + 1))
      (fun τ hτ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card
        (Finset.mem_powerset.mp hτ))))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfilt : σ.powerset.filter (fun τ => τ.card = k) = σ.powersetCard k := by
      ext τ; simp [Finset.mem_powersetCard]
    rw [hfilt]
    trans ∑ _ ∈ σ.powersetCard k, (-1 : ℤ) ^ k
    · refine Finset.sum_congr rfl fun τ hτ => by rw [(Finset.mem_powersetCard.mp hτ).2]
    · simp only [Finset.sum_const, Finset.card_powersetCard, one_pow, mul_one]
      rw [mul_comm]
      rfl
  have hne0 : σ ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hσ
  have hmem0 : ∅ ∈ σ.powerset := Finset.empty_mem_powerset σ
  have hmemσ : σ ∈ σ.powerset.erase ∅ := Finset.mem_erase.mpr ⟨hne0, Finset.mem_powerset_self σ⟩
  have hsplit1 := Finset.add_sum_erase σ.powerset (fun τ => (-1 : ℤ) ^ τ.card) hmem0
  have hsplit2 := Finset.add_sum_erase (σ.powerset.erase ∅) (fun τ => (-1 : ℤ) ^ τ.card) hmemσ
  rw [← hsplit2] at hsplit1
  rw [hpow, Finset.card_empty, pow_zero] at hsplit1
  have hneg_sum : ∑ τ ∈ (σ.powerset.erase ∅).erase σ, (-1 : ℤ) ^ τ.card =
      -(∑ τ ∈ (σ.powerset.erase ∅).erase σ, (-1 : ℤ) ^ (τ.card - 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    have hτne : τ ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_erase.mp hτ).2).1
    have hpos : 1 ≤ τ.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hτne)
    have hsub : τ.card = (τ.card - 1) + 1 := by omega
    conv_lhs => rw [hsub, pow_succ]
    ring
  have hσneg : (-1 : ℤ) ^ σ.card = -((-1 : ℤ) ^ (σ.card - 1)) := by
    have hpos : 1 ≤ σ.card := Finset.card_pos.mpr hσ
    have hsub : σ.card = (σ.card - 1) + 1 := by omega
    conv_lhs => rw [hsub, pow_succ]
    ring
  rw [hneg_sum, hσneg] at hsplit1
  linarith

/-- Main combinatorial Euler characteristic theorem: for every finite geometric simplicial complex
`K`, the mod-2 singular Euler characteristic of `K.space` equals `∑_{F ∈ K.faces} (-1)^{|F|-1}`. -/
private lemma hasEulerChar_simplicialComplex {d : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Euc d)) (hfin : K.faces.Finite) :
    HasEulerChar (TopCat.of K.space)
      (∑ F ∈ hfin.toFinset, (-1 : ℤ) ^ (F.card - 1)) := by
  suffices h : ∀ n : ℕ, ∀ (K : Geometry.SimplicialComplex ℝ (Euc d)) (hfin : K.faces.Finite),
      hfin.toFinset.card = n →
      HasEulerChar (TopCat.of K.space) (∑ F ∈ hfin.toFinset, (-1 : ℤ) ^ (F.card - 1)) from
    h hfin.toFinset.card K hfin rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K hfin hcard
    by_cases hn : n = 0
    · have hemp : hfin.toFinset = ∅ := Finset.card_eq_zero.mp (hcard.trans hn)
      have hsp : IsEmpty K.space := by
        refine ⟨fun ⟨x, hx⟩ => ?_⟩
        rcases K.mem_space_iff.mp hx with ⟨s, hs, _⟩
        have : s ∈ hfin.toFinset := hfin.mem_toFinset.mpr hs
        rw [hemp] at this; exact Finset.notMem_empty s this
      rw [hemp, Finset.sum_empty]
      exact hasEulerChar_empty
    · have hne : hfin.toFinset.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨σ, hσmem, hσmax⟩ := Finset.exists_max_image hfin.toFinset Finset.card hne
      have hσ : σ ∈ K.faces := hfin.mem_toFinset.mp hσmem
      have hmax : ∀ τ ∈ K.faces, σ ⊆ τ → τ = σ := fun τ hτ hsub =>
        (Finset.eq_of_subset_of_card_le hsub (hσmax τ (hfin.mem_toFinset.mpr hτ))).symm
      let K' := eraseFacetComplex K σ hmax
      have hfin' : K'.faces.Finite := hfin.subset Set.sdiff_subset
      have htoFin' : hfin'.toFinset = hfin.toFinset.erase σ := by
        ext τ; simp [K', eraseFacetComplex, Set.Finite.mem_toFinset, and_comm]
      have hcard' : hfin'.toFinset.card < n := by
        rw [htoFin', Finset.card_erase_of_mem hσmem]; omega
      have hIH_K' := ih hfin'.toFinset.card hcard' K' hfin' rfl
      -- Boundary of closed star of maximal σ consists of proper nonempty subsets of σ
      let Kbd := boundaryStarComplex K σ
      have hfinBd : Kbd.faces.Finite := hfin.subset (fun _ h => h.1)
      have htoFinBd : hfinBd.toFinset = (σ.powerset.erase ∅).erase σ := by
        ext τ
        simp only [Set.Finite.mem_toFinset, Kbd, boundaryStarComplex, Set.mem_ofPred_eq,
          Finset.mem_erase, Finset.mem_powerset]
        constructor
        · rintro ⟨hτ, hτu, hnot⟩
          have hτu_eq : τ ∪ σ = σ := hmax (τ ∪ σ) hτu Finset.subset_union_right
          have hsub : τ ⊆ σ := hτu_eq ▸ Finset.subset_union_left
          exact ⟨fun heq => hnot (heq ▸ Finset.Subset.rfl),
            Finset.nonempty_iff_ne_empty.mp (K.nonempty_of_mem_faces hτ), hsub⟩
        · rintro ⟨hneσ, hne0, hsub⟩
          have hτ : τ ∈ K.faces := K.down_closed hσ hsub (Finset.nonempty_iff_ne_empty.mpr hne0)
          refine ⟨hτ, by rwa [Finset.union_eq_right.mpr hsub], fun hσsub =>
            hneσ (Finset.Subset.antisymm hsub hσsub)⟩
      have hcardBd : hfinBd.toFinset.card < n := by
        have hsub : hfinBd.toFinset ⊆ hfin'.toFinset := by
          intro τ hτ
          rw [htoFin', Finset.mem_erase]
          rw [htoFinBd, Finset.mem_erase, Finset.mem_erase, Finset.mem_powerset] at hτ
          exact ⟨hτ.1, hfin.mem_toFinset.mpr
            (K.down_closed hσ hτ.2.2 (Finset.nonempty_iff_ne_empty.mpr hτ.2.1))⟩
        exact lt_of_le_of_lt (Finset.card_le_card hsub) hcard'
      have hIH_Bd := ih hfinBd.toFinset.card hcardBd Kbd hfinBd rfl
      -- OrderedTwoSetCover of K.space by {x ≠ barycenter σ} and openStar K σ
      let b : Euc d := barycenter σ
      let U : OrderedTwoSetCover.{0} :=
        { X := TopCat.of K.space
          left := {x : K.space | x.1 ≠ b}
          right := openStar K σ
          interior_cover := by
            intro x _
            have hLopen : IsOpen ({x : K.space | x.1 ≠ b}) :=
              (isClosed_singleton.preimage continuous_subtype_val).isOpen_compl
            have hRopen : IsOpen (openStar K σ) := isOpen_openStar K hfin σ
            rw [hLopen.interior_eq, hRopen.interior_eq]
            by_cases hx : x.1 = b
            · right
              have hpt : x = ⟨b, K.convexHull_subset_space hσ
                  (barycenter_mem_convexHull (K.nonempty_of_mem_faces hσ))⟩ := Subtype.ext hx
              rw [hpt]; exact barycenter_mem_openStar K hσ
            · left; exact hx }
      have hEU_L : HasEulerChar (TopCat.of U.left)
          (∑ F ∈ hfin'.toFinset, (-1 : ℤ) ^ (F.card - 1)) :=
        hasEulerChar_of_homotopyEquiv (complBarycenterFacetHomotopyEquiv K hfin hσ hmax) hIH_K'
      have hEU_R : HasEulerChar (TopCat.of U.right) 1 := by
        have := contractibleSpace_openStar K hσ
        exact hasEulerChar_contractible U.right
      have hEU_I : HasEulerChar (TopCat.of (U.left ∩ U.right : Set U.X))
          (∑ F ∈ hfinBd.toFinset, (-1 : ℤ) ^ (F.card - 1)) := by
        let eSwap : (U.left ∩ U.right : Set U.X) ≃ₜ
            {x : K.space | x ∈ openStar K σ ∧ x.1 ≠ b} :=
          { toFun := fun ⟨x, hxL, hxR⟩ => ⟨x, hxR, hxL⟩
            invFun := fun ⟨x, hxR, hxL⟩ => ⟨x, hxL, hxR⟩
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl
            continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
            continuous_invFun := Continuous.subtype_mk continuous_subtype_val _ }
        exact hasEulerChar_of_homeomorph eSwap
          (hasEulerChar_of_homotopyEquiv (openStarComplBarycenterHomotopyEquiv K hfin hσ) hIH_Bd)
      have hMV := hasEulerChar_mayerVietoris U hEU_L hEU_R hEU_I
      have hBdVal : ∑ F ∈ hfinBd.toFinset, (-1 : ℤ) ^ (F.card - 1) =
          1 - (-1 : ℤ) ^ (σ.card - 1) := by
        rw [htoFinBd]
        exact sum_proper_nonempty_subsets_neg_one_pow (K.nonempty_of_mem_faces hσ)
      have hSumEq : (∑ F ∈ hfin'.toFinset, (-1 : ℤ) ^ (F.card - 1)) + 1 -
          (∑ F ∈ hfinBd.toFinset, (-1 : ℤ) ^ (F.card - 1)) =
          ∑ F ∈ hfin.toFinset, (-1 : ℤ) ^ (F.card - 1) := by
        rw [hBdVal, htoFin']
        have := Finset.add_sum_erase hfin.toFinset (fun F => (-1 : ℤ) ^ (F.card - 1)) hσmem
        linarith
      rwa [hSumEq] at hMV

/-- Homeomorphism `Metric.sphere (0 : Euc d) 1 ≃ₜ TopCat.sphere.{0} (d - 1)` for `1 ≤ d`. -/
private noncomputable def sphereHomeoTopCat {d : ℕ} (hd : 1 ≤ d) :
    Metric.sphere (0 : Euc d) 1 ≃ₜ TopCat.sphere.{0} (d - 1) := by
  have hS_eq : (d - 1) + 1 = d := by omega
  let eEuc : Euc d ≃ₗᵢ[ℝ] Euc ((d - 1) + 1) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hS_eq.symm)
  have hmem_to : ∀ x : Metric.sphere (0 : Euc d) 1,
      eEuc x.1 ∈ Metric.sphere (0 : Euc ((d - 1) + 1)) 1 := fun x => by
    rw [mem_sphere_zero_iff_norm, eEuc.norm_map]; exact mem_sphere_zero_iff_norm.mp x.2
  have hmem_inv : ∀ y : Metric.sphere (0 : Euc ((d - 1) + 1)) 1,
      eEuc.symm y.1 ∈ Metric.sphere (0 : Euc d) 1 := fun y => by
    rw [mem_sphere_zero_iff_norm, eEuc.symm.norm_map]; exact mem_sphere_zero_iff_norm.mp y.2
  let eM : Metric.sphere (0 : Euc d) 1 ≃ₜ Metric.sphere (0 : Euc ((d - 1) + 1)) 1 :=
    { toFun := fun x => ⟨eEuc x.1, hmem_to x⟩
      invFun := fun y => ⟨eEuc.symm y.1, hmem_inv y⟩
      left_inv := fun x => Subtype.ext (eEuc.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eEuc.apply_symm_apply y.1)
      continuous_toFun := Continuous.subtype_mk
        (eEuc.continuous.comp continuous_subtype_val) hmem_to
      continuous_invFun := Continuous.subtype_mk
        (eEuc.symm.continuous.comp continuous_subtype_val) hmem_inv }
  exact eM.trans Homeomorph.ulift.symm

/-- For a finite simplicial `(d - 1)`-sphere (`1 ≤ d`), removing any point leaves a contractible
space. -/
private lemma contractibleSpace_sphere_compl_pt {d : ℕ} (X : FiniteSimplicialSphere d)
    (hd : 1 ≤ d) (p : X.K.space) :
    ContractibleSpace ↥({x : X.K.space | x.1 ≠ p.1}) := by
  obtain ⟨φ⟩ := X.sphere_homeomorph
  let eCompl : ↥({x : X.K.space | x.1 ≠ p.1}) ≃ₜ
      ↥(({φ p}ᶜ : Set (Metric.sphere (0 : Euc d) 1))) :=
    { toFun := fun x => ⟨φ x.1, fun h => x.2 (congrArg Subtype.val (φ.injective h))⟩
      invFun := fun y => ⟨φ.symm y.1, fun h => by
        have h1 : φ.symm y.1 = p := Subtype.ext h
        have hy : y.1 = φ p := (φ.apply_symm_apply y.1).symm.trans (congrArg φ h1)
        exact y.2 hy⟩
      left_inv := fun x => by apply Subtype.ext; exact φ.symm_apply_apply x.1
      right_inv := fun y => by apply Subtype.ext; exact φ.apply_symm_apply y.1
      continuous_toFun := Continuous.subtype_mk (φ.continuous.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk
        (φ.symm.continuous.comp continuous_subtype_val) _ }
  have : Fact (Module.finrank ℝ (Euc d) = (d - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  have hC : ContractibleSpace ↥(({φ p}ᶜ : Set (Metric.sphere (0 : Euc d) 1))) :=
    contractibleSpace_sphere_compl_singleton (d - 1) (φ p)
  exact @Homeomorph.contractibleSpace _ _ _ _ hC eCompl

/-- Every face of a finite simplicial `(d - 1)`-sphere has at most `d` vertices. -/
private lemma card_le_dim_of_sphere {d : ℕ} (X : FiniteSimplicialSphere d) (hd : 1 ≤ d) :
    ∀ G ∈ X.K.faces, G.card ≤ d := by
  have hcard_le_succ : ∀ τ ∈ X.K.faces, τ.card ≤ d + 1 := by
    intro τ hτ
    have h1 := (X.K.indep hτ).card_le_finrank_succ
    have hle := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : τ → Euc d)))
    rw [finrank_euclideanSpace_fin] at hle
    have hcoe : Fintype.card τ = τ.card := Fintype.card_coe τ
    omega
  intro G hG
  have hle_succ : G.card ≤ d + 1 := hcard_le_succ G hG
  by_contra hgt
  have hcard : G.card = d + 1 := by omega
  obtain ⟨φ⟩ := X.sphere_homeomorph
  by_cases hd1 : d = 1
  · subst hd1
    have hG2 : G.card = 2 := hcard
    obtain ⟨u, v, huv, hGeq⟩ := Finset.card_eq_two.mp hG2
    have hu : u ∈ convexHull ℝ (G : Set (Euc 1)) := subset_convexHull ℝ _ (by simp [hGeq])
    have hv : v ∈ convexHull ℝ (G : Set (Euc 1)) := subset_convexHull ℝ _ (by simp [hGeq])
    let seg : Set.Icc (0 : ℝ) 1 → X.K.space := fun t =>
      ⟨(1 - t.1) • u + t.1 • v, X.K.convexHull_subset_space hG
        ((convex_convexHull ℝ _) hu hv (by linarith [t.2.2]) t.2.1 (by ring))⟩
    have hinj : Function.Injective seg := by
      intro t₁ t₂ h
      have hvec : (1 - t₁.1) • u + t₁.1 • v = (1 - t₂.1) • u + t₂.1 • v :=
        congrArg Subtype.val h
      have hdiff : (t₁.1 - t₂.1) • (v - u) = 0 := by
        rw [sub_smul, smul_sub, smul_sub]
        have : t₁.1 • v - t₁.1 • u - (t₂.1 • v - t₂.1 • u) =
            ((1 - t₁.1) • u + t₁.1 • v) - ((1 - t₂.1) • u + t₂.1 • v) := by
          simp only [sub_smul, one_smul]; abel
        rw [this, hvec, sub_self]
      have hvu : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
      exact Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hvu))
    have hfinS : Finite (Metric.sphere (0 : Euc 1) 1) := by
      let f : Metric.sphere (0 : Euc 1) 1 → Bool := fun x => decide (0 ≤ x.1 0)
      have hf : Function.Injective f := by
        intro x y hxy
        apply Subtype.ext; ext i
        have hi : i = 0 := Subsingleton.elim i 0
        rw [hi]
        have hx : |x.1 0| = 1 := by
          have h1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
          rw [EuclideanSpace.norm_eq] at h1
          have hsq : Real.sqrt ((x.1 0) ^ 2) = 1 := by simpa using h1
          rwa [Real.sqrt_sq_eq_abs] at hsq
        have hy : |y.1 0| = 1 := by
          have h1 : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
          rw [EuclideanSpace.norm_eq] at h1
          have hsq : Real.sqrt ((y.1 0) ^ 2) = 1 := by simpa using h1
          rwa [Real.sqrt_sq_eq_abs] at hsq
        have hbool : (0 ≤ x.1 0) ↔ (0 ≤ y.1 0) := by simpa [f] using hxy
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hx with hx1 | hxm1 <;>
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hy with hy1 | hym1
        · rw [hx1, hy1]
        · exfalso; have := hbool.mp (by linarith); linarith
        · exfalso; have := hbool.mpr (by linarith); linarith
        · rw [hxm1, hym1]
      exact Finite.of_injective f hf
    have hfinK : Finite X.K.space := Finite.of_equiv _ φ.symm.toEquiv
    have hfinIcc : Finite (Set.Icc (0 : ℝ) 1) := Finite.of_injective seg hinj
    exact (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)) (Set.toFinite _)
  · have hd2 : 2 ≤ d := by omega
    have hGne := X.K.nonempty_of_mem_faces hG
    have hGmax : ∀ τ ∈ X.K.faces, G ⊆ τ → τ = G := fun τ hτ hsub =>
      (Finset.eq_of_subset_of_card_le hsub (by have := hcard_le_succ τ hτ; omega)).symm
    let b : Euc d := barycenter G
    let bK : X.K.space := ⟨b, X.K.convexHull_subset_space hG (barycenter_mem_convexHull hGne)⟩
    obtain ⟨v0, hv0G⟩ := X.K.nonempty_of_mem_faces hG
    let G' := G.erase v0
    have hG'card : G'.card = d := by rw [Finset.card_erase_of_mem hv0G, hcard]; omega
    have hG'ne : G'.Nonempty := Finset.card_pos.mp (by omega)
    have : Nonempty G' := ⟨⟨hG'ne.choose, hG'ne.choose_spec⟩⟩
    have hlin : LinearIndependent ℝ (fun v : G' => (v : Euc d) - v0) := by
      have hind := (affineIndependent_iff_linearIndependent_vsub ℝ ((↑) : G → Euc d)
        ⟨v0, hv0G⟩).mp (X.K.indep hG)
      let e : G' ≃ {x : G // x ≠ ⟨v0, hv0G⟩} :=
        { toFun := fun v => ⟨⟨v.1, Finset.mem_of_mem_erase v.2⟩,
            fun h => (Finset.mem_erase.mp v.2).1 (congrArg Subtype.val h)⟩
          invFun := fun x => ⟨x.1.1, Finset.mem_erase.mpr
            ⟨fun h => x.2 (Subtype.ext h), x.1.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact hind.comp e e.injective
    let B : Module.Basis G' ℝ (Euc d) :=
      basisOfLinearIndependentOfCardEqFinrank hlin
        (by rw [Fintype.card_coe, hG'card, finrank_euclideanSpace_fin])
    let O : Set (Euc d) :=
      {y | (∀ v : G', 0 < B.repr (y - v0) v) ∧ ∑ v : G', B.repr (y - v0) v < 1}
    have hO_open : IsOpen O := by
      have hcoord : ∀ v : G', Continuous (fun y : Euc d => B.repr (y - v0) v) := fun v =>
        ((B.coord v).continuous_of_finiteDimensional).comp (continuous_id.sub continuous_const)
      have h1 : IsOpen {y : Euc d | ∀ v : G', 0 < B.repr (y - v0) v} := by
        have hEq : {y : Euc d | ∀ v : G', 0 < B.repr (y - v0) v} =
            ⋂ v : G', {y : Euc d | 0 < B.repr (y - v0) v} := by ext y; simp
        rw [hEq]
        exact isOpen_iInter_of_finite fun v => isOpen_lt continuous_const (hcoord v)
      have hsum_cont : Continuous (fun y : Euc d => ∑ v : G', B.repr (y - v0) v) := by
        have haux : ∀ T : Finset G', Continuous (fun y : Euc d => ∑ v ∈ T, B.repr (y - v0) v) := by
          intro T
          induction T using Finset.induction_on with
          | empty => simp [continuous_const]
          | @insert a T ha ih => simp_rw [Finset.sum_insert ha]; exact (hcoord a).add ih
        exact haux Finset.univ
      exact h1.inter (isOpen_lt hsum_cont continuous_const)
    have hO_weights : ∀ y ∈ O,
        let w : Euc d → ℝ := fun u =>
          if hu : u ∈ G' then B.repr (y - v0) ⟨u, hu⟩
          else if u = v0 then 1 - ∑ v : G', B.repr (y - v0) v else 0
        (∀ u, u ∉ G → w u = 0) ∧ (∀ u ∈ G, 0 ≤ w u) ∧ ∑ u ∈ G, w u = 1 ∧
          ∑ u ∈ G, w u • u = y := by
      intro y hy w
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro z hz
        have hz' : z ∉ G' := fun h => hz (Finset.mem_of_mem_erase h)
        have hzv0 : z ≠ v0 := fun h => hz (h ▸ hv0G)
        simp [w, hz', hzv0]
      · intro u _
        simp only [w]
        split_ifs with h1 h2
        · exact le_of_lt (hy.1 ⟨u, h1⟩)
        · linarith [hy.2]
        · exact le_rfl
      · rw [← Finset.insert_erase hv0G, Finset.sum_insert (Finset.notMem_erase v0 G)]
        have hv0w : w v0 = 1 - ∑ v : G', B.repr (y - v0) v := by simp [w, G']
        have hG'w : ∑ u ∈ G', w u = ∑ v : G', B.repr (y - v0) v := by
          rw [← Finset.sum_coe_sort G']
          refine Finset.sum_congr rfl fun v _ => by simp [w, v.2]
        change w v0 + ∑ u ∈ G', w u = 1
        rw [hv0w, hG'w]; ring
      · have hrep := B.sum_repr (y - v0)
        have hB : ∑ v : G', B.repr (y - v0) v • ((v : Euc d) - v0) = y - v0 := by
          simpa [B] using hrep
        rw [← Finset.insert_erase hv0G, Finset.sum_insert (Finset.notMem_erase v0 G)]
        have hv0w : w v0 = 1 - ∑ v : G', B.repr (y - v0) v := by simp [w, G']
        have hG'w : ∑ u ∈ G', w u • u = ∑ v : G', B.repr (y - v0) v • (v : Euc d) := by
          rw [← Finset.sum_coe_sort G' (f := fun u => w u • u)]
          refine Finset.sum_congr rfl fun v _ => by simp [w, v.2]
        change w v0 • v0 + ∑ u ∈ G', w u • u = y
        rw [hv0w, hG'w, sub_smul, one_smul, Finset.sum_smul]
        have hsub_eq : ∑ v : G', B.repr (y - v0) v • (v : Euc d) -
            ∑ v : G', B.repr (y - v0) v • v0 = y - v0 := by
          rw [← Finset.sum_sub_distrib]
          simpa [smul_sub] using hB
        have : v0 - ∑ v : G', B.repr (y - v0) v • v0 +
            ∑ v : G', B.repr (y - v0) v • (v : Euc d) =
            v0 + (∑ v : G', B.repr (y - v0) v • (v : Euc d) -
              ∑ v : G', B.repr (y - v0) v • v0) := by abel
        rw [this, hsub_eq, add_sub_cancel]
    have hO_mem : ∀ y ∈ O, y ∈ convexHull ℝ (G : Set (Euc d)) := by
      intro y hy
      rcases hO_weights y hy with ⟨_, hw0, hw1, hwcomb⟩
      have hcm : G.centerMass (fun u => if hu : u ∈ G' then B.repr (y - v0) ⟨u, hu⟩
          else if u = v0 then 1 - ∑ v : G', B.repr (y - v0) v else 0) id = y := by
        simp only [Finset.centerMass, id_eq, hw1, inv_one, one_smul, hwcomb]
      exact hcm ▸ Finset.centerMass_mem_convexHull G hw0 (by rw [hw1]; exact zero_lt_one)
        (fun _ hu => hu)
    have hO_star : ∀ y (hy : y ∈ O),
        (⟨y, X.K.convexHull_subset_space hG (hO_mem y hy)⟩ : X.K.space) ∈ openStar X.K G := by
      intro y hy u hu
      rcases hO_weights y hy with ⟨hsupp, hw0, hw1, hwcomb⟩
      rw [bary_eq_faceBary X.K hG _ (hO_mem y hy) u]
      rw [faceBary_eq_of_weights G (X.K.indep hG) ⟨y, hO_mem y hy⟩ _ hsupp hw0 hw1 hwcomb u]
      split_ifs with h1 h2
      · exact hy.1 ⟨u, h1⟩
      · linarith [hy.2]
      · exfalso; exact h1 (Finset.mem_erase.mpr ⟨h2, hu⟩)
    have hbO : b ∈ O := by
      have hcard_pos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hGne)
      have hb_diff : b - v0 = ∑ v : G', (G.card : ℝ)⁻¹ • ((v : Euc d) - v0) := by
        have hsumG : ∑ u ∈ G, u = v0 + ∑ v : G', (v : Euc d) := by
          rw [← Finset.insert_erase hv0G, Finset.sum_insert (Finset.notMem_erase v0 G)]
          congr 1
          exact (Finset.sum_coe_sort G' (f := fun u : Euc d => u)).symm
        have hcard_eq : (G.card : ℝ) = 1 + (G'.card : ℝ) := by
          rw [hG'card, hcard]; push_cast; ring
        have hrhs : ∑ v : G', (G.card : ℝ)⁻¹ • ((v : Euc d) - v0) =
            (G.card : ℝ)⁻¹ • ∑ v : G', (v : Euc d) -
              ((G.card : ℝ)⁻¹ * (G'.card : ℝ)) • v0 := by
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_coe]
          congr 1
          rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm]
        rw [hrhs]
        simp only [b, barycenter, hsumG, smul_add]
        have hv0coeff : (G.card : ℝ)⁻¹ • v0 - v0 = -(((G.card : ℝ)⁻¹ * (G'.card : ℝ)) • v0) := by
          have h1 : (G.card : ℝ)⁻¹ • v0 - v0 = ((G.card : ℝ)⁻¹ - 1) • v0 := by
            rw [sub_smul, one_smul]
          rw [h1, ← neg_smul]
          congr 1
          field_simp [ne_of_gt hcard_pos]; linarith [hcard_eq]
        have : (G.card : ℝ)⁻¹ • v0 + (G.card : ℝ)⁻¹ • ∑ v : G', (v : Euc d) - v0 =
            (G.card : ℝ)⁻¹ • ∑ v : G', (v : Euc d) + ((G.card : ℝ)⁻¹ • v0 - v0) := by abel
        rw [this, hv0coeff]; abel
      have hrepr : ∀ v : G', B.repr (b - v0) v = (G.card : ℝ)⁻¹ := by
        intro v
        rw [hb_diff, map_sum]
        have hterm : ∀ u : G', B.repr ((G.card : ℝ)⁻¹ • ((u : Euc d) - v0)) =
            (G.card : ℝ)⁻¹ • Finsupp.single u 1 := fun u => by
          rw [map_smul]
          have hBu : B u = (u : Euc d) - v0 := by
            simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
          rw [← hBu, B.repr_self]
        simp_rw [hterm]
        simp [Finsupp.single_apply]
      constructor
      · intro v; rw [hrepr v]; exact inv_pos.mpr hcard_pos
      · simp_rw [hrepr, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
          hG'card, hcard]
        have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
        push_cast
        rw [mul_inv_lt_iff₀ hd_pos]; linarith
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO_open b hbO
    let r := ε / 2
    have hr : 0 < r := by positivity
    have hstar_convex : ∀ (x y : X.K.space), x ∈ openStar X.K G → y ∈ openStar X.K G →
        ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          ((1 - t) • x.1 + t • y.1) ∈ convexHull ℝ (G : Set (Euc d)) := by
      intro x y hx hy t ht0 ht1
      have hxG : x.1 ∈ convexHull ℝ (G : Set (Euc d)) := by
        have hcar : carrier X.K x = G :=
          hGmax _ (carrier_mem_faces X.K x) (fun v hv => (mem_carrier_iff X.K x v).mpr (hx v hv))
        rw [← hcar]; exact mem_convexHull_carrier X.K x
      have hyG : y.1 ∈ convexHull ℝ (G : Set (Euc d)) := by
        have hcar : carrier X.K y = G :=
          hGmax _ (carrier_mem_faces X.K y) (fun v hv => (mem_carrier_iff X.K y v).mpr (hy v hv))
        rw [← hcar]; exact mem_convexHull_carrier X.K y
      exact (convex_convexHull ℝ _) hxG hyG (by linarith) ht0 (by ring)
    let toS : C({x : X.K.space | x ∈ openStar X.K G ∧ x.1 ≠ b}, Metric.sphere (0 : Euc d) 1) :=
      { toFun := fun x => ⟨‖x.1.1 - b‖⁻¹ • (x.1.1 - b), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr x.2.2))]⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          have hdiff : Continuous (fun x : {x : X.K.space | x ∈ openStar X.K G ∧ x.1 ≠ b} =>
              x.1.1 - b) :=
            (continuous_subtype_val.comp continuous_subtype_val).sub continuous_const
          exact (hdiff.norm.inv₀ fun x => norm_ne_zero_iff.mpr (sub_ne_zero.mpr x.2.2)).smul hdiff }
    have hsph_O : ∀ u : Metric.sphere (0 : Euc d) 1, b + r • u.1 ∈ O := by
      intro u
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, mem_sphere_zero_iff_norm.mp u.2, mul_one]
      change ε / 2 < ε
      linarith
    let invS : C(Metric.sphere (0 : Euc d) 1, {x : X.K.space | x ∈ openStar X.K G ∧ x.1 ≠ b}) :=
      { toFun := fun u => ⟨⟨b + r • u.1, X.K.convexHull_subset_space hG
          (hO_mem _ (hsph_O u))⟩, hO_star _ (hsph_O u), fun heq => by
            have h0 : r • u.1 = 0 := by
              have := congrArg (fun z : Euc d => z - b) heq
              simpa using this
            have hu0 : u.1 = 0 := (smul_eq_zero.mp h0).resolve_left (ne_of_gt hr)
            have hnorm := mem_sphere_zero_iff_norm.mp u.2
            rw [hu0, norm_zero] at hnorm; norm_num at hnorm⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
          exact continuous_const.add (Continuous.const_smul continuous_subtype_val r) }
    have hrightS : ∀ u : Metric.sphere (0 : Euc d) 1, toS (invS u) = u := by
      intro u
      apply Subtype.ext
      change ‖(b + r • u.1) - b‖⁻¹ • ((b + r • u.1) - b) = u.1
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        mem_sphere_zero_iff_norm.mp u.2, mul_one, smul_smul, inv_mul_cancel₀ (ne_of_gt hr),
        one_smul]
    have hleftS_props : ∀ (t : unitInterval)
        (x : {x : X.K.space | x ∈ openStar X.K G ∧ x.1 ≠ b}),
        ((1 - (t : ℝ)) • (invS (toS x)).1.1 + (t : ℝ) • x.1.1) ∈ convexHull ℝ (G : Set (Euc d)) ∧
        (⟨(1 - (t : ℝ)) • (invS (toS x)).1.1 + (t : ℝ) • x.1.1,
          X.K.convexHull_subset_space hG (hstar_convex (invS (toS x)).1 x.1
            (invS (toS x)).2.1 x.2.1 t.1 t.2.1 t.2.2)⟩ : X.K.space) ∈ openStar X.K G ∧
        ((1 - (t : ℝ)) • (invS (toS x)).1.1 + (t : ℝ) • x.1.1) ≠ b := by
      intro t x
      have hconv := hstar_convex (invS (toS x)).1 x.1 (invS (toS x)).2.1 x.2.1 t.1 t.2.1 t.2.2
      have hinvG : (invS (toS x)).1.1 ∈ convexHull ℝ (G : Set (Euc d)) :=
        hO_mem _ (hsph_O (toS x))
      have hxG : x.1.1 ∈ convexHull ℝ (G : Set (Euc d)) := by
        have hcar : carrier X.K x.1 = G :=
          hGmax _ (carrier_mem_faces X.K x.1)
            (fun v hv => (mem_carrier_iff X.K x.1 v).mpr (x.2.1 v hv))
        have h := mem_convexHull_carrier X.K x.1
        rwa [hcar] at h
      refine ⟨hconv, fun v hv => ?_, fun heq => ?_⟩
      · rw [bary_convex_comb X.K hG (invS (toS x)).1 x.1 hinvG hxG t.2.1 t.2.2 v]
        have h1pos : 0 < bary X.K (invS (toS x)).1 v := (invS (toS x)).2.1 v hv
        have h2pos : 0 < bary X.K x.1 v := x.2.1 v hv
        rcases eq_or_lt_of_le t.2.1 with ht0 | htpos
        · rw [← ht0]; linarith
        · have ha : 0 ≤ (1 - (t : ℝ)) * bary X.K (invS (toS x)).1 v :=
            mul_nonneg (by linarith [t.2.2]) (le_of_lt h1pos)
          have hb : 0 < (t : ℝ) * bary X.K x.1 v := mul_pos htpos h2pos
          linarith
      · have hn : 0 < ‖x.1.1 - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr x.2.2)
        have hcomb : (1 - (t : ℝ)) • (invS (toS x)).1.1 + (t : ℝ) • x.1.1 - b =
            ((1 - (t : ℝ)) * (r * ‖x.1.1 - b‖⁻¹) + (t : ℝ)) • (x.1.1 - b) := by
          change (1 - (t : ℝ)) • (b + r • (‖x.1.1 - b‖⁻¹ • (x.1.1 - b))) + (t : ℝ) • x.1.1 - b = _
          rw [smul_add, smul_smul, smul_smul, add_smul]
          have h1 : (1 - (t : ℝ)) • b + (t : ℝ) • x.1.1 - b = (t : ℝ) • (x.1.1 - b) := by
            rw [sub_smul, one_smul, smul_sub]; abel
          have h2 : (1 - (t : ℝ)) • b + ((1 - (t : ℝ)) * (r * ‖x.1.1 - b‖⁻¹)) • (x.1.1 - b) +
              (t : ℝ) • x.1.1 - b =
              ((1 - (t : ℝ)) * (r * ‖x.1.1 - b‖⁻¹)) • (x.1.1 - b) +
                ((1 - (t : ℝ)) • b + (t : ℝ) • x.1.1 - b) := by abel
          rw [mul_assoc, h2, h1]
        have hzero : ((1 - (t : ℝ)) * (r * ‖x.1.1 - b‖⁻¹) + (t : ℝ)) • (x.1.1 - b) = 0 := by
          rw [← hcomb, heq, sub_self]
        have hcoeff_pos : 0 < (1 - (t : ℝ)) * (r * ‖x.1.1 - b‖⁻¹) + (t : ℝ) := by
          have hrn : 0 < r * ‖x.1.1 - b‖⁻¹ := mul_pos hr (inv_pos.mpr hn)
          rcases eq_or_lt_of_le t.2.1 with ht0 | htpos
          · rw [← ht0]; linarith
          · have : 0 ≤ (1 - (t : ℝ)) * (r * ‖x.1.1 - b‖⁻¹) :=
              mul_nonneg (by linarith [t.2.2]) (le_of_lt hrn)
            linarith
        have hxb0 : x.1.1 - b = 0 :=
          (smul_eq_zero.mp hzero).resolve_left (ne_of_gt hcoeff_pos)
        exact x.2.2 (sub_eq_zero.mp hxb0)
    let eInter : ContinuousMap.HomotopyEquiv
        {x : X.K.space | x ∈ openStar X.K G ∧ x.1 ≠ b} (Metric.sphere (0 : Euc d) 1) :=
      { toFun := toS
        invFun := invS
        left_inv := Nonempty.intro
          { toFun := fun p => ⟨⟨(1 - (p.1 : ℝ)) • (invS (toS p.2)).1.1 + (p.1 : ℝ) • p.2.1.1,
              X.K.convexHull_subset_space hG (hleftS_props p.1 p.2).1⟩,
              (hleftS_props p.1 p.2).2.1, (hleftS_props p.1 p.2).2.2⟩
            continuous_toFun := by
              refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
              exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
                (continuous_subtype_val.comp (continuous_subtype_val.comp
                  ((invS.comp toS).continuous.comp continuous_snd)))).add
                ((continuous_subtype_val.comp continuous_fst).smul
                  (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
            map_zero_left := fun x => by apply Subtype.ext; apply Subtype.ext; simp
            map_one_left := fun x => by apply Subtype.ext; apply Subtype.ext; simp }
        right_inv := Nonempty.intro
          { toFun := fun p => p.2
            continuous_toFun := continuous_snd
            map_zero_left := fun u => (hrightS u).symm
            map_one_left := fun _ => rfl } }
    let U : OrderedTwoSetCover.{0} :=
      { X := TopCat.of X.K.space
        left := {x : X.K.space | x.1 ≠ b}
        right := openStar X.K G
        interior_cover := by
          intro x _
          have hLopen : IsOpen ({x : X.K.space | x.1 ≠ b}) :=
            (isClosed_singleton.preimage continuous_subtype_val).isOpen_compl
          have hRopen : IsOpen (openStar X.K G) := isOpen_openStar X.K X.finite_faces G
          rw [hLopen.interior_eq, hRopen.interior_eq]
          by_cases hx : x.1 = b
          · right; have : x = bK := Subtype.ext hx; rw [this]; exact barycenter_mem_openStar X.K hG
          · left; exact hx }
    have : ContractibleSpace ↥U.left := contractibleSpace_sphere_compl_pt X hd bK
    have : ContractibleSpace ↥U.right := contractibleSpace_openStar X.K hG
    let eSwap : (U.left ∩ U.right : Set U.X) ≃ₜ
        {x : X.K.space | x ∈ openStar X.K G ∧ x.1 ≠ b} :=
      { toFun := fun p => ⟨p.1, p.2.2, p.2.1⟩
        invFun := fun p => ⟨p.1, p.2.2, p.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
        continuous_invFun := Continuous.subtype_mk continuous_subtype_val _ }
    have hdn : d - 1 ≠ 0 := by omega
    have hMV_iso := H2.contractibleCoverMayerVietorisIso U (d - 1) hdn
    have hIso_Z2 : (H2.H (d : ℤ)).obj (TopCat.of X.K.space) ≅ Z2 := by
      have hdeg1 : (((d - 1) + 1 : ℕ) : ℤ) = (d : ℤ) := by omega
      have hdeg2 : (((d - 1) + 1 : ℕ) : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) := by omega
      have hMV1 : (H2.H (d : ℤ)).obj U.X ≅
          (H2.H ((d - 1 : ℕ) : ℤ)).obj (TopCat.of (U.left ∩ U.right : Set U.X)) :=
        eqToIso (by rw [hdeg1]) ≪≫ hMV_iso ≪≫ eqToIso (by rw [hdeg2])
      exact hMV1 ≪≫
        h2IsoOfHomotopyEquiv (eSwap.toHomotopyEquiv.trans
          (eInter.trans (sphereHomeoTopCat hd).toHomotopyEquiv)) ((d - 1 : ℕ) : ℤ) ≪≫
        ((singularHomologyNatToIntIso AddCommGrpCat.{0} Z2 (d - 1)).app
          (TopCat.sphere.{0} (d - 1))) ≪≫
        sphereHomologyDiagonalIso Z2 (d - 1) hdn
    have hIso_zero : IsZero ((H2.H (d : ℤ)).obj (TopCat.of X.K.space)) := by
      have hzS : IsZero ((H2.H (d : ℤ)).obj (TopCat.sphere.{0} (d - 1))) :=
        (isZero_sphereHomology_of_ne Z2 (d - 1) d (by omega) (by omega)).of_iso
          ((singularHomologyNatToIntIso AddCommGrpCat.{0} Z2 d).app (TopCat.sphere.{0} (d - 1)))
      exact hzS.of_iso
        (h2IsoOfHomotopyEquiv (φ.trans (sphereHomeoTopCat hd)).toHomotopyEquiv (d : ℤ))
    have hc1 : Nat.card ((H2.H (d : ℤ)).obj (TopCat.of X.K.space)) = 1 :=
      natCard_of_isZero hIso_zero
    have hc2 : Nat.card ((H2.H (d : ℤ)).obj (TopCat.of X.K.space)) = 2 := by
      rw [natCard_iso hIso_Z2, natCard_Z2]
    omega

/-- Link Euler identity for every face `F` of a finite simplicial `(d - 1)`-sphere (`1 ≤ d`). -/
private lemma link_euler_of_sphere {d : ℕ} (X : FiniteSimplicialSphere d) (hd : 1 ≤ d)
    (hEU_X : HasEulerChar (TopCat.of X.K.space) (1 + (-1 : ℤ) ^ (d - 1)))
    (F : Finset (Euc d)) (hF : F ∈ X.K.faces) :
    ∑ G ∈ X.finite_faces.toFinset.filter (fun G => F ⊆ G),
      (-1 : ℤ) ^ (G.card - 1) = (-1 : ℤ) ^ (d - 1) := by
  let b : Euc d := barycenter F
  let bK : X.K.space := ⟨b, X.K.convexHull_subset_space hF
    (barycenter_mem_convexHull (X.K.nonempty_of_mem_faces hF))⟩
  let U : OrderedTwoSetCover.{0} :=
    { X := TopCat.of X.K.space
      left := {x : X.K.space | x.1 ≠ b}
      right := openStar X.K F
      interior_cover := by
        intro x _
        have hLopen : IsOpen ({x : X.K.space | x.1 ≠ b}) :=
          (isClosed_singleton.preimage continuous_subtype_val).isOpen_compl
        have hRopen : IsOpen (openStar X.K F) := isOpen_openStar X.K X.finite_faces F
        rw [hLopen.interior_eq, hRopen.interior_eq]
        by_cases hx : x.1 = b
        · right; have : x = bK := Subtype.ext hx; rw [this]
          exact barycenter_mem_openStar X.K hF
        · left; exact hx }
  have : ContractibleSpace ↥U.left := contractibleSpace_sphere_compl_pt X hd bK
  have : ContractibleSpace ↥U.right := contractibleSpace_openStar X.K hF
  let Kbd := boundaryStarComplex X.K F
  have hfinBd : Kbd.faces.Finite := X.finite_faces.subset (fun _ h => h.1)
  let eSwap : (U.left ∩ U.right : Set U.X) ≃ₜ
      {x : X.K.space | x ∈ openStar X.K F ∧ x.1 ≠ b} :=
    { toFun := fun ⟨x, hxL, hxR⟩ => ⟨x, hxR, hxL⟩
      invFun := fun ⟨x, hxR, hxL⟩ => ⟨x, hxL, hxR⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl
      continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
      continuous_invFun := Continuous.subtype_mk continuous_subtype_val _ }
  have hEU_I : HasEulerChar (TopCat.of (U.left ∩ U.right : Set U.X))
      (∑ G ∈ hfinBd.toFinset, (-1 : ℤ) ^ (G.card - 1)) :=
    hasEulerChar_of_homeomorph eSwap
      (hasEulerChar_of_homotopyEquiv (openStarComplBarycenterHomotopyEquiv X.K X.finite_faces hF)
        (hasEulerChar_simplicialComplex Kbd hfinBd))
  have hMV := hasEulerChar_mayerVietoris U
    (hasEulerChar_contractible U.left) (hasEulerChar_contractible U.right) hEU_I
  have hbd_eq : 1 + 1 - ∑ G ∈ hfinBd.toFinset, (-1 : ℤ) ^ (G.card - 1) =
      1 + (-1 : ℤ) ^ (d - 1) := hasEulerChar_unique hMV hEU_X
  let Kst := closedStarComplex X.K F
  have hfinSt : Kst.faces.Finite := X.finite_faces.subset (fun _ h => h.1)
  have : ContractibleSpace Kst.space := contractibleSpace_closedStarComplex X.K hF
  have hst_eq : ∑ G ∈ hfinSt.toFinset, (-1 : ℤ) ^ (G.card - 1) = 1 :=
    hasEulerChar_unique (hasEulerChar_simplicialComplex Kst hfinSt)
      (hasEulerChar_contractible Kst.space)
  have hdisj : Disjoint hfinBd.toFinset (X.finite_faces.toFinset.filter (fun G => F ⊆ G)) := by
    rw [Finset.disjoint_left]
    intro G hG1 hG2
    exact (hfinBd.mem_toFinset.mp hG1).2.2 (Finset.mem_filter.mp hG2).2
  have hunion : hfinSt.toFinset =
      hfinBd.toFinset ∪ X.finite_faces.toFinset.filter (fun G => F ⊆ G) := by
    ext G
    simp only [Set.Finite.mem_toFinset, Finset.mem_union, Finset.mem_filter, Kst, Kbd,
      closedStarComplex, boundaryStarComplex, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hG, hGF⟩
      by_cases hFG : F ⊆ G
      · right; exact ⟨hG, hFG⟩
      · left; exact ⟨hG, hGF, hFG⟩
    · rintro (⟨hG, hGF, _⟩ | ⟨hG, hFG⟩)
      · exact ⟨hG, hGF⟩
      · exact ⟨hG, by rwa [Finset.union_eq_left.mpr hFG]⟩
  rw [hunion, Finset.sum_union hdisj] at hst_eq
  linarith

end SimplicialComplexTopology

set_option linter.dupNamespace false in
/- **Dehn–Sommerville equations.** The h-vector of a finite simplicial sphere
is symmetric: `h_j = h_{d-j}`. -/
/-- **Dehn–Sommerville equations.** Let $X$ be a finite simplicial $(d-1)$-sphere, that is, a
finite geometric simplicial complex in $\mathbb{R}^d$ whose underlying space is homeomorphic to
the unit sphere of $\mathbb{R}^d$. Then for every natural number $j \le d$, the h-vector of $X$
satisfies $h_j = h_{d-j}$. Here $h_j = \sum_{i=0}^{j} (-1)^{j-i} \binom{d-i}{j-i} f_{i-1}$,
where $f_{-1} = 1$ and $f_k$ is the number of $k$-dimensional faces of $X$.

Source: M. Dehn (1905); D. M. Y. Sommerville (1927); see Stanley, *Combinatorics and Commutative
Algebra*. Knill, *Some fundamental theorems in mathematics*, §142. Via leanprover/lean-eval@38361be,
problem `dehn_sommerville`. -/
public theorem dehn_sommerville
    {d j : ℕ} (X : FiniteSimplicialSphere d) (hj : j ≤ d) :
    hVector X j = hVector X (d - j) := by
  by_cases hd0 : d = 0
  · subst hd0
    have hj0 : j = 0 := by omega
    subst hj0
    rfl
  · have hd : 1 ≤ d := by omega
    obtain ⟨φ⟩ := X.sphere_homeomorph
    have hEU_X : HasEulerChar (TopCat.of X.K.space) (1 + (-1 : ℤ) ^ (d - 1)) :=
      hasEulerChar_of_homeomorph (φ.trans (sphereHomeoTopCat hd)) (hasEulerChar_sphere (d - 1))
    have heuler : ∑ G ∈ X.finite_faces.toFinset, (-1 : ℤ) ^ (G.card - 1) =
        1 + (-1 : ℤ) ^ (d - 1) :=
      hasEulerChar_unique (hasEulerChar_simplicialComplex X.K X.finite_faces) hEU_X
    exact hVector_symm_of_klee_euler X hj
      (klee_euler_of_link_identities X hd (card_le_dim_of_sphere X hd) heuler
        (link_euler_of_sphere X hd hEU_X))

end Combinatorics.DehnSommerville
end MathlibExt.Combinatorics.DehnSommervilleWanted
