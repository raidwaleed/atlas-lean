/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.PortedForm
import MathlibExt.Topology.Annulus.Internal.ReachSwap
/-!
# Changing the positions of geometric modules

A bounded map stays bounded when the positions of the basis elements are changed by maps that
respect bounded distances. Isometries and realisations by ported forms carry over.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

open MathlibExt.LinearAlgebra.BoundedMatrix

variable {X Z : Type} [PseudoMetricSpace X] [PseudoMetricSpace Z] {M N P : Type} [AddCommGroup M]
  [AddCommGroup N]
  [AddCommGroup P]

-- The same module with new positions.
@[nolint docBlame]
abbrev Geo.withPos (A : Geo X M) (p : A.ι → Z) (hp : LocallyFiniteFamily p) : Geo Z M :=
    ⟨A.ι, A.basis, p, hp⟩

-- New positions respect bounded distances.
@[nolint docBlame]
def CoarseCompat {A : Geo X M} {B : Geo X N} (pA : A.ι → Z) (pB : B.ι → Z) : Prop :=
  ∀ d : ℝ, ∃ d' : ℝ, ∀ i k, dist (A.pos i) (B.pos k) ≤ d → dist (pA i) (pB k) ≤ d'

variable {A : Geo X M} {B : Geo X N} {pA : A.ι → Z} {pB : B.ι → Z}

-- Bounded maps stay bounded under a compatible change of positions.
theorem IsBdd.transport {f : M →ₗ[ℤ] N} (hf : IsBdd A B f) (hpA : LocallyFiniteFamily pA)
    (hpB : LocallyFiniteFamily pB) (h : CoarseCompat pA pB) : IsBdd (A.withPos pA hpA)
    (B.withPos pB hpB) f := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨d', hd'⟩ := h d
  exact ⟨d', fun i k hik => hd' i k (hd i k hik)⟩

-- The compatibility of new positions is symmetric.
theorem CoarseCompat.symm (h : CoarseCompat pA pB) : CoarseCompat (A := B) (B := A) pB pA :=
    fun d => by
  obtain ⟨d', hd'⟩ := h d
  exact ⟨d', fun i k hik => by rw [dist_comm] at hik ⊢; exact hd' k i hik⟩

-- A bounded map with new positions.
@[nolint docBlame]
def BHom.transport (f : BHom A B) (hpA : LocallyFiniteFamily pA) (hpB : LocallyFiniteFamily pB)
    (h : CoarseCompat pA pB) : BHom (A.withPos pA hpA) (B.withPos pB hpB) :=
  ⟨f.toFun, f.adj, f.bdd.transport hpA hpB h, f.bdd_adj.transport hpB hpA h.symm, f.adjoint⟩

-- Moving the positions does not change the values of a map.
@[simp] theorem BHom.transport_apply (f : BHom A B) (hpA : LocallyFiniteFamily pA)
    (hpB : LocallyFiniteFamily pB)
    (h : CoarseCompat pA pB) (x : M) : f.transport hpA hpB h x = f x := rfl

-- Moving the positions does not change the adjoint of a map.
@[simp] theorem BHom.star_transport (f : BHom A B) (hpA : LocallyFiniteFamily pA)
    (hpB : LocallyFiniteFamily pB)
    (h : CoarseCompat pA pB) (y : N) : (f.transport hpA hpB h).star y = f.star y := rfl

-- New positions whose distances increase by at most a constant are compatible.
theorem CoarseCompat.of_le {c : ℝ} (h : ∀ i k, dist (pA i) (pB k) ≤ dist (A.pos i) (B.pos k) + c) :
    CoarseCompat pA pB := fun d => ⟨d + c, fun i k hik => (h i k).trans (by linarith)⟩

-- The compatibility of new positions for a direct sum.
theorem CoarseCompat.sumElim {P' Q' : Type} [AddCommGroup P'] [AddCommGroup Q'] {A' : Geo X P'}
    {B' : Geo X Q'}
    {pA' : A'.ι → Z} {pB' : B'.ι → Z} (h11 : CoarseCompat (A := A) (B := B) pA pB)
    (h12 : CoarseCompat (A := A) (B := B') pA pB') (h21 : CoarseCompat (A := A') (B := B) pA' pB)
    (h22 : CoarseCompat (A := A') (B := B') pA' pB') :
    CoarseCompat (A := A.prod A') (B := B.prod B') (Sum.elim pA pA') (Sum.elim pB pB') :=
      fun d => by
  obtain ⟨d₁, hd₁⟩ := h11 d
  obtain ⟨d₂, hd₂⟩ := h12 d
  obtain ⟨d₃, hd₃⟩ := h21 d
  obtain ⟨d₄, hd₄⟩ := h22 d
  refine ⟨max (max d₁ d₂) (max d₃ d₄), fun i k hik => ?_⟩
  rcases i with i | i <;> rcases k with k | k
  · exact (hd₁ i k hik).trans (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact (hd₂ i k hik).trans (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact (hd₃ i k hik).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact (hd₄ i k hik).trans (le_trans (le_max_right _ _) (le_max_right _ _))

variable {ε : ℤ}

-- An isometry of hyperbolic modules with new positions.
@[nolint docBlame]
noncomputable def HIso.transport (U : HIso ε A B) (hpA : LocallyFiniteFamily pA)
    (hpB : LocallyFiniteFamily pB)
    (hAA : CoarseCompat (A := A) (B := A) pA pA) (hAB : CoarseCompat pA pB) :
    HIso ε (A.withPos pA hpA) (B.withPos pB hpB) where
  f := U.f.transport (A := A.prod A) (B := B.prod B) (hpA.sumElim hpA) (hpB.sumElim hpB)
    (hAB.sumElim hAB hAB hAB)
  g := U.g.transport (A := B.prod B) (B := A.prod A) (hpB.sumElim hpB) (hpA.sumElim hpA)
    (hAB.symm.sumElim hAB.symm hAB.symm hAB.symm)
  f_g x := U.f_g x
  g_f x := U.g_f x
  isom := by
    obtain ⟨χ, hχ⟩ := U.isom
    exact ⟨χ.transport (A := A.prod A) (B := A.prod A) (hpA.sumElim hpA) (hpA.sumElim hpA)
      (hAA.sumElim hAA hAA hAA), hχ⟩

-- Moving the positions does not change the inverse of an isometry.
@[simp] theorem HIso.transport_g (U : HIso ε A B) (hpA : LocallyFiniteFamily pA)
    (hpB : LocallyFiniteFamily pB)
    (hAA : CoarseCompat (A := A) (B := A) pA pA) (hAB : CoarseCompat pA pB)
    (x : N × N) : (U.transport hpA hpB hAA hAB).g x = U.g x := rfl

-- A realisation with new positions.
private theorem Realises.transport {D : Geo X P} {pD : D.ι → Z} {U : HIso (-ε) A B} {T : BHom D D}
    {π : BHom D B}
    (h : Realises U T π) (hpA : LocallyFiniteFamily pA) (hpB : LocallyFiniteFamily pB)
    (hpD : LocallyFiniteFamily pD)
    (hAA : CoarseCompat (A := A) (B := A) pA pA) (hAB : CoarseCompat pA pB)
    (hDD : CoarseCompat (A := D) (B := D) pD pD) (hDB : CoarseCompat (A := D) (B := B) pD pB)
    (hAD : CoarseCompat (A := A) (B := D) pA pD) :
    Realises (U.transport hpA hpB hAA hAB) (T.transport hpD hpD hDD) (π.transport hpD hpB hDB) := by
  obtain ⟨h1, Φ, h2⟩ := h
  exact ⟨h1, Φ.transport (A := D.prod A) (B := D.prod B) (hpD.sumElim hpA) (hpD.sumElim hpB)
    (hDD.sumElim hDB hAD hAB), h2⟩

-- Forgetting the height preserves the local finiteness of a family in a strip of bounded height.
theorem locallyFiniteFamily_fst_of_strip {ι : Type} {p : ι → X × ℝ} (hp : LocallyFiniteFamily p)
    {c : ℝ}
    (hc : ∀ i, |(p i).2| ≤ c) : LocallyFiniteFamily fun i => (p i).1 := fun x r =>
  (hp (x, 0) (max r c)).subset fun i hi => by
    change dist (p i).1 x ≤ r at hi
    change dist (p i) (x, 0) ≤ max r c
    rw [Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_le_max hi (hc i)

-- Lifting a family to height zero preserves its local finiteness.
theorem locallyFiniteFamily_withZero {ι : Type} {p : ι → X} (hp : LocallyFiniteFamily p) :
    LocallyFiniteFamily fun i => ((p i, 0) : X × ℝ) := fun x r =>
  (hp x.1 r).subset fun i hi => by
    change dist ((p i, 0) : X × ℝ) x ≤ r at hi
    change dist (p i) x.1 ≤ r
    exact (le_max_left _ _).trans hi

-- The distance of two points in a strip.
theorem dist_strip_le {x x' : X} {t t' c : ℝ} (ht : |t| ≤ c) (ht' : |t'| ≤ c) :
    dist ((x, t) : X × ℝ) (x', t') ≤ dist x x' + 2 * c := by
  rw [Prod.dist_eq, Real.dist_eq]
  have h1 : |t - t'| ≤ 2 * c := (abs_sub _ _).trans (by linarith)
  have h2 : 0 ≤ c := (abs_nonneg t).trans ht
  exact max_le (by linarith [dist_nonneg (x := x) (y := x')])
    (by linarith [dist_nonneg (x := x) (y := x')])

-- The projection to the first factor does not increase distances.
theorem dist_fst_le' (y y' : X × ℝ) : dist y.1 y'.1 ≤ dist y y' + 0 := by
  rw [add_zero, Prod.dist_eq]
  exact le_max_left _ _

-- Reachability for modules in a strip.
theorem reach_strip {ε : ℤ}
    (hR : ∀ {M' N' : Type} [AddCommGroup M'] [AddCommGroup N'] (A' : Geo X M') (B' : Geo X N')
      (U' : HIso (-ε) A' B'), Reach U') {c : ℝ} (hc : 0 ≤ c) {A : Geo (X × ℝ) M} {B : Geo (X × ℝ) N}
    (hA : ∀ i, |(A.pos i).2| ≤ c) (hB : ∀ i, |(B.pos i).2| ≤ c) (U : HIso (-ε) A B) :
    ∃ (P : Type) (_ : AddCommGroup P) (D : Geo (X × ℝ) P) (T : BHom D D) (π : BHom D B),
    Realises U T π ∧
      ∀ i, (D.pos i).2 = 0 := by
  have hpA := locallyFiniteFamily_fst_of_strip A.lf hA
  have hpB := locallyFiniteFamily_fst_of_strip B.lf hB
  let UX := U.transport hpA hpB (CoarseCompat.of_le fun i k => dist_fst_le' _ _)
    (CoarseCompat.of_le fun i k => dist_fst_le' _ _)
  obtain ⟨P, _, D, T, π, hreal⟩ := hR _ _ UX
  have hpD : LocallyFiniteFamily fun i => ((D.pos i, 0) : X × ℝ) :=
    locallyFiniteFamily_withZero D.lf
  have h0 : |(0 : ℝ)| ≤ c := by rw [abs_zero]; exact hc
  have hAA : CoarseCompat (A := A.withPos _ hpA) (B := A.withPos _ hpA) A.pos A.pos :=
    CoarseCompat.of_le (c := 2 * c) fun i k => dist_strip_le (hA i) (hA k)
  have hAB : CoarseCompat (A := A.withPos _ hpA) (B := B.withPos _ hpB) A.pos B.pos :=
    CoarseCompat.of_le (c := 2 * c) fun i k => dist_strip_le (hA i) (hB k)
  have hDD : CoarseCompat (A := D) (B := D) (fun i => ((D.pos i, 0) : X × ℝ)) fun i =>
      (D.pos i, 0) :=
    CoarseCompat.of_le (c := 2 * c) fun i k => dist_strip_le h0 h0
  have hDB : CoarseCompat (A := D) (B := B.withPos _ hpB) (fun i => ((D.pos i, 0) : X × ℝ)) B.pos :=
    CoarseCompat.of_le (c := 2 * c) fun i k => dist_strip_le (x' := (B.pos k).1) h0 (hB k)
  have hAD : CoarseCompat (A := A.withPos _ hpA) (B := D) A.pos fun i => ((D.pos i, 0) : X × ℝ) :=
    CoarseCompat.of_le (c := 2 * c) fun i k => dist_strip_le (x := (A.pos i).1) (hA i) h0
  have h1 := hreal.transport A.lf B.lf hpD hAA hAB hDD hDB hAD
  exact ⟨P, _, D.withPos _ hpD, T.transport hpD hpD hDD, π.transport hpD B.lf hDB, Realises.congr h1
    fun _ => rfl,
    fun i => rfl⟩

end MathlibExt.Topology.Annulus.Internal
