/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.StablyHyperbolic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
/-!
# The swindle for quadratic modules

Nonsingular forms over a half space are stably hyperbolic.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

open MathlibExt.LinearAlgebra.BoundedMatrix

variable {X : Type} [PseudoMetricSpace X] {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {A : Geo X M} {B : Geo X N} {ε : ℤ}

namespace Geo

-- Countably many copies of a geometric module with given positions.
@[nolint docBlame]
noncomputable abbrev copies (A : Geo X M) (P : ℕ × A.ι → X) (hP : LocallyFiniteFamily P) :
    Geo X (ℕ →₀ M) where
  ι := Σ _ : ℕ, A.ι
  basis := Finsupp.basis fun _ => A.basis
  pos x := P (x.1, x.2)
  lf := hP.comp_injective (e := fun x : Σ _ : ℕ, A.ι => (x.1, x.2)) fun x y h => by
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

-- The coefficients of a vector in the sum of infinitely many copies.
theorem copies_repr (A : Geo X M) (P : ℕ × A.ι → X) (hP : LocallyFiniteFamily P) (f : ℕ →₀ M)
    (x : Σ _ : ℕ, A.ι) :
    (A.copies P hP).basis.repr f x = A.basis.repr (f x.1) x.2 := rfl

-- The basis vectors of the sum of infinitely many copies.
theorem copies_basis (A : Geo X M) (P : ℕ × A.ι → X) (hP : LocallyFiniteFamily P)
    (x : Σ _ : ℕ, A.ι) :
    (A.copies P hP).basis x = Finsupp.single x.1 (A.basis x.2) := by
  simp [copies]

-- The scalar product with a vector in one of the copies.
theorem dot_single (A : Geo X M) (P : ℕ × A.ι → X) (hP : LocallyFiniteFamily P) (n : ℕ) (x : M)
    (f : ℕ →₀ M) :
    (A.copies P hP).dot (Finsupp.single n x) f = A.dot x (f n) := by
  have h : ((A.copies P hP).dot.flip f) ∘ₗ Finsupp.lsingle n = A.dot.flip (f n) :=
      A.basis.ext fun i => by
    change (A.copies P hP).dot (Finsupp.single n (A.basis i)) f = A.dot (A.basis i) (f n)
    rw [← copies_basis A P hP ⟨n, i⟩, dot_basis_left, dot_basis_left, copies_repr]
  exact congrArg (fun g : M →ₗ[ℤ] ℤ => g x) h

end Geo

-- Positions of the copies such that the layers are not wider than the original module, consecutive
-- copies are close to each other and the first copy is close to the original module.
@[nolint docBlame]
structure IsPush (A : Geo X M) (P : ℕ × A.ι → X) (d : ℝ) : Prop where
  lf : LocallyFiniteFamily P
  layer : ∀ n i k, dist (P (n, i)) (P (n, k)) ≤ dist (A.pos i) (A.pos k)
  start : ∀ i, dist (A.pos i) (P (0, i)) ≤ d
  step : ∀ n i, dist (P (n, i)) (P (n + 1, i)) ≤ d

variable {P : ℕ × A.ι → X} {d : ℝ}

-- Two linear functionals on the sum of the copies that agree on each copy are equal.
theorem Geo.dot_copies_induction {F G : (ℕ →₀ M) →ₗ[ℤ] ℤ}
    (h1 : ∀ n x, F (Finsupp.single n x) = G (Finsupp.single n x)) (f : ℕ →₀ M) : F f = G f :=
  congrArg (fun F : (ℕ →₀ M) →ₗ[ℤ] ℤ => F f) (Finsupp.lhom_ext h1)

section Diag

variable {Q : ℕ × B.ι → X}

-- The diagonal map on the sum of the copies is bounded.
theorem IsBdd.mapRange {f : M →ₗ[ℤ] N} (hf : IsBdd A B f) (hP : LocallyFiniteFamily P)
    (hQ : LocallyFiniteFamily Q)
    (hPQ : ∀ n i k, dist (P (n, i)) (Q (n, k)) ≤ dist (A.pos i) (B.pos k)) :
    IsBdd (A.copies P hP) (B.copies Q hQ) (Finsupp.mapRange.linearMap f) := by
  obtain ⟨d', hd⟩ := hf
  refine ⟨d', fun x y hxy => ?_⟩
  obtain ⟨n, i⟩ := x
  obtain ⟨n', k⟩ := y
  rw [Geo.copies_repr, Geo.copies_basis, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
    at hxy
  by_cases h1 : n = n'
  · subst h1
    rw [Finsupp.single_eq_same] at hxy
    exact (hPQ _ _ _).trans (hd i k hxy)
  · refine absurd ?_ hxy
    change B.basis.repr ((Finsupp.single n (f (A.basis i))) n') k = 0
    rw [Finsupp.single_apply, ite_eq_right (Ne.symm h1), _root_.map_zero, Finsupp.zero_apply]

-- The same map on all copies of two modules.
@[nolint docBlame]
noncomputable def BHom.diag₂ (f : BHom A B) (hP : LocallyFiniteFamily P)
    (hQ : LocallyFiniteFamily Q)
    (hPQ : ∀ n i k, dist (P (n, i)) (Q (n, k)) ≤ dist (A.pos i) (B.pos k)) :
    BHom (A.copies P hP) (B.copies Q hQ) where
  toFun := Finsupp.mapRange.linearMap f.toFun
  adj := Finsupp.mapRange.linearMap f.adj
  bdd := IsBdd.mapRange (f := f.toFun) f.bdd hP hQ hPQ
  bdd_adj := IsBdd.mapRange (f := f.adj) f.bdd_adj hQ hP fun n i k => by
    rw [dist_comm, dist_comm (B.pos i)]
    exact hPQ n k i
  adjoint x y := Geo.dot_copies_induction (F := ((B.copies Q hQ).dot.flip y) ∘ₗ
    Finsupp.mapRange.linearMap f.toFun)
    (G := (A.copies P hP).dot.flip (Finsupp.mapRange.linearMap f.adj y)) (fun n z => by
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, Finsupp.mapRange.linearMap_apply,
        Finsupp.mapRange_single, Geo.dot_single, Finsupp.mapRange_apply]
      exact f.adjoint _ _) x

end Diag

-- The same map on all copies.
@[nolint docBlame]
noncomputable def BHom.diag (f : BHom A A) (h : IsPush A P d) : BHom (A.copies P h.lf)
    (A.copies P h.lf) := f.diag₂ h.lf h.lf h.layer

-- The value of the diagonal map on the sum of the copies.
@[simp] theorem BHom.diag_apply (f : BHom A A) (h : IsPush A P d) (x : ℕ →₀ M) (n : ℕ) :
    f.diag h x n = f (x n) := rfl

-- The adjoint of the diagonal map on the sum of the copies.
@[simp] theorem BHom.star_diag (f : BHom A A) (h : IsPush A P d) : (f.diag h).star =
    f.star.diag h := rfl

-- The shift of the copies.
@[nolint docBlame]
noncomputable def BHom.shift (h : IsPush A P d) : BHom (A.prod (A.copies P h.lf))
    (A.copies P h.lf) where
  toFun := (Finsupp.lsingle 0).comp (LinearMap.fst ℤ M (ℕ →₀ M)) +
    (Finsupp.lmapDomain M ℤ Nat.succ).comp (LinearMap.snd ℤ M (ℕ →₀ M))
  adj := (Finsupp.lapply 0).prod (Finsupp.lcomapDomain Nat.succ Nat.succ_injective)
  bdd := by
    classical
    refine ⟨d, fun x y hxy => ?_⟩
    obtain ⟨n', k⟩ := y
    rw [Geo.copies_repr] at hxy
    rcases x with i | ⟨n, i⟩
    · rw [Geo.prod_basis_inl] at hxy
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, _root_.map_zero, add_zero, Finsupp.lsingle_apply,
        Finsupp.single_apply] at hxy
      split_ifs at hxy with h1
      · subst h1
        rw [Basis.repr_self, Finsupp.single_apply] at hxy
        obtain rfl : i = k := by
          by_contra h2
          exact hxy (ite_eq_right (Ne.symm h2))
        exact h.start i
      · exact absurd (by simp) hxy
    · rw [Geo.prod_basis_inr, Geo.copies_basis] at hxy
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, _root_.map_zero, zero_add, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, Finsupp.single_apply] at hxy
      split_ifs at hxy with h1
      · subst h1
        rw [Basis.repr_self, Finsupp.single_apply] at hxy
        obtain rfl : i = k := by
          by_contra h2
          exact hxy (ite_eq_right (Ne.symm h2))
        exact h.step n i
      · exact absurd (by simp) hxy
  bdd_adj := by
    classical
    refine ⟨d, fun x y hxy => ?_⟩
    obtain ⟨n, i⟩ := x
    rw [Geo.copies_basis] at hxy
    rcases y with k | ⟨n', k⟩
    · have h1 : A.basis.repr ((Finsupp.single n (A.basis i)) 0) k ≠ 0 := by
        simpa [Finsupp.lapply_apply] using hxy
      rw [Finsupp.single_apply] at h1
      split_ifs at h1 with h2
      · subst h2
        rw [Basis.repr_self, Finsupp.single_apply] at h1
        obtain rfl : i = k := by
          by_contra h2
          exact h1 (ite_eq_right (Ne.symm h2))
        rw [dist_comm]
        exact h.start i
      · exact absurd (by simp) h1
    · have h1 : A.basis.repr ((Finsupp.single n (A.basis i)) (n' + 1)) k ≠ 0 := by simpa using hxy
      rw [Finsupp.single_apply] at h1
      split_ifs at h1 with h2
      · subst h2
        rw [Basis.repr_self, Finsupp.single_apply] at h1
        obtain rfl : i = k := by
          by_contra h2
          exact h1 (ite_eq_right (Ne.symm h2))
        rw [dist_comm]
        exact h.step n' i
      · exact absurd (by simp) h1
  adjoint x y := by
    obtain ⟨x, f⟩ := x
    rw [Geo.dot_prod]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      _root_.map_add, Finsupp.lsingle_apply, Geo.dot_single, LinearMap.prod_apply, Function.prod,
      Finsupp.lapply_apply]
    congr 1
    exact Geo.dot_copies_induction (F := ((A.copies P h.lf).dot.flip y) ∘ₗ Finsupp.lmapDomain M ℤ
      Nat.succ)
      (G := (A.copies P h.lf).dot.flip (Finsupp.lcomapDomain Nat.succ Nat.succ_injective y))
          (fun n z => by
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single, Geo.dot_single]
        rfl) f

-- The zeroth entry after the shift.
theorem BHom.shift_apply_zero (h : IsPush A P d) (x : M × (ℕ →₀ M)) : BHom.shift h x 0 = x.1 := by
  change (Finsupp.single 0 x.1 + Finsupp.mapDomain Nat.succ x.2 : ℕ →₀ M) 0 = x.1
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
    add_zero]

-- The other entries after the shift.
theorem BHom.shift_apply_succ (h : IsPush A P d) (x : M × (ℕ →₀ M)) (n : ℕ) : BHom.shift h x
    (n + 1) = x.2 n := by
  change (Finsupp.single 0 x.1 + Finsupp.mapDomain Nat.succ x.2 : ℕ →₀ M) (n + 1) = x.2 n
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp), zero_add]
  exact Finsupp.mapDomain_apply_of_injective Nat.succ_injective _ _

-- The value of the adjoint of the shift.
theorem BHom.star_shift_apply (h : IsPush A P d) (f : ℕ →₀ M) :
    (BHom.shift h).star f = (f 0, Finsupp.comapDomain Nat.succ f Nat.succ_injective.injOn) := rfl

-- The swindle.
private theorem Triv.of_push (hε : ε * ε = 1) (h : IsPush A P d) {θ : BHom A A}
    (hθ : IsNonsing ε θ) : Triv ε θ := by
  have hdiag : ∀ θ : BHom A A, QIso ε (Internal.osum θ (θ.diag h)) (θ.diag h) := fun θ => by
    refine ⟨BHom.shift h, (BHom.shift h).star, fun f => Finsupp.ext fun n => ?_, fun x => ?_, 0,
      fun x => ?_⟩
    · cases n with
      | zero => rw [BHom.shift_apply_zero, BHom.star_shift_apply]
      | succ n =>
        rw [BHom.shift_apply_succ, BHom.star_shift_apply]
        rfl
    · rw [BHom.star_shift_apply]
      refine Prod.ext (BHom.shift_apply_zero h x) (Finsupp.ext fun n => ?_)
      exact BHom.shift_apply_succ h x n
    · rw [pull_apply, BHom.star_shift_apply]
      simp only [BHom.zero_apply, BHom.star_zero, smul_zero, sub_zero, add_zero, osum_apply]
      refine Prod.ext ?_ (Finsupp.ext fun n => ?_)
      · change θ (BHom.shift h x 0) = θ x.1
        rw [BHom.shift_apply_zero]
      · change θ (BHom.shift h x (n + 1)) = θ (x.2 n)
        rw [BHom.shift_apply_succ]
  have hns : IsNonsing ε (θ.diag h) := by
    obtain ⟨ν, h1, h2⟩ := hθ
    exact ⟨ν.diag h, fun f => Finsupp.ext fun n => h1 (f n), fun f => Finsupp.ext fun n => h2 (f n)⟩
  have h1 := QIso.osum_neg hε hns
  refine ⟨_, _, A.copies P h.lf, _, _, A.copies P h.lf, ((QIso.refl θ).osum h1.symm).trans ?_⟩
  exact ((QIso.osum_assoc _ _ _).symm.trans ((hdiag θ).osum (.refl _))).trans h1

-- The positions of copies that are pushed away in the direction of the sign `s`.
@[nolint docBlame]
def pushPos (A : Geo (X × ℝ) M) (s : ℝ) : ℕ × A.ι → X × ℝ := fun x =>
    ((A.pos x.2).1, (A.pos x.2).2 + s * x.1)

-- The positions of a module over a half space can be pushed away by steps of length one.
theorem isPush_pushPos {A : Geo (X × ℝ) M} {s c : ℝ} (hs : s = 1 ∨ s = -1)
    (hc : ∀ i, c ≤ s * (A.pos i).2) :
    IsPush A (pushPos A s) 1 := by
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  let P : ℕ × A.ι → X × ℝ := pushPos A s
  refine ⟨fun x r => ?_, fun n i k => ?_, fun i => ?_, fun n i => ?_⟩
  · -- the layer is bounded
    obtain ⟨n, hn⟩ := exists_nat_ge (s * x.2 + r - c)
    refine ((finite_Iic n).prod (A.lf x (r + n))).subset ?_
    rintro ⟨j, i⟩ h
    have h1 : dist (P (j, i)) x ≤ r := h
    have h2 : |((A.pos i).2 + s * j) - x.2| ≤ r := by
      rw [← Real.dist_eq]
      exact (le_max_right _ _).trans h1
    have h3 : (j : ℝ) ≤ n := by
      have h4 : s * (((A.pos i).2 + s * j) - x.2) ≤ r := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hs1, one_mul]
        exact h2
      have h5 : s * (((A.pos i).2 + s * j) - x.2) = s * (A.pos i).2 + (s * s) * j - s *
        x.2 := by ring
      rw [h5, hss, one_mul] at h4
      linarith [hc i]
    refine ⟨by exact_mod_cast h3, ?_⟩
    have h6 : dist (A.pos i) (P (j, i)) ≤ n := by
      simp only [P, pushPos, Prod.dist_eq, dist_self]
      refine max_le (Nat.cast_nonneg n) ?_
      rw [Real.dist_eq, sub_add_cancel_left, abs_neg, abs_mul, hs1, one_mul,
        abs_of_nonneg (Nat.cast_nonneg j)]
      exact h3
    change dist (A.pos i) x ≤ r + n
    linarith [dist_triangle (A.pos i) (P (j, i)) x]
  · simp only [pushPos, Prod.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub]
    exact le_rfl
  · simp [pushPos]
  · simp only [pushPos, Prod.dist_eq, dist_self]
    refine max_le zero_le_one ?_
    rw [Real.dist_eq]
    have h2 : (A.pos i).2 + s * (n : ℝ) - ((A.pos i).2 + s * ((n + 1 : ℕ) : ℝ)) =
      -s := by push_cast; ring
    rw [h2, abs_neg, hs1]

-- Modules over a half space can be pushed away. The sign `s` is the direction in which the half
-- space is unbounded.
private theorem exists_isPush {A : Geo (X × ℝ) M} {s c : ℝ} (hs : s = 1 ∨ s = -1)
    (hc : ∀ i, c ≤ s * (A.pos i).2) :
    ∃ P : ℕ × A.ι → X × ℝ, IsPush A P 1 := ⟨_, isPush_pushPos hs hc⟩

-- Nonsingular forms over a half space are stably hyperbolic.
theorem Triv.of_halfSpace (hε : ε * ε = 1) {A : Geo (X × ℝ) M} {s c : ℝ} (hs : s = 1 ∨ s = -1)
    (hc : ∀ i, c ≤ s * (A.pos i).2) {θ : BHom A A} (hθ : IsNonsing ε θ) : Triv ε θ := by
  obtain ⟨P, h⟩ := exists_isPush hs hc
  exact .of_push hε h hθ

end MathlibExt.Topology.Annulus.Internal
