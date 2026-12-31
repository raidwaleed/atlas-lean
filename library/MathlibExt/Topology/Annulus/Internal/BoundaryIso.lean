/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.BoundaryLagrangian
public import MathlibExt.Topology.Annulus.Internal.IdemBasis
public import MathlibExt.Topology.Annulus.Internal.LagrangianIso
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
/-!
# The boundary isometry

The boundary lagrangian of the right part of a nonsingular glued form is stabilised by a coordinate
lagrangian. If the stabilised lagrangian has a basis, then an isometry takes it into the first
lagrangian.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

open MathlibExt.LinearAlgebra.BoundedMatrix

variable {X : Type} [PseudoMetricSpace X] {L N P K : Type} [AddCommGroup L] [AddCommGroup N]
  [AddCommGroup P]
  [AddCommGroup K] {B : Geo X N} {G : Geo X K} {ε : ℤ}

/-- The rearrangement of a sum of four modules. -/
private noncomputable def rearr (B : Geo X N) (G : Geo X K) :
    BHom (((B.prod B).prod G).prod G) ((B.prod G).prod (B.prod G)) :=
  (BHom.inl (B.prod G) (B.prod G)).comp
    ((BHom.inl B G).comp ((BHom.fst B B).comp ((BHom.fst (B.prod B) G).comp
    (BHom.fst ((B.prod B).prod G) G))) + (BHom.inr B G).comp ((BHom.snd (B.prod B) G).comp
      (BHom.fst ((B.prod B).prod G) G))) + (BHom.inr (B.prod G) (B.prod G)).comp
        ((BHom.inl B G).comp
        ((BHom.snd B B).comp ((BHom.fst (B.prod B) G).comp (BHom.fst ((B.prod B).prod G) G))) +
          (BHom.inr B G).comp (BHom.snd ((B.prod B).prod G) G))

private theorem rearr_apply (y : ((N × N) × K) × K) : rearr B G y =
    ((y.1.1.1, y.1.2), (y.1.1.2, y.2)) := by
  simp [rearr]

/-- The inverse rearrangement. -/
private noncomputable def rearrInv (B : Geo X N) (G : Geo X K) :
    BHom ((B.prod G).prod (B.prod G)) (((B.prod B).prod G).prod G) :=
  (BHom.inl ((B.prod B).prod G) G).comp
    ((BHom.inl (B.prod B) G).comp ((BHom.inl B B).comp ((BHom.fst B G).comp
    (BHom.fst (B.prod G) (B.prod G))) + (BHom.inr B B).comp
      ((BHom.fst B G).comp (BHom.snd (B.prod G) (B.prod G)))) +
      (BHom.inr (B.prod B) G).comp ((BHom.snd B G).comp (BHom.fst (B.prod G) (B.prod G)))) +
        (BHom.inr ((B.prod B).prod G) G).comp ((BHom.snd B G).comp (BHom.snd (B.prod G) (B.prod G)))

private theorem rearrInv_apply (z : (N × K) × (N × K)) : rearrInv B G z =
    (((z.1.1, z.2.1), z.1.2), z.2.2) := by
  simp [rearrInv]

-- The boundary map is idempotent.
theorem bdryIdem_idem {C : Geo X L} {E : Geo X P} {α : BHom C C} {j : BHom B C} {T : BHom E E}
    {π : BHom E B} {ν : BHom (C.prod E) (C.prod E)} (hν1 : ∀ x, lam ε (glue α j T π) (ν x) = x)
    (hν2 : ∀ x, ν (lam ε (glue α j T π) x) = x) (z : N × N) :
    bdryIdem ε j π ν (bdryIdem ε j π ν z) = bdryIdem ε j π ν z := by
  obtain ⟨v, hv1, hv2⟩ := bdryIdem_mem hν1 z
  have h1 : bdryIdem ε j π ν z = (π v, (bdryIdem ε j π ν z).2) := Prod.ext hv2 rfl
  rw [h1, bdryIdem_fix hν2 hv1]

-- The boundary isometry, given a basis of the stabilised boundary lagrangian.
theorem exists_hiso_boundary' (hε : ε * ε = 1) {C : Geo X L} {E : Geo X P}
    {α : BHom C C} {j : BHom B C} {T : BHom E E} {π : BHom E B} {ν : BHom (C.prod E) (C.prod E)}
    (hν1 : ∀ x, lam ε (glue α j T π) (ν x) = x) (hν2 : ∀ x, ν (lam ε (glue α j T π) x) = x)
    {κ : Type}
    (q : κ → X) (hq : LocallyFiniteFamily q) (Tset : Set κ) (S : Set ((B.ι ⊕ B.ι) ⊕ κ))
    (ι₀ : BHom (((B.prod B).prod (Geo.ofPos q hq)).sub S) ((B.prod B).prod (Geo.ofPos q hq)))
    (ι₀' : BHom ((B.prod B).prod (Geo.ofPos q hq)) (((B.prod B).prod (Geo.ofPos q hq)).sub S))
    (h01 : ∀ a, ι₀' (ι₀ a) = a)
    (h02 : ∀ x, (bdryIdem ε j π ν x.1, HIso.proj (Geo.ofPos q hq) Tset x.2) = x → ι₀ (ι₀' x) = x)
    (h03 : ∀ a, (bdryIdem ε j π ν (ι₀ a).1, HIso.proj (Geo.ofPos q hq) Tset (ι₀ a).2) = ι₀ a) :
    ∃ U : HIso (-ε) ((((B.prod B).prod (Geo.ofPos q hq)).sub S).prod ((Geo.ofPos q hq).sub Tsetᶜ))
      (B.prod (Geo.ofPos q hq)), ∀ (v : P) (w : Tset →₀ ℤ) (ξ : N)
        (ζ : κ →₀ ℤ), lam ε T v = π.star ξ → (BHom.incl (Geo.ofPos q hq) Tset).star ζ = 0 →
          (U.g ((π v, BHom.incl (Geo.ofPos q hq) Tset w), (ξ, ζ))).2 = 0 := by
  classical
  set e := bdryIdem ε j π ν with hedef
  -- the coordinate on the right part
  let Ψ : BHom (B.prod B) E := (BHom.snd C E).comp (ν.comp (BHom.blocks j 0 0 π.star))
  have hΨ : ∀ z, Ψ z = (ν (j z.1, π.star z.2)).2 := fun z => by simp [Ψ]
  have hLT : ∀ z, (e z).1 = π (Ψ z) ∧ lam ε T (Ψ z) = π.star (e z).2 := fun z => by
    set w := ν (j z.1, π.star z.2) with hw
    have h1 := hν1 (j z.1, π.star z.2)
    rw [← hw, lam_glue] at h1
    have h2 : lam ε T w.2 + ε • π.star (j.star w.1) = π.star z.2 := congrArg Prod.snd h1
    refine ⟨by rw [hedef, bdryIdem_apply, hΨ], ?_⟩
    rw [hΨ, ← hw, hedef, bdryIdem_apply, ← hw, BHom.map_sub, BHom.map_zsmul, ← h2]
    abel
  have hfix : ∀ x, e x = x → x.1 = π (Ψ x) ∧ lam ε T (Ψ x) = π.star x.2 := fun x hx => by
    have h1 := hLT x
    rwa [hx] at h1
  set Kq := Geo.ofPos q hq
  set G' := (B.prod B).prod Kq
  have hTT : ∀ c : (Tsetᶜ : Set κ) →₀ ℤ, ∀ k : κ →₀ ℤ, HIso.proj Kq Tset k = k →
      Kq.dot (BHom.incl Kq Tsetᶜ c) k = 0 := fun c k hk => by
    rw [← hk, BHom.dot_left, HIso.proj, BHom.comp_apply, BHom.star_incl_compl_incl, map_zero]
  let ι'' : BHom ((G'.sub S).prod (Kq.sub Tsetᶜ)) ((B.prod Kq).prod (B.prod Kq)) :=
    (rearr B Kq).comp (BHom.blocks ι₀ 0 0 (BHom.incl Kq Tsetᶜ))
  have hι'' : ∀ y, ι'' y = ((((ι₀ y.1).1).1, (ι₀ y.1).2),
      (((ι₀ y.1).1).2, BHom.incl Kq Tsetᶜ y.2)) := fun y => by
    simp [ι'', rearr_apply]
  let ι''' : BHom ((B.prod Kq).prod (B.prod Kq)) ((G'.sub S).prod (Kq.sub Tsetᶜ)) :=
    (BHom.blocks ι₀' 0 0 (BHom.incl Kq Tsetᶜ).star).comp (rearrInv B Kq)
  have hι''' : ∀ z, ι''' z = (ι₀' (((z.1.1, z.2.1), z.1.2)), (BHom.incl Kq Tsetᶜ).star z.2.2) :=
      fun z => by
    simp [ι''', rearrInv_apply]
  have hι : ∀ y, ι''' (ι'' y) = y := fun y => by
    rw [hι''', hι'']
    simp only [Prod.mk.eta, h01, BHom.star_incl_incl]
  -- the lagrangian is isotropic
  let Φ : BHom ((G'.sub S).prod (Kq.sub Tsetᶜ)) E := Ψ.comp ((BHom.fst (B.prod B) Kq).comp (ι₀.comp
    (BHom.fst (G'.sub S) (Kq.sub Tsetᶜ))))
  have hΦ : ∀ y, Φ y = Ψ (ι₀ y.1).1 := fun y => rfl
  have hiso : QEq (-ε) 0 (pull ι'' (hyp (B.prod Kq))) := by
    refine ⟨pull Φ T, fun y => ((G'.sub S).prod (Kq.sub Tsetᶜ)).ext_dot fun y' => ?_⟩
    have hx := hfix _ (congrArg Prod.fst (h03 y.1))
    have hx' := hfix _ (congrArg Prod.fst (h03 y'.1))
    have hk' : HIso.proj Kq Tset (ι₀ y'.1).2 = (ι₀ y'.1).2 := congrArg Prod.snd (h03 y'.1)
    rw [BHom.zero_apply, zero_add]
    have lhs : ((G'.sub S).prod (Kq.sub Tsetᶜ)).dot (pull ι'' (hyp (B.prod Kq)) y) y' =
        B.dot (ι₀ y.1).1.2 (ι₀ y'.1).1.1 := by
      rw [pull_apply, ← BHom.dot_right ι'' y', hyp_apply, Geo.dot_prod, Geo.dot_prod, hι'', hι'']
      simp only [map_zero, LinearMap.zero_apply, add_zero]
      rw [hTT _ _ hk', add_zero]
    have mid : B.dot (ι₀ y.1).1.2 (ι₀ y'.1).1.1 = E.dot (T (Φ y)) (Φ y') + ε * E.dot (T.star (Φ y))
        (Φ y') := by
      rw [hx'.1, BHom.dot_right π, ← hx.2, hΦ, hΦ, lam_apply, map_add, map_zsmul,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have rhs : ((G'.sub S).prod (Kq.sub Tsetᶜ)).dot (pull Φ T y - -ε • (pull Φ T).star y) y' =
        E.dot (T (Φ y)) (Φ y') + ε * E.dot (T.star (Φ y)) (Φ y') := by
      rw [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, pull_apply,
        ← BHom.dot_right Φ y']
      simp only [pull, BHom.star_comp, BHom.star_star, BHom.comp_apply]
      rw [← BHom.dot_right Φ y']
      ring
    rw [lhs, mid, rhs]
  -- the lagrangian is its own orthogonal
  have hmem : ∀ z : (N × (κ →₀ ℤ)) × (N × (κ →₀ ℤ)), e (z.1.1, z.2.1) = (z.1.1, z.2.1) →
      HIso.proj Kq Tset z.1.2 = z.1.2 → (BHom.incl Kq Tset).star z.2.2 = 0 → ι'' (ι''' z) = z :=
        fun z h1 h2 h3 => by
    have h4 : ι₀ (ι₀' (((z.1.1, z.2.1), z.1.2))) = ((z.1.1, z.2.1), z.1.2) := h02 _ (by rw [h1, h2])
    have h5 : BHom.incl Kq Tsetᶜ ((BHom.incl Kq Tsetᶜ).star z.2.2) = z.2.2 := by
      have h6 := BHom.incl_add_incl (A := Kq) Tset z.2.2
      rw [h3, BHom.map_zero, zero_add] at h6
      exact h6
    rw [hι'', hι''', h4, h5]
  have hlag : ∀ z, ι''.star (lam (-ε) (hyp (B.prod Kq)) z) = 0 → ι'' (ι''' z) = z := fun z hz => by
    have horth : ∀ y, hb ε (B.prod Kq) z (ι'' y) = 0 := fun y => by
      rw [← dot_lam_hyp, BHom.dot_right ι'' y, hz, map_zero, LinearMap.zero_apply]
    have hbz : ∀ w : (N × (κ →₀ ℤ)) × (N × (κ →₀ ℤ)), hb ε (B.prod Kq) z w =
        B.dot z.2.1 w.1.1 + Kq.dot z.2.2 w.1.2 - ε * (B.dot z.1.1 w.2.1 + Kq.dot z.1.2 w.2.2) :=
          fun w => by
      rw [hb, Geo.dot_prod, Geo.dot_prod]
    -- the first test
    have h1 : e (z.1.1, z.2.1) = (z.1.1, z.2.1) := by
      refine bdryIdem_of_orth hν1 hε fun v ξ hvξ => ?_
      have h2 : ι₀ (ι₀' (((π v, ξ), 0))) = ((π v, ξ), 0) := h02 _ (by
        rw [bdryIdem_fix hν2 hvξ, BHom.map_zero])
      have h3 := horth (ι₀' (((π v, ξ), 0)), 0)
      rw [hι'', h2, BHom.map_zero, hbz] at h3
      simp only [map_zero, add_zero] at h3
      rw [hb]
      exact h3
    -- the second test
    have h4 : (BHom.incl Kq Tset).star z.2.2 = 0 := (Kq.sub Tset).ext_dot fun w => by
      have h5 : ι₀ (ι₀' (((0, 0), BHom.incl Kq Tset w))) = ((0, 0), BHom.incl Kq Tset w) :=
          h02 _ (by
        rw [show ((0, 0) : N × N) = 0 from rfl, BHom.map_zero, HIso.proj_incl])
      have h6 := horth (ι₀' (((0, 0), BHom.incl Kq Tset w)), 0)
      rw [hι'', h5, BHom.map_zero, hbz] at h6
      simp only [map_zero, zero_add, add_zero, mul_zero, sub_zero] at h6
      rw [map_zero, LinearMap.zero_apply, ← BHom.dot_right]
      exact h6
    -- the third test
    have h7 : HIso.proj Kq Tset z.1.2 = z.1.2 := by
      have h8 : (BHom.incl Kq Tsetᶜ).star z.1.2 = 0 := (Kq.sub Tsetᶜ).ext_dot fun c => by
        have h9 := horth (0, c)
        rw [hι'', BHom.map_zero, hbz] at h9
        simp only [Prod.fst_zero, Prod.snd_zero, map_zero, zero_add, add_zero] at h9
        rw [map_zero, LinearMap.zero_apply, ← BHom.dot_right]
        have h10 : ε * (ε * Kq.dot z.1.2 (BHom.incl Kq Tsetᶜ c)) =
          0 := by rw [← neg_eq_zero]; linear_combination ε * h9
        rwa [← mul_assoc, hε, one_mul] at h10
      have h11 := BHom.incl_add_incl (A := Kq) Tset z.1.2
      rw [h8, BHom.map_zero, add_zero] at h11
      exact h11
    exact hmem z h1 h7 h4
  obtain ⟨U, hU⟩ := exists_hiso_of_lagrangian hε ι'' ι''' hι hiso hlag
  refine ⟨U, fun v w ξ ζ hvξ hζ => ?_⟩
  have h1 := hmem ((π v, BHom.incl Kq Tset w), (ξ, ζ)) (bdryIdem_fix hν2 hvξ) (HIso.proj_incl _ _)
    hζ
  rw [← h1, ← hU, U.g_f]

end MathlibExt.Topology.Annulus.Internal
