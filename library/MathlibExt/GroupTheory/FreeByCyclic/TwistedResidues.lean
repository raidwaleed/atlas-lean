/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeByCyclic.SignedExtensions
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.Schreier

/-!
# Twisted conjugacy with a prescribed residue

Suppose finite quotients detect whether two elements are twisted conjugate by a word of
a prescribed residue. We prove that this property passes from a finite-rank free group to a
signed extension by finitely many letters. For positive minimal length we compare prefixes
and affine orbits. At length zero we lift the successive changes of the factor element as
the conjugating word crosses new letters.
-/

namespace MathlibExt.GroupTheory.FreeByCyclic.Internal

open Extension

section Control

variable {G D : Type} [Group G] [Group D]

-- Modulo each finite-index normal subgroup, `twist α w x = y` for some `w` with `π w = a`.
@[expose, nolint docBlame]
public def Matches (α : MulAut G) (x y : G) (π : G →* D) (a : D) : Prop :=
  ∀ N : Subgroup G, ∀ [N.Normal] [N.FiniteIndex],
    ∃ w, π w = a ∧ QuotientGroup.mk' N (twist α w x) = QuotientGroup.mk' N y

-- Finite quotients detect twisted conjugacy from `x` with a prescribed finite image of `w`.
@[expose, nolint docBlame] public def ControlAt (α : MulAut G) (x : G) : Prop :=
  ∀ (y : G) (D : Type) [Group D] [Finite D] (π : G →* D) (a : D), Matches α x y π a →
    ∃ w, π w = a ∧ twist α w x = y

-- Finite quotients detect twisted conjugacy with prescribed residues for all `x`.
@[expose, nolint docBlame] public def Control (α : MulAut G) := ∀ x, ControlAt α x

private theorem Matches.symm {α : MulAut G} {x y : G} {π : G →* D} {a : D}
    (h : Matches α x y π a) : Matches α y x π a⁻¹ := by
  intro N _ _
  obtain ⟨w, hw, he⟩ := h N
  refine ⟨w⁻¹, by rw [map_inv, hw], ?_⟩
  rw [twist_apply, map_mul, map_mul, ← he, ← map_mul, ← map_mul, ← twist_apply,
    ← twist_mul, mul_inv_cancel]
  simp [twist_apply]

/- Matching follows changes of `x` and `y` in their twisted classes. -/
private theorem Matches.change {α : MulAut G} {x y : G} {π : G →* D} {a : D}
    (h : Matches α x y π a) (r s : G) :
    Matches α (twist α r x) (twist α s y) π ((π r)⁻¹ * a * π s) := by
  intro N hn hf
  obtain ⟨w, hw, he⟩ := h N
  refine ⟨r⁻¹ * w * s, by simp [hw], ?_⟩
  rw [← twist_mul, ← mul_assoc, mul_inv_cancel_left, twist_mul]
  rw [twist_apply α s, twist_apply α s, map_mul, map_mul, map_inv, he]
  simp [mul_assoc]

/- A twisting element found after a change of `x` and `y` in their twisted classes gives one for
`x` and `y`. -/
private theorem undo_change {α : MulAut G} {x y r s w : G} {π : G →* D} {a : D}
    (hw : π w = (π r)⁻¹ * a * π s)
    (he : twist α w (twist α r x) = twist α s y) :
    ∃ z, π z = a ∧ twist α z x = y := by
  refine ⟨r * w * s⁻¹, by simp [hw, mul_assoc], ?_⟩
  rw [twist_mul, twist_mul, he, ← twist_mul, mul_inv_cancel]
  simp [twist_apply]

-- One coset works simultaneously in all quotient tests.
public theorem Matches.lift_residue {α : MulAut G} {x y : G} {π : G →* D} {a : D}
    (ha : Matches α x y π a) (H : Subgroup G) [H.Normal] [H.FiniteIndex] :
    ∃ r, π r = a ∧ Matches α x y (QuotientGroup.mk' H) (QuotientGroup.mk' H r) := by
  classical
  have hc : ∃ q : G ⧸ H, ∀ N : Subgroup G, ∀ [N.Normal] [N.FiniteIndex],
      ∃ w, π w = a ∧ QuotientGroup.mk' H w = q ∧
        QuotientGroup.mk' N (twist α w x) = QuotientGroup.mk' N y := by
    by_contra! hne
    choose N hn hf hN using hne
    have : (⨅ q, N q).Normal := Subgroup.normal_iInf_normal hn
    have : (⨅ q, N q).FiniteIndex := Subgroup.finiteIndex_iInf hf
    obtain ⟨w, hw, he⟩ := ha (⨅ q, N q)
    exact hN _ w hw rfl (QuotientGroup.eq.mpr (Subgroup.mem_iInf.mp (QuotientGroup.eq.mp he) _))
  obtain ⟨q, hq⟩ := hc
  obtain ⟨r, hr, rfl, _⟩ := hq ⊤
  refine ⟨r, hr, fun N _ _ => ?_⟩
  obtain ⟨w, _, hw⟩ := hq N
  exact ⟨w, hw⟩

-- Suppose `H` is a normal subgroup of finite index in `G` contained in the kernel of `π`.
-- If the restriction `γ` of `conj x ∘ α` to `H` is boundary closed, a match from `x` to `y`
-- with prescribed image under `π` gives an actual solution with that image.
public theorem control_restrict (α : MulAut G) (x : G) (π : G →* D)
    (H : Subgroup G) [H.Normal] [H.FiniteIndex] (hH : H ≤ π.ker)
    (γ : MulAut H) (hγ : ∀ w : H, (γ w).val = MulAut.conj x (α w.val))
    (hbc : BoundaryClosed γ) (y : G) (a : D) (ha : Matches α x y π a) :
    ∃ w, π w = a ∧ twist α w x = y := by
  obtain ⟨r, hr, hq⟩ := ha.lift_residue H
  let b := r * y * (α r)⁻¹ * x⁻¹
  have ht : ∀ N : Subgroup G, ∀ [N.Normal] [N.FiniteIndex], ∃ t : H,
      QuotientGroup.mk' N (t.val⁻¹ * (γ t).val) = QuotientGroup.mk' N b := by
    intro N _ _
    obtain ⟨w, hw, he⟩ := hq N
    have hw' : w * r⁻¹ ∈ H := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one]
      exact hw
    refine ⟨⟨_, hw'⟩, ?_⟩
    rw [hγ]
    dsimp only [b]
    rw [map_mul (QuotientGroup.mk' N) (r * y * _), map_mul (QuotientGroup.mk' N) (r * y),
      map_mul (QuotientGroup.mk' N) r, ← he]
    simp [twist_apply, MulAut.conj_apply, mul_assoc]
  have hb : b ∈ H := by
    obtain ⟨t, ht⟩ := ht H
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' H b = 1
    rw [← ht]
    exact (QuotientGroup.eq_one_iff _).mpr (H.mul_mem (H.inv_mem t.property) (γ t).property)
  have h' : Approximates γ ⟨b, hb⟩ := by
    intro N hn hf
    let J := N.map H.subtype
    have : J.FiniteIndex := by
      constructor
      dsimp only [J]
      rw [Subgroup.index_map_subtype]
      exact mul_ne_zero N.index_ne_zero H.index_ne_zero
    obtain ⟨t, he⟩ := ht J.normalCore
    obtain ⟨z, hz, hze⟩ := J.normalCore_le (QuotientGroup.eq.mp he)
    exact ⟨t, QuotientGroup.eq.mpr ((show z = (t⁻¹ * γ t)⁻¹ * (⟨b, hb⟩ : H) from
      Subtype.ext hze) ▸ hz)⟩
  obtain ⟨t, he⟩ := hbc _ h'
  have he' : t.val⁻¹ * x * α t.val = r * y * (α r)⁻¹ := by
    have h := congrArg Subtype.val he
    rw [Subgroup.coe_mul, Subgroup.coe_inv, hγ, MulAut.conj_apply,
      ← mul_assoc, ← mul_assoc] at h
    exact mul_right_cancel (show t.val⁻¹ * x * α t.val * x⁻¹ = r * y * (α r)⁻¹ * x⁻¹ from h)
  refine ⟨t.val * r, by rw [map_mul, MonoidHom.mem_ker.mp (hH t.property), one_mul, hr], ?_⟩
  rw [twist_mul, twist_apply α t.val, he', twist_apply]
  group

end Control

section FiniteControl

variable {G D : Type} [Group G] [Group D]

-- An automorphism of finite order of a finitely generated virtually free group has control.
public theorem periodic_control [Group.FG G] (α : MulAut G)
    (H : Subgroup G) [H.FiniteIndex] [IsFreeGroup H]
    {m : ℕ} (hm : 0 < m) (hα : α ^ m = 1) : Control α := by
  intro x y D _ _ π a ha
  let β := MulAut.conj x * α
  let c := orbitProd α x m
  have hb : β ^ m = MulAut.conj c := by rw [show β = _ from rfl, twist_power_eq, hα, mul_one]
  obtain ⟨K, _, _, hk, hi⟩ := stable_refinement (π.ker ⊓ H)
  have hle : K ≤ H := hk.trans inf_le_right
  have : IsFreeGroup K := IsFreeGroup.ofMulEquiv
    (MonoidHom.ofInjective (Subgroup.inclusion_injective hle)).symm
  obtain ⟨γ, hγ⟩ := restrict_aut β K (hi β)
  obtain ⟨k, hpos, _, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero K.index_ne_zero c
  apply control_restrict α x π K (hk.trans inf_le_left) γ hγ _ y a ha
  apply periodic_free_subgroup γ (m * k) (Nat.mul_pos hm hpos) ⟨_, hmem⟩
  ext z
  rw [restrict_pow hγ, pow_mul, hb, ← map_pow, MulAut.conj_apply]
  rfl

-- Matching passes to equivariant images.
public theorem Matches.project {H : Type} [Group H] {α : MulAut G} {β : MulAut H}
    {x y : G} {π : G →* D} {a : D} (h : Matches α x y π a)
    (q : G →* H) (hq : ∀ w, q (α w) = β (q w)) (ρ : H →* D)
    (hρ : ∀ w, ρ (q w) = π w) : Matches β (q x) (q y) ρ a := by
  intro N hn hf
  obtain ⟨w, hw, he⟩ := h (N.comap q)
  refine ⟨q w, (hρ _).trans hw, QuotientGroup.eq.mpr ?_⟩
  simpa only [Subgroup.mem_comap, map_mul, map_inv, twist_apply, hq] using QuotientGroup.eq.mp he

end FiniteControl

section ProjectControl

variable {A I D : Type} [Group A] [Group D] [Finite D] [Finite I]
    {ψ : MulAut A} {α : MulAut (Extension A I)} {L : I × Bool → A}
    {x y : Extension A I} {π : Extension A I →* D} {a : D}

/- Suppose that `x` and `y` are twisted conjugate in every finite quotient by elements with the
image `a` under `π`, and let `K` be an invariant subgroup of finite index of the factor `A` in the
kernel of `π`. Then this holds in the free product of `A ⧸ K` and the free group. -/
private theorem project_solution (hs : Signed ψ L α) (h : Matches α x y π a)
    (K : Subgroup A) [K.Normal] [K.FiniteIndex] (φ : MulAut (A ⧸ K))
    (hφ : ∀ b, QuotientGroup.mk' K (ψ b) = φ (QuotientGroup.mk' K b))
    (hk : K ≤ (π.comp (base I)).ker) :
    ∃ ρ : Extension (A ⧸ K) I →* D, (∀ w, ρ (project I (QuotientGroup.mk' K) w) = π w) ∧
      ∃ w, ρ w = a ∧ twist (signedAut φ (QuotientGroup.mk' K ∘ L)) w
        (project I (QuotientGroup.mk' K) x) = project I (QuotientGroup.mk' K) y := by
  let p := QuotientGroup.mk' K
  let q := QuotientGroup.lift K (π.comp (base I)) hk
  let ρ := lift q (fun i => π (letter A (i, true)))
  have he : ρ.comp (project I p) = π := by
    apply hom_ext
    · intro b
      rw [MonoidHom.comp_apply, project_base, show ρ = lift _ _ from rfl, lift_base]
      rfl
    · intro i
      rw [MonoidHom.comp_apply, project_letter]
      exact lift_letter _ _ _
  have hρ := DFunLike.congr_fun he
  refine ⟨ρ, hρ, ?_⟩
  obtain ⟨H, _, _⟩ := finite_extension_free (Q := A ⧸ K) (I := I)
  obtain ⟨m, hm, hpow⟩ := signed_periodic φ (p ∘ L)
  have : Group.FG (Extension (A ⧸ K) I) := finite_extension_fg
  exact periodic_control _ H hm hpow _ _ _ ρ _
    (h.project (project I p) (project_equivariant hs p hφ) ρ hρ)

-- For a signed extension of a finitely generated free group by finitely many letters, if `x`
-- has minimal length in its twisted class and `y` matches it modulo every finite-index normal
-- subgroup with a prescribed residue, then `y` is at least as long as `x`.
private theorem length_le [IsFreeGroup A] [Group.FG A] [DecidableEq A] [DecidableEq I]
    (hs : Signed ψ L α) (hx : ∀ w, distBase x ≤ distBase (twist α w x))
    (h : Matches α x y π a) : distBase x ≤ distBase y := by
  classical
  by_cases hx0 : distBase x = 0
  · omega
  have := free_residual A
  obtain ⟨N, _, _, hN⟩ := detect_length x
  obtain ⟨M, _, _, hM⟩ := detect_length (x * α x)
  obtain ⟨K, _, _, hK, φ, hφ⟩ := refine_quotient ψ ((π.comp (base I)).ker ⊓ (N ⊓ M))
  obtain ⟨hp, hKM⟩ := le_inf_iff.mp hK
  obtain ⟨_, _, w, _, hw⟩ := project_solution hs h K φ hφ hp
  let p := QuotientGroup.mk' K
  have hx' := hN K (hKM.trans inf_le_left)
  have hx2 := hM K (hKM.trans inf_le_right)
  rw [map_mul, project_equivariant hs p hφ, cyclic_minimal hs hx, ← hx'] at hx2
  have hle := (axis_min_label (signedAut_spec ..) (project I p x) w 1 hx2
    (hx'.symm ▸ Nat.pos_of_ne_zero hx0)).1
  rw [hw] at hle
  exact hx'.symm.trans_le (hle.trans (project_le _ _))

end ProjectControl

section Labels

variable {G D : Type} [Group G] [Group D] {α : MulAut G}

private theorem affine_hom {β : MulAut D} (p : G →* D) (hp : ∀ w, p (α w) = β (p w))
    (a b w : G) (j : ℤ) : p ((affine α a b ^ j) w) = (affine β (p a) (p b) ^ j) (p w) :=
  transport_iter _ _ p (fun v => by simp only [affine_apply, map_mul, hp]) j w

private theorem affine_power (α : MulAut G) (a b : G) (m : ℕ) :
    ∃ c d, affine α a b ^ m = affine (α ^ m) c d := by
  induction m with
  | zero => exact ⟨1, 1, by ext x; simp [affine_apply]⟩
  | succ m ih =>
    obtain ⟨c, d, h⟩ := ih
    refine ⟨a * α c, α d * b, ?_⟩
    rw [pow_succ', h, pow_succ']
    apply Equiv.ext
    intro x
    simp only [Equiv.Perm.mul_apply, affine_apply, MulAut.mul_apply, map_mul]
    group

omit [Group D] in
private theorem constrained_orbit [IsFreeGroup G] [Group.FG G] [Finite D]
    (α : MulAut G) (a b u v : G) (σ : Equiv.Perm D) (c d : D)
    (h : ∀ N : Subgroup G, ∀ [N.Normal] [N.FiniteIndex], ∃ j : ℤ,
      QuotientGroup.mk' N ((affine α a b ^ j) u) = QuotientGroup.mk' N v ∧ (σ ^ j) c = d) :
    ∃ j : ℤ, (affine α a b ^ j) u = v ∧ (σ ^ j) c = d := by
  classical
  let m := orderOf σ
  have hm : 0 < (m : ℤ) := by exact_mod_cast orderOf_pos σ
  let τ := affine α a b
  have hr : ∃ r : Fin m, (σ ^ r.val) c = d ∧
      ∀ N : Subgroup G, ∀ [N.Normal] [N.FiniteIndex], ∃ j : ℤ,
        QuotientGroup.mk' N (((τ ^ m) ^ j) ((τ ^ r.val) u)) = QuotientGroup.mk' N v := by
    by_contra! hn
    have hsep : ∀ r : Fin m, ∃ N : Subgroup G, ∃ (_ : N.Normal) (_ : N.FiniteIndex),
        ∀ j : ℤ, (σ ^ r.val) c = d →
          QuotientGroup.mk' N (((τ ^ m) ^ j) ((τ ^ r.val) u)) ≠ QuotientGroup.mk' N v := by
      intro r
      by_cases he : (σ ^ r.val) c = d
      · obtain ⟨N, hn, hf, hN⟩ := hn r he
        exact ⟨N, hn, hf, fun j _ => hN j⟩
      · exact ⟨⊤, inferInstance, inferInstance, fun _ h' => (he h').elim⟩
    choose N hN hf hsep using hsep
    have : (⨅ r, N r).Normal := Subgroup.normal_iInf_normal hN
    have : (⨅ r, N r).FiniteIndex := Subgroup.finiteIndex_iInf hf
    obtain ⟨i, hi, hσ⟩ := h (⨅ r, N r)
    have h0 := Int.emod_nonneg i hm.ne'
    have h1 := Int.emod_lt_of_pos i hm
    let r : Fin m := ⟨(i % (m : ℤ)).toNat, by omega⟩
    have hr : (r.val : ℤ) = i % (m : ℤ) := Int.toNat_of_nonneg h0
    have key {A : Type} [Group A] (x : A) :
        (x ^ m) ^ (i / (m : ℤ)) * x ^ r.val = x ^ i := by
      rw [← zpow_natCast x m, ← zpow_mul, ← zpow_natCast x r.val, hr, ← zpow_add,
        add_comm, Int.emod_add_mul_ediv]
    have he := key σ
    rw [show σ ^ m = 1 from pow_orderOf_eq_one _, one_zpow, one_mul] at he
    apply hsep r (i / (m : ℤ)) (by rwa [he])
    rw [← Equiv.Perm.mul_apply, key]
    exact QuotientGroup.eq.mpr (Subgroup.mem_iInf.mp (QuotientGroup.eq.mp hi) r)
  obtain ⟨r, hc, hr⟩ := hr
  obtain ⟨e, f, he⟩ := affine_power α a b m
  have he' : τ ^ m = affine (α ^ m) e f := he
  rw [he'] at hr
  obtain ⟨j, hj⟩ := affine_closed _ _ _ _ _ hr
  rw [← he'] at hj
  refine ⟨m * j + r.val, ?_, ?_⟩
  · rwa [zpow_add, zpow_mul, zpow_natCast, zpow_natCast, Equiv.Perm.mul_apply]
  · rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast, show σ ^ m = 1 from pow_orderOf_eq_one _,
      one_zpow, one_mul, hc]

end Labels

section AxisLabel

variable {A I : Type} [Group A] {α : MulAut (Extension A I)}
    {ψ : MulAut A} {L : I × Bool → A}

variable [DecidableEq A] [DecidableEq I]

private theorem heading_backward (hs : Signed ψ L α) {x : Extension A I} {s : I × Bool}
    (hx : Heading 1 s (turnStep ψ α (L s) x)) : Heading 1 s x := by
  have he : distBase (turnStep ψ α (L s) x) = distBase x := by
    rw [turnStep_apply hs, base_twist_length hs, signed_isometry hs]
  have h0 : 0 < distBase x := by unfold Heading at hx; omega
  obtain ⟨a, t, h⟩ := exists_heading x h0
  rw [turnStep_apply hs] at hx
  obtain ⟨ha, ht⟩ := heading_unique (heading_twist hs (heading_act hs h) (L s)) hx
  subst t
  have ha' : ψ a = 1 := by
    rw [inv_mul_eq_one, eq_comm] at ha
    exact mul_right_cancel (ha.trans (one_mul _).symm)
  rwa [(map_eq_one_iff ψ ψ.injective).mp ha'] at h

/- The integral iterates of the turn at a letter keep the first letter. -/
private theorem heading_int (hs : Signed ψ L α) {x : Extension A I} {s : I × Bool}
    (hx : Heading 1 s x) (j : ℤ) : Heading 1 s ((turnStep ψ α (L s) ^ j) x) := by
  induction j using Int.induction_on with
  | zero => rw [zpow_zero]; exact hx
  | succ i ih =>
    rw [zpow_add, zpow_one, (Commute.self_zpow _ _).symm.eq, Equiv.Perm.mul_apply,
      turnStep_apply hs]
    simpa using heading_twist hs (heading_act hs ih) (L s)
  | pred i ih =>
    apply heading_backward hs
    rw [← Equiv.Perm.mul_apply, (Commute.self_zpow _ _).eq, ← zpow_add_one, sub_add_cancel]
    exact ih

/- Two prefixes with the same number of letters at which the twisted conjugate starts with a letter
are equal. -/
private theorem same_prefix (hs : Signed ψ L α) {x p q : Extension A I} {s t : I × Bool}
    (hp : distBase p + distBase (p⁻¹ * x) = distBase x)
    (hq : distBase q + distBase (q⁻¹ * x) = distBase x)
    (he : distBase p = distBase q)
    (h1 : Heading 1 s (twist α p x)) (h2 : Heading 1 t (twist α q x)) : p = q := by
  obtain ⟨b, rfl⟩ := along_unique x p q hp hq he
  rw [twist_mul] at h2
  have hb := (heading_unique (heading_twist hs h1 b) h2).1
  rw [mul_one, inv_eq_one] at hb
  rw [hb, map_one, mul_one]

end AxisLabel

section PositiveControl

variable {A I D : Type} [Group A] [Group D] {α : MulAut (Extension A I)}
    {ψ : MulAut A} {L : I × Bool → A} {x y : Extension A I} {s : I × Bool}
    {π : Extension A I →* D} {β : MulAut D} {a : D}

private theorem project_factor_act (hs : Signed ψ L α) (hπ : ∀ w, π (α w) = β (π w))
    {Q : Type} [Group Q] (p : A →* Q) (hp : Function.Surjective p)
    (φ : MulAut Q) (hφ : ∀ a, p (ψ a) = φ (p a))
    (ρ : Extension Q I →* D) (hρ : ∀ w, ρ (project I p w) = π w) :
    ∀ v, ρ (signedAut φ (p ∘ L) v) = β (ρ v) := by
  let σ := signedAut φ (p ∘ L)
  have hcomp (w : Extension A I) : ρ (σ (project I p w)) = β (ρ (project I p w)) := by
    rw [← project_equivariant hs p hφ, hρ, hρ, hπ]
  have hh : ρ.comp σ.toMonoidHom = β.toMonoidHom.comp ρ := by
    apply hom_ext
    · intro q
      obtain ⟨b, rfl⟩ := hp q
      rw [← project_base]
      exact hcomp _
    · intro i
      rw [← project_letter p]
      exact hcomp _
  exact DFunLike.congr_fun hh

variable [DecidableEq A] [DecidableEq I]

private theorem projected_hit_control (hs : Signed ψ L α) (hπ : ∀ w, π (α w) = β (π w))
    {Q : Type} [Group Q] [DecidableEq Q] (p : A →* Q) (hp : Function.Surjective p)
    (φ : MulAut Q) (hφ : ∀ a, p (ψ a) = φ (p a))
    (ρ : Extension Q I →* D) (hρ : ∀ w, ρ (project I p w) = π w)
    (hx : distBase (x * α x) = 2 * distBase x) (hx0 : 0 < distBase x)
    (hy : Heading 1 s y) (hle : distBase y ≤ distBase x)
    (P : Fin (distBase x + 1) → Extension A I)
    (hP : ∀ k, distBase (P k) = k.val ∧ distBase (P k) + distBase ((P k)⁻¹ * x) = distBase x ∧
      ∃ t, Heading 1 t (twist α (P k) x))
    (hd : distBase (project I p x) = distBase x) (hdy : distBase (project I p y) = distBase y)
    (hd2 : distBase (project I p (x * α x)) = distBase (x * α x))
    (w : Extension Q I) (hw : ρ w = a)
    (he : twist (signedAut φ (p ∘ L)) w (project I p x) = project I p y) :
    ∃ k, ∃ j : ℤ, project I p ((turnStep ψ α (L s) ^ j) y) = project I p (twist α (P k) x) ∧
      (affine β (π x) (π (base I (L s))) ^ j) a = π (P k) := by
  let σ := signedAut φ (p ∘ L)
  let q := project I p
  have hσ := signedAut_spec φ (p ∘ L)
  have hq := project_equivariant hs p hφ
  have hh : distBase (q x * σ (q x)) = 2 * distBase (q x) := by
    simpa only [q, σ, map_mul, hq, hd, hx] using hd2
  have hhy : Heading 1 s (q y) := by simpa using heading_project p hy hdy
  obtain ⟨j, hj⟩ := (axis_min_label hσ (q x) w (p (L s)) hh (hd.symm ▸ hx0)).2
    (by rw [he, hd, hdy]; exact hle)
  let T := affine σ (q x) (base I (p (L s)))
  let v := (T ^ j) w
  change distBase v + distBase (v⁻¹ * q x) = distBase (q x) at hj
  have hv : twist σ v (q x) = (turnStep φ σ (p (L s)) ^ j) (q y) := by
    dsimp only [v, T]
    rw [twist_affine_iter hσ, he]
  have hvh : Heading 1 s (twist σ v (q x)) := by rw [hv]; exact heading_int hσ hhy j
  let k : Fin (distBase x + 1) := ⟨distBase v, by dsimp [q] at hj; omega⟩
  obtain ⟨hpk, hpk', t, ht⟩ := hP k
  obtain ⟨h1, h2⟩ := segment_project p hd hpk'
  have heq : q (twist α (P k) x) = twist σ (q (P k)) (q x) := by
    simp [q, σ, twist_apply, hq]
  have hlen : distBase (q (twist α (P k) x)) = distBase (twist α (P k) x) := by
    rw [heq, segment_value hσ hh (hd.symm ▸ hx0) h2, segment_value hs hx hx0 hpk', hd]
  have ht' := heading_project p ht hlen
  rw [map_one, heq] at ht'
  have hv' : q (P k) = v := same_prefix hσ h2 hj (h1.trans hpk) ht' hvh
  refine ⟨k, j, ?_, ?_⟩
  · rw [heq, hv', hv]
    apply transport_iter
    intro u
    simp only [σ, turnStep, affine_apply, map_mul, map_inv, project_base, hq, hφ]
  · have heρ := project_factor_act hs hπ p hp φ hφ ρ hρ
    have hval := congrArg ρ hv'
    dsimp only [q, v, T, σ] at hval
    rw [hρ, affine_hom ρ heρ, hρ, ← project_base, hρ, hw] at hval
    exact hval.symm

variable [Finite D] [IsFreeGroup A] [Group.FG A] [Finite I]

/- Control for the pair of `x` and `y` if `x` is minimal in its twisted conjugacy class and not in
the factor, and `y` is not longer than `x` and starts with a letter. -/
private theorem positive_control (hs : Signed ψ L α) (hπ : ∀ w, π (α w) = β (π w))
    (hx : ∀ w, distBase x ≤ distBase (twist α w x))
    (hx0 : 0 < distBase x) (hle : distBase y ≤ distBase x) (hy : Heading 1 s y)
    (h : Matches α x y π a) : ∃ z, π z = a ∧ twist α z x = y := by
  classical
  have hc := cyclic_minimal hs hx
  choose P hP using choose_prefix hs x hc hx0
  obtain ⟨_, _⟩ := extension_free (A := A) (I := I)
  let τ := affine β (π x) (π (base I (L s)))
  -- There are only finitely many prefix lengths, so one works modulo every `N`.
  have hex : ∃ k, ∀ N : Subgroup (Extension A I), ∀ [N.Normal] [N.FiniteIndex],
      ∃ j : ℤ, QuotientGroup.mk' N ((turnStep ψ α (L s) ^ j) y) =
        QuotientGroup.mk' N (twist α (P k) x) ∧ (τ ^ j) a = π (P k) := by
    by_contra! hne
    choose N hn hf hd using hne
    let M := ⨅ k, N k
    have : M.Normal := Subgroup.normal_iInf_normal hn
    have : M.FiniteIndex := Subgroup.finiteIndex_iInf hf
    have := free_residual A
    obtain ⟨X, _, _, hX⟩ := detect_length x
    obtain ⟨Y, _, _, hY⟩ := detect_length y
    obtain ⟨Z, _, _, hZ⟩ := detect_length (x * α x)
    obtain ⟨K, _, _, hK, φ, hφ⟩ := refine_quotient ψ
      ((π.comp (base I)).ker ⊓ (M.comap (base I) ⊓ X ⊓ (Y ⊓ Z)))
    obtain ⟨hp, h1⟩ := le_inf_iff.mp hK
    obtain ⟨h2, h3⟩ := le_inf_iff.mp h1
    obtain ⟨ρ, hρ, w, hw, he⟩ := project_solution hs h K φ hφ hp
    obtain ⟨k, j, hj, hr⟩ := projected_hit_control hs hπ _ (QuotientGroup.mk'_surjective K)
      φ hφ ρ hρ hc hx0 hy hle P hP (hX K (h2.trans inf_le_right))
      (hY K (h3.trans inf_le_left)) (hZ K (h3.trans inf_le_right)) w hw he
    exact hd k j (project_finer K ((h2.trans inf_le_left).trans
      (Subgroup.comap_mono (iInf_le N k))) hj) hr
  obtain ⟨k, hk⟩ := hex
  obtain ⟨j, hj, ha⟩ := constrained_orbit α (base I (L s))⁻¹ (base I (ψ (L s))) y
    (twist α (P k) x) τ a _ hk
  refine ⟨(affine α x (base I (L s)) ^ (-j)) (P k), ?_, ?_⟩
  · rw [affine_hom π hπ, ← ha]
    change (τ ^ (-j)) ((τ ^ j) a) = a
    rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
  · rw [twist_affine_iter hs, ← hj]
    change (turnStep ψ α (L s) ^ (-j)) ((turnStep ψ α (L s) ^ j) y) = y
    rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl

end PositiveControl

section LowerControl

variable {A I D : Type} [Group A] [Group D] {α : MulAut (Extension A I)}
    {ψ : MulAut A} {L : I × Bool → A}

/- Induction along the twisted conjugacies between elements of the factor: a relation compatible
with twisting in the factor and with the bridges at the letters holds at the end if it holds at the
start. -/
private theorem lower_words (hs : Signed ψ L α) (P : A → Extension A I → Prop)
    (hP : ∀ x g a, P x g → P (twist ψ a x) (g * base I a))
    (hB : ∀ s g, P (L s)⁻¹ g → P (L (s.1, !s.2))⁻¹ (g * letter A s))
    {x y : A} {w : Extension A I} (hw : twist α w (base I x) = base I y)
    (g : Extension A I) (hx : P x g) : P y (g * w) := by
  classical
  generalize hN : distBase w = n
  induction n using Nat.strong_induction_on generalizing x w g with
  | ind n ih =>
    subst n
    by_cases hz : distBase w = 0
    · rw [zero_base hz, lower_twist hs] at hw
      rw [zero_base hz, ← SemidirectProduct.inr_inj.mp hw]
      exact hP x g w.right hx
    obtain ⟨a, s, hp⟩ := exists_heading w (by omega)
    let p := step a s
    let q := base I x * α p
    have hd := signed_isometry hs
    have hp' : distBase p + distBase (p⁻¹ * w) = distBase w := by
      rw [show distBase p = 1 from step_one a s]; exact hp
    have he : base I x * α w = w * base I y := by
      rw [twist_apply, mul_assoc] at hw
      exact inv_mul_eq_iff_eq_mul.mp hw
    have hq : distBase q = distBase p := (distance_base_left _ _).trans (hd p)
    have hq' : distBase (q⁻¹ * w) = distBase (p⁻¹ * w) := by
      rw [← distance_base_right (q⁻¹ * w) y, mul_assoc, ← he]
      dsimp only [q]
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← map_inv, ← map_mul, hd]
    obtain ⟨b, hb⟩ := along_unique w p q hp' (by rw [hq, hq', hp']) hq.symm
    obtain ⟨h1, h2⟩ := lower_step hs a x s b hb
    have hr : distBase (p⁻¹ * w) < distBase w := by
      rw [show distBase p = 1 from step_one a s] at hp'
      omega
    have hnext : P (L (s.1, !s.2))⁻¹ (g * p) := by
      rw [show p = base I a * letter A s from rfl, ← mul_assoc]
      exact hB s _ (h1 ▸ hP x g a hx)
    have ht : twist α (p⁻¹ * w) (base I (L (s.1, !s.2))⁻¹) = base I y := by
      rw [← h2, ← twist_mul, mul_inv_cancel_left, hw]
    have result := ih _ hr ht (g * p) hnext rfl
    simpa [mul_assoc] using result

private theorem control_classes [Finite D] (hψ : Control ψ) (π : A →* D)
    (S : Set A) (hS : S.Finite) :
    ∃ M : Subgroup A, M.Normal ∧ M.FiniteIndex ∧ ∀ K : Subgroup A, ∀ [K.Normal], K ≤ M →
      ∀ φ : MulAut (A ⧸ K), (∀ a, QuotientGroup.mk' K (ψ a) = φ (QuotientGroup.mk' K a)) →
      ∀ x ∈ S, ∀ y ∈ S, ∀ a : A,
        twist φ (QuotientGroup.mk' K a) (QuotientGroup.mk' K x) = QuotientGroup.mk' K y →
        ∃ u, π u = π a ∧ twist ψ u x = y := by
  classical
  have : Finite S := hS.to_subtype
  let T := {t : S × S × D // ¬ ∃ a : A, π a = t.2.2 ∧ twist ψ a t.1.val = t.2.1.val}
  have he : ∀ t : T, ∃ N : Subgroup A, ∃ (_ : N.Normal) (_ : N.FiniteIndex),
      ∀ u, π u = t.1.2.2 → QuotientGroup.mk' N (twist ψ u t.1.1.val) ≠
        QuotientGroup.mk' N t.1.2.1.val := by
    intro t
    by_contra! ht
    exact t.property (hψ _ _ D π _ ht)
  choose N hn hf hN using he
  refine ⟨⨅ t, N t, Subgroup.normal_iInf_normal hn, Subgroup.finiteIndex_iInf hf, ?_⟩
  intro K hK hle φ hp x hx y hy a h
  have he : QuotientGroup.mk' K (twist ψ a x) = QuotientGroup.mk' K y := by
    simpa only [twist_apply, map_mul, map_inv, hp] using h
  by_contra! hxy
  let t : T := ⟨(⟨x, hx⟩, ⟨y, hy⟩, π a), fun ⟨w, hw, he'⟩ => hxy w hw he'⟩
  exact hN t a rfl (QuotientGroup.eq.mpr (Subgroup.mem_iInf.mp (hle (QuotientGroup.eq.mp he)) t))

/- Control of `ψ` gives detection of twisted conjugacy with prescribed residues between elements of
the factor. -/
private theorem lower_control [Finite I] [Finite D] [Group.FG A]
    (hs : Signed ψ L α) (hψ : Control ψ) {x y : A} {π : Extension A I →* D} {a : D}
    (h : Matches α (base I x) (base I y) π a) :
    ∃ w, π w = a ∧ twist α w (base I x) = base I y := by
  classical
  let S := insert x (insert y (Set.range fun s => (L s)⁻¹))
  have hx : x ∈ S := Set.mem_insert ..
  have hy : y ∈ S := by simp [S]
  have hl (s) : (L s)⁻¹ ∈ S :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self _))
  obtain ⟨M, _, _, hM⟩ := control_classes hψ (π.comp (base I)) S (by simp [S, Set.finite_range])
  obtain ⟨K, _, _, hK, φ, hp⟩ := refine_quotient ψ (M ⊓ (π.comp (base I)).ker)
  let p := QuotientGroup.mk' K
  obtain ⟨ρ, hρ, w, hw, he⟩ := project_solution hs h K φ hp (hK.trans inf_le_right)
  rw [project_base, project_base] at he
  have hu : ∀ b ∈ S, ∀ z ∈ S, ∀ r : A ⧸ K, twist φ r (p b) = p z →
      ∃ a : A, π (base I a) = ρ (base I r) ∧ twist ψ a b = z := by
    intro b hb z hz r hr
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective K r
    obtain ⟨a, ha, ha'⟩ := hM K (hK.trans inf_le_left) φ hp b hb z hz v hr
    rw [← project_base, hρ]
    exact ⟨a, ha, ha'⟩
  let P (q : A ⧸ K) (g : Extension (A ⧸ K) I) :=
    ∀ z ∈ S, ∀ r, twist φ r q = p z →
      ∃ t, π t = ρ (g * base I r) ∧ twist α t (base I x) = base I z
  have hinit : P (p x) 1 := by
    intro z hz r hr
    obtain ⟨a, ha, ha'⟩ := hu x hx z hz r hr
    exact ⟨base I a, by rw [one_mul, ha], by rw [lower_twist hs, ha']⟩
  have hP : ∀ q g b, P q g → P (twist φ b q) (g * base I b) := by
    intro q g b hg z hz r hr
    rw [← twist_mul] at hr
    rw [mul_assoc, ← map_mul]
    exact hg z hz _ hr
  have hB : ∀ s g, P ((p ∘ L) s)⁻¹ g →
      P ((p ∘ L) (s.1, !s.2))⁻¹ (g * letter (A ⧸ K) s) := by
    intro s g hg z hz r hr
    simp only [Function.comp_apply, ← map_inv] at hg hr
    obtain ⟨t, ht, ht'⟩ := hg _ (hl s) 1 (by simp [twist_apply])
    obtain ⟨a, ha, ha'⟩ := hu _ (hl (s.1, !s.2)) _ hz r hr
    refine ⟨t * letter A s * base I a, ?_, ?_⟩
    · rw [map_one, mul_one] at ht
      have hle := hρ (letter A s)
      rw [project_letter] at hle
      rw [map_mul, map_mul, map_mul, map_mul, ha, ht, hle]
    · rw [twist_mul, twist_mul, ht', bridge hs, lower_twist hs, ha']
  have hy' : P (p y) (1 * w) := lower_words (signedAut_spec ..) P hP hB he _ hinit
  obtain ⟨t, ht, ht'⟩ := hy' _ hy 1 (by simp [twist_apply])
  exact ⟨t, by simpa [hw] using ht, ht'⟩

end LowerControl

section ControlAll

variable {G I : Type} [Group G] [Group.FG G]

private theorem refine_control (α : MulAut G) (x : G)
    (h : ∀ (y : G) (K : Type) [Group K] [Finite K] (π : G →* K)
      (β : MulAut K), (∀ w, π (α w) = β (π w)) → ∀ a : K, Matches α x y π a →
        ∃ w, π w = a ∧ twist α w x = y) : ControlAt α x := by
  intro y D _ _ π a ha
  obtain ⟨M, _, _, hM, β, hβ⟩ := refine_quotient α π.ker
  obtain ⟨r, hr, hh⟩ := ha.lift_residue M
  obtain ⟨w, hw, he⟩ := h y _ _ β hβ _ hh
  have hker : w⁻¹ * r ∈ π.ker := hM (QuotientGroup.eq.mp hw)
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hker
  exact ⟨w, hker.trans hr, he⟩

variable [IsFreeGroup G] [Finite I] {α : MulAut (Extension G I)}
    {ψ : MulAut G} {L : I × Bool → G}

private theorem exists_minimal {A : Type} [Group A] (α : MulAut A) (x : A) (d : A → ℕ) :
    ∃ r, ∀ w, d (twist α r x) ≤ d (twist α w (twist α r x)) := by
  classical
  have he : ∃ n, ∃ r, d (twist α r x) = n := ⟨_, 1, rfl⟩
  obtain ⟨r, hr⟩ := Nat.find_spec he
  refine ⟨r, fun w => ?_⟩
  rw [← twist_mul]
  exact hr.trans_le (Nat.find_min' he ⟨_, rfl⟩)

-- Detection of twisted conjugacy with prescribed residues passes from a finitely generated
-- free group to a signed extension by finitely many letters.
public theorem signed_control (hs : Signed ψ L α) (hψ : Control ψ) : Control α := by
  classical
  intro x
  obtain ⟨_, _⟩ := extension_free (A := G) (I := I)
  apply refine_control
  intro y D _ _ π β hπ a ha
  obtain ⟨r, hmu⟩ := exists_minimal α x distBase
  obtain ⟨s, hmv⟩ := exists_minimal α y distBase
  let u := twist α r x
  let v := twist α s y
  have h := ha.change r s
  change Matches α u v π _ at h
  have he : distBase u = distBase v := (length_le hs hmu h).antisymm (length_le hs hmv h.symm)
  suffices ∃ w, π w = (π r)⁻¹ * a * π s ∧ twist α w u = v by
    obtain ⟨w, hw, he⟩ := this
    exact undo_change hw he
  by_cases h0 : distBase u = 0
  · rw [zero_base h0, zero_base (he.symm.trans h0)] at h ⊢
    exact lower_control hs hψ h
  obtain ⟨b, t, hb⟩ := normalize_heading hs v (by omega)
  have hl : distBase (twist α (base I b) v) ≤ distBase u := by rw [base_twist_length hs, he]
  have h' := h.change 1 (base I b)
  rw [show twist α 1 u = u by simp [twist_apply], map_one, inv_one, one_mul] at h'
  obtain ⟨w, hw, hw'⟩ := positive_control hs hπ hmu (Nat.pos_of_ne_zero h0) hl hb h'
  exact ⟨w * (base I b)⁻¹, by rw [map_mul, map_inv, hw, mul_inv_cancel_right], by
    rw [twist_mul, hw', ← twist_mul, mul_inv_cancel]; simp [twist_apply]⟩

end ControlAll

end MathlibExt.GroupTheory.FreeByCyclic.Internal
