/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SemidirectProduct
public import MathlibExt.GroupTheory.FreeGroup.Automorphism.PlaneCharts
public import MathlibExt.GroupTheory.KourovkaNotebookShared
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic.Group
import MathlibExt.GroupTheory.BraidGroup.FreeSplit
import MathlibExt.GroupTheory.FreeByCyclic.BoundarySeparation
import MathlibExt.GroupTheory.FreeByCyclic.TwistedConjugacy

/-!
# Twisted conjugacy classes in the free group of rank two

Let `β` be an automorphism of the free group `F` of rank two that acts on the abelianization
`ℤ²` without nonzero periodic vectors. If `y` agrees with an element of the twisted conjugacy class
`{w * x * (β w)⁻¹}` modulo every normal subgroup of finite index, then `y` lies in this class.

After a twisted conjugation, `y * x⁻¹` lies in the commutator subgroup, and the question is whether
it has the form `w⁻¹ * α w` for an inner twist `α` of `β`. A radial basis of the commutator
subgroup turns the question for `α²` into one about the twisted conjugacy classes of a permutation
of the basis, which polynomial maps separate. Finite charts show that the polynomial maps needed
are seen in finite quotients of `F`. The step from `α²` back to `α` uses a homomorphism to the
group of order two.
-/

namespace MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal.Punctures

open Multiplicative
open MathlibExt.GroupTheory.FreeByCyclic.Internal (Approximates approx_translate orbitProd
  orbitProd_boundary orbitProd_mod orbitProd_translate stable_refinement twist twist_apply)

/- The element `b` lies in the kernel of the abelianization, and modulo every normal subgroup of
finite index it has the form `w⁻¹ * β w` with `w` in the kernel of the abelianization. -/
private def InKernelApprox (β : MulAut F) (b : F) :=
  pos b = 1 ∧ ∀ N : Subgroup F, ∀ [N.Normal] [N.FiniteIndex],
    ∃ w : F, pos w = 1 ∧ QuotientGroup.mk' N (w⁻¹ * β w) = QuotientGroup.mk' N b

private theorem deck_witness (β : MulAut F) (A : MulAut Deck) (h : ∀ w, pos (β w) = A (pos w))
    (b : F) (hb : Approximates β b) (n : ℕ) (hn : 0 < n)
    (N : Subgroup F) [N.Normal] [N.FiniteIndex] :
    ∃ w r, QuotientGroup.mk' N (w⁻¹ * β w) = QuotientGroup.mk' N b ∧
      displacement A (pos w) = pos b * r ^ n := by
  let : NeZero n := ⟨hn.ne'⟩
  let p := (reduceDeck n).comp pos
  obtain ⟨w, hw⟩ := hb (N ⊓ p.ker)
  have hm := QuotientGroup.eq.mp hw
  have he : p (w⁻¹ * β w) = p b := by
    have he' := MonoidHom.mem_ker.mp hm.2
    rwa [map_mul, map_inv, inv_mul_eq_one] at he'
  have ht := (reduce_eq n _ _).mp
    (show reduceDeck n (pos (w⁻¹ * β w)) = reduceDeck n (pos b) from he)
  obtain ⟨r, hr⟩ := ht
  exact ⟨w, r, QuotientGroup.eq.mpr hm.1, by
    rw [displacement_apply, ← hr, map_mul pos, map_inv pos, h, div_eq_mul_inv, mul_comm]⟩

/- If `β` has no nonzero periodic vectors, an element that has the form `w⁻¹ * β w` in every finite
quotient is twisted conjugate to an element of the kernel of the abelianization that has this form
in every finite quotient with `w` in the kernel. -/
private theorem plane_reduction (β : MulAut F) (h : ExpandingPlane β) (b : F)
    (hb : Approximates β b) : ∃ a, InKernelApprox β (a * b * (β a)⁻¹) := by
  obtain ⟨A, he, ha⟩ := h
  obtain ⟨d, hd, B, hB, hB'⟩ := dilate (displacement A)
    (displacement_inj (by simpa using ha 1 Nat.one_pos))
  obtain ⟨w, r, _, hh⟩ := deck_witness β A he b hb d hd ⊤
  let v := strand (pos w / B r)
  have hv : displacement A (pos v) = pos b := by
    rw [show v = _ from rfl, pos_strand, map_div, hh, hB, mul_div_cancel_right]
  let c := v * b * (β v)⁻¹
  have hc : pos c = 1 := by
    rw [show c = _ from rfl, map_mul, map_mul, map_inv, he, ← hv, displacement_apply,
      div_eq_mul_inv, mul_comm (A _), ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel]
  refine ⟨v, hc, ?_⟩
  intro N _ _
  let Q := F ⧸ N
  let s := Nat.card Q
  have hs : 0 < s := Nat.card_pos
  obtain ⟨t, u, ht, hu⟩ := deck_witness β A he c (approx_translate hb v) (d*s)
    (Nat.mul_pos hd hs) N
  rw [hc, one_mul] at hu
  have hp : pos t = B u ^ s := by
    apply (pow_left_inj hd.ne').mp
    rw [← hB', hu, map_pow, ← pow_mul, mul_comm s]
  let g := strand (B u)
  let π := QuotientGroup.mk' N
  have hk (z : F) : π (z ^ s) = 1 := by rw [map_pow]; exact pow_card_eq_one'
  refine ⟨t * (g ^ s)⁻¹, ?_, ?_⟩
  · rw [map_mul, map_inv, map_pow, hp, show pos g = B u from pos_strand _, mul_inv_cancel]
  · rw [← ht]
    change π _ = π _
    rw [map_mul β, map_inv β, map_pow β]
    simp only [map_mul π, map_inv π, hk, inv_one, mul_one]

namespace Radial
variable {β : MulAut F} (R : Radial β)

/- A positive power of the affine permutation has at most one fixed point. -/
private theorem per_eq {n : ℕ} (hn : 0 < n) {i j : Deck}
    (hi : (R.perm ^ n) i = i) (hj : (R.perm ^ n) j = j) : i = j := by
  apply div_eq_one.mp
  apply R.expanding n hn
  rw [← R.diff_power, hi, hj]

/- A fixed point of a positive power of the affine permutation is fixed by the permutation. -/
private theorem per_fixed {n : ℕ} (hn : 0 < n) {i : Deck}
    (hi : (R.perm ^ n) i = i) : R.perm i = i := by
  apply R.per_eq hn _ hi
  rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply, hi]

/- A nontrivial element conjugate to its image under `turn` is conjugate to a power of a fixed
generator. -/
private theorem fixed_image {w : K} (h : IsConj (R.turn w) w) (hw : w ≠ 1) :
    ∃ i m, R.perm i = i ∧ IsConj w (FreeGroup.of i ^ (m : ℤ)) := by
  obtain ⟨u, hu⟩ := isConj_iff.mp h
  have hp {i : Deck} (hi : ∃ n, 0 < n ∧ (R.perm ^ 2 : Equiv.Perm Deck)^[n] i = i) :
      R.perm i = i := by
    obtain ⟨n, hn, hi⟩ := hi
    exact R.per_fixed (Nat.mul_pos two_pos hn) (by rwa [pow_mul, ← Equiv.Perm.iterate_eq_pow])
  rcases BraidGroup.fixed_eq_conj (fun _ : Unit => (MulAut.conj u).toMonoidHom.comp R.turn)
    (fun _ => (R.perm ^ 2 : Equiv.Perm Deck)) (fun _ => Equiv.injective _)
    (fun _ i => ⟨u, by simp [turn]⟩) (fun _ => hu) (Q := Set.univ) (by simp)
    (fun i _ j _ hi hj => R.per_eq Nat.one_pos (by rw [pow_one, hp (hi ())])
      (by rw [pow_one, hp (hj ())])) with he | ⟨i, k, m, hi, he⟩
  · exact absurd he hw
  · exact ⟨i, m, hp (hi ()), (isConj_iff.mpr ⟨k, he.symm⟩).symm⟩

private theorem to_fixed_image {c : F} (hc : pos c = 1) (h : β c = c⁻¹) (hne : c ≠ 1) :
    ∃ i m, R.perm i = i ∧ ∃ u, c = R.j (u * FreeGroup.of i ^ (m : ℤ) * u⁻¹) := by
  obtain ⟨w, rfl⟩ := R.lift hc
  have hw : w ≠ 1 := by intro he; simp [he] at hne
  have he : IsConj (R.turn w) w := by
    refine isConj_iff.mpr ⟨R.x, R.inj ?_⟩
    change R.j (R.x * FreeGroup.map (R.perm ^ 2 : Equiv.Perm Deck) w * R.x⁻¹) = _
    rw [← R.action, pow_two, MulAut.mul_apply, h, map_inv, h, inv_inv]
  obtain ⟨i, m, hi, hconj⟩ := R.fixed_image he hw
  obtain ⟨u, hu⟩ := isConj_iff.mp hconj.symm
  exact ⟨i, m, hi, u, by rw [hu]⟩

end Radial

private theorem bit_sq (x : Bit) : x ^ 2 = 1 := by
  apply toAdd.injective
  rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, toAdd_one]

private theorem bit_inv (x : Bit) : x⁻¹ = x := by
  have h := bit_sq x
  rw [pow_two] at h
  exact inv_eq_of_mul_eq_one_right h

/- Count every square once modulo two. Inverting a square leaves its weight unchanged. -/
private def shade (_ : Deck) : Bit := ofAdd 1

/- With values in a commutative group, the scan of a conjugate `loopAt w` of the commutator is the
value of `f` at the point of `w`. -/
private theorem scan_loop {G : Type} [CommGroup G] (f : Deck → G) (w : F) :
    scan f (loopAt w) 1 = f (pos w) := by
  rw [loopAt, scan_conj, mul_comm (scan _ _ _), mul_inv_cancel_right]

private theorem shade_peripheral {β : MulAut F} (R : Radial β)
    (w : F) : scan shade (β (loopAt w)) 1 = scan shade (loopAt w) 1 := by
  obtain ⟨u, _, he⟩ := R.peripheral
  rcases he with he | he
  · have hh : β (loopAt w) = loopAt (β w * u) := by
      rw [loopAt, loopAt, map_mul, map_mul, map_inv, he]; group
    rw [hh, scan_loop, scan_loop]; rfl
  · have hh : β (loopAt w) = (loopAt (β w * u))⁻¹ := by
      rw [loopAt, loopAt, map_mul, map_mul, map_inv, he]; group
    have hn := scan_inv shade (loopAt (β w * u)) 1
    have hz : pos (loopAt (β w * u)) = 1 := by
      rw [loopAt, map_mul, map_mul, map_inv, pos_c, mul_one, mul_inv_cancel]
    rw [hz, one_mul, bit_inv] at hn
    rw [hh, hn, scan_loop, scan_loop]; rfl

private theorem shade_invariant {β : MulAut F} (R : Radial β)
    {w : F} (hw : pos w = 1) : scan shade (β w) 1 = scan shade w 1 := by
  obtain ⟨v, rfl⟩ := R.lift hw
  let J := β.toMonoidHom.comp R.j
  have hJ : ∀ x, pos (J x) = 1 := fun x => by
    change pos (β _) = _; rw [R.equiv, R.zero, map_one]
  have he : decoder shade J hJ = decoder shade R.j R.zero := by
    apply FreeGroup.ext_hom
    intro j
    obtain ⟨g, _, hg⟩ := R.basis j
    change scan shade (β (R.j _)) 1 = scan shade (R.j _) 1
    rw [hg]; exact shade_peripheral R g
  exact DFunLike.congr_fun he v

private theorem shade_boundary {β : MulAut F} (R : Radial β)
    {c : F} (hb : InKernelApprox β c) : scan shade c 1 = 1 := by
  obtain ⟨Q, _, _, ρ, _, he⟩ := scan_quotient (by decide : 0 < 1) (by decide : 0 < 2)
    (f := shade) (fun _ _ _ => rfl) bit_sq
  obtain ⟨w, hw, hm⟩ := hb.2 ρ.ker
  have h := QuotientGroup.eq.mp hm
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h
  have hinv := scan_inv shade w 1
  rw [hw, one_mul] at hinv
  rw [← he _ _ h, scan_mul, map_inv pos, hw, inv_one, one_mul, hinv, shade_invariant R hw,
    inv_mul_cancel]

/- An element with trivial orbit product of length two that has the form `w⁻¹ * β w` in every
finite quotient, with `w` in the kernel of the abelianization, has this form. -/
private theorem norm_two {β : MulAut F} (R : Radial β) (c : F) (hb : InKernelApprox β c)
    (hn : orbitProd β c 2 = 1) : ∃ w, w⁻¹ * β w = c := by
  by_cases h : c = 1
  · exact ⟨1, by simp [h]⟩
  have hc : β c = c⁻¹ := by
    have he : c * β c = 1 := by simpa [orbitProd] using hn
    exact (inv_eq_of_mul_eq_one_right he).symm
  obtain ⟨i, m, _, u, hu⟩ := R.to_fixed_image hb.1 hc h
  have hz := shade_boundary R hb
  rw [hu] at hz
  let q := decoder shade R.j R.zero
  have hq : q (FreeGroup.of i) = ofAdd 1 := by
    obtain ⟨w, hw, he⟩ := R.basis i
    change scan shade (R.j _) 1 = _
    rw [he, show w * meridian * w⁻¹ = loopAt w from rfl, scan_loop, hw]
    simp [shade]
  change q _ = 1 at hz
  rw [map_mul, map_mul, map_zpow, map_inv, hq, mul_comm (q u), mul_inv_cancel_right] at hz
  have hm := congrArg toAdd hz
  simp only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one, toAdd_one] at hm
  have hd : (2 : ℤ) ∣ m := by
    simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub (0 : ℤ) m 2).mp (by simpa using hm.symm)
  obtain ⟨k, rfl⟩ := hd
  let g := R.j (u * FreeGroup.of i ^ k * u⁻¹)
  have hg : c = g ^ 2 := by
    rw [hu, mul_comm (2 : ℤ), zpow_mul, zpow_two, show g = _ from rfl, ← map_pow,
      pow_two]; congr 1; group
  have hi' : β g = g⁻¹ := by
    apply (pow_left_inj (by decide : (2 : ℕ) ≠ 0)).mp
    rw [← map_pow, ← hg, hc, inv_pow, hg]
  exact ⟨g⁻¹, by rw [inv_inv, map_inv, hi', inv_inv, hg, pow_two]⟩

section Closed

variable {β : MulAut F}

private theorem kernel_translate {b : F} (h : InKernelApprox β b) (a : F) (ha : pos a = 1)
    (hβ : pos (β a) = 1) : InKernelApprox β (a * b * (β a)⁻¹) := by
  refine ⟨by simp [h.1, ha, hβ], ?_⟩
  intro N _ _
  obtain ⟨w, hw, hw'⟩ := h.2 N
  refine ⟨w * a⁻¹, by simp [hw, ha], ?_⟩
  rw [map_mul (QuotientGroup.mk' N) (a * b), map_mul (QuotientGroup.mk' N) a, ← hw']
  simp [mul_assoc]

private theorem Radial.approx_square (R : Radial β) {b : F} (hb : InKernelApprox β b)
    {y : K} (hy : R.j y = orbitProd β b 2 * R.j R.x)
    (N : Subgroup F) [N.Normal] [N.FiniteIndex] :
    ∃ w : K, QuotientGroup.mk' N
      (R.j (w⁻¹ * R.x * FreeGroup.map (R.perm ^ 2 : Equiv.Perm Deck) w)) =
      QuotientGroup.mk' N (R.j y) := by
  obtain ⟨M, _, _, hm, hi⟩ := stable_refinement N
  obtain ⟨g, hg, he⟩ := hb.2 M
  obtain ⟨w, rfl⟩ := R.lift hg
  have ht := orbitProd_mod M (fun x hx => (hi β x).mp hx) he 2
  rw [orbitProd_boundary] at ht
  have hN : QuotientGroup.mk' N ((R.j w)⁻¹ * (β ^ 2) (R.j w)) =
      QuotientGroup.mk' N (orbitProd β b 2) := QuotientGroup.eq.mpr (hm (QuotientGroup.eq.mp ht))
  refine ⟨w, ?_⟩
  rw [hy, map_mul (QuotientGroup.mk' N) (orbitProd _ _ _), ← hN, ← map_mul, R.action]
  simp [mul_assoc]

private theorem Charts.test {R : Radial β} {b : F} (hb : InKernelApprox β b)
    {y : K} (hy : R.j y = orbitProd β b 2 * R.j R.x) (C : Charts R y)
    (f g : FreeGroup C.I → ZMod 5) (vf : C.V f) (vg : C.V g) :
    ∃ w, f (twist C.α w (C.erase R.x)) = f (C.erase y) ∧
      g (shift C.α (C.erase R.x) (C.erase y) w) = g w := by
  obtain ⟨B, _, s, hs⟩ := C.visible _ vf
  obtain ⟨A, _, t, ht⟩ := C.visible _ vg
  obtain ⟨w, hw⟩ := R.approx_square hb hy (screen s ⊓ screen t)
  have hm := QuotientGroup.eq.mp hw
  refine ⟨C.erase w, ?_, ?_⟩
  · have e := hs _ _ (QuotientGroup.eq.mpr hm.1)
    simpa only [map_mul, map_inv, C.down, twist_apply] using e
  · have e : QuotientGroup.mk' (screen t)
        (R.j (w⁻¹ * R.x * FreeGroup.map (R.perm ^ 2 : Equiv.Perm Deck) w)) =
        QuotientGroup.mk' (screen t) (R.j y) := QuotientGroup.eq.mpr hm.2
    let u := R.x * FreeGroup.map (R.perm ^ 2 : Equiv.Perm Deck) w * y⁻¹
    have h : QuotientGroup.mk' (screen t) (R.j u) = QuotientGroup.mk' (screen t) (R.j w) := by
      unfold u
      rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, ← e]
      simp only [map_mul, map_inv]
      group
    simpa only [u, shift, map_mul, map_inv, C.down] using ht _ _ h

private theorem Radial.square (R : Radial β) {b : F} (hb : InKernelApprox β b) :
    ∃ w : K, (R.j w)⁻¹ * (β ^ 2) (R.j w) = orbitProd β b 2 := by
  obtain ⟨y, hy⟩ := R.lift (b := orbitProd β b 2 * R.j R.x)
    (by simp [orbitProd, R.zero, hb.1, R.equiv])
  obtain ⟨C⟩ := finite_charts R y
  obtain ⟨u, hu⟩ := (C.grid.windows C.stable C.readout).close C.stable C.hx C.hy C.moves
    C.shiftClosed C.twistClosed C.constants (Charts.test hb hy C)
  have he := congrArg C.restore hu
  rw [twist_apply, map_mul, map_mul, map_inv, C.keepX, C.keepY, C.up] at he
  refine ⟨C.restore u, ?_⟩
  rw [R.action, ← map_inv, ← map_mul, ← mul_assoc, ← mul_assoc, he, map_mul, map_inv, hy]
  group

/- If `β` acts on `ℤ²` without nonzero periodic vectors, an element that has the form `w⁻¹ * β w`
in every finite quotient has this form. -/
private theorem boundary_plane (β : MulAut F) (h : ExpandingPlane β) (b : F)
    (hb : Approximates β b) : ∃ w, w⁻¹ * β w = b := by
  obtain ⟨R⟩ := radial_basis β h
  obtain ⟨a, ha⟩ := plane_reduction β h b hb
  obtain ⟨w, hw⟩ := R.square ha
  obtain ⟨r, hr⟩ := norm_two R _
    (kernel_translate ha (R.j w) (R.zero w) (by rw [R.equiv, R.zero, map_one]))
    (by rw [orbitProd_translate, ← hw]; group)
  refine ⟨r * (R.j w * a), ?_⟩
  rw [map_mul, mul_inv_rev, mul_assoc, ← mul_assoc r⁻¹, hr, map_mul]
  group

end Closed


/- The hypothesis of the theorems below on `φ` passes to every nonzero integral power of `φ`. -/
private theorem aperiodic_zpow (φ : MulAut F)
    (hφ : ∀ m : ℕ, 0 < m → ∀ w, w⁻¹ * (φ ^ m) w ∈ commutator F → w ∈ commutator F) {k : ℤ}
    (hk : k ≠ 0) (m : ℕ) (hm : 0 < m) (w : F) (hw : w⁻¹ * ((φ ^ k) ^ m) w ∈ commutator F) :
    w ∈ commutator F := by
  rw [← zpow_natCast, ← zpow_mul] at hw
  have hkm : k * m ≠ 0 := mul_ne_zero hk (by exact_mod_cast hm.ne')
  obtain ⟨n, hn, he | he⟩ : ∃ n : ℕ, 0 < n ∧ (k * m = n ∨ k * m = -n) :=
    ⟨(k * m).natAbs, Int.natAbs_pos.mpr hkm, Int.natAbs_eq (k * m)⟩
  · rw [he, zpow_natCast] at hw
    exact hφ n hn w hw
  · rw [he, zpow_neg, zpow_natCast] at hw
    apply hφ n hn w
    have hc := ((commutator F).characteristic_iff_comap_eq.mp inferInstance (φ ^ n)).ge hw
    simpa using inv_mem hc

end MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal.Punctures

open MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal.Punctures in
/-- **The twisted conjugacy classes of an automorphism of $F_2$ without nontrivial periodic vectors
on the abelianization are closed in the profinite topology.** Let $F$ be the free group with basis
$a, b$ and $\beta$ an automorphism of $F$ such that no positive power of the automorphism that
$\beta$ induces on the abelianization of $F$ fixes a nontrivial element. Let $x, y \in F$, and
suppose that for every normal subgroup $N$ of finite index in $F$ there is $w \in F$ with $w x
\beta(w)^{-1} y^{-1} \in N$. Then there is $w \in F$ with $w x \beta(w)^{-1} = y$.

See also F. Dahmani, S. Hughes, M. Kudlinska and N. Touikan,
arXiv:2509.22346v2 (2026) (not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem FreeGroup.exists_twisted_eq_of_fin_two (β : MulAut (FreeGroup (Fin 2)))
    (hβ : ∀ m : ℕ, 0 < m → ∀ w, w⁻¹ * (β ^ m) w ∈ commutator (FreeGroup (Fin 2)) →
      w ∈ commutator (FreeGroup (Fin 2))) {x y : FreeGroup (Fin 2)}
    (h : ∀ N : Subgroup (FreeGroup (Fin 2)), N.Normal → N.FiniteIndex →
      ∃ w, w * x * (β w)⁻¹ * y⁻¹ ∈ N) : ∃ w, w * x * (β w)⁻¹ = y := by
  obtain ⟨A, hA, ha⟩ := expanding_of_commutator hβ
  obtain ⟨u, hu⟩ := boundary_plane (MulAut.conj x * β) ⟨A, fun w => by
      rw [MulAut.mul_apply, MulAut.conj_apply, _root_.map_mul, _root_.map_mul, _root_.map_inv, hA,
        mul_comm (pos x), mul_inv_cancel_right], ha⟩ (y * x⁻¹) (by
    intro N _ _
    obtain ⟨w, hw⟩ := h N ‹_› ‹_›
    refine ⟨w⁻¹, QuotientGroup.eq.mpr ?_⟩
    convert ‹N.Normal›.conj_mem _ (N.inv_mem hw) (x * (w * x * (β w)⁻¹)⁻¹) using 1
    simp only [MulAut.mul_apply, MulAut.conj_apply, _root_.map_inv]
    group)
  refine ⟨u⁻¹, ?_⟩
  rw [MulAut.mul_apply, MulAut.conj_apply] at hu
  rw [_root_.map_inv, inv_inv]
  calc u⁻¹ * x * β u = u⁻¹ * (x * β u * x⁻¹) * x := by group
    _ = y := by rw [hu]; group

open MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal.Punctures in
/-- **Mapping tori of automorphisms of $F_2$ without nontrivial periodic vectors on the
abelianization are conjugacy separable.** Let $F$ be the free group of rank two and $\varphi$ an
automorphism of $F$ such that no positive power of the automorphism that $\varphi$ induces on the
abelianization of $F$ fixes a nontrivial element. Let $G = F \rtimes_\varphi \mathbb{Z}$ be the
semidirect product in which the generator $1$ of $\mathbb{Z}$ acts on $F$ as $\varphi$. If the
images of two elements of $G$ are conjugate in $G/N$ for every normal subgroup $N$ of finite index
in $G$, then the two elements are conjugate in $G$.

See also E. Hamilton, H. Wilton and P. Zalesskii,
J. London Math. Soc. (2) 87 (2013) (not read; unverified).

See also F. Dahmani, S. Hughes, M. Kudlinska and N. Touikan,
arXiv:2509.22346v2 (2026) (not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem FreeGroup.isConjugacySeparable_semidirectProduct_of_fin_two_hyperbolic
    (φ : MulAut (FreeGroup (Fin 2)))
    (hφ : ∀ m : ℕ, 0 < m → ∀ w, w⁻¹ * (φ ^ m) w ∈ commutator (FreeGroup (Fin 2)) →
      w ∈ commutator (FreeGroup (Fin 2))) :
    MathlibExt.GroupTheory.KourovkaNotebookShared.IsConjugacySeparable
      (FreeGroup (Fin 2) ⋊[zpowersHom (MulAut (FreeGroup (Fin 2))) φ] Multiplicative ℤ) := by
  exact FreeGroup.isConjugacySeparable_semidirectProduct_of_twisted φ fun k hk x y h =>
    FreeGroup.exists_twisted_eq_of_fin_two (φ ^ k) (aperiodic_zpow φ hφ hk) h
