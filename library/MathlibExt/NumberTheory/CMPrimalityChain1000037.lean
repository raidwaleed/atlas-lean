/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBound
public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
open WeierstrassCurve Affine
private abbrev W {k : Type*} [Field k] (a b : k) : WeierstrassCurve k := ⟨0,0,0,a,b⟩
section
variable {R k : Type*} [CommRing R] [Field k] [DecidableEq k] (f : R →+* k) (a b : R)
omit [DecidableEq k] in
private lemma smooth (i : R) (h : (-16 * (4 * a ^ 3 + 27 * b ^ 2)) * i = 1) :
    (W (f a) (f b)).IsElliptic := by
  have m := congrArg f h; simp only [map_mul,map_neg,map_ofNat,map_add,map_pow,map_one] at m
  rw [isElliptic_iff,isUnit_iff_ne_zero]; intro z
  have d : (W (f a) (f b)).Δ= -16*(4*f a^3+27*f b^2) := by
    simp [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]; ring
  rw [d] at z; rw [z,zero_mul] at m; exact zero_ne_one m
variable [(W (f a) (f b)).IsElliptic]
omit [DecidableEq k] in
/-- If `y ^ 2 = x ^ 3 + a * x + b` in `R` and the curve `Y ^ 2 = X ^ 3 + f a * X + f b` over `k` is
elliptic, then `(f x, f y)` is a nonsingular point of that curve. -/
private lemma nonsingular_map (x y : R) (on : y ^ 2 = x ^ 3 + a * x + b) :
    (W (f a) (f b)).toAffine.Nonsingular (f x) (f y) :=
  equation_iff_nonsingular.mp (by
    rw [equation_iff]
    simpa [W] using congrArg f on)
private def pt (x y : R) (on : y ^ 2 = x ^ 3 + a * x + b) : (W (f a) (f b)).toAffine.Point :=
  .some (f x) (f y) (nonsingular_map f a b x y on)
private lemma addCert (x y z w u v m i : R) (eP : y ^ 2 = x ^ 3 + a * x + b)
    (eQ : w ^ 2 = z ^ 3 + a * z + b)
    (eS : v ^ 2 = u ^ 3 + a * u + b) (ex : u = m ^ 2 - x - z) (ey : v = m * (x - u) - y)
    (op : ((x - z) * i = 1 ∧ (x - z) * m = y - w) ∨
      (x = z ∧ y = w ∧ (2 * y) * i = 1 ∧ (2 * y) * m = 3 * x ^ 2 + a)) :
    pt f a b x y eP + pt f a b z w eQ = pt f a b u v eS := by
  let E := (W (f a) (f b)).toAffine
  have nx : f u=(f m)^2-f x-f z := by simpa using congrArg f ex
  have ny : f v=f m*(f x-f u)-f y := by simpa using congrArg f ey
  have no : ¬(f x=f z ∧ f y=E.negY (f z) (f w)) := by
    rintro ⟨h,k⟩; change f y= -f w-0*f z-0 at k; simp only [zero_mul,sub_zero] at k
    rcases op with ⟨inv,_⟩|⟨_,rfl,inv,_⟩
    · have e := congrArg f inv; simp [h] at e
    · have e := congrArg f inv; simp only [map_mul,map_ofNat,map_one] at e
      have z : 2*f y=0 := by linear_combination k
      rw [z,zero_mul] at e; exact zero_ne_one e
  have slope : E.slope (f x) (f z) (f y) (f w)=f m := by
    rcases op with ⟨inv,line⟩|⟨rfl,rfl,inv,line⟩
    · have h : f x ≠ f z := by intro h; have e := congrArg f inv; simp [h] at e
      rw [slope_of_X_ne h]; apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
      have e := congrArg f line; simpa [mul_comm] using e.symm
    · have h : f y≠E.negY (f x) (f y) := fun k ↦ no ⟨rfl,k⟩
      rw [slope_of_Y_ne rfl h]; apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
      have e := congrArg f line; simp only [map_mul,map_ofNat,map_pow,map_add] at e
      dsimp [E,W,negY]; linear_combination -e
  unfold pt; rw [Point.add_some no,Point.some.injEq]
  rw [slope]; simp only [addY,negAddY,addX,negY]; dsimp [E,W]; constructor
  · linear_combination -nx
  · rw [nx] at ny; linear_combination -ny
private lemma cancelCert (x y w : R) (eP : y ^ 2 = x ^ 3 + a * x + b)
    (eQ : w ^ 2 = x ^ 3 + a * x + b)
    (h : y = -w) : pt f a b x y eP + pt f a b x w eQ = 0 := by
  apply Point.add_of_Y_eq rfl
  simpa [W,negY] using congrArg f h
/-- One step of an addition chain on `Y ^ 2 = X ^ 3 + f a * X + f b`, assumed elliptic over `k`. Let
`(x, y)`, `(z, w)` and `(u, v)` satisfy `Y ^ 2 = X ^ 3 + a * X + b` in `R`. If `j • P` and `l • P`
are the images of `(x, y)` and `(z, w)`, if `j + l = n`, and if the slope `m` and the inverse `i`
certify in `R` that `(x, y) + (z, w) = (u, v)` (the hypotheses `ex`, `ey` and `op`), then `n • P`
is the image of `(u, v)`. -/
private lemma chainStep {P : (W (f a) (f b)).toAffine.Point} {j l n : ℕ} {x y z w u v : R}
    {eP : y ^ 2 = x ^ 3 + a * x + b} {eQ : w ^ 2 = z ^ 3 + a * z + b}
    {eS : v ^ 2 = u ^ 3 + a * u + b} (m i : R) (hj : j • P = pt f a b x y eP)
    (hl : l • P = pt f a b z w eQ) (hn : j + l = n)
    (ex : u = m ^ 2 - x - z) (ey : v = m * (x - u) - y)
    (op : ((x - z) * i = 1 ∧ (x - z) * m = y - w) ∨
      (x = z ∧ y = w ∧ (2 * y) * i = 1 ∧ (2 * y) * m = 3 * x ^ 2 + a)) :
    n • P = pt f a b u v eS := by
  rw [← hn, add_nsmul, hj, hl]
  exact addCert f a b x y z w u v m i eP eQ eS ex ey op
/-- The last step of an addition chain on `Y ^ 2 = X ^ 3 + f a * X + f b`, assumed elliptic over
`k`. Let `(x, y)` and `(x, w)` satisfy `Y ^ 2 = X ^ 3 + a * X + b` in `R`. If `j • P` and `l • P`
are their images, if `j + l = n` and if `y = -w`, then `n • P = 0`. -/
private lemma chainEnd {P : (W (f a) (f b)).toAffine.Point} {j l n : ℕ} {x y w : R}
    {eP : y ^ 2 = x ^ 3 + a * x + b} {eQ : w ^ 2 = x ^ 3 + a * x + b}
    (hj : j • P = pt f a b x y eP) (hl : l • P = pt f a b x w eQ) (hn : j + l = n)
    (h : y = -w) : n • P = 0 := by
  rw [← hn, add_nsmul, hj, hl]
  exact cancelCert f a b x y w eP eQ h
end

private lemma primeFromOrder (n q u : ℕ) (hn : 1 < n) (hq : q.Prime) (upper : n < (u + 1) ^ 2)
    (bound : u + 1 < q ∧ 4 * u < (q - u - 1) ^ 2)
    (point : ∀ (r : ℕ) [Fact r.Prime], r ∣ n →
      ∃ (E : WeierstrassCurve (ZMod r)) (_ : E.IsElliptic)
        (P : E.toAffine.Point), P ≠ 0 ∧ q • P = 0) : n.Prime := by
  by_contra composite
  let r := n.minFac; let chainPrimeDivisor : Fact r.Prime := ⟨Nat.minFac_prime (by omega)⟩
  have s : r^2≤n := Nat.minFac_sq_le_self (by omega) composite
  have ru : r≤u := by nlinarith only [upper,s]
  obtain ⟨E,ell,P,nz,ann⟩ := point r (Nat.minFac_dvd n)
  let chainElliptic : E.IsElliptic := ell
  have order : addOrderOf P=q := have := Fact.mk hq; addOrderOf_eq_prime ann nz
  have div : q ∣ Nat.card E.toAffine.Point := order ▸ addOrderOf_dvd_natCard P
  have lo := Nat.le_of_dvd (Nat.card_pos (α:=E.toAffine.Point)) div
  have H := MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBoundWanted.hasse_bound E
  rw [Nat.card_zmod] at H
  have lim : (4:ℤ)*u < ((q:ℤ)-u-1)^2 := by
    zify [show 1≤q-u by omega,show u≤q by omega] at bound; omega
  have x : (q:ℤ)-u-1 ≤ (Nat.card E.toAffine.Point:ℤ)-r-1 := by omega
  nlinarith [sq_nonneg ((Nat.card E.toAffine.Point:ℤ)-r-1-((q:ℤ)-u-1)),
    mul_nonneg (show 0≤(q:ℤ)-u-1 by omega) (sub_nonneg.mpr x)]

/-- Reduction of an affine certificate at every prime divisor, without assuming primality
of the candidate modulus. Both points keep their affine coordinates. -/
public def cmLocalOrderCertificate (n q c A B x y u v : ℕ) : Prop :=
  ∀ (r : ℕ) [Fact r.Prime] (hd : r ∣ n),
    let f := ZMod.castHom hd (ZMod r)
    let E : WeierstrassCurve (ZMod r) := ⟨0,0,0,f A,f B⟩
    E.IsElliptic ∧ ∃ (H : E.toAffine.Nonsingular (f x) (f y))
      (J : E.toAffine.Nonsingular (f u) (f v)),
      c • Point.some _ _ H=Point.some _ _ J ∧ q • Point.some _ _ J=0
private lemma link {n q c A B x y u v bound : ℕ} (cert : cmLocalOrderCertificate n q c A B x y u v)
    (hp : q.Prime) (hn : 1 < n) (hi : n < (bound + 1) ^ 2)
    (size : bound + 1 < q ∧ 4 * bound < (q - bound - 1) ^ 2) : n.Prime := by
  apply primeFromOrder n q bound hn hp hi size
  intro r _ hd; obtain ⟨ell,_,h,_,o⟩ := cert r hd
  exact ⟨_,ell,Point.some _ _ h,Point.some_ne_zero _,o⟩

private lemma cert1000037 :
    cmLocalOrderCertificate 1000037 2671 375 30683 267748 2 187437 629855 208228 := by
  intro r _ hd; let f := ZMod.castHom hd (ZMod r)
  let a : ZMod 1000037 := 30683; let b : ZMod 1000037 := 267748
  let chainModel1000037 := smooth f a b 458553 (by decide +kernel)
  let v0 := pt f a b 2 187437 (by decide +kernel)
  let v1 := pt f a b 300389 656475 (by decide +kernel)
  let v2 := pt f a b 824543 66325 (by decide +kernel)
  let v3 := pt f a b 64195 959217 (by decide +kernel)
  let v4 := pt f a b 874819 451588 (by decide +kernel)
  let v5 := pt f a b 711216 728736 (by decide +kernel)
  let v6 := pt f a b 3711 574730 (by decide +kernel)
  let v7 := pt f a b 939344 155223 (by decide +kernel)
  let v8 := pt f a b 354077 94757 (by decide +kernel)
  let v9 := pt f a b 887982 829603 (by decide +kernel)
  let v10 := pt f a b 591513 234687 (by decide +kernel)
  let v11 := pt f a b 953800 570557 (by decide +kernel)
  let v12 := pt f a b 528951 895162 (by decide +kernel)
  let v13 := pt f a b 170462 767404 (by decide +kernel)
  let v14 := pt f a b 629855 208228 (by decide +kernel)
  let v15 := pt f a b 603521 819108 (by decide +kernel)
  let v16 := pt f a b 1317 676238 (by decide +kernel)
  let v17 := pt f a b 45451 652632 (by decide +kernel)
  let v18 := pt f a b 709584 704634 (by decide +kernel)
  let v19 := pt f a b 51424 643715 (by decide +kernel)
  let v20 := pt f a b 802337 621771 (by decide +kernel)
  let v21 := pt f a b 700403 875464 (by decide +kernel)
  let v22 := pt f a b 575412 801005 (by decide +kernel)
  let v23 := pt f a b 146350 173818 (by decide +kernel)
  let v24 := pt f a b 430350 884692 (by decide +kernel)
  let v25 := pt f a b 916076 811429 (by decide +kernel)
  let v26 := pt f a b 766535 53735 (by decide +kernel)
  let v27 := pt f a b 109104 253167 (by decide +kernel)
  let v28 := pt f a b 228835 638022 (by decide +kernel)
  let v29 := pt f a b 405838 200760 (by decide +kernel)
  let v30 := pt f a b 558769 382543 (by decide +kernel)
  let v31 := pt f a b 629855 791809 (by decide +kernel)
  have hv0 : 1 • v0=v0 := one_nsmul _
  have s1 : 2 • v0=v1 :=
    chainStep f a b 921173 555874 hv0 hv0 rfl (by decide) (by decide) (by decide)
  have s2 : 4 • v0=v2 :=
    chainStep f a b 906262 817561 s1 s1 rfl (by decide) (by decide) (by decide)
  have s3 : 5 • v0=v3 :=
    chainStep f a b 100246 233296 s2 hv0 rfl (by decide) (by decide) (by decide)
  have s4 : 10 • v0=v4 :=
    chainStep f a b 717952 400958 s3 s3 rfl (by decide) (by decide) (by decide)
  have s5 : 11 • v0=v5 :=
    chainStep f a b 366750 282657 s4 hv0 rfl (by decide) (by decide) (by decide)
  have s6 : 22 • v0=v6 :=
    chainStep f a b 305717 116998 s5 s5 rfl (by decide) (by decide) (by decide)
  have s7 : 23 • v0=v7 :=
    chainStep f a b 962394 176604 s6 hv0 rfl (by decide) (by decide) (by decide)
  have s8 : 46 • v0=v8 :=
    chainStep f a b 48727 705524 s7 s7 rfl (by decide) (by decide) (by decide)
  have s9 : 92 • v0=v9 :=
    chainStep f a b 482218 469360 s8 s8 rfl (by decide) (by decide) (by decide)
  have s10 : 93 • v0=v10 :=
    chainStep f a b 710293 229008 s9 hv0 rfl (by decide) (by decide) (by decide)
  have s11 : 186 • v0=v11 :=
    chainStep f a b 327866 837408 s10 s10 rfl (by decide) (by decide) (by decide)
  have s12 : 187 • v0=v12 :=
    chainStep f a b 824348 374092 s11 hv0 rfl (by decide) (by decide) (by decide)
  have s13 : 374 • v0=v13 :=
    chainStep f a b 699628 985605 s12 s12 rfl (by decide) (by decide) (by decide)
  have s14 : 375 • v0=v14 :=
    chainStep f a b 426213 986702 s13 hv0 rfl (by decide) (by decide) (by decide)
  have hv14 : 1 • v14=v14 := one_nsmul _
  have s16 : 2 • v14=v15 :=
    chainStep f a b 175636 381142 hv14 hv14 rfl (by decide) (by decide) (by decide)
  have s17 : 4 • v14=v16 :=
    chainStep f a b 808672 813678 s16 s16 rfl (by decide) (by decide) (by decide)
  have s18 : 5 • v14=v17 :=
    chainStep f a b 827843 851342 s17 hv14 rfl (by decide) (by decide) (by decide)
  have s19 : 10 • v14=v18 :=
    chainStep f a b 570063 285503 s18 s18 rfl (by decide) (by decide) (by decide)
  have s20 : 20 • v14=v19 :=
    chainStep f a b 592620 943287 s19 s19 rfl (by decide) (by decide) (by decide)
  have s21 : 40 • v14=v20 :=
    chainStep f a b 741326 809827 s20 s20 rfl (by decide) (by decide) (by decide)
  have s22 : 41 • v14=v21 :=
    chainStep f a b 966568 87566 s21 hv14 rfl (by decide) (by decide) (by decide)
  have s23 : 82 • v14=v22 :=
    chainStep f a b 519182 937770 s22 s22 rfl (by decide) (by decide) (by decide)
  have s24 : 83 • v14=v23 :=
    chainStep f a b 477846 72923 s23 hv14 rfl (by decide) (by decide) (by decide)
  have s25 : 166 • v14=v24 :=
    chainStep f a b 669845 911559 s24 s24 rfl (by decide) (by decide) (by decide)
  have s26 : 332 • v14=v25 :=
    chainStep f a b 481123 495198 s25 s25 rfl (by decide) (by decide) (by decide)
  have s27 : 333 • v14=v26 :=
    chainStep f a b 486693 738006 s26 hv14 rfl (by decide) (by decide) (by decide)
  have s28 : 666 • v14=v27 :=
    chainStep f a b 820990 485707 s27 s27 rfl (by decide) (by decide) (by decide)
  have s29 : 667 • v14=v28 :=
    chainStep f a b 7209 238065 s28 hv14 rfl (by decide) (by decide) (by decide)
  have s30 : 1334 • v14=v29 :=
    chainStep f a b 123913 212959 s29 s29 rfl (by decide) (by decide) (by decide)
  have s31 : 1335 • v14=v30 :=
    chainStep f a b 710709 507824 s30 hv14 rfl (by decide) (by decide) (by decide)
  have s32 : 2670 • v14=v31 :=
    chainStep f a b 292260 898378 s31 s31 rfl (by decide) (by decide) (by decide)
  have s33 : 2671 • v14=0 := chainEnd f a b s32 hv14 rfl (by decide)
  exact ⟨chainModel1000037,nonsingular_map f a b 2 187437 (by decide),
    nonsingular_map f a b 629855 208228 (by decide),s14,s33⟩

private lemma cert2671 : cmLocalOrderCertificate 2671 331 8 2620 113 3 73 1456 1878 := by
  intro r _ hd; let f := ZMod.castHom hd (ZMod r)
  let a : ZMod 2671 := 2620; let b : ZMod 2671 := 113
  let chainModel2671 := smooth f a b 1249 (by decide +kernel)
  let v0 := pt f a b 3 73 (by decide +kernel)
  let v1 := pt f a b 2243 1027 (by decide +kernel)
  let v2 := pt f a b 624 265 (by decide +kernel)
  let v3 := pt f a b 1456 1878 (by decide +kernel)
  let v4 := pt f a b 241 2598 (by decide +kernel)
  let v5 := pt f a b 1899 2308 (by decide +kernel)
  let v6 := pt f a b 2036 2075 (by decide +kernel)
  let v7 := pt f a b 1764 1731 (by decide +kernel)
  let v8 := pt f a b 2288 1410 (by decide +kernel)
  let v9 := pt f a b 583 881 (by decide +kernel)
  let v10 := pt f a b 2440 890 (by decide +kernel)
  let v11 := pt f a b 2573 1702 (by decide +kernel)
  let v12 := pt f a b 745 567 (by decide +kernel)
  let v13 := pt f a b 624 2406 (by decide +kernel)
  let v14 := pt f a b 1456 793 (by decide +kernel)
  have hv0 : 1 • v0=v0 := one_nsmul _
  have s1 : 2 • v0=v1 :=
    chainStep f a b 2122 2360 hv0 hv0 rfl (by decide) (by decide) (by decide)
  have s2 : 4 • v0=v2 :=
    chainStep f a b 1512 1000 s1 s1 rfl (by decide) (by decide) (by decide)
  have s3 : 8 • v0=v3 :=
    chainStep f a b 52 2162 s2 s2 rfl (by decide) (by decide) (by decide)
  have hv3 : 1 • v3=v3 := one_nsmul _
  have s5 : 2 • v3=v4 :=
    chainStep f a b 650 1770 hv3 hv3 rfl (by decide) (by decide) (by decide)
  have s6 : 4 • v3=v5 :=
    chainStep f a b 490 311 s5 s5 rfl (by decide) (by decide) (by decide)
  have s7 : 5 • v3=v6 :=
    chainStep f a b 7 205 s6 hv3 rfl (by decide) (by decide) (by decide)
  have s8 : 10 • v3=v7 :=
    chainStep f a b 2194 1396 s7 s7 rfl (by decide) (by decide) (by decide)
  have s9 : 20 • v3=v8 :=
    chainStep f a b 1722 726 s8 s8 rfl (by decide) (by decide) (by decide)
  have s10 : 40 • v3=v9 :=
    chainStep f a b 1770 2187 s9 s9 rfl (by decide) (by decide) (by decide)
  have s11 : 41 • v3=v10 :=
    chainStep f a b 1843 976 s10 hv3 rfl (by decide) (by decide) (by decide)
  have s12 : 82 • v3=v11 :=
    chainStep f a b 342 1334 s11 s11 rfl (by decide) (by decide) (by decide)
  have s13 : 164 • v3=v12 :=
    chainStep f a b 932 481 s12 s12 rfl (by decide) (by decide) (by decide)
  have s14 : 165 • v3=v13 :=
    chainStep f a b 1636 1266 s13 hv3 rfl (by decide) (by decide) (by decide)
  have s15 : 330 • v3=v14 :=
    chainStep f a b 2619 509 s14 s14 rfl (by decide) (by decide) (by decide)
  have s16 : 331 • v3=0 := chainEnd f a b s15 hv3 rfl (by decide)
  exact ⟨chainModel2671,nonsingular_map f a b 3 73 (by decide),
    nonsingular_map f a b 1456 1878 (by decide),s3,s16⟩

private lemma cert331 : cmLocalOrderCertificate 331 37 8 266 287 2 128 302 136 := by
  intro r _ hd; let f := ZMod.castHom hd (ZMod r)
  let a : ZMod 331 := 266; let b : ZMod 331 := 287
  let chainModel331 := smooth f a b 22 (by decide +kernel)
  let v0 := pt f a b 2 128 (by decide +kernel)
  let v1 := pt f a b 81 156 (by decide +kernel)
  let v2 := pt f a b 91 187 (by decide +kernel)
  let v3 := pt f a b 302 136 (by decide +kernel)
  let v4 := pt f a b 122 79 (by decide +kernel)
  let v5 := pt f a b 168 4 (by decide +kernel)
  let v6 := pt f a b 74 218 (by decide +kernel)
  let v7 := pt f a b 39 173 (by decide +kernel)
  let v8 := pt f a b 91 144 (by decide +kernel)
  let v9 := pt f a b 302 195 (by decide +kernel)
  have hv0 : 1 • v0=v0 := one_nsmul _
  have s1 : 2 • v0=v1 :=
    chainStep f a b 164 203 hv0 hv0 rfl (by decide) (by decide) (by decide)
  have s2 : 4 • v0=v2 :=
    chainStep f a b 65 209 s1 s1 rfl (by decide) (by decide) (by decide)
  have s3 : 8 • v0=v3 :=
    chainStep f a b 22 77 s2 s2 rfl (by decide) (by decide) (by decide)
  have hv3 : 1 • v3=v3 := one_nsmul _
  have s5 : 2 • v3=v4 :=
    chainStep f a b 323 230 hv3 hv3 rfl (by decide) (by decide) (by decide)
  have s6 : 4 • v3=v5 :=
    chainStep f a b 322 44 s5 s5 rfl (by decide) (by decide) (by decide)
  have s7 : 8 • v3=v6 :=
    chainStep f a b 108 207 s6 s6 rfl (by decide) (by decide) (by decide)
  have s8 : 9 • v3=v7 :=
    chainStep f a b 49 45 s7 hv3 rfl (by decide) (by decide) (by decide)
  have s9 : 18 • v3=v8 :=
    chainStep f a b 13 309 s8 s8 rfl (by decide) (by decide) (by decide)
  have s10 : 36 • v3=v9 :=
    chainStep f a b 309 254 s9 s9 rfl (by decide) (by decide) (by decide)
  have s11 : 37 • v3=0 := chainEnd f a b s10 hv3 rfl (by decide)
  exact ⟨chainModel331,nonsingular_map f a b 2 128 (by decide),
    nonsingular_map f a b 302 136 (by decide),s3,s11⟩

/-- **A three-link elliptic primality certificate for 1000037.**
The curves are $y^2=x^3+30683x+267748$ modulo $1000037$, $y^2=x^3+2620x+113$ modulo $2671$ and
$y^2=x^3+266x+287$ modulo $331$. On them $375\cdot(2,187437)=(629855,208228)$,
$8\cdot(3,73)=(1456,1878)$ and $8\cdot(2,128)=(302,136)$, and these images are killed by $2671$,
$331$ and $37$ respectively. These statements hold after reduction at every prime divisor of the
candidate; no upper-link primality is used to check the point arithmetic. Hasse's bound then proves
primality upwards from 37.

For the three curves in this order, the Frobenius traces $t=p+1-\#E(\mathbb F_p)$ are $-1587$, $24$
and $36$. The respective factorizations of $t^2-4p$ are $-11\cdot367^2$, $-7\cdot38^2$ and
$-7\cdot2^2$, with fundamental discriminants $-11$, $-7$ and $-7$. The theorem states the
identities between these numbers, not the point counts $\#E(\mathbb F_p)$ themselves.

Source: posed as an exercise in Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring
2017, Problem Set 11, Problem 3, pp. 5–6, accompanying Lecture 22, §22.4,
<https://math.mit.edu/classes/18.783/2017/ProblemSet11.pdf#page=5>. This fixed numerical
chain is derived from the given Atkin–Morain procedure, not the student-dependent input. -/
public theorem cm_ecpp_chain_one_million_thirty_seven :
    cmLocalOrderCertificate 1000037 2671 375 30683 267748 2 187437 629855 208228 ∧
    cmLocalOrderCertificate 2671 331 8 2620 113 3 73 1456 1878 ∧
    cmLocalOrderCertificate 331 37 8 266 287 2 128 302 136 ∧
    4*1000037=1587^2+11*367^2 ∧ 1000037+1+1587=375*2671 ∧
    4*2671=24^2+7*38^2 ∧ 2671+1-24=8*331 ∧
    4*331=36^2+7*2^2 ∧ 331+1-36=8*37 ∧
    Nat.Prime 37 ∧ Nat.Prime 331 ∧ Nat.Prime 2671 ∧ Nat.Prime 1000037 := by
  have bottom : Nat.Prime 37 := by decide
  have p := link (bound:=18) cert331 bottom (by decide) (by decide) (by decide)
  have q := link (bound:=51) cert2671 p (by decide) (by decide) (by decide)
  have n := link (bound:=1000) cert1000037 q (by decide) (by decide) (by decide)
  exact ⟨cert1000037,cert2671,cert331,by decide,by decide,by decide,by decide,by decide,
    by decide,bottom,p,q,n⟩

end MetaMathlibExt
