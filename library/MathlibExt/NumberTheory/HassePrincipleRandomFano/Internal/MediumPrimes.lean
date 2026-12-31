/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.LocalDensity

/-!
# Random Fano hypersurfaces: primes up to the coefficient bound

Moments of zero counts modulo a prime on an affine chart, and a sieve for primes exceeding the
coefficient bound `A`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

set_option autoImplicit false

namespace HassePrincipleRandomFano

open MvPolynomial Filter NumberField Real

open scoped LinearAlgebra.Projectivization

variable (d n : ℕ)

open IsDedekindDomain

open scoped Pointwise

/-! ### Affine-chart second moment at primes up to the coefficient bound -/

namespace Medium
open PrimitiveLimit Residues Jets

variable {d n : ℕ} {F : Type} [Field F] [Fintype F]

private abbrev Chart (n : ℕ) (F : Type) [One F] := {x : Pt n F // x 0 = 1}

private noncomputable def roots (a : Co d n F) : ℝ := by
  classical
  exact ∑ x : Chart n F, if valAt a x.val = 0 then (1 : ℝ) else 0

private noncomputable def singulars (a : Co d n F) : ℝ := by
  classical
  exact ∑ x : Chart n F, if singular a x.val 0 then (1 : ℝ) else 0

private def fails (a : Co d n F) := ∀ x : Chart n F, valAt a x.val = 0 → singular a x.val 0

private lemma card_chart : Nat.card (Chart n F) = Fintype.card F ^ n := by
  classical
  have h : Finset.univ.filter (fun x : Pt n F => x 0 = 1) =
      Fintype.piFinset (Fin.cons {1} fun _ => Finset.univ) := by
    ext x; simp [Fin.forall_fin_succ]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, h, Fintype.card_piFinset, Fin.prod_univ_succ]
  simp

/-- For a surjective additive map of finite abelian groups, with decidable equality on the target,
the zero fibre has size `#A / #B`. -/
lemma kernel_size {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    [DecidableEq B] (f : A → B) (hadd : ∀ a b, f (a + b) = f a + f b)
    (hs : Function.Surjective f) :
    (∑ a : A, if f a = 0 then (1 : ℝ) else 0) = Fintype.card A / (Fintype.card B : ℝ) := by
  have h := (AddMonoidHom.mk' f hadd).ker.card_mul_index
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hs, AddSubgroup.card_top] at h
  rw [Finset.sum_boole, ← Fintype.card_subtype, eq_div_iff (by positivity)]
  simp only [← Nat.card_eq_fintype_card]
  exact_mod_cast h

omit [Fintype F] in
/-- Over a field, evaluation at a fixed point is additive in the coefficients. -/
lemma val_add (a b : Co d n F) (x : Pt n F) : valAt (a+b) x = valAt a x + valAt b x := by
  simp only [valAt, poly_add, map_add]

private lemma one_moment (hd : 1 ≤ d) (x : Chart n F) [DecidableEq F] :
    (∑ a : Co d n F, if valAt a x.val = 0 then (1 : ℝ) else 0) =
      Fintype.card (Co d n F) / (Fintype.card F : ℝ) := by
  apply kernel_size (fun a => valAt a x.val) (fun a b => val_add _ _ _)
  intro r
  refine ⟨shift hd 0 (Pi.single 0 r), ?_⟩
  simp [val_shift hd x.val x.property, Pi.single_apply, x.property]

private lemma two_moment (hd : 1 ≤ d) (x y : Chart n F) (hne : x ≠ y) [DecidableEq F] :
    (∑ a : Co d n F, (if valAt a x.val = 0 then (1 : ℝ) else 0) *
      (if valAt a y.val = 0 then (1 : ℝ) else 0)) =
      Fintype.card (Co d n F) / (Fintype.card F : ℝ) ^ 2 := by
  let f := fun a : Co d n F => (valAt a x.val, valAt a y.val)
  have hs : Function.Surjective f := by
    rintro ⟨r,s⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (show x.val ≠ y.val from fun h => hne (Subtype.ext h))
    let b := (r-s) / (x.val i - y.val i)
    let a := s - b * y.val i
    have hh : b * (x.val i - y.val i) = r-s := div_mul_cancel₀ _ (sub_ne_zero.mpr hi)
    let u : Pt n F := Pi.single 0 a + Pi.single i b
    have hv (z : Chart n F) : valAt (shift hd 0 u) z.val = a + b * z.val i := by
      rw [val_shift hd z.val z.property]
      simp [u, Pi.single_apply, add_mul, Finset.sum_add_distrib, z.property]
    refine ⟨shift hd 0 u, Prod.ext ?_ ?_⟩
    · change valAt _ x.val = r
      rw [hv]; unfold a; linear_combination hh
    · change valAt _ y.val = s
      rw [hv]; unfold a; ring
  have hk := kernel_size f (fun a b => Prod.ext (val_add _ _ _) (val_add _ _ _)) hs
  rw [Fintype.card_prod, Nat.cast_mul, ← sq] at hk
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hk
  by_cases hx : valAt a x.val = 0 <;> simp [f, Prod.ext_iff, hx]

private lemma jet_moment (hd : 1 ≤ d) (x : Chart n F)
    [DecidablePred fun a : Co d n F => singular a x.val 0] :
    (∑ a : Co d n F, if singular a x.val 0 then (1 : ℝ) else 0) ≤
      Fintype.card (Co d n F) / (Fintype.card F : ℝ) ^ (n + 1) := by
  let K := {a : Co d n F // singular a x.val 0}
  let f : K × Pt n F → Co d n F := fun z => z.1.val + shift hd 0 z.2
  have hi : Function.Injective f := by
    rintro ⟨a,u⟩ ⟨b,v⟩ h
    obtain ⟨hab, huv⟩ := recover hd a.property b.property (u := u) (v := v) h
    exact Prod.ext (Subtype.ext hab) huv
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod, show Fintype.card (Pt n F) = Fintype.card F ^ (n+1) by
    simp [Pt]] at hc
  rw [Finset.sum_boole, ← Fintype.card_subtype, le_div_iff₀ (by positivity)]
  exact_mod_cast hc

private lemma few_fail (hd : 1 ≤ d) (hn : 3 ≤ n) :
    (Fintype.card F : ℝ) ^ 2 * Nat.card {a : Co d n F // fails a} ≤
      3 * (Fintype.card F : ℝ) ^ Dim d n := by
  classical
  let q : ℝ := Fintype.card F
  let M : ℝ := Fintype.card (Co d n F)
  let μ := q^n/q
  let Z := fun (a : Co d n F) (x : Chart n F) => if valAt a x.val = 0 then (1 : ℝ) else 0
  have hq : 0 < q := by unfold q; positivity
  have hq1 : 1 ≤ q := by
    unfold q
    exact_mod_cast Fintype.card_pos (α := F)
  have hM : 0 ≤ M := by unfold M; positivity
  have hμ : 0 < μ := by unfold μ; positivity
  have he : (Fintype.card (Chart n F) : ℝ) = q^n := by
    rw [← Nat.card_eq_fintype_card, card_chart, Nat.cast_pow]
  have hz (a : Co d n F) : roots a = ∑ x, Z a x := rfl
  have h1 : (∑ a : Co d n F, roots a) = M * μ := by
    simp_rw [hz]
    rw [Finset.sum_comm]
    simp_rw [show ∀ x, ∑ a : Co d n F, Z a x = M / q from fun x => one_moment hd x]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, he]
    unfold μ; ring
  have h2 (x y : Chart n F) : (∑ a : Co d n F, Z a x * Z a y) ≤
      M / q^2 + if x = y then M / q else 0 := by
    by_cases h : x = y
    · subst y
      rw [ite_eq_left rfl]
      have hid (a : Co d n F) : Z a x * Z a x = Z a x := by unfold Z; split <;> simp
      simp_rw [hid]
      rw [show ∑ a : Co d n F, Z a x = M / q from one_moment hd x]
      exact le_add_of_nonneg_left (by positivity)
    · rw [ite_eq_right h, add_zero]
      exact (two_moment hd x y h).le
  have hsq : ∑ a : Co d n F, roots a ^ 2 ≤ M * μ^2 + M * μ := by
    calc
      _ = ∑ x : Chart n F, ∑ y : Chart n F, ∑ a : Co d n F, Z a x * Z a y := by
        simp_rw [hz, sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ ≤ ∑ x : Chart n F, ∑ y : Chart n F,
          (M / q^2 + if x = y then M / q else 0) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h2 x y
      _ = _ := by
        simp only [Finset.sum_add_distrib, Fintype.sum_ite_eq, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, he]
        unfold μ; ring
  have hsing : (∑ a : Co d n F, singulars a) ≤ M := by
    unfold singulars
    rw [Finset.sum_comm]
    apply (Finset.sum_le_sum (fun (x : Chart n F) _ => jet_moment hd x)).trans
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, he]
    change q ^ n * (M / q ^ (n + 1)) ≤ M
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), pow_succ]
    nlinarith [mul_nonneg (mul_nonneg hM (pow_nonneg hq.le n)) (sub_nonneg.mpr hq1)]
  have hbad : (Nat.card {a : Co d n F // fails a} : ℝ) * μ^2 ≤ 3 * M * μ := by
    have hle (a : Co d n F) : (if fails a then (1 : ℝ) else 0) * μ^2 ≤
        roots a ^ 2 - 2 * μ * roots a + μ ^ 2 + 2 * μ * singulars a := by
      by_cases h : fails a
      · have hsr : singulars a = roots a := by
          rw [hz]
          apply Finset.sum_congr rfl
          intro x _
          exact if_congr (show singular a x.val 0 ↔ valAt a x.val = 0 from
            ⟨fun hh => hh.2.1, h x⟩) rfl rfl
        rw [ite_eq_left h, hsr]
        nlinarith [sq_nonneg (roots a)]
      · rw [ite_eq_right h, zero_mul]
        have hh : 0 ≤ singulars a := Finset.sum_nonneg fun _ _ => by split <;> norm_num
        nlinarith [sq_nonneg (roots a - μ)]
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hle a)
    rw [← Finset.sum_mul, Finset.sum_boole, ← Fintype.card_subtype,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, h1, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hh
    rw [Nat.card_eq_fintype_card]
    apply hh.trans
    change _ - 2 * μ * (M * μ) + M * μ ^ 2 + _ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hsing hμ.le]
  have hμ2 : q ^ 2 ≤ μ := by
    rw [show μ = q ^ n / q from rfl, le_div_iff₀ hq, ← pow_succ]
    exact pow_le_pow_right₀ hq1 hn
  have hmcard : (Fintype.card F : ℝ) ^ Dim d n = M := by
    simp [Dim, M, Co]
  rw [hmcard]
  apply le_of_mul_le_mul_right _ hμ
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hμ2 (Nat.cast_nonneg _)) hμ.le)
    (by convert hbad using 1; ring)

private lemma insoluble_fails (p : ℕ) [Fact p.Prime] (a : Vec d n)
    (h : ¬ HasSolutionsIn (form d n a) ℚ_[p]) : fails (residue d n p a) := by
  intro z hz
  refine ⟨z.property, hz, ?_⟩
  let x := fun j => ((z.val j).val : ℤ_[p])
  have hx : x 0 = 1 := by
    change ((z.val 0).val : ℤ_[p]) = 1
    rw [z.property, ZMod.val_one, Nat.cast_one]
  have he : PadicInt.toZMod ∘ x = z.val := by funext i; simp [x]
  have ha : PadicInt.toZMod ∘ intVec p a = residue d n p a := by
    funext i; simp [intVec, residue]
  have heq (t : ℤ_[p]) : PadicInt.toZMod t = 0 ↔ ‖t‖ < 1 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]
  have ht : ‖valAt (intVec p a) x‖ < 1 := by rw [← heq, map_val, ha, he, hz]
  intro i hi
  rw [← ha, ← he, ← map_jet, heq]
  by_contra! hge
  exact h (hensel_step p a x hx hi (ht.trans_le (by nlinarith)))

/-- The number `p` is prime and the form has no nonzero zero over `ℚ_[p]`. -/
def Obstruction (p : ℕ) (a : Vec d n) := ∃ hp : Fact p.Prime,
  ¬ HasSolutionsIn (form d n a) (@Padic p hp)

private lemma prime_bound (hd : 1 ≤ d) (hn : 3 ≤ n) (p : ℕ) (p0 : 0 < p)
    (A : ℝ) (hA : (p : ℝ) ≤ A) :
    ratio d n (Obstruction p) A ≤ (3 * 5 ^ Dim d n) * (1 / (p : ℝ)^2) := by
  classical
  by_cases hp : p.Prime
  swap
  · have hf : ∀ a : Vec d n, ¬Obstruction p a := fun _ h => hp h.choose.out
    simp [ratio, region, hf]
  let _ : Fact p.Prime := ⟨hp⟩
  have hp' : (0 : ℝ) < p := by exact_mod_cast p0
  have hA' := hp'.trans_le hA
  let S : Finset (Test d n p) := Finset.univ.filter fails
  have hs : Sieve.Covers (Obstruction p) p S := fun a h =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, insoluble_fails p a h.choose_spec⟩
  have hh := few_fail (F := ZMod p) hd hn
  rw [ZMod.card, Nat.card_eq_fintype_card, Fintype.card_subtype] at hh
  have hb := Sieve.count_le p0 hs hA (F := region d n (Obstruction p) A)
    (fun a ha => ⟨ha.2, fun i => (coordinate_bound d n a i).trans ha.1⟩)
  unfold ratio
  rw [one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans ?_
  calc
    _ = ((p : ℝ)^2 * S.card) * (5 * A / p) ^ Dim d n := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hh (show 0 ≤ (5 * A / p) ^ Dim d n by positivity)).trans
      (le_of_eq (by rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hp'.ne', mul_pow]; ring))

private def medium (B : ℕ) (A : ℝ) (a : Vec d n) :=
  ∃ p : ℕ, B < p ∧ (p : ℝ) ≤ A ∧ Obstruction p a

/-- The form has a local obstruction at some prime larger than `A`. -/
def large (A : ℝ) (a : Vec d n) := ∃ p : ℕ, A < p ∧ Obstruction p a

private lemma medium_bound (hd : 1 ≤ d) (hn : 3 ≤ n) (B : ℕ) (hB : 2 ≤ B) (A : ℝ) (hA : 0 < A) :
    ratio d n (medium B A) A ≤ (3 * 5 ^ Dim d n) / B := by
  classical
  let I := Finset.Icc (B+1) ⌊A⌋₊
  let T := fun p => (finite_region d n (Obstruction p) A).toFinset
  have hsub : region d n (medium B A) A ⊆ (↑(I.biUnion T) : Set (Vec d n)) := by
    rintro a ⟨ha, p, hp, hpa, h⟩
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr ⟨hp, Nat.le_floor hpa⟩,
      (finite_region d n _ A).mem_toFinset.mpr ⟨ha, h⟩⟩
  have hh := Set.ncard_le_ncard hsub (I.biUnion T).finite_toSet
  rw [Set.ncard_coe_finset] at hh
  have hc := hh.trans Finset.card_biUnion_le
  calc
    _ ≤ ∑ p ∈ I, ratio d n (Obstruction p) A := by
      unfold ratio
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have he (p) : (region d n (Obstruction p) A).ncard = (T p).card :=
        Set.ncard_eq_toFinset_card _ (finite_region d n _ _)
      simp_rw [he]
      exact_mod_cast hc
    _ ≤ ∑ p ∈ I, (3 * 5 ^ Dim d n) * (1 / (p : ℝ)^2) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hlo, hup⟩ := Finset.mem_Icc.mp hp
      exact prime_bound hd hn p (by omega) A ((Nat.cast_le.mpr hup).trans (Nat.floor_le hA.le))
    _ ≤ _ := by
      rw [← Finset.mul_sum, div_eq_mul_one_div (3 * 5 ^ Dim d n)]
      exact mul_le_mul_of_nonneg_left (tail_bound B _ hB) (by positivity)

/-- For `2 ≤ d ≤ n` and `n ≥ 3`, if `ratio d n (large A) A` tends to zero, then for every `ε > 0`
some cutoff `B` makes the primitive tail proportion eventually at most `ε`. -/
lemma tail_of_large (hd : 2 ≤ d) (h₁ : d ≤ n) (hn : 3 ≤ n)
    (ht : Tendsto (fun A => ratio d n (large A) A) atTop (nhds 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ᶠ A : ℝ in atTop, latticeRatio d n (Tail n B) A ≤ ε := by
  intro ε hε
  obtain ⟨c, hc, hvol⟩ := lattice_lower d n hd h₁
  let δ := ε / c / 2
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨B, hB⟩ := exists_nat_gt (max 2 ((3 * 5 ^ Dim d n) / δ))
  have hB2 : 2 ≤ B := by exact_mod_cast (le_max_left _ _).trans hB.le
  have hB' : (0 : ℝ) < B := by positivity
  have hsmall : (3 * 5 ^ Dim d n) / (B : ℝ) ≤ δ := by
    rw [div_le_iff₀ hB', mul_comm δ, ← div_le_iff₀ hδ]
    exact (le_max_right _ _).trans hB.le
  refine ⟨B, ?_⟩
  filter_upwards [hvol, ht.eventually (gt_mem_nhds hδ), eventually_gt_atTop (0 : ℝ)]
    with A hv htA hA
  have hsub : lattice d n (Tail n B) A ⊆ region d n (medium B A) A ∪ region d n (large A) A := by
    rintro a ⟨_, ha, _, p, hp, hpB, h⟩
    rcases le_or_gt (p : ℝ) A with he | he
    · exact Or.inl ⟨ha,p,hpB,he,hp,h⟩
    · exact Or.inr ⟨ha,p,he,hp,h⟩
  have hu := (Set.ncard_le_ncard hsub ((finite_region d n _ _).union (finite_region d n _ _))).trans
    (Set.ncard_union_le _ _)
  have he : ((lattice d n (Tail n B) A).ncard : ℝ) / A ^ Dim d n ≤ ε / c := by
    apply (div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hu)
      (pow_nonneg hA.le (Dim d n))).trans
    rw [Nat.cast_add, add_div]
    have hlarge : ratio d n (large A) A ≤ δ := le_of_lt htA
    apply (add_le_add ((medium_bound (by omega : 1 ≤ d) hn B hB2 A hA).trans hsmall) hlarge).trans
    unfold δ; linarith
  have hden : 0 < ((lattice d n (fun _ => True) A).ncard : ℝ) :=
    pos_of_mul_pos_right (lt_of_lt_of_le (pow_pos hA _) hv) hc.le
  rw [latticeRatio, div_le_iff₀ hden]
  rw [div_le_div_iff₀ (by positivity) hc] at he
  apply le_of_mul_le_mul_right _ hc
  exact he.trans (by convert mul_le_mul_of_nonneg_left hv hε.le using 1; ring)

end Medium

/-! ### A sieve for primes greater than the coefficient bound -/

namespace Escape
open PrimitiveLimit
variable {d n : ℕ}

/-- A family whose count in the ball of radius `A`, divided by `A^Dim`, tends to zero. -/
def Thin (P : ℝ → Vec d n → Prop) :=
  Tendsto (fun A => ratio d n (P A) A) atTop (nhds 0)

/-- If `ratio d n (P A) A ≤ u A` for all sufficiently large `A` and `u` tends to zero at infinity,
then `P` is thin. -/
private lemma thin_of_le {P : ℝ → Vec d n → Prop} {u : ℝ → ℝ} (hu : Tendsto u atTop (nhds 0))
    (h : ∀ᶠ A in atTop, ratio d n (P A) A ≤ u A) : Thin P := by
  refine squeeze_zero' ?_ h hu
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
  unfold ratio; positivity

/-- A family eventually contained in a thin family is thin. -/
lemma thin_sub {P Q : ℝ → Vec d n → Prop} (hQ : Thin Q)
    (h : ∀ᶠ A in atTop, ∀ a, P A a → Q A a) : Thin P := by
  refine thin_of_le hQ ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), h] with A hA h
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard
    (fun a ha => ⟨ha.1,h a ha.2⟩) (finite_region d n _ A))) (pow_nonneg hA.le _)

/-- The union of two thin families is thin. -/
lemma thin_union {P Q : ℝ → Vec d n → Prop} (hP : Thin P) (hQ : Thin Q) :
    Thin (fun A a => P A a ∨ Q A a) := by
  refine thin_of_le (by simpa only [add_zero] using hP.add hQ) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
  have he : region d n (fun a => P A a ∨ Q A a) A = region d n (P A) A ∪ region d n (Q A) A := by
    ext a; simp [region, and_or_left]
  unfold ratio
  rw [he, ← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_union_le _ _)) (by positivity)

/-- A family is negligible if, for all sufficiently large `A`, fixing all but one specified
coordinate leaves at most `C` possible values in the region of radius `A`. -/
private lemma thin_lines (P : ℝ → Vec d n → Prop) (i : Mon d n) (C : ℕ)
    (h : ∀ᶠ A in atTop, ∀ s : Finset (Vec d n), (∀ a ∈ s, a ∈ region d n (P A) A) →
      (∀ a ∈ s, ∀ b ∈ s, ∀ k, k ≠ i → a k = b k) → s.card ≤ C) : Thin P := by
  classical
  refine thin_of_le (u := fun A => (C : ℝ) * 3 ^ Dim d n / A)
    (tendsto_const_nhds.div_atTop tendsto_id) ?_
  filter_upwards [h, eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1 : ℝ)] with A hh hA' hA
  let U := (finite_region d n (P A) A).toFinset
  let I := Finset.Icc (-⌊A⌋) ⌊A⌋
  let T : Finset ({j // j ≠ i} → ℤ) := Fintype.piFinset fun _ => I
  have hU {a} (ha : a ∈ U) : a ∈ region d n (P A) A := (finite_region d n _ A).mem_toFinset.mp ha
  have hcard : U.card ≤ C * T.card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun a j => a j.1)
      (fun a ha => Fintype.mem_piFinset.mpr fun j => ?_) C fun b _ =>
      hh _ (fun a ha => hU (Finset.mem_filter.mp ha).1) fun a ha c hc k hk =>
        congrFun ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hc).2.symm) ⟨k, hk⟩
    rw [Finset.mem_Icc, ← abs_le, Int.le_floor, Int.cast_abs]
    exact (coordinate_bound d n a j).trans (hU ha).1
  have hI : (I.card : ℝ) ≤ 3 * A := by
    have h0 : 0 ≤ ⌊A⌋ := Int.floor_nonneg.mpr hA'.le
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast; linarith [Int.floor_le A]
  have hT : T.card = I.card ^ (Dim d n - 1) := by simp [T, Dim, Fintype.card_subtype_compl]
  have hD : Dim d n ≠ 0 := (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  rw [ratio, Set.ncard_eq_toFinset_card _ (finite_region d n _ _), div_le_div_iff₀
    (by positivity) hA']
  calc
    _ ≤ (C * (I.card : ℝ) ^ (Dim d n - 1)) * (3 * A) :=
      mul_le_mul (by exact_mod_cast hT ▸ hcard) (by linarith) hA'.le (by positivity)
    _ ≤ (C * (3 * A) ^ (Dim d n - 1)) * (3 * A) := by gcongr
    _ = _ := by rw [mul_assoc, pow_sub_one_mul hD, mul_pow, mul_assoc]

/-- If `A ≥ 2`, `z ≠ 0` and `|z| ≤ A^k`, any finite set of distinct prime divisors of `z` greater
than `A` has at most `k` members. -/
private lemma primes_card {A : ℝ} (hA : 2 ≤ A) {s : Finset ℕ} {z : ℤ} {k : ℕ} (hz : z ≠ 0)
    (hb : |(z : ℝ)| ≤ A ^ k) (hs : ∀ p ∈ s, p.Prime ∧ A < (p : ℝ) ∧ (p : ℤ) ∣ z) :
    s.card ≤ k := by
  have hd : (∏ p ∈ s, (p : ℤ)) ∣ z := by
    refine Finset.prod_dvd_of_coprime ?_ (fun p hp => (hs p hp).2.2)
    intro p hp q hq he
    exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hs p hp).1 (hs q hq).1).mpr he)
  have he : A ^ s.card ≤ A ^ k := calc
    _ = ∏ _p ∈ s, A := by simp
    _ ≤ ∏ p ∈ s, (p : ℝ) := by
      have h0 : 0 ≤ A := by linarith
      gcongr with p hp
      exact (hs p hp).2.1.le
    _ ≤ |(z : ℝ)| := by
      have h1 := Int.le_of_dvd (abs_pos.mpr hz) ((dvd_abs _ _).mpr hd)
      simpa only [Int.cast_prod, Int.cast_natCast, Int.cast_abs] using (Int.cast_le (R := ℝ)).mpr h1
    _ ≤ _ := hb
  exact (pow_le_pow_iff_right₀ (show 1 < A by linarith)).mp he

/-- Two coefficient vectors agreeing at coordinate `i` and at every other coordinate are equal. -/
private lemma eq_of_line {a b : Vec d n} {i : Mon d n} (h : ∀ k, k ≠ i → a k = b k)
    (hi : a i = b i) : a = b :=
  funext fun k => (eq_or_ne k i).elim (fun e => e ▸ hi) (h k)

/-- Suppose varying coordinate `i` changes `f` with slope `u`, and varying `j` fixes `f` and changes
`g` with slope `u`. If `|f| ≤ A^k` on each sufficiently large ball of radius `A`, the family with
some prime `p > A` dividing both values but not `u` is negligible. -/
lemma thin_two (i j : Mon d n) (u f g : Vec d n → ℤ)
    (hi : ∀ a b, (∀ k, k ≠ i → a k = b k) → f a - f b = u a * (a i - b i))
    (hj : ∀ a b, (∀ k, k ≠ j → a k = b k) →
      f a = f b ∧ g a - g b = u a * (a j - b j))
    (k : ℕ) (hf : ∀ᶠ A : ℝ in atTop, ∀ a, lengthVec d n a ≤ A → |(f a : ℝ)| ≤ A ^ k) :
    Thin (fun A a => ∃ p : ℕ, p.Prime ∧ A < p ∧ ¬ (p : ℤ) ∣ u a ∧
      (p : ℤ) ∣ f a ∧ (p : ℤ) ∣ g a) := by
  classical
  let P := fun (A : ℝ) (a : Vec d n) => ∃ p : ℕ, p.Prime ∧ A < p ∧ ¬ (p : ℤ) ∣ u a ∧
    (p : ℤ) ∣ f a ∧ (p : ℤ) ∣ g a
  have hzero : Thin (fun _ a => u a ≠ 0 ∧ f a = 0) := by
    apply thin_lines _ i 1
    filter_upwards with A
    intro s hs hline
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have he := hi a b (hline a ha b hb)
    rw [(hs a ha).2.2, (hs b hb).2.2, sub_zero] at he
    exact eq_of_line (hline a ha b hb)
      (sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (hs a ha).2.1))
  have hrest : Thin (fun A a => P A a ∧ f a ≠ 0) := by
    apply thin_lines _ j (2*k)
    filter_upwards [hf, eventually_ge_atTop (2 : ℝ)] with A hF hA
    intro s hs hline
    rcases s.eq_empty_or_nonempty with h | ⟨a₀,h₀⟩
    · simp [h]
    choose! p hp using fun a ha => (hs a ha).2.1
    have hc : (s.image p).card ≤ k := by
      refine primes_card hA (hs a₀ h₀).2.2 (hF a₀ (hs a₀ h₀).1) ?_
      intro r hr
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
      rw [← (hj a a₀ (hline a ha a₀ h₀)).1]
      exact ⟨(hp a ha).1, (hp a ha).2.1, (hp a ha).2.2.2.1⟩
    apply le_trans _ (Nat.mul_le_mul_left 2 hc)
    apply Finset.card_le_mul_card_image
    intro r hr
    let V := s.filter fun a => p a = r
    have hV (a) (ha : a ∈ V) : a ∈ s ∧ r.Prime ∧ ¬ (r : ℤ) ∣ u a ∧ (r : ℤ) ∣ g a ∧
        |a j| < (r : ℤ) := by
      obtain ⟨has, rfl⟩ := Finset.mem_filter.mp ha
      have hpr := hp a has
      refine ⟨has, hpr.1, hpr.2.2.1, hpr.2.2.2.2, ?_⟩
      exact_mod_cast ((coordinate_bound d n a j).trans (hs a has).1).trans_lt hpr.2.1
    have hsign : Set.InjOn (fun a : Vec d n => decide (0 ≤ a j)) ↑V := by
      intro a ha b hb he
      obtain ⟨ha, hr, hu, hga, hma⟩ := hV a ha
      obtain ⟨hb, _, _, hgb, hmb⟩ := hV b hb
      have hdv := dvd_sub hga hgb
      rw [(hj a b (hline a ha b hb)).2] at hdv
      refine eq_of_line (hline a ha b hb) (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd
        (((Nat.prime_iff_prime_int.mp hr).dvd_mul.mp hdv).resolve_left hu) ?_))
      simp only [decide_eq_decide] at he
      rw [abs_lt] at hma hmb ⊢
      omega
    rw [← Finset.card_image_iff.mpr hsign]
    exact (Finset.card_le_univ _).trans (by simp)
  apply thin_sub (thin_union hzero hrest)
  filter_upwards with A a ha
  by_cases hz : f a = 0
  · obtain ⟨p,_,_,hu,_⟩ := ha
    exact Or.inl ⟨fun he => hu (he.symm ▸ dvd_zero _), hz⟩
  exact Or.inr ⟨ha,hz⟩

end Escape

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
