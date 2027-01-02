/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.Reduction

/-!
# Random Fano hypersurfaces: a congruence sieve and conics

For `2 ≤ d ≤ n`, the primitive lattice proportion tends to zero if, for some `c > 0` and every odd
prime `p`, a proportion at most `1 / (1 + c/p)` of the residue classes modulo `p²` covers all
coefficient vectors satisfying the predicate. For plane conics the local proportion tends to zero.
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

/-! ### A density-zero criterion using covers modulo the squares of odd primes -/

namespace Sieve

variable {ι : Type} [Fintype ι]

/-- Vectors indexed by `ι` with entries in `ZMod m`. -/
abbrev ModVec (ι : Type) (m : ℕ) := ι → ZMod m

/-- Every integer vector satisfying `P` reduces modulo `m` to a member of `T`. -/
def Covers (P : (ι → ℤ) → Prop) (m : ℕ) (T : Finset (ModVec ι m)) :=
  ∀ a, P a → (fun i => (a i : ZMod m)) ∈ T

omit [Fintype ι] in
private lemma combine {P : (ι → ℤ) → Prop} {m k : ℕ} (h : m.Coprime k)
    {T : Finset (ModVec ι m)} {U : Finset (ModVec ι k)} (ht : Covers P m T) (hu : Covers P k U) :
    ∃ S : Finset (ModVec ι (m * k)), Covers P (m * k) S ∧ S.card ≤ T.card * U.card := by
  classical
  let f := fun z : ModVec ι m × ModVec ι k => fun i =>
    (ZMod.chineseRemainder h).symm (z.1 i, z.2 i)
  refine ⟨(T ×ˢ U).image f, ?_, Finset.card_image_le.trans (by rw [Finset.card_product])⟩
  intro a ha
  refine Finset.mem_image.mpr ⟨((fun i => (a i : ZMod m)), fun i => (a i : ZMod k)),
    Finset.mem_product.mpr ⟨ht a ha, hu a ha⟩, ?_⟩
  funext i
  apply (ZMod.chineseRemainder h).injective
  exact Prod.ext (by simp [f]) (by simp [f])

private lemma sieve_bound {P : (ι → ℤ) → Prop} {c : ℝ} (hc : 0 < c)
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ S : Finset (ModVec ι (p ^ 2)),
      Covers P (p ^ 2) S ∧ (1 + c / p) * S.card ≤ ((p : ℝ) ^ 2) ^ Fintype.card ι)
    (s : Finset Nat.Primes) (hs : ∀ p ∈ s, p.val ≠ 2) :
    let M := ∏ p ∈ s, p.val ^ 2
    ∃ S : Finset (ModVec ι M), Covers P M S ∧
      (1 + c * ∑ p ∈ s, 1 / (p.val : ℝ)) * S.card ≤ (M : ℝ) ^ Fintype.card ι := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    refine ⟨Finset.univ, fun a _ => Finset.mem_univ _, ?_⟩
    simp [ModVec]
  | @insert p s hp ih =>
    obtain ⟨T, ht, htc⟩ := h p.val p.property (hs p (Finset.mem_insert_self _ _))
    obtain ⟨U, hu, huc⟩ := ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : (p.val ^ 2).Coprime (∏ q ∈ s, q.val ^ 2) := by
      refine Nat.Coprime.prod_right fun q hq => Nat.Coprime.pow _ _ ?_
      exact (Nat.coprime_primes p.property q.property).mpr fun e =>
        hp ((Subtype.ext e : p = q).symm ▸ hq)
    obtain ⟨S, hs', hcard⟩ := combine hcop ht hu
    dsimp only
    rw [Finset.prod_insert hp, Finset.sum_insert hp]
    refine ⟨S, hs', ?_⟩
    let r := ∑ q ∈ s, 1 / (q.val : ℝ)
    have hr : 0 ≤ r := by unfold r; positivity
    have hle : 1 + c * (1 / (p.val : ℝ) + r) ≤ (1 + c / p.val) * (1 + c * r) := by
      rw [mul_add c, ← mul_div_assoc, mul_one]
      nlinarith [mul_nonneg (show 0 ≤ c / p.val by positivity) (mul_nonneg hc.le hr)]
    have hh := mul_le_mul htc huc (by positivity) (by positivity)
    have hcast : (S.card : ℝ) ≤ T.card * (U.card : ℝ) := by exact_mod_cast hcard
    refine (mul_le_mul hle hcast (by positivity) (by positivity)).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow, mul_pow]
    convert hh using 1
    ring

private lemma thin_covers {P : (ι → ℤ) → Prop} {c : ℝ} (hc : 0 < c)
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ S : Finset (ModVec ι (p ^ 2)),
      Covers P (p ^ 2) S ∧ (1 + c / p) * S.card ≤ ((p : ℝ) ^ 2) ^ Fintype.card ι)
    (K : ℝ) : ∃ M : ℕ, 0 < M ∧ ∃ S : Finset (ModVec ι M),
      Covers P M S ∧ K * S.card ≤ (M : ℝ) ^ Fintype.card ι := by
  have hb : ∃ s : Finset Nat.Primes, K / c + 1 < ∑ p ∈ s, 1 / (p.val : ℝ) := by
    by_contra! hle
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun p => by simp) hle)
  obtain ⟨s, hs⟩ := hb
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  let t := s.erase q
  have ht : ∀ p ∈ t, p.val ≠ 2 := fun p hp e => (Finset.mem_erase.mp hp).1 (Subtype.ext e)
  obtain ⟨S, hS, hcard⟩ := sieve_bound hc h t ht
  refine ⟨_, Finset.prod_pos (fun p _ => pow_pos p.property.pos _), S, hS, ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) hcard
  have hsum : K / c ≤ ∑ p ∈ t, 1 / (p.val : ℝ) := by
    have h₂ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_erase_subset q s)
      fun p _ _ => show 0 ≤ 1 / (p.val : ℝ) by positivity
    rw [Finset.sum_insert (Finset.notMem_erase _ _), show (q.val : ℝ) = 2 from rfl] at h₂
    linarith
  rw [div_le_iff₀ hc] at hsum
  linarith

/-- For finite `ι` and `0 < M ≤ A`, a cover `S` of `P` modulo `M` bounds the size of any set of
vectors satisfying `P` in `[-A,A]^ι` by `#S (5A/M)^#ι`. -/
lemma count_le {P : (ι → ℤ) → Prop} {M : ℕ} (hM : 0 < M) {S : Finset (ModVec ι M)}
    (hs : Covers P M S) {A : ℝ} (hA : (M : ℝ) ≤ A) {F : Set (ι → ℤ)}
    (hF : ∀ a ∈ F, P a ∧ ∀ i, |(a i : ℝ)| ≤ A) :
    (F.ncard : ℝ) ≤ S.card * (5 * A / M) ^ Fintype.card ι := by
  classical
  let _ : NeZero M := ⟨hM.ne'⟩
  have hmr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hmi : 0 < (M : ℤ) := by exact_mod_cast hM
  let b := ⌊2 * A / M⌋
  let Q : Finset (ι → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-b) b
  let f := fun a : ι → ℤ => ((fun i => (a i : ZMod M)), fun i => a i / (M : ℤ))
  have hmaps : Set.MapsTo f F (↑(S ×ˢ Q) : Set _) := by
    intro a ha
    refine Finset.mem_product.mpr ⟨hs a (hF a ha).1, Fintype.mem_piFinset.mpr ?_⟩
    intro i
    rw [Finset.mem_Icc, ← abs_le, Int.le_floor, le_div_iff₀ hmr, Int.cast_abs,
      ← abs_of_pos hmr, ← abs_mul, ← Int.cast_natCast, ← Int.cast_mul]
    have hid : a i / (M : ℤ) * M = a i - a i % (M : ℤ) := by
      rw [eq_sub_iff_add_eq, add_comm, Int.emod_add_ediv_mul]
    have hb : |((a i % (M : ℤ) : ℤ) : ℝ)| ≤ A := by
      rw [abs_of_nonneg (by exact_mod_cast Int.emod_nonneg (a i) hmi.ne')]
      exact (show ((a i % (M : ℤ) : ℤ) : ℝ) ≤ M by
        exact_mod_cast (Int.emod_lt_of_pos (a i) hmi).le).trans hA
    rw [hid, Int.cast_sub]
    exact (abs_sub _ _).trans (by linarith [(hF a ha).2 i])
  have hinj : Function.Injective f := by
    intro a b hab
    funext i
    have hr := congrArg (fun z => ((z.1 i : ZMod M).val : ℤ)) hab
    have hq := congrArg (fun z => z.2 i) hab
    simp only [f, ZMod.val_intCast] at hr hq
    exact (Int.emod_add_mul_ediv (a i) M).symm.trans (by
      rw [hr, hq, Int.emod_add_mul_ediv])
  have hcard := Set.ncard_le_ncard_of_injOn f hmaps hinj.injOn (S ×ˢ Q).finite_toSet
  rw [Set.ncard_coe_finset, Finset.card_product] at hcard
  have hqcard : Q.card = (2 * b + 1).toNat ^ Fintype.card ι := by
    simp [Q, Fintype.card_piFinset, Int.card_Icc, two_mul, add_right_comm b 1 b]
  rw [hqcard] at hcard
  have hA0 : 0 ≤ A := by linarith
  have hbn : 0 ≤ b := Int.floor_nonneg.mpr (by positivity)
  have hbase : ((2 * b + 1).toNat : ℝ) ≤ 5 * A / M := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    have hfl : (b : ℝ) ≤ 2 * A / M := Int.floor_le _
    rw [le_div_iff₀ hmr] at hfl ⊢
    linarith
  exact le_trans (by exact_mod_cast hcard : (F.ncard : ℝ) ≤ S.card *
    (((2 * b + 1).toNat : ℝ) ^ Fintype.card ι))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) (by positivity))

private lemma sieve_zero (hd : 2 ≤ d) (h₁ : d ≤ n) (P : Form n → Prop) {c : ℝ} (hc : 0 < c)
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ S : Finset (ModVec (Mon d n) (p ^ 2)),
      Covers (fun a => P (form d n a)) (p ^ 2) S ∧
      (1 + c / p) * S.card ≤ ((p : ℝ) ^ 2) ^ Fintype.card (Mon d n)) :
    Tendsto (latticeRatio d n P) atTop (nhds 0) := by
  apply density_zero_of_sparse d n hd h₁ P
  rw [Metric.tendsto_nhds]
  intro ε hε
  let N := Fintype.card (Mon d n)
  obtain ⟨M, hm, S, hS, hthin⟩ := thin_covers hc h (5 ^ N / (ε / 2))
  have hm' : (0 : ℝ) < M := by exact_mod_cast hm
  filter_upwards [eventually_ge_atTop (M : ℝ)] with A hA
  have hA' : 0 < A := hm'.trans_le hA
  have hcount := count_le hm hS hA (F := lattice d n P A) (by
    intro a ha
    refine ⟨ha.2.2, fun i => ?_⟩
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => (a j : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))).trans ha.2.1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [div_le_iff₀ (by positivity)]
  apply hcount.trans
  rw [div_pow, mul_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hthin
  convert mul_le_mul_of_nonneg_right hthin (pow_nonneg hA'.le N) using 1 <;> unfold N <;> ring

end Sieve

namespace Conic

private abbrev Coeff (R : Type) := Fin 6 → R

private def q {R : Type} [CommRing R] (a : Coeff R) (x : Fin 3 → R) : R :=
  a 0 * x 0 * x 0 + a 1 * x 0 * x 1 + a 2 * x 0 * x 2 +
    a 3 * x 1 * x 1 + a 4 * x 1 * x 2 + a 5 * x 2 * x 2

/-- The six exponent vectors of degree 2 in three variables, in the order used by `q`. -/
private def exps : Fin 6 → Fin 3 → ℕ :=
  ![![2, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 2, 0], ![0, 1, 1], ![0, 0, 2]]

/-- The degree-2 monomials in three variables, enumerated by `exps`. -/
private noncomputable def indices : Fin 6 ≃ Mon 2 2 :=
  Equiv.ofBijective (fun i => ⟨Finsupp.equivFunOnFinite.symm (exps i), by
    rw [Finsupp.degree_eq_sum]
    revert i
    decide⟩) <| by
    refine ⟨fun i j h => (by decide : Function.Injective exps) (by simpa using h), fun m => ?_⟩
    have ht := (by decide : ∀ m ∈ Finset.Nat.antidiagonalTuple 3 2, ∃ i, exps i = m) m.1
      (Finset.Nat.mem_antidiagonalTuple.mpr ((Finsupp.degree_eq_sum _).symm.trans m.2))
    exact ht.imp fun i hi => Subtype.ext (by simp [hi])

private lemma eval_q {K : Type} [Field K] [CharZero K] (a : Vec 2 2) (x : Fin 3 → K) :
    aeval x (form 2 2 a) = q (fun i => (a (indices i) : K)) x := by
  rw [form, map_sum, ← indices.sum_comp, Fin.sum_univ_six]
  simp [aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_three, q, indices, exps]
  ring

private lemma mod_zero (p : ℕ) [Fact p.Prime] {a : Vec 2 2} (ha : AllLocal 2 (form 2 2 a)) :
    ∃ (z : Fin 3 → ZMod (p ^ 2)) (j : Fin 3), z j = 1 ∧
      q (fun i => (a (indices i) : ZMod (p ^ 2))) z = 0 := by
  obtain ⟨x, hx, hfx⟩ := solution_field.mp (ha.2 p)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun k => ‖x k‖) Finset.univ_nonempty
  have hjp := (norm_pos_iff.mpr (show x i ≠ 0 from hi)).trans_le (hj i (Finset.mem_univ _))
  let y : Fin 3 → ℤ_[p] := fun k => ⟨x k / x j, by
    change ‖x k / x j‖ ≤ 1
    rw [norm_div, div_le_one₀ hjp]
    exact hj k (Finset.mem_univ _)⟩
  have hjy : y j = 1 := PadicInt.ext (div_self (norm_pos_iff.mp hjp))
  have he : q (fun i => (a (indices i) : ℤ_[p])) y = 0 := by
    have hu := eval_scalar (form_homogeneous a) x (x j)⁻¹
    rw [eval_q, hfx, mul_zero, show (x j)⁻¹ • x = fun k => x k / x j from
      funext fun k => (div_eq_inv_mul _ _).symm] at hu
    exact PadicInt.ext hu
  refine ⟨fun i => PadicInt.toZModPow 2 (y i), j, by simp [hjy], ?_⟩
  simpa [q] using congrArg (PadicInt.toZModPow 2) he

section Obstruction

variable {p : ℕ} [hp : Fact p.Prime]

private abbrev R (p : ℕ) := ZMod (p ^ 2)
private noncomputable def red (p : ℕ) : R p →+* ZMod p :=
  ZMod.castHom (by exact dvd_pow_self p (by decide : 2 ≠ 0)) _

private lemma unit_of_red {x : R p} (h : red p x ≠ 0) : IsUnit x := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, Ne, ZMod.natCast_eq_zero_iff] at h
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  exact (hp.out.coprime_iff_not_dvd.mpr h).symm.pow_right _

private lemma sq_zero {x : R p} (h : red p x = 0) : x ^ 2 = 0 := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at h
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow_of_dvd h _

/-- For prime `p`, the residues modulo `p²` that reduce modulo `p` into `t` number `p · #t`. -/
private lemma card_red (t : Finset (ZMod p)) :
    (Finset.univ.filter fun a : R p => red p a ∈ t).card = t.card * p := by
  have hs : Function.Surjective (red p) := ZMod.ringHom_surjective _
  have hc (t : Finset (ZMod p)) := Finset.sum_card_fiberwise_eq_card_filter Finset.univ t (red p)
  have he (x : ZMod p) := AddMonoidHom.card_fiber_eq_of_mem_range (red p) (hs x) (hs 0)
  simp only [he, Finset.sum_const, smul_eq_mul] at hc
  have h := hc Finset.univ
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, ZMod.card, pow_two] at h
  rw [← hc, Nat.eq_of_mul_eq_mul_left hp.out.pos h]

private noncomputable def nsq (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  Finset.univ.filter fun x => ¬ IsSquare x

private lemma nsq_card (ho : p ≠ 2) : 2 * (nsq p).card + 1 = p := by
  have he (x : ZMod p) : quadraticChar (ZMod p) x + 2 * (if ¬ IsSquare x then 1 else 0) +
      (if x = 0 then 1 else 0) = 1 := by
    rw [quadraticChar_apply, quadraticCharFun]
    split_ifs <;> simp_all
  have hs := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => he x
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
    quadraticChar_sum_zero (by rwa [ZMod.ringChar_zmod_n])] at hs
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul, mul_one, zero_add] at hs
  exact_mod_cast hs

private noncomputable def factors (p : ℕ) [Fact p.Prime] : Finset (R p) :=
  Finset.univ.filter fun a => red p a ∈ nsq p

private noncomputable def constants (p : ℕ) [Fact p.Prime] : Finset (R p) :=
  (Finset.univ.filter fun a => red p a ∈ ({0} : Finset (ZMod p))).erase 0

private lemma factors_spec {a : R p} (h : a ∈ factors p) : ¬ IsSquare (red p a) := by
  simpa [factors, nsq] using h

private lemma factors_unit {a : R p} (h : a ∈ factors p) : IsUnit a :=
  unit_of_red fun he => factors_spec h (he.symm ▸ IsSquare.zero)

private lemma constants_spec {a : R p} (h : a ∈ constants p) : red p a = 0 ∧ a ≠ 0 := by
  simpa [constants, and_comm] using h

private abbrev Params (p : ℕ) := R p × R p × R p × R p × R p × R p

private noncomputable def params (p : ℕ) [Fact p.Prime] : Finset (Params p) :=
  factors p ×ˢ factors p ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ constants p

private noncomputable def bad : Params p → Coeff (R p)
  | (a,t,b,c,d,e) => ![a, 2*a*b, 2*a*c, a*(b^2-t), 2*a*(b*c-t*d), a*(c^2-t*d^2)+e]

private lemma bad_inj (ho : p ≠ 2) : Set.InjOn (bad (p := p)) ↑(params p) := by
  rintro ⟨a,t,b,c,d,e⟩ hs ⟨a',t',b',c',d',e'⟩ _ he
  simp only [Finset.mem_coe, params, Finset.mem_product] at hs
  have ha := factors_unit hs.1
  have ht := factors_unit hs.2.1
  have h2 : IsUnit (2 : R p) := by
    have hcop := Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two ho)
    simpa using (ZMod.isUnit_iff_coprime 2 (p ^ 2)).mpr (hcop.pow_right 2)
  have h0 : a = a' := congrFun he 0
  subst a'
  have hb : b = b' := (h2.mul ha).mul_right_inj.mp (congrFun he 1)
  have hc : c = c' := (h2.mul ha).mul_right_inj.mp (congrFun he 2)
  subst b' c'
  have ht' : b^2 - t = b^2 - t' := ha.mul_right_inj.mp (congrFun he 3)
  have hte : t = t' := by simpa [sub_eq_add_neg] using ht'
  subst t'
  have hd : b*c - t*d = b*c - t*d' := (h2.mul ha).mul_right_inj.mp (congrFun he 4)
  have hde : d = d' := ht.mul_right_inj.mp (by simpa [sub_eq_add_neg] using hd)
  subst d'
  have he' : a*(c^2-t*d^2)+e = a*(c^2-t*d^2)+e' := congrFun he 5
  have hee := add_left_cancel he'
  subst e'
  rfl

private lemma obstruct {s : Params p} (hs : s ∈ params p) (x : Fin 3 → R p)
    (j : Fin 3) (hj : x j = 1) : q (bad s) x ≠ 0 := by
  rcases s with ⟨a,t,b,c,d,e⟩
  simp only [params, Finset.mem_product] at hs
  have ha : red p a ≠ 0 := fun h => factors_spec hs.1 (by rw [h]; exact IsSquare.zero)
  have ht := factors_spec hs.2.1
  obtain ⟨he, he'⟩ := constants_spec hs.2.2.2.2.2
  let U := x 0 + b * x 1 + c * x 2
  let V := x 1 + d * x 2
  intro hf
  have h : a * (U ^ 2 - t * V ^ 2) + e * x 2 ^ 2 = 0 := by
    convert hf using 1
    simp [q, bad, U, V]
    ring
  have hr := congrArg (red p) h
  simp only [map_add, map_mul, map_sub, map_pow, he, zero_mul, add_zero, map_zero] at hr
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left ha)
  have hv : red p V = 0 := by
    by_contra hv'
    apply ht
    refine ⟨red p U / red p V, ?_⟩
    rw [← sq, div_pow, heq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hv')]
  have hu : red p U = 0 := by simpa [hv] using heq
  rw [sq_zero hu, sq_zero hv, mul_zero, sub_zero, mul_zero, zero_add] at h
  have hx2 : red p (x 2) = 0 := by
    by_contra hn
    exact he' (((unit_of_red hn).pow 2).mul_left_inj.mp (h.trans (zero_mul _).symm))
  have hx1 : red p (x 1) = 0 := by simpa [V, hx2] using hv
  have hx0 : red p (x 0) = 0 := by simpa [U, hx1, hx2] using hu
  have hh : red p (x j) = 0 := by fin_cases j <;> assumption
  simp [hj] at hh

private lemma params_card (ho : p ≠ 2) : (p : ℝ) ^ 12 ≤ 32 * p * ((params p).card : ℝ) := by
  have hf : (factors p).card = (nsq p).card * p := card_red _
  have hc : (constants p).card = p - 1 := by
    rw [constants, Finset.card_erase_of_mem (by simp), card_red, Finset.card_singleton, one_mul]
  have hn := nsq_card ho
  have h2 := hp.out.two_le
  have hl : (p : ℝ) ≤ 4 * (nsq p).card := by exact_mod_cast (show p ≤ 4 * (nsq p).card by omega)
  have hl' : (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show p ≤ 2 * (p - 1) by omega)
  simp only [params, Finset.card_product, hf, hc, Finset.card_univ, R, ZMod.card,
    Nat.cast_mul, Nat.cast_pow]
  have hh := mul_le_mul (pow_le_pow_left₀ (by positivity) hl 2) hl' (by positivity) (by positivity)
  convert mul_le_mul_of_nonneg_left hh (pow_nonneg (Nat.cast_nonneg (α := ℝ) p) 9) using 1 <;> ring

end Obstruction

private lemma cover (p : ℕ) (hp : p.Prime) (ho : p ≠ 2) :
    ∃ S : Finset (Sieve.ModVec (Mon 2 2) (p ^ 2)),
      Sieve.Covers (fun a => AllLocal 2 (form 2 2 a)) (p ^ 2) S ∧
      (1 + (1/32 : ℝ) / p) * S.card ≤ ((p : ℝ) ^ 2) ^ Fintype.card (Mon 2 2) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let f : Params p → Sieve.ModVec (Mon 2 2) (p ^ 2) := fun u i => bad u (indices.symm i)
  let T := (params p).image f
  have htc : T.card = (params p).card := by
    apply Finset.card_image_iff.mpr
    intro u hu v hv huv
    apply bad_inj ho hu hv
    funext i
    simpa [f] using congrFun huv (indices i)
  have hmon : Fintype.card (Mon 2 2) = 6 := by rw [← Fintype.card_congr indices, Fintype.card_fin]
  refine ⟨Tᶜ, ?_, ?_⟩
  · intro a ha
    apply Finset.mem_compl.mpr
    intro h
    obtain ⟨u, hu, e⟩ := Finset.mem_image.mp h
    obtain ⟨z, j, hj, hz⟩ := mod_zero p ha
    apply obstruct hu z j hj
    rwa [show bad u = fun i => (a (indices i) : ZMod (p ^ 2)) from
      funext fun i => by simpa [f] using congrFun e (indices i)]
  · have hall : Fintype.card (Sieve.ModVec (Mon 2 2) (p ^ 2)) = p ^ 12 := by
      change Fintype.card (Mon 2 2 → ZMod (p ^ 2)) = p ^ 12
      rw [Fintype.card_fun, ZMod.card, hmon, ← pow_mul]
    have hsum : ((Tᶜ.card : ℕ) : ℝ) + (params p).card = (p : ℝ) ^ 12 := by
      exact_mod_cast (show Tᶜ.card + (params p).card = p ^ 12 by
        rw [← htc, Finset.card_compl_add_card, hall])
    rw [hmon, ← pow_mul]
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
    rw [add_mul, one_mul, div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ hp']
    norm_num
    nlinarith [params_card (p := p) ho, congrArg (fun z : ℝ => z * p) hsum,
      Nat.cast_nonneg (α := ℝ) (params p).card]

private lemma local_zero : Tendsto (latticeRatio 2 2 (AllLocal 2)) atTop (nhds 0) :=
  Sieve.sieve_zero 2 2 le_rfl le_rfl _ (by norm_num : (0 : ℝ) < 1/32) cover

private theorem local_density_zero : ρLoc 2 2 = 0 := by
  have ht : Tendsto (localRatio 2 2) atTop (nhds 0) := by
    rw [localRatio_eq, latticeRatio_congr 2 2 (P := fun f => HasSolutionsIn f 𝔸)
      (Q := AllLocal 2) (fun _ hf => local_iff hf)]
    exact local_zero
  exact ht.limUnder_eq

/-- For plane conics the proportion with a rational point tends to the local density. -/
theorem conic_case : Tendsto (ρ 2 2) atTop (nhds (ρLoc 2 2)) := by
  apply density_of_estimates 2 2 (local_convergence_of_lattice 2 2 ⟨0, local_zero⟩)
  rw [show exceptionalRatio 2 2 = fun _ => 0 from funext (exceptional_quadratic 2)]
  exact tendsto_const_nhds

end Conic

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
