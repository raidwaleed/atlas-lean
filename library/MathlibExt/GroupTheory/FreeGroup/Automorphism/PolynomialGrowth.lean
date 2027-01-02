/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.Algebra.Group.End
import MathlibExt.GroupTheory.FreeGroup.Automorphism.IteratedFolds

/-!
# A triangular cover for a positive power of a polynomially growing automorphism

For a free group of finite rank, work among graph representatives of bounded size, minimizing first
the largest Perron factor and then the number of edges attaining it. If this factor exceeds one,
either some turn degenerates under iteration and a sequence of folds improves the second minimum,
or none does and the weighted train-track condition gives an exponentially growing conjugacy class.

Thus some representative has all factors at most one. Its substitution matrix has polynomially
bounded powers. Adding one generator absorbs the conjugation in the marking and preserves
the diagonal bounds. The triangular cover theorem for substitutions then applies.
-/

open FreeGroup renaming IsEdgePath → Walk

namespace MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal

section Marking

variable {X : Type} [Fintype X] [DecidableEq X]

/- Absorb the conjugator in a new generator. Each old letter has the same return counts as
before, and the new generator occurs exactly once in each of its own iterated images. -/
private theorem cover_of_outer {G : Type} [Group G] (φ : MulAut G) (f : X → List (X × Bool))
    (j : G →* FreeGroup X) (hj : Function.Injective j) (c : FreeGroup X)
    (he : ∀ w, wordHom f (j w) = c * j (φ w) * c⁻¹)
    (hs : ∀ i, ∃ C d : ℕ, ∀ m : ℕ, ((Matrix.of (incidence f)) ^ m) i i ≤ C * (m + 1) ^ d) :
    ∃ d : ℕ, 0 < d ∧ TriangularCover (φ ^ d) := by
  let ι : FreeGroup X →* FreeGroup (Option X) := FreeGroup.map some
  have hι : Function.Injective ι := FreeGroup.map_injective (Option.some_injective X)
  let lif : List (X × Bool) → List (Option X × Bool) := List.map fun a => (some a.1, a.2)
  have hlif : ∀ l, FreeGroup.mk (lif l) = ι (FreeGroup.mk l) := fun l => by
    rw [show ι = FreeGroup.map some from rfl, FreeGroup.map.mk]
  let g : Option X → List (Option X × Bool) := fun o => match o with
    | none => (none, true) :: lif (c⁻¹).toWord
    | some x => lif (f x)
  let e : FreeGroup (Option X) := FreeGroup.of none
  have hge : wordHom g e = e * ι c⁻¹ := by
    rw [show wordHom g e = FreeGroup.mk (g none) from FreeGroup.lift_apply_of]
    change FreeGroup.mk ([(none, true)] ++ lif (c⁻¹).toWord) = _
    rw [← FreeGroup.mul_mk, hlif, FreeGroup.mk_toWord]; rfl
  have hgι : ∀ w, wordHom g (ι w) = ι (wordHom f w) := by
    have : (wordHom g).comp ι = ι.comp (wordHom f) := by
      apply FreeGroup.ext_hom
      intro x
      simp only [MonoidHom.comp_apply]
      rw [show ι (FreeGroup.of x) = FreeGroup.of (some x) from FreeGroup.map.of,
        show wordHom g (FreeGroup.of (some x)) = FreeGroup.mk (g (some x)) from
          FreeGroup.lift_apply_of,
        show wordHom f (FreeGroup.of x) = FreeGroup.mk (f x) from FreeGroup.lift_apply_of]
      exact hlif _
    exact DFunLike.congr_fun this
  let i : G →* FreeGroup (Option X) := (MulAut.conj e).toMonoidHom.comp (ι.comp j)
  have hi : ∀ w, i w = e * ι (j w) * e⁻¹ := fun w => rfl
  apply FreeGroup.exists_triangularCover_of_polynomial_substitution φ g i
  · exact (MulAut.conj e).injective.comp (hι.comp hj)
  · intro w
    change i (φ w) = wordHom g (i w)
    rw [hi, hi, map_mul, map_mul, map_inv, hge, hgι, he, map_mul, map_mul, map_inv]
    group
  · have hb : (instBEqOfDecidableEq : BEq (Option X)) = instBEqOption :=
      lawful_beq_subsingleton _ _
    have h0 : ∀ m : ℕ, ∀ x : X, ((Matrix.of (incidence g)) ^ m) (some x) none = 0 ∧
        ∀ y : X, ((Matrix.of (incidence g)) ^ m) (some x) (some y) =
          ((Matrix.of (incidence f)) ^ m) x y := by
      have hc : ∀ (l : List (X × Bool)),
          @List.count _ instBEqOfDecidableEq none ((lif l).map Prod.fst) = 0 ∧
          ∀ y, @List.count _ instBEqOfDecidableEq (some y) ((lif l).map Prod.fst) =
            (l.map Prod.fst).count y := by
        intro l
        have : (lif l).map Prod.fst = (l.map Prod.fst).map some := by
          simp [lif, List.map_map, Function.comp_def]
        rw [this, hb]
        refine ⟨List.count_eq_zero.mpr (by simp), fun y => ?_⟩
        exact List.count_map_of_injective _ _ (Option.some_injective X) y
      intro m
      induction m with
      | zero => intro x; simp [Matrix.one_apply]
      | succ m ih =>
        intro x
        simp only [pow_succ, Matrix.mul_apply, Fintype.sum_option, (ih x).1, (ih x).2, zero_mul,
          zero_add]
        refine ⟨Finset.sum_eq_zero fun z _ => ?_, fun y => Finset.sum_congr rfl fun z _ => ?_⟩
        · rw [Matrix.of_apply, show incidence g (some z) none = 0 from (hc (f z)).1, mul_zero]
        · rw [Matrix.of_apply, Matrix.of_apply, show incidence g (some z) (some y) =
            incidence f z y from (hc (f z)).2 y]
    have h1 : ∀ m : ℕ, ((Matrix.of (incidence g)) ^ m) none none = 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Matrix.mul_apply, Fintype.sum_option, ih]
        simp only [(h0 m _).1, mul_zero, Finset.sum_const_zero, add_zero, mul_one]
        have : @List.count _ instBEqOfDecidableEq none ((lif (c⁻¹).toWord).map Prod.fst) = 0 := by
          rw [hb]
          simp [lif, List.count_eq_zero]
        rw [Matrix.of_apply]
        change @List.count _ instBEqOfDecidableEq none
          (((none, true) :: lif (c⁻¹).toWord).map Prod.fst) = 1
        rw [List.map_cons, hb, List.count_cons_self, ← hb, this]
    rintro (_ | x)
    · exact ⟨1, 0, fun m => by
        change (Matrix.of (incidence g) ^ m) none none ≤ _
        simp [h1]⟩
    · obtain ⟨C, d, h⟩ := hs x
      exact ⟨C, d, fun m => by
        change (Matrix.of (incidence g) ^ m) (some x) (some x) ≤ _
        rw [(h0 m x).2]; exact h m⟩

end Marking

private def Slow {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) : Prop :=
  ∀ w, ∃ C e : ℕ, ∀ k : ℕ,
    (FreeGroup.reduceCyclically ((φ ^ k) w).toWord).length ≤ C * (k + 1) ^ e

section Improve

variable {G : Type} [Group G] {φ : MulAut G} {K : ℕ}

-- A failure of any depth gives a certificate lowering the top count by at least the level size.
private theorem unfold (k : ℕ) : ∀ (R : Rep φ K) {t : ℝ} (_ : 0 < t) {r p u w} {h : ℕ},
    Failure R t r p u w h k → ∃ R' : Rep φ K, ∃ m', Cert (incidence R'.f) t m' ∧
      m' + (Finset.univ.filter fun x => r x = h).card ≤ topCount r p t := by
  induction k with
  | zero => exact fun R _ _ _ _ _ _ _ hf => (failure_zero R hf).elim
  | succ k ih =>
    intro R t ht r p u w h hf
    rcases unfold_step R ht hf with hd | ⟨R', r', p', u', w', h', hf', hc⟩
    · exact hd
    · obtain ⟨R'', m'', hc'', hm''⟩ := ih R' ht hf'
      exact ⟨R'', m'', hc'', by omega⟩

/- Either free reduction and a sequence of folds lower the bound `m` on the number of letters
in levels of factor `t`, or some representative satisfies the weighted train track conditions
with factor `t` on a set that contains an edge of positive weight. -/
private theorem rep_fold (R : Rep φ K) {t : ℝ} (ht : 0 < t) {m : ℕ} (hm : m ≠ 0)
    (h : Cert (incidence R.f) t m) :
    (∃ R' : Rep φ K, ∃ m' < m, Cert (incidence R'.f) t m') ∨
      ∃ (R' : Rep φ K) (w : R'.X → ℝ) (L : Set R'.X),
        R'.toGraphRepresentative.IsWeightedTrainTrack t w L ∧ ∃ e ∈ L, 0 < w e := by
  classical
  let R₁ := tighten R
  have h₁ : Cert (incidence R₁.f) t m := cert_tighten R h
  obtain ⟨r, p, u, w, hc⟩ := Matrix.exists_perronFrobeniusLevels (Matrix.of (incidence R₁.f))
  obtain ⟨hle, hcount⟩ := canon_of_cert h₁ hc
  by_cases hlt : topCount r p t < m
  · exact .inl ⟨R₁, _, hlt, cert_of_canon hc hle ht⟩
  have heq : topCount r p t = m := le_antisymm hcount (not_lt.mp hlt)
  obtain ⟨x₀, hx₀⟩ : ∃ x, p (r x) = t := by
    have : 0 < topCount r p t := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp this
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  set h := r x₀ with hh
  let wH := levelWeight r w h
  have hw0 : ∀ x, 0 ≤ wH x := levelWeight_nonneg hc.wpos h
  have hpos : ∀ x, 0 < wH x ↔ r x = h := fun _ => levelWeight_pos hc.wpos
  have hmem : ∀ x, ∀ a ∈ R₁.f x, r a.1 ≤ r x := fun x a ha => by
    refine hc.le x a.1 fun h0 => ?_
    have : a.1 ∈ (R₁.f x).map Prod.fst := List.mem_map_of_mem ha
    exact (List.count_pos_iff.mpr this).ne' h0
  have hscale : ∀ x, r x ≤ h → wt wH (R₁.f x) = t * wH x := by
    intro x hx
    rw [wt_eq_sum]
    rcases hx.lt_or_eq with hx | hx
    · rw [show wH x = 0 from ite_eq_right_iff.mpr (fun h0 => absurd h0 hx.ne), mul_zero]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : r y = h
      · have : incidence R₁.f x y = 0 := by
          by_contra h0
          have := hc.le x y h0
          omega
        change (incidence R₁.f x y : ℝ) * _ = 0
        rw [this, Nat.cast_zero, zero_mul]
      · simp [wH, levelWeight, hy]
    · have hr := hc.right x
      rw [hx, hx₀] at hr
      rw [show wH x = w x by simp [wH, levelWeight, hx], ← hr, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [wH, levelWeight]
      split_ifs <;> simp [incidence]
  have hPD : ∀ d : R₁.X × Bool, ∃ (Pd : List (R₁.X × Bool)) (Dd : R₁.X × Bool), r d.1 = h →
      ∃ rest, dirWord R₁.f d = Pd ++ Dd :: rest ∧ wt wH Pd = 0 ∧ r Dd.1 = h := by
    intro d
    by_cases hd : r d.1 = h
    · have hp : 0 < wt wH (dirWord R₁.f d) := by
        have : wt wH (dirWord R₁.f d) = wt wH (R₁.f d.1) := by
          rcases d with ⟨x, _ | _⟩ <;> simp [dirWord, wt_invRev]
        rw [this, hscale _ hd.le, mul_pos_iff_of_pos_left ht]
        exact (hpos _).mpr hd
      obtain ⟨Pd, c, rest, he, hP, hc'⟩ := first_letter hw0 hp
      exact ⟨Pd, c, fun _ => ⟨rest, he, (wt_eq_zero hw0).mpr hP, (hpos _).mp hc'⟩⟩
    · exact ⟨[], d, fun h0 => (hd h0).elim⟩
  choose P D hPD using hPD
  by_cases hfail : ∃ k, Failure R₁ t r p u w h k
  · obtain ⟨k, hk⟩ := hfail
    obtain ⟨R', m', hc', hm'⟩ := unfold k R₁ ht hk
    have : 0 < (Finset.univ.filter fun x => r x = h).card :=
      Finset.card_pos.mpr ⟨x₀, by simp [hh]⟩
    exact .inl ⟨R', m', by omega, hc'⟩
  refine .inr ⟨R₁, wH, {x | r x ≤ h}, ⟨hw0, fun x hx a ha => (hmem x a ha).trans hx,
    fun x hx => hscale x hx, P, D, fun d _ hd => ?_, ?_⟩, x₀, le_refl (r x₀),
    (hpos _).mpr rfl⟩
  · obtain ⟨rest, h1, h2, h3⟩ := hPD d ((hpos _).mp hd)
    exact ⟨rest, h1, h2, (hpos _).mpr h3⟩
  intro _ x hx pre a v b post he ha hv hb k d hk
  have ha' := (hpos _).mp ha
  have hxh : r x = h := le_antisymm hx (ha' ▸ hmem x a (by rw [he]; simp))
  exact hfail ⟨k, hc, hle, by rw [hh]; exact hx₀, tighten_reduced R, P, D,
    fun d hd => hPD d hd, x, hxh, pre, a, v, b, post, he, ha', hv, (hpos _).mp hb, d, hk⟩

open Filter Topology in
private theorem exponential_conflict {C t : ℝ} (hC : 0 < C) (ht : 1 < t) (A d : ℕ) :
    ∃ k : ℕ, (A : ℝ) * ((k : ℝ) + 1) ^ d < C * t ^ k := by
  have h0 : 0 < t := by linarith
  have hu := (tendsto_pow_const_mul_const_pow_of_lt_one d (r := t⁻¹)
    (by positivity) (inv_lt_one_of_one_lt₀ ht)).comp (tendsto_add_atTop_nat 1)
  have hs := hu.const_mul ((A : ℝ) * t)
  rw [mul_zero] at hs
  obtain ⟨k, hk⟩ := (hs.eventually (gt_mem_nhds hC)).exists
  change (A : ℝ) * t * (↑(k + 1 : ℕ) ^ d * (t⁻¹) ^ (k + 1)) < C at hk
  refine ⟨k, ?_⟩
  rw [Nat.cast_add, Nat.cast_one, inv_pow, pow_succ] at hk
  field_simp at hk
  linarith

private theorem rep_growth {n : ℕ} {φ : MulAut (FreeGroup (Fin n))} {K : ℕ} (R : Rep φ K)
    (hg : Slow φ) {t : ℝ} (ht : 1 < t) {w : R.X → ℝ} {L : Set R.X}
    (hL : R.toGraphRepresentative.IsWeightedTrainTrack t w L)
    {e : R.X} (he : e ∈ L) (hw : 0 < w e) : False := by
  obtain ⟨g, C, hC, hb⟩ :=
    FreeGroup.exists_exponential_cyclicLength_of_trainTrack R.toGraphRepresentative ht hL he hw
  obtain ⟨A, d, ha⟩ := hg g
  obtain ⟨k, hk⟩ := exponential_conflict hC ht A d
  exact (hk.not_ge ((hb k).trans (by exact_mod_cast ha k)))

private theorem rep_improve {n : ℕ} {φ : MulAut (FreeGroup (Fin n))} {K : ℕ} (R : Rep φ K)
    (hg : Slow φ) {t : ℝ} (ht : 1 < t) {m : ℕ} (hm : m ≠ 0) (h : Cert (incidence R.f) t m) :
    ∃ R' : Rep φ K, ∃ m' < m, Cert (incidence R'.f) t m' := by
  rcases rep_fold R (zero_lt_one.trans ht) hm h with h | ⟨R', w, L, hL, e, he, hw⟩
  · exact h
  · exact (rep_growth R' hg ht hL he hw).elim

private theorem rose_walk {X : Type} (l : List (X × Bool)) :
    Walk (fun _ => ()) (fun _ => ()) () l () := by
  induction l with
  | nil => rfl
  | cons s l ih => rcases s with ⟨x, _ | _⟩ <;> exact ⟨rfl, ih⟩

private theorem rep_init {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) :
    ∃ R : Rep φ n, Fintype.card R.X ≤ 3 * (n + 1) := by
  let f := fun i => (φ (FreeGroup.of i)).toWord
  have he : wordHom f = φ.toMonoidHom := by
    apply FreeGroup.ext_hom
    intro i
    rw [wordHom, FreeGroup.lift_apply_of]
    exact FreeGroup.mk_toWord
  refine ⟨{
    V := Unit
    X := Fin n
    finV := inferInstance
    decV := inferInstance
    finX := inferInstance
    decX := inferInstance
    ι := fun _ => ()
    τ := fun _ => ()
    f := f
    F := id
    walk := fun _ => rose_walk _
    j := MonoidHom.id _
    inj := fun _ _ h => h
    o := ()
    based := fun _ => rose_walk _
    c := 1
    equi := fun g => by
      change wordHom f g = 1 * φ g * (1 : FreeGroup (Fin n))⁻¹
      simp [he]
    conn := fun v => ⟨[], Subsingleton.elim () v⟩
    surj := fun p _ => ⟨FreeGroup.mk p, rfl⟩
    size := by simp }, ?_⟩
  change Fintype.card (Fin n) ≤ _
  rw [Fintype.card_fin]; omega

end Improve

private theorem cover_of_slow {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) (hg : Slow φ) :
    ∃ d : ℕ, 0 < d ∧ TriangularCover (φ ^ d) := by
  classical
  by_contra hno
  have hbig : ∀ (R : Rep φ n) r p u w, Levels (incidence R.f) r p u w → ∃ x, 1 < p (r x) := by
    intro R r p u w hc
    by_contra! h
    obtain ⟨C, d, hpow⟩ := hc.exists_pow_apply_le_iff.mpr h
    exact hno (cover_of_outer φ R.f R.j R.inj R.c R.map_mark fun i => ⟨C, d, fun m => hpow m i i⟩)
  let N := 3 * (n + 1)
  let 𝒮 : Set ℝ := {t | 1 < t ∧ ∃ R : Rep φ n, Fintype.card R.X ≤ N ∧ ∃ r p u w,
    Levels (incidence R.f) r p u w ∧ (∀ x, p (r x) ≤ t) ∧ ∃ x, p (r x) = t}
  have peak : ∀ R : Rep φ n, Fintype.card R.X ≤ N → ∃ r p u w, Levels (incidence R.f) r p u w ∧
      ∃ t ∈ 𝒮, (∀ x, p (r x) ≤ t) ∧ ∃ x, p (r x) = t := by
    intro R hR
    obtain ⟨r, p, u, w, hc⟩ := Matrix.exists_perronFrobeniusLevels (Matrix.of (incidence R.f))
    obtain ⟨x, hx⟩ := hbig R r p u w hc
    obtain ⟨z, _, hz⟩ :=
      Finset.exists_max_image Finset.univ (fun x => p (r x)) ⟨x, Finset.mem_univ _⟩
    exact ⟨r, p, u, w, hc, p (r z), ⟨hx.trans_le (hz x (Finset.mem_univ _)), R, hR, r, p, u, w, hc,
      fun y => hz y (Finset.mem_univ _), z, rfl⟩, fun y => hz y (Finset.mem_univ _), z, rfl⟩
  obtain ⟨R₀, hR₀⟩ := rep_init φ
  obtain ⟨_, _, _, _, _, t₀, ht₀, _⟩ := peak R₀ hR₀
  have hfin : (𝒮 ∩ Set.Iic t₀).Finite := by
    refine (Matrix.PerronFrobeniusLevels.finite_setOf_factor_le N t₀).subset ?_
    rintro s ⟨⟨_, R, hR, r, p, u, w, hc, _, hx⟩, hs⟩
    exact ⟨hs, R.X, R.finX, _, r, p, u, w, hR, hc, hx⟩
  obtain ⟨t, ⟨ht, ht'⟩, hmin⟩ := hfin.exists_minimal ⟨t₀, ht₀, le_refl t₀⟩
  have hmin' : ∀ s ∈ 𝒮, t ≤ s := by
    intro s hs
    by_contra! hlt
    exact absurd (hmin ⟨hs, hlt.le.trans ht'⟩ hlt.le) (not_le_of_gt hlt)
  have hex : ∃ m, ∃ R : Rep φ n, Fintype.card R.X ≤ N ∧ Cert (incidence R.f) t m := by
    obtain ⟨h1, R, hR, r, p, u, w, hc, hle, _⟩ := ht
    exact ⟨_, R, hR, cert_of_canon hc hle (by linarith)⟩
  obtain ⟨R, hR, hcert⟩ := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by
    intro h0
    obtain ⟨r, p, u, w, hc, s, hs, _, x, hx⟩ := peak R hR
    have h := canon_of_cert hcert hc
    rw [h0, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    have := hmin' s hs
    have := h.1 x
    exact h.2 (Finset.mem_univ x) (by linarith)
  obtain ⟨R', m', hm', hcert'⟩ := rep_improve R hg ht.1 hne hcert
  obtain ⟨R'', hR'', hcert''⟩ := rep_normalize R' hcert'
  exact Nat.find_min hex hm' ⟨R'', hR'', hcert''⟩

end MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal

open MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal

/-- **A triangular cover for a positive power of a polynomially growing automorphism of a free
group of finite rank.** Let $φ$ be an automorphism of the free group $F_n$ on $n$ generators.
Suppose that for each $g$ there are natural numbers $C,e$ such that the cyclically reduced
length of $φ^k(g)$ in the standard basis is at most $C(k+1)^e$ for all integers $k ≥ 0$.

Then there exist a positive integer $d$, a finite set $S$, a function $r : S → ℕ$, an
automorphism $α$ of the free group on $S$, and an injective homomorphism $j$ from $F_n$ into
that group such that $j(φ^d(g)) = α(j(g))$ for every $g$. For every $s$ in $S$, the image
$α(s)$ has the form $u s v$, where $u$ and $v$ lie in the subgroup generated by the $t$ in
$S$ with $r(t) < r(s)$. This includes rank zero, and $S$ is allowed to be empty.

See also M. Bestvina and M. Handel, Train tracks and automorphisms of free groups, Ann. of Math.
135 (1992) (not read; unverified); M. Bestvina, M. Feighn and M. Handel, The Tits alternative
for Out(F_n) I: Dynamics of exponentially-growing automorphisms, Ann. of Math. (2) 151 (2000),
and II: A Kolchin type theorem, Ann. of Math. (2) 161 (2005). This formalization makes no claim
of independence or priority. -/
public theorem FreeGroup.exists_triangularCover_of_polynomialGrowth {n : ℕ}
    (φ : MulAut (FreeGroup (Fin n)))
    (hφ : ∀ w, ∃ C e : ℕ, ∀ k : ℕ,
      (FreeGroup.reduceCyclically ((φ ^ k) w).toWord).length ≤ C * (k + 1) ^ e) :
    ∃ d : ℕ, 0 < d ∧ ∃ (S : Type) (_ : Finite S) (r : S → ℕ) (α : MulAut (FreeGroup S)),
      (∀ s : S, let H := Subgroup.closure (FreeGroup.of '' {t | r t < r s})
        ∃ u ∈ H, ∃ v ∈ H, α (FreeGroup.of s) = u * FreeGroup.of s * v) ∧
      ∃ j : FreeGroup (Fin n) →* FreeGroup S, Function.Injective j ∧
        ∀ w, j ((φ ^ d) w) = α (j w) :=
  cover_of_slow φ hφ
