/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.AmenableGroup
public import MathlibExt.GroupTheory.FreeBurnside.FineWilf
public import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic

/-!
# Non-amenability from non-trivial power-free words

If a group receives a homomorphism from the free group of rank two under which every nonempty
reduced word without a high power as a factor survives, then the group is not amenable.
-/

@[expose] public section

open scoped Pointwise symmDiff

namespace MathlibExt.GroupTheory.FreeBurnside.Internal

/- A word is `K`-power-free when no nonempty word occurs in it `K` times in a row. -/
def PowerFree {α : Type*} (K : ℕ) (w : List α) : Prop :=
  ∀ x : List α, (List.replicate K x).flatten <:+: w → x = []

namespace PowerFree

variable {α : Type*} {K : ℕ} {w : List α}

/- A factor of a `K`-power-free word is `K`-power-free. -/
private theorem of_infix {v : List α} (h : PowerFree K w) (hv : v <:+: w) : PowerFree K v :=
  fun x hx => h x (hx.trans hv)

/- A `K`-power-free word is `K'`-power-free for every `K' ≥ K`. -/
theorem mono {K' : ℕ} (h : PowerFree K w) (hK : K ≤ K') : PowerFree K' w := by
  intro x hx
  refine h x (List.IsInfix.trans ?_ hx)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
  rw [List.replicate_add, List.flatten_append]
  exact (List.prefix_append _ _).isInfix

end PowerFree

section Core

variable {G : Type*} [Group G]

open Classical in
/- An amenable group contains, for every finite symmetric family of `2 * d` letters with `d`
positive, a finite nonempty set in which every element keeps at least `d` neighbours. -/
private theorem exists_core_of_isAmenable {ι : Type*} [Fintype ι] (hG : IsAmenable G) (s : ι → G)
    (inv : ι → ι) (hinv : ∀ i, s (inv i) = (s i)⁻¹) (hinv' : Function.Involutive inv)
    (d : ℕ) (hd : 0 < d) (hcard : Fintype.card ι = 2 * d) :
    ∃ F : Finset G, F.Nonempty ∧
      ∀ g ∈ F, d ≤ (Finset.univ.filter fun i => s i * g ∈ F).card := by
  by_contra hcon
  push Not at hcon
  -- without such a set, every finite set spans few ordered edges
  have key : ∀ N : ℕ, ∀ F : Finset G, F.card = N →
      ∑ g ∈ F, (Finset.univ.filter fun i => s i * g ∈ F).card + 2 * F.card ≤ 2 * d * F.card := by
    intro N
    induction N with
    | zero => intro F hF; rw [Finset.card_eq_zero] at hF; subst hF; simp
    | succ N ih =>
      intro F hF
      obtain ⟨g, hg, hlt⟩ := hcon F (Finset.card_pos.mp (by omega))
      have hE := ih (F.erase g) (by rw [Finset.card_erase_of_mem hg]; omega)
      have hsplit : ∑ h ∈ F, (Finset.univ.filter fun i => s i * h ∈ F).card =
          (Finset.univ.filter fun i => s i * g ∈ F).card +
          ∑ h ∈ F.erase g, (Finset.univ.filter fun i => s i * h ∈ F).card :=
        (Finset.add_sum_erase F _ hg).symm
      have hle : ∑ h ∈ F.erase g, (Finset.univ.filter fun i => s i * h ∈ F).card ≤
          ∑ h ∈ F.erase g, (Finset.univ.filter fun i => s i * h ∈ F.erase g).card +
          ∑ h ∈ F.erase g, (Finset.univ.filter fun i => s i * h = g).card := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun h _ => ?_
        rw [← Finset.card_union_add_card_inter]
        refine le_trans (Finset.card_le_card ?_) (Nat.le_add_right _ _)
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_erase] at hi ⊢
        by_cases hh : s i * h = g
        · exact Or.inr hh
        · exact Or.inl ⟨hh, hi⟩
      have hback : ∑ h ∈ F.erase g, (Finset.univ.filter fun i => s i * h = g).card ≤
          (Finset.univ.filter fun i => s i * g ∈ F).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_le_card_of_injOn (fun p => inv p.2) ?_ ?_
        · rintro ⟨h, i⟩ hp
          simp only [Finset.coe_sigma, Finset.mem_coe, Set.mem_sigma_iff, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_erase] at hp ⊢
          rw [hinv, ← hp.2]
          simpa using hp.1.2
        · rintro ⟨h, i⟩ hp ⟨h', i'⟩ hp' he
          simp only [Finset.coe_sigma, Finset.mem_coe, Set.mem_sigma_iff, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_erase] at hp hp' he
          have hi := hinv'.injective he
          subst hi
          have : h = h' := mul_left_cancel (hp.2.trans hp'.2.symm)
          subst this; rfl
      have hc : (F.erase g).card = N := by rw [Finset.card_erase_of_mem hg]; omega
      rw [hc] at hE
      rw [hsplit, hF]
      nlinarith
  obtain ⟨F, hF, hFol⟩ := hG (Finset.univ.image s) (1 / d) (by positivity)
  have hk := key _ F rfl
  have hFpos : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hlow : ∀ i, (F.card : ℝ) - F.card / d < ((F.filter fun g => s i * g ∈ F).card : ℝ) := by
    intro i
    have hc : (F.filter fun g => ¬ s i * g ∈ F).card ≤ ((s i • F) ∆ F).card := by
      refine Finset.card_le_card_of_injOn (s i * ·) (fun g hg => ?_)
        (mul_right_injective _).injOn
      have hg' := Finset.mem_filter.mp (Finset.mem_coe.mp hg)
      exact Finset.mem_coe.mpr (Finset.mem_symmDiff.mpr
        (Or.inl ⟨(Finset.mul_mem_smul_finset_iff _).mpr hg'.1, hg'.2⟩))
    have hs := Finset.card_filter_add_card_filter_not (s := F) (fun g => s i * g ∈ F)
    have hs' : ((F.filter fun g => s i * g ∈ F).card : ℝ) +
      (F.filter fun g => ¬ s i * g ∈ F).card = F.card := by exact_mod_cast hs
    have hc' : ((F.filter fun g => ¬ s i * g ∈ F).card : ℝ) ≤ ((s i • F) ∆ F).card := by
      exact_mod_cast hc
    have := (div_lt_iff₀ hFpos).mp (hFol (s i) (by simp))
    have e : (1 / d : ℝ) * F.card = F.card / d := by ring
    rw [e] at this
    linarith
  have hswap : ∑ g ∈ F, (Finset.univ.filter fun i => s i * g ∈ F).card =
      ∑ i, (F.filter fun g => s i * g ∈ F).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap] at hk
  have hk' : (∑ i, ((F.filter fun g => s i * g ∈ F).card : ℝ)) + 2 * F.card ≤
      2 * d * F.card := by exact_mod_cast hk
  have hne : (Finset.univ : Finset ι).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, hcard]; omega
  have hsum : ∑ _i : ι, ((F.card : ℝ) - F.card / d) <
      ∑ i, ((F.filter fun g => s i * g ∈ F).card : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hne fun i _ => hlow i
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at hsum
  have e2 : ((2 * d : ℕ) : ℝ) * ((F.card : ℝ) - F.card / d) = 2 * d * F.card - 2 * F.card := by
    push_cast; field_simp
  rw [e2] at hsum
  linarith

end Core

section Periodic

variable {α : Type*}

private theorem getElem?_of_power (K : ℕ) (u x v : List α) (i : ℕ) (hu : u.length ≤ i)
    (hi : i + x.length < u.length + K * x.length) :
    (u ++ (List.replicate K x).flatten ++ v)[i]? =
      (u ++ (List.replicate K x).flatten ++ v)[i + x.length]? := by
  have hl := length_flatten_replicate K x
  have hmid : ∀ j, u.length ≤ j → j < u.length + K * x.length →
      (u ++ (List.replicate K x).flatten ++ v)[j]? =
        (List.replicate K x).flatten[j - u.length]? := by
    intro j h1 h2
    rw [List.append_assoc, List.getElem?_append_right h1, List.getElem?_append_left (by omega)]
  have hper := List.hasPeriod_iff_getElem?.mp (hasPeriod_flatten_replicate x K)
    (i - u.length) (by omega)
  rw [hmid i hu (by omega), hmid (i + x.length) (by omega) hi, hper]
  congr 1; omega

/- A word is determined by its first letter and a suffix that still shows one full period of a
power that starts at the first or second letter. -/
private theorem eq_of_power_of_drop {K m : ℕ} {u₁ x₁ v₁ u₂ x₂ v₂ : List α} (c p : ℕ)
    (hu₁ : u₁.length = c) (hu₂ : u₂.length = c) (hc : c ≤ 1) (hx₁ : x₁.length = p)
    (hx₂ : x₂.length = p) (hp : 0 < p) (hm : m + p ≤ c + K * p)
    (h0 : (u₁ ++ (List.replicate K x₁).flatten ++ v₁)[0]? =
      (u₂ ++ (List.replicate K x₂).flatten ++ v₂)[0]?)
    (hdrop : (u₁ ++ (List.replicate K x₁).flatten ++ v₁).drop m =
      (u₂ ++ (List.replicate K x₂).flatten ++ v₂).drop m) :
    u₁ ++ (List.replicate K x₁).flatten ++ v₁ = u₂ ++ (List.replicate K x₂).flatten ++ v₂ := by
  have hge : ∀ i, m ≤ i → (u₁ ++ (List.replicate K x₁).flatten ++ v₁)[i]? =
      (u₂ ++ (List.replicate K x₂).flatten ++ v₂)[i]? := by
    intro i hi
    have := congrArg (fun l => l[i - m]?) hdrop
    simpa only [List.getElem?_drop, Nat.add_sub_cancel' hi] using this
  have hall : ∀ d i, m ≤ i + d → (u₁ ++ (List.replicate K x₁).flatten ++ v₁)[i]? =
      (u₂ ++ (List.replicate K x₂).flatten ++ v₂)[i]? := by
    intro d
    induction d with
    | zero => intro i hi; exact hge i (by omega)
    | succ d ih =>
      intro i hi
      by_cases hmi : m ≤ i
      · exact hge i hmi
      · by_cases hci : c ≤ i
        · rw [getElem?_of_power K u₁ x₁ v₁ i (by omega) (by rw [hu₁, hx₁]; omega),
            getElem?_of_power K u₂ x₂ v₂ i (by omega) (by rw [hu₂, hx₂]; omega), hx₁, hx₂]
          exact ih _ (by omega)
        · have : i = 0 := by omega
          subst this; exact h0
  exact List.ext_getElem? fun i => hall m i (by omega)

end Periodic

section Walk

variable {G : Type*} [Group G]

/-- Letters of the free group of rank two. -/
private abbrev Letter := Fin 2 × Bool

/-- Reduced words of length two. -/
private abbrev Pair := {p : Letter × Letter // ¬ (p.1.1 = p.2.1 ∧ p.1.2 = !p.2.2)}

private def Pair.inv (p : Pair) : Pair :=
  ⟨((p.1.2.1, !p.1.2.2), (p.1.1.1, !p.1.1.2)), by
    have := p.2
    rintro ⟨h1, h2⟩
    simp only [Bool.not_not] at h1 h2
    exact this ⟨h1.symm, by rw [← h2]⟩⟩

private theorem Pair.inv_involutive : Function.Involutive Pair.inv := by
  intro p; ext <;> simp [Pair.inv]

private theorem Pair.card : Fintype.card Pair = 2 * 6 := by decide

private theorem Pair.card_snd (c : Letter) :
    (Finset.univ.filter fun p : Pair => p.1.2.1 = c.1 ∧ p.1.2.2 = !c.2).card = 3 := by
  revert c; decide

variable (φ : FreeGroup (Fin 2) →* G)

private def Pair.val (p : Pair) : G := φ (FreeGroup.mk [p.1.1, p.1.2])

private theorem Pair.val_inv (p : Pair) : Pair.val φ p.inv = (Pair.val φ p)⁻¹ := by
  rw [Pair.val, Pair.val, ← map_inv, FreeGroup.inv_mk]
  rfl

/-- The labels of walks with `t` double steps that stay in `F`. -/
private def walks (K : ℕ) (F : Finset G) (g₀ : G) (t : ℕ) : Set (List Letter) :=
  {w | w.length = 2 * t ∧ FreeGroup.IsReduced w ∧ PowerFree K w ∧
    ∀ j ≤ t, φ (FreeGroup.mk (w.drop (2 * j))) * g₀ ∈ F}

private theorem walks_finite (K : ℕ) (F : Finset G) (g₀ : G) (t : ℕ) :
    (walks φ K F g₀ t).Finite :=
  (List.finite_length_eq Letter (2 * t)).subset fun _ hw => hw.1

private theorem sum_le_of_mul_two_pow_le (a : ℕ → ℕ) (M N : ℕ)
    (h : ∀ p, 1 ≤ p → a p * 2 ^ p ≤ M) : ∑ p ∈ Finset.Icc 1 N, a p ≤ M := by
  have : ∀ N, (∑ p ∈ Finset.Icc 1 N, a p) * 2 ^ N + M ≤ M * 2 ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have := h (N + 1) (by omega)
      rw [pow_succ] at this ⊢
      nlinarith
  have h1 := this N
  have h2 : 0 < 2 ^ N := by positivity
  by_contra hlt
  push Not at hlt
  nlinarith [Nat.mul_le_mul_right (2 ^ N) hlt.le]

/- One double step: the number of admissible labels at least doubles. -/
private theorem two_mul_ncard_walks_le (q : ℕ) (hq : 6 ≤ q) (F : Finset G) (g₀ : G)
    (hF : ∀ g ∈ F, 6 ≤ (@Finset.filter _ (fun i : Pair => Pair.val φ i * g ∈ F)
      (Classical.decPred _) Finset.univ).card) (t : ℕ) :
    2 * (walks φ (2 * q + 1) F g₀ t).ncard ≤ (walks φ (2 * q + 1) F g₀ (t + 1)).ncard := by
  classical
  induction t using Nat.strong_induction_on with
  | _ t IH =>
  set K := 2 * q + 1 with hK
  -- iterate the induction hypothesis
  have hiter : ∀ j ≤ t, 2 ^ j * (walks φ K F g₀ (t - j)).ncard ≤ (walks φ K F g₀ t).ncard := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ihj =>
      intro hj
      have h1 := ihj (by omega)
      have h2 := IH (t - (j + 1)) (by omega)
      rw [show t - (j + 1) + 1 = t - j by omega] at h2
      calc _ = 2 ^ j * (2 * (walks φ K F g₀ (t - (j + 1))).ncard) := by ring
        _ ≤ 2 ^ j * (walks φ K F g₀ (t - j)).ncard := Nat.mul_le_mul_left _ h2
        _ ≤ _ := h1
  -- one-step extensions
  set A := (walks_finite φ K F g₀ t).toFinset with hA
  set E : Set (List Letter) := {w | w.length = 2 * (t + 1) ∧ FreeGroup.IsReduced w ∧
    w.drop 2 ∈ walks φ K F g₀ t ∧ φ (FreeGroup.mk w) * g₀ ∈ F} with hE
  have hEfin : E.Finite :=
    (List.finite_length_eq Letter (2 * (t + 1))).subset fun _ hw => hw.1
  have hE3 : 3 * (walks φ K F g₀ t).ncard ≤ E.ncard := by
    rw [Set.ncard_eq_toFinset_card _ (walks_finite φ K F g₀ t),
      Set.ncard_eq_toFinset_card _ hEfin, ← hA]
    let I : List Letter → Finset Pair := fun w => Finset.univ.filter fun i : Pair =>
      Pair.val φ i * (φ (FreeGroup.mk w) * g₀) ∈ F ∧
        ∀ c ∈ w.head?, ¬ (i.1.2.1 = c.1 ∧ i.1.2.2 = !c.2)
    have hI : ∀ w ∈ A, 3 ≤ (I w).card := by
      intro w hw
      have hw' : w ∈ walks φ K F g₀ t := by simpa [hA] using hw
      have h0 := hF _ (by simpa using hw'.2.2.2 0 (Nat.zero_le _))
      have hc : (Finset.univ.filter fun i : Pair =>
          ¬ ∀ c ∈ w.head?, ¬ (i.1.2.1 = c.1 ∧ i.1.2.2 = !c.2)).card ≤ 3 := by
        cases hh : w.head? with
        | none => simp
        | some c =>
          refine le_trans (Finset.card_le_card ?_) (Pair.card_snd c).le
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not,
            Option.mem_def] at hi ⊢
          obtain ⟨c', hc', hi⟩ := hi
          rwa [Option.some.inj hc']
      have hsplit : (Finset.univ.filter fun i : Pair =>
          Pair.val φ i * (φ (FreeGroup.mk w) * g₀) ∈ F).card ≤ (I w).card +
          (Finset.univ.filter fun i : Pair =>
            ¬ ∀ c ∈ w.head?, ¬ (i.1.2.1 = c.1 ∧ i.1.2.2 = !c.2)).card := by
        rw [← Finset.card_union_add_card_inter]
        refine le_trans (Finset.card_le_card ?_) (Nat.le_add_right _ _)
        intro i hi
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
        by_cases hh : ∀ c ∈ w.head?, ¬ (i.1.2.1 = c.1 ∧ i.1.2.2 = !c.2)
        · exact Or.inl ⟨hi, hh⟩
        · exact Or.inr hh
      have h6 : 6 ≤ (Finset.univ.filter fun i : Pair =>
          Pair.val φ i * (φ (FreeGroup.mk w) * g₀) ∈ F).card := by
        convert h0
      omega
    calc 3 * A.card = ∑ _w ∈ A, 3 := by simp [mul_comm]
      _ ≤ ∑ w ∈ A, (I w).card := Finset.sum_le_sum hI
      _ = (A.sigma I).card := (Finset.card_sigma _ _).symm
      _ ≤ _ := by
        refine Finset.card_le_card_of_injOn (fun p => p.2.1.1 :: p.2.1.2 :: p.1) ?_ ?_
        · rintro ⟨w, i⟩ hp
          simp only [Finset.coe_sigma, Finset.mem_coe, Set.mem_sigma_iff] at hp
          have hw' : w ∈ walks φ K F g₀ t := by simpa [hA] using hp.1
          obtain ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hp.2).2
          simp only [Set.Finite.coe_toFinset, hE, Set.mem_ofPred_eq, List.length_cons,
            List.drop_succ_cons, List.drop_zero]
          refine ⟨by rw [hw'.1]; ring, ?_, hw', ?_⟩
          · rw [FreeGroup.isReduced_cons_cons]
            refine ⟨fun h => ?_, ?_⟩
            · by_contra hne
              exact i.2 ⟨h, by revert hne; cases i.1.1.2 <;> cases i.1.2.2 <;> simp⟩
            · cases w with
              | nil => exact FreeGroup.IsReduced.singleton
              | cons c w =>
                rw [FreeGroup.isReduced_cons_cons]
                refine ⟨fun h => ?_, hw'.2.1⟩
                by_contra hne
                exact hi2 c (by simp) ⟨h, by
                  revert hne; cases i.1.2.2 <;> cases c.2 <;> simp⟩
          · have : FreeGroup.mk (i.1.1 :: i.1.2 :: w) =
                FreeGroup.mk [i.1.1, i.1.2] * FreeGroup.mk w := by
              rw [FreeGroup.mul_mk]; rfl
            rw [this, map_mul, mul_assoc]
            exact hi1
        · rintro ⟨w, i⟩ _ ⟨w', i'⟩ _ he
          simp only [List.cons.injEq] at he
          obtain ⟨h1, h2, rfl⟩ := he
          have : i = i' := Subtype.ext (Prod.ext h1 h2)
          subst this; rfl
  -- extensions that complete a power
  let cnt : ℕ → ℕ := fun p =>
    if q * p ≤ t + 1 then (walks φ K F g₀ (t + 1 - q * p)).ncard else 0
  let B : ℕ → ℕ → Set (List Letter) := fun p c => {w | w ∈ E ∧ ∃ u x v : List Letter,
    u.length = c ∧ x.length = p ∧ w = u ++ (List.replicate K x).flatten ++ v}
  have hBfin : ∀ p c, (B p c).Finite := fun p c => hEfin.subset fun _ hw => hw.1
  have hB : ∀ p c, 1 ≤ p → c ≤ 1 → (B p c).ncard ≤ 4 * cnt p := by
    intro p c hp hc
    by_cases hne : (B p c).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
    have hqp : q * p ≤ t + 1 := by
      obtain ⟨w, hwE, u, x, v, hu, hx, rfl⟩ := hne
      have := hwE.1
      simp only [List.length_append, length_flatten_replicate, hu, hx, hK] at this
      nlinarith
    have hcnt : cnt p = (walks φ K F g₀ (t + 1 - q * p)).ncard := by simp [cnt, hqp]
    have hprod : 4 * cnt p = ((Set.univ : Set Letter) ×ˢ
        walks φ K F g₀ (t + 1 - q * p)).ncard := by
      rw [Set.ncard_prod, Set.ncard_univ, hcnt]; simp [Nat.card_eq_fintype_card]
    rw [hprod]
    refine Set.ncard_le_ncard_of_injOn (fun w => (w.headI, w.drop (2 * (q * p)))) ?_ ?_
      ((Set.finite_univ).prod (walks_finite φ K F g₀ _))
    · rintro w ⟨hwE, -⟩
      refine ⟨Set.mem_univ _, ?_⟩
      have h1 : 1 ≤ q * p := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hd : w.drop (2 * (q * p)) = (w.drop 2).drop (2 * (q * p - 1)) := by
        rw [List.drop_drop]; congr 1; omega
      have hw2 := hwE.2.2.1
      refine ⟨by rw [List.length_drop, hwE.1]; omega, ?_, ?_, ?_⟩
      · exact hwE.2.1.infix (List.drop_suffix _ _).isInfix
      · change PowerFree K (w.drop (2 * (q * p)))
        rw [hd]
        exact hw2.2.2.1.of_infix (List.drop_suffix _ _).isInfix
      · intro j hj
        have := hw2.2.2.2 (q * p - 1 + j) (by omega)
        rw [List.drop_drop] at this ⊢
        convert this using 5
        omega
    · rintro w₁ ⟨hw₁, u₁, x₁, v₁, hu₁, hx₁, rfl⟩ w₂ ⟨hw₂, u₂, x₂, v₂, hu₂, hx₂, rfl⟩ he
      simp only [Prod.mk.injEq] at he
      have hl₁ := hw₁.1
      have hl₂ := hw₂.1
      refine eq_of_power_of_drop (m := 2 * (q * p)) c p hu₁ hu₂ hc hx₁ hx₂ hp
        (by rw [hK]; nlinarith) ?_ he.2
      have aux : ∀ l : List Letter, l.length = 2 * (t + 1) → l[0]? = some l.headI := by
        intro l hl
        cases l with
        | nil => simp at hl
        | cons a l => simp
      rw [aux _ hl₁, aux _ hl₂, he.1]
  have hcover : E ⊆ walks φ K F g₀ (t + 1) ∪
      ⋃ p ∈ Finset.Icc 1 (t + 1), (B p 0 ∪ B p 1) := by
    intro w hw
    by_cases hpf : PowerFree K w
    · refine Or.inl ⟨hw.1, hw.2.1, hpf, fun j hj => ?_⟩
      cases j with
      | zero => simpa using hw.2.2.2
      | succ j =>
        have := hw.2.2.1.2.2.2 j (by omega)
        rw [List.drop_drop] at this
        convert this using 5
        omega
    · right
      simp only [PowerFree, not_forall] at hpf
      obtain ⟨x, ⟨u, v, huv⟩, hx⟩ := hpf
      have hxl : 1 ≤ x.length := List.length_pos_iff.mpr hx
      have hlen := hw.1
      rw [← huv] at hlen
      simp only [List.length_append, length_flatten_replicate, hK] at hlen
      have hu : u.length ≤ 1 := by
        by_contra hu
        push Not at hu
        refine hx (hw.2.2.1.2.2.1 x ⟨u.drop 2, v, ?_⟩)
        rw [← huv, List.append_assoc, List.append_assoc, List.drop_append_of_le_length (by omega)]
      simp only [Set.mem_iUnion, Finset.mem_Icc]
      refine ⟨x.length, ⟨hxl, by nlinarith⟩, ?_⟩
      interval_cases hul : u.length
      · exact Or.inl ⟨hw, u, x, v, hul, rfl, huv.symm⟩
      · exact Or.inr ⟨hw, u, x, v, hul, rfl, huv.symm⟩
  have hbad : ∑ p ∈ Finset.Icc 1 (t + 1), 8 * cnt p ≤ (walks φ K F g₀ t).ncard := by
    refine sum_le_of_mul_two_pow_le _ _ _ fun p hp => ?_
    by_cases hqp : q * p ≤ t + 1
    · have h1 : 1 ≤ q * p := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have h2 := hiter (q * p - 1) (by omega)
      rw [show t - (q * p - 1) = t + 1 - q * p by omega] at h2
      have h3 : 2 ^ (p + 3) ≤ 2 ^ (q * p - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by have : 6 * p ≤ q * p := by gcongr
                                               omega)
      simp only [cnt, hqp, ite_true]
      calc _ = 2 ^ (p + 3) * (walks φ K F g₀ (t + 1 - q * p)).ncard := by ring
        _ ≤ 2 ^ (q * p - 1) * (walks φ K F g₀ (t + 1 - q * p)).ncard :=
          Nat.mul_le_mul_right _ h3
        _ ≤ _ := h2
    · simp [cnt, hqp]
  have hfin1 : (⋃ p ∈ Finset.Icc 1 (t + 1), (B p 0 ∪ B p 1)).Finite :=
    (Finset.finite_toSet _).biUnion fun p _ => (hBfin p 0).union (hBfin p 1)
  have hE4 : E.ncard ≤ (walks φ K F g₀ (t + 1)).ncard + (walks φ K F g₀ t).ncard := by
    calc E.ncard ≤ _ := Set.ncard_le_ncard hcover ((walks_finite φ K F g₀ _).union hfin1)
      _ ≤ _ := Set.ncard_union_le _ _
      _ ≤ _ := by
        refine Nat.add_le_add_left ?_ _
        refine le_trans (Finset.set_ncard_biUnion_le _ _) (le_trans ?_ hbad)
        refine Finset.sum_le_sum fun p hp => ?_
        have hp1 := (Finset.mem_Icc.mp hp).1
        calc _ ≤ (B p 0).ncard + (B p 1).ncard := Set.ncard_union_le _ _
          _ ≤ 4 * cnt p + 4 * cnt p :=
            add_le_add (hB p 0 hp1 (by omega)) (hB p 1 hp1 le_rfl)
          _ = 8 * cnt p := by ring
  omega

/- **Power-free words and amenability.** Let `φ` be a homomorphism from the free group of rank two
to a group `G`. If, for some `q ≥ 6`, no nonempty reduced word that is `(2 * q + 1)`-power-free lies
in the kernel of `φ`, then `G` is not amenable. -/
theorem not_isAmenable_of_powerFree_ne_one (q : ℕ) (hq : 6 ≤ q)
    (h : ∀ w : List (Fin 2 × Bool), w ≠ [] → FreeGroup.IsReduced w → PowerFree (2 * q + 1) w →
      φ (FreeGroup.mk w) ≠ 1) : ¬ IsAmenable G := by
  classical
  intro hG
  obtain ⟨F, ⟨g₀, hg₀⟩, hF⟩ := exists_core_of_isAmenable hG (Pair.val φ) Pair.inv (Pair.val_inv φ)
    Pair.inv_involutive 6 (by norm_num) Pair.card
  have hstep := two_mul_ncard_walks_le φ q hq F g₀ (fun g hg => by convert hF g hg)
  have hpos : ∀ t, 0 < (walks φ (2 * q + 1) F g₀ t).ncard := by
    intro t
    induction t with
    | zero =>
      rw [Set.ncard_pos (walks_finite φ _ F g₀ 0)]
      refine ⟨[], by simp, FreeGroup.IsReduced.nil, fun x hx => ?_, fun j _ => ?_⟩
      · have := List.infix_nil.mp hx
        by_contra hne
        have hl := congrArg List.length this
        rw [length_flatten_replicate] at hl
        have : 1 ≤ x.length := List.length_pos_iff.mpr hne
        simp only [List.length_nil] at hl
        nlinarith
      · simpa [← FreeGroup.one_eq_mk] using hg₀
    | succ t ih => have := hstep t; omega
  obtain ⟨w, hw⟩ := (Set.ncard_pos (walks_finite φ _ F g₀ _)).mp (hpos F.card)
  obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (F.card + 1)) (t := F) (by simp)
    (f := fun j => φ (FreeGroup.mk (w.drop (2 * j))) * g₀)
    (fun j hj => hw.2.2.2 j (by simpa [Nat.lt_succ_iff] using hj))
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hij.symm he.symm (by omega)
  have hj' : j ≤ F.card := by simpa [Nat.lt_succ_iff] using hj
  have hsplit : w.drop (2 * i) =
      (w.drop (2 * i)).take (2 * (j - i)) ++ w.drop (2 * j) := by
    conv_lhs => rw [← List.take_append_drop (2 * (j - i)) (w.drop (2 * i))]
    rw [List.drop_drop]; congr 2; omega
  have hinf : (w.drop (2 * i)).take (2 * (j - i)) <:+: w :=
    (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  refine h ((w.drop (2 * i)).take (2 * (j - i))) ?_ (hw.2.1.infix hinf)
    (hw.2.2.1.of_infix hinf) ?_
  · have hl := hw.1
    rw [← List.length_pos_iff, List.length_take, List.length_drop, hl]
    omega
  · have he' := mul_right_cancel he
    rw [hsplit, ← FreeGroup.mul_mk, map_mul] at he'
    exact mul_eq_right.mp he'

end Walk

end MathlibExt.GroupTheory.FreeBurnside.Internal
