/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.TakeWhile
import Mathlib.Tactic

/-!
# Rank one: the free product of two cyclic groups

A nonempty reduced word in two letters in which no letter occurs `n` times in a row is not trivial
modulo the `n`-th powers of the two generators.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal

/- The free product of two copies of the cyclic group `ℤ/n`. -/
private abbrev CyclicFreeProduct (n : ℕ) := Monoid.CoprodI fun _ : Fin 2 => Multiplicative (ZMod n)

/- The homomorphism that sends each of the two free generators to the generator of its factor. -/
private noncomputable def toCyclicFreeProduct (n : ℕ) : FreeGroup (Fin 2) →* CyclicFreeProduct n :=
  FreeGroup.lift fun i => Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1)

private theorem toCyclicFreeProduct_single (n : ℕ) (i : Fin 2) (b : Bool) :
    toCyclicFreeProduct n (FreeGroup.mk [(i, b)]) =
      Monoid.CoprodI.of (i := i)
        (Multiplicative.ofAdd ((if b then (1 : ℤ) else -1 : ℤ) : ZMod n)) := by
  cases b
  · have : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
    rw [this, map_inv, toCyclicFreeProduct, FreeGroup.lift_apply_of, ← map_inv, ← ofAdd_neg]
    simp
  · have : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
    rw [this, toCyclicFreeProduct, FreeGroup.lift_apply_of]
    simp

private theorem toCyclicFreeProduct_replicate (n : ℕ) (i : Fin 2) (b : Bool) (e : ℕ) :
    toCyclicFreeProduct n (FreeGroup.mk (List.replicate e (i, b))) =
      Monoid.CoprodI.of (i := i)
        (Multiplicative.ofAdd ((if b then (e : ℤ) else -(e : ℤ) : ℤ) : ZMod n)) := by
  induction e with
  | zero => cases b <;> simp [← FreeGroup.one_eq_mk]
  | succ e ih =>
    rw [List.replicate_succ, ← List.singleton_append, ← FreeGroup.mul_mk, map_mul, ih,
      toCyclicFreeProduct_single, ← map_mul, ← ofAdd_add]
    congr 2
    cases b <;> simp; ring

/- A reduced word in which no letter occurs `n` times in a row maps to the product of a reduced
word of the free product with the same first factor, nonempty when the word is. -/
private theorem exists_word (n : ℕ) :
    ∀ (k : ℕ) (w : List (Fin 2 × Bool)), w.length ≤ k → FreeGroup.IsReduced w →
      (∀ l : Fin 2 × Bool, ¬ List.replicate n l <:+: w) →
      ∃ W : Monoid.CoprodI.Word fun _ : Fin 2 => Multiplicative (ZMod n),
        W.prod = toCyclicFreeProduct n (FreeGroup.mk w) ∧
        W.fstIdx = w.head?.map Prod.fst ∧ (w ≠ [] → W ≠ Monoid.CoprodI.Word.empty) := by
  intro k
  induction k with
  | zero =>
    intro w hw _ _
    have : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    exact ⟨Monoid.CoprodI.Word.empty, by simp [Monoid.CoprodI.Word.prod_empty,
      ← FreeGroup.one_eq_mk], rfl, fun h => (h rfl).elim⟩
  | succ k ih =>
    intro w hw hred hpow
    cases w with
    | nil =>
      exact ⟨Monoid.CoprodI.Word.empty, by simp [Monoid.CoprodI.Word.prod_empty,
        ← FreeGroup.one_eq_mk], rfl, fun h => (h rfl).elim⟩
    | cons l w0 =>
      classical
      obtain ⟨i, b⟩ := l
      set w := (i, b) :: w0 with hwdef
      set e := (w.takeWhile (· = (i, b))).length with he
      set rest := w.dropWhile (· = (i, b)) with hrest
      have htw : w.takeWhile (· = (i, b)) = List.replicate e (i, b) := by
        rw [List.eq_replicate_iff]
        refine ⟨rfl, fun x hx => ?_⟩
        simpa using List.mem_takeWhile_imp hx
      have hsplit : w = List.replicate e (i, b) ++ rest := by
        rw [← htw, hrest, List.takeWhile_append_dropWhile]
      have he1 : 1 ≤ e := by
        rw [he, hwdef, List.takeWhile_cons_of_pos (by simp)]
        simp
      have hlen : w.length = e + rest.length := by
        conv_lhs => rw [hsplit]
        simp
      have hen : e < n := by
        by_contra hc
        push Not at hc
        refine hpow (i, b) (List.IsInfix.trans ?_ (hsplit ▸ (List.prefix_append _ _).isInfix))
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hc
        rw [hd, List.replicate_add]
        exact (List.prefix_append _ _).isInfix
      have hhead : ∀ c ∈ rest.head?, c.1 ≠ i := by
        intro c hc hci
        have hrne : rest ≠ [] := by
          rintro h
          rw [h] at hc
          simp at hc
        have hc' : rest.head hrne = c := by
          rw [List.head?_eq_some_head hrne] at hc
          exact Option.some.inj hc
        have hne : c ≠ (i, b) := by
          have := List.head_dropWhile_not (fun x => decide (x = (i, b))) (l := w) hrne
          simp only [decide_eq_false_iff_not] at this
          change ¬ (rest.head hrne = (i, b)) at this
          rwa [hc'] at this
        have hinf : [(i, b), c] <:+: w := by
          obtain ⟨e', he'⟩ := Nat.exists_eq_add_of_le' he1
          refine ⟨List.replicate e' (i, b), rest.tail, ?_⟩
          conv_rhs => rw [hsplit, ← List.cons_head_tail hrne, hc', he', List.replicate_succ']
          simp
        have hr2 := hred.infix hinf
        rw [FreeGroup.isReduced_cons_cons] at hr2
        exact hne (Prod.ext hci (hr2.1 hci.symm).symm)
      have hrest_red : FreeGroup.IsReduced rest :=
        hred.infix (hsplit ▸ (List.suffix_append _ _).isInfix)
      have hrest_pow : ∀ l : Fin 2 × Bool, ¬ List.replicate n l <:+: rest := fun l hl =>
        hpow l (hl.trans (hsplit ▸ (List.suffix_append _ _).isInfix))
      obtain ⟨W', hW'prod, hW'fst, -⟩ := ih rest (by omega) hrest_red hrest_pow
      set m : Multiplicative (ZMod n) :=
        Multiplicative.ofAdd ((if b then (e : ℤ) else -(e : ℤ) : ℤ) : ZMod n) with hm
      have hm1 : m ≠ 1 := by
        intro h
        rw [hm, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
        obtain ⟨c, hc⟩ := h
        have h1 : (1 : ℤ) ≤ e := by exact_mod_cast he1
        have h2 : (e : ℤ) < n := by exact_mod_cast hen
        have h3 : (0 : ℤ) ≤ n := by positivity
        have hsplit3 : c ≤ -1 ∨ c = 0 ∨ 1 ≤ c := by omega
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hc
          rcases hsplit3 with hc0 | rfl | hc0
          · nlinarith
          · simp at hc; omega
          · nlinarith
        · simp only [↓reduceIte] at hc
          rcases hsplit3 with hc0 | rfl | hc0
          · nlinarith
          · simp at hc; omega
          · nlinarith
      have hfst : W'.fstIdx ≠ some i := by
        rw [hW'fst]
        intro h
        cases hr : rest with
        | nil => simp [hr] at h
        | cons c rest' =>
          rw [hr] at h
          simp only [List.head?_cons, Option.map_some, Option.some.injEq] at h
          exact hhead c (by simp [hr]) h
      refine ⟨Monoid.CoprodI.Word.cons m W' hfst hm1, ?_, ?_, ?_⟩
      · rw [Monoid.CoprodI.Word.prod_cons, hW'prod, hsplit, ← FreeGroup.mul_mk, map_mul,
          toCyclicFreeProduct_replicate]
      · rw [Monoid.CoprodI.Word.fstIdx_cons]
        rfl
      · intro _ h
        have := congrArg Monoid.CoprodI.Word.toList h
        simp [Monoid.CoprodI.Word.empty] at this

/- **Rank one.** A nonempty reduced word in two letters in which no letter occurs `n` times in a
row does not map to `1` in the free product of two cyclic groups of order `n`. -/
private theorem toCyclicFreeProduct_mk_ne_one {n : ℕ} {w : List (Fin 2 × Bool)} (hw : w ≠ [])
    (hred : FreeGroup.IsReduced w) (hpow : ∀ l : Fin 2 × Bool, ¬ List.replicate n l <:+: w) :
    toCyclicFreeProduct n (FreeGroup.mk w) ≠ 1 := by
  obtain ⟨W, hprod, -, hne⟩ := exists_word n w.length w le_rfl hred hpow
  rw [← hprod]
  intro h
  apply hne hw
  apply Monoid.CoprodI.Word.equiv.symm.injective
  change W.prod = Monoid.CoprodI.Word.empty.prod
  rw [h, Monoid.CoprodI.Word.prod_empty]

/- **Rank one.** A nonempty reduced word in two letters and their inverses in which no letter
occurs `n` times in a row does not lie in the normal closure of the `n`-th powers of the two
generators. -/
theorem mk_not_mem_normalClosure_pow_of {n : ℕ} {w : List (Fin 2 × Bool)} (hw : w ≠ [])
    (hred : FreeGroup.IsReduced w) (hpow : ∀ l : Fin 2 × Bool, ¬ List.replicate n l <:+: w) :
    FreeGroup.mk w ∉ Subgroup.normalClosure (Set.range fun i : Fin 2 => FreeGroup.of i ^ n) := by
  intro hmem
  refine toCyclicFreeProduct_mk_ne_one hw hred hpow ?_
  have hle : Subgroup.normalClosure (Set.range fun i : Fin 2 => FreeGroup.of i ^ n) ≤
      (toCyclicFreeProduct n).ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, toCyclicFreeProduct,
      FreeGroup.lift_apply_of, ← map_pow, ← ofAdd_nsmul]
    simp
  exact hle hmem

end MathlibExt.GroupTheory.FreeBurnside.Internal
