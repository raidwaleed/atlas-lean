/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.FreeGroup.Reduce
import MathlibExt.GroupTheory.FreeGroupAutomorphismFixedPointKourovka10Problem25

/-! # Examples for deciding fixed points of free group automorphisms -/

open FreeGroup
open MathlibExt.GroupTheory.FreeGroupAutomorphismFixedPointKourovka10Problem25Wanted

-- The letters `(i, true)` and `(i, false)` stand for a generator and its inverse.
example : endo ![[(0, true)], [(1, true), (0, false)]] (of 1) = of 1 * (of 0)⁻¹ := by decide

-- The endomorphism that fixes the first generator and multiplies the second one by it is bijective.
private theorem bijective_shear :
    Function.Bijective (endo ![[(0, true)], [(1, true), (0, true)]]) := by
  refine Function.bijective_iff_has_inverse.2 ⟨endo ![[(0, true)], [(1, true), (0, false)]],
    DFunLike.congr_fun (f := (endo _).comp (endo _)) (g := MonoidHom.id _) ?_,
    DFunLike.congr_fun (f := (endo _).comp (endo _)) (g := MonoidHom.id _) ?_⟩ <;>
  exact ext_hom _ _ (by decide)

private theorem endo_swap : endo ![[(1, true)], [(0, true)]] = map (Equiv.swap 0 1) :=
  ext_hom _ _ (by decide)

-- The automorphism that exchanges the two generators fixes only `1`, because it changes every
-- letter of a reduced word.
private theorem eq_one_of_map_swap {w : FreeGroup (Fin 2)} (h : map (Equiv.swap 0 1) w = w) :
    w = 1 := by
  have h1 : IsReduced (w.toWord.map fun x => (Equiv.swap 0 1 x.1, x.2)) :=
    (List.isChain_map _).2 (isReduced_toWord.imp fun a b hab he => hab (Equiv.injective _ he))
  have h2 : w.toWord.map (fun x => (Equiv.swap 0 1 x.1, x.2)) = w.toWord := by
    rw [← h1.reduce_eq, ← toWord_mk, ← map.mk, mk_toWord, h]
  have h3 : ∀ i : Fin 2, Equiv.swap 0 1 i ≠ i := by decide
  rw [← toWord_eq_nil_iff]
  cases hw : w.toWord with
  | nil => rfl
  | cons x l =>
    rw [hw, List.map_cons, List.cons.injEq] at h2
    exact absurd (congrArg Prod.fst h2.1) (h3 x.1)

-- In rank two, an algorithm answers yes for the first automorphism and no for the second.
example : ∃ f : (Fin 2 → Word 2) → Bool, Computable f ∧
    f ![[(0, true)], [(1, true), (0, true)]] = true ∧ f ![[(1, true)], [(0, true)]] = false := by
  obtain ⟨f, hf, h⟩ := automorphismFixedPointDecidable_holds 2
  refine ⟨f, hf, (h _ bijective_shear).2 ⟨of 0, of_ne_one 0, by simp [endo, of]⟩, ?_⟩
  rw [Bool.eq_false_iff, ne_eq, h _ (endo_swap ▸ (freeGroupCongr (Equiv.swap 0 1)).bijective)]
  exact fun ⟨w, hw, hfix⟩ => hw (eq_one_of_map_swap (endo_swap ▸ hfix))
