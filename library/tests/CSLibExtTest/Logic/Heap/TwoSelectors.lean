/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logic.Heap.TwoSelectors

namespace Cslib.SeparationLogic.TwoSelectors.Tests

variable {U : Type*} [Countable U]

example (x : U) : ¬ (dom x).Holds id (∅ : Heap U 1) := by
  rw [holds_dom_iff le_rfl]
  simp

example (x : U) (v : Fin 2 → U) :
    (cell x v).Holds id (Finmap.singleton x v) := by
  classical
  rw [holds_cell_iff (by decide)]
  exact ⟨Finmap.mem_keys.mpr ((Finmap.mem_singleton _ _ _).mpr rfl), Finmap.lookup_singleton_eq⟩

open Classical in
omit [Countable U] in
example (A : TwoFunctions U) (a : A.carrier) :
    (A.encode (k := 3) (by decide)).lookup a.val =
      some (fun j => if j = 0 then (A.op .f a).val else if j = 1 then (A.op .g a).val else a.val) :=
  (encode_spec A (by decide)).2 a

-- The repeated g(x) needs one name. Its test precedes that of f(g(x)).
example : (translate (k := 2) le_rfl (.eq [.f, .g] [.g])).universals =
    [.x, .field 0, .field 1, .result (.g, []), .result (.f, [.g]),
      .aux (.g, []) 0, .aux (.f, [.g]) 1] := by
  have h : (Matrix.eq [.f, .g] [.g]).calls = [(.g, []), (.f, [.g])] := by
    simp [Matrix.calls, Matrix.operands, List.tails]
  unfold translate
  rw [h]
  rfl

example : (translate (k := 2) le_rfl (.eq [] [])).universals = [.x, .field 0, .field 1] :=
  (translate_no_calls le_rfl _ (by simp [Matrix.calls, Matrix.operands])).1

example (φ : Matrix) :
    let b := translate (k := 3) (by decide) φ
    (b.witness :: b.universals).Nodup ∧ b.body.Scoped (b.witness :: b.universals) := by
  have h := translate_sentence (k := 3) (by decide) φ
  exact ⟨h.1, h.2.1⟩

end Cslib.SeparationLogic.TwoSelectors.Tests
