/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.OddStages
public import MathlibExt.NumberTheory.QuadraticForms.Internal.EarlyRows5
public import MathlibExt.NumberTheory.QuadraticForms.Internal.EarlyRows12
public import MathlibExt.NumberTheory.QuadraticForms.Internal.EarlyRows13
public import MathlibExt.NumberTheory.QuadraticForms.Internal.EarlyRows14
public import MathlibExt.NumberTheory.QuadraticForms.Internal.EarlyRows15
public import MathlibExt.NumberTheory.QuadraticForms.Internal.EarlyRows22
public import MathlibExt.NumberTheory.QuadraticForms.Internal.EarlyRows24
public import MathlibExt.NumberTheory.QuadraticForms.Internal.EarlyRows28
public import MathlibExt.NumberTheory.QuadraticForms.Internal.EarlyRows30
public import MathlibExt.NumberTheory.QuadraticForms.Internal.EarlyRows33
public import MathlibExt.NumberTheory.QuadraticForms.Internal.Packets5
public import MathlibExt.NumberTheory.QuadraticForms.Internal.Packets12
public import MathlibExt.NumberTheory.QuadraticForms.Internal.Packets13
public import MathlibExt.NumberTheory.QuadraticForms.Internal.Packets14
public import MathlibExt.NumberTheory.QuadraticForms.Internal.Packets15
public import MathlibExt.NumberTheory.QuadraticForms.Internal.Packets22
public import MathlibExt.NumberTheory.QuadraticForms.Internal.Packets24
public import MathlibExt.NumberTheory.QuadraticForms.Internal.Packets28
public import MathlibExt.NumberTheory.QuadraticForms.Internal.Packets30
public import MathlibExt.NumberTheory.QuadraticForms.Internal.Packets33

/-!
# Coverage of all canonical extensions

For the mixed plans, join the initial interval to the three classes modulo four
above it. A nonzero shortcut parameter is justified by the scalar grid test for
that very stage. The four odd-only cases have their own coverage lemma. The
single-vertex cases were already settled by local tests and explicit vectors.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve

open LocalBlock Neighbour Tail

private theorem mixed {B : LocalBlock} {P : Plan} {q : ℕ} {I : InitialData} {D : Directory}
    (hh : P.solves B.keys.stage) (he : 2 ∣ Receiver.det B.keys.stage.T)
    (hf : Shortcut B.keys.stage.T q) (hI : Early.check I B P q 0 B.keys.count = true)
    (hD : D.check = true) (hp : ClassData.Covers D B P q 0 (3 * B.keys.count)) : Solved B := by
  intro hb ht i hi m hm hc
  rw [Receiver.det_eq] at he
  have hr : Ready B P q := ⟨LocalBlock.valid_of_mem hb, hh, hf, he, ht⟩
  rcases le_or_gt m 5000 with hsmall | hlarge
  · exact Early.sound hr hI (Nat.zero_le _) (by simpa using hi) hm hc hsmall
  · exact hp.all hD hr hi hlarge hm

private theorem scalar {K : Keys} {G : MarkGrid} {q : ℕ} (h : Folded.check K G [] 1 = true)
    (i : ℕ) (hi : Dyadic.stagesAtTwo[i]? = some K.stage) (hp : q.Prime)
    (hd : Receiver.det K.stage.T = 2 * (q : ℤ)) (ho : Int.gcd 2 q = 1) :
    Shortcut K.stage.T q := by
  exact shortcut_of_scalar (S := K.stage) (G := G) (List.mem_of_getElem? hi) hp hd
    (Int.isCoprime_iff_gcd_eq_one.mpr ho) (Folded.scalar_sound h)

private theorem checked {B : LocalBlock} (hb : B ∈ withNeighbours) : Solved B := by
  simp only [withNeighbours, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine mixed (B := block5) solves5 (by decide +kernel) ?_ prefix5 verified5 packet5
    exact scalar Keys.checked5 0 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine mixed (B := block12) solves12 (by decide +kernel) ?_ prefix12 verified12 packet12
    exact scalar Keys.checked12 1 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine mixed (B := block13) solves13 (by decide +kernel) ?_ prefix13 verified13 packet13
    exact scalar Keys.checked13 2 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mixed (B := block14) solves14 (by decide +kernel) (shortcut_zero _)
      prefix14 verified14 packet14
  · exact mixed (B := block15) solves15 (by decide +kernel) (shortcut_zero _)
      prefix15 verified15 packet15
  · exact ordinary16
  · exact ordinary20
  · refine mixed (B := block22) solves22 (by decide +kernel) ?_ prefix22 verified22 packet22
    exact scalar Keys.checked22 5 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine mixed (B := block24) solves24 (by decide +kernel) ?_ prefix24 verified24 packet24
    exact scalar Keys.checked24 6 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact ordinary26
  · exact ordinary27
  · exact mixed (B := block28) solves28 (by decide +kernel) (shortcut_zero _)
      prefix28 verified28 packet28
  · refine mixed (B := block30) solves30 (by decide +kernel) ?_ prefix30 verified30 packet30
    exact scalar Keys.checked30 8 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine mixed (B := block33) solves33 (by decide +kernel) ?_ prefix33 verified33 packet33
    exact scalar Keys.checked33 9 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem canonical {K : Keys} (hk : K ∈ Keys.tables) (ht : K.stage.T.PosDef) {i : ℕ}
    (hi : i < K.count) {m : ℕ} (hf : Squarefree m) (hc : m ∉ exceptions) :
    (K.row i).represents m := by
  refine reduce_to_neighbours ?_ hk ht hi hf hc
  intro B hb
  have he : blocks.filter (fun b => !(b.keys.stage.rules.contains [])) = withNeighbours := rfl
  have h := hb
  rw [← he] at h
  exact checked hb (List.mem_filter.mp h).1

end NumberTheory.QuadraticForms.Internal.Sieve
