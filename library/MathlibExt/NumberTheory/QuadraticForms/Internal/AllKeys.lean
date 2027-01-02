/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.KeysA
public import MathlibExt.NumberTheory.QuadraticForms.Internal.KeysB
public import MathlibExt.NumberTheory.QuadraticForms.Internal.KeysC
public import MathlibExt.NumberTheory.QuadraticForms.Internal.KeysD
public import MathlibExt.NumberTheory.QuadraticForms.Internal.KeysE
public import MathlibExt.NumberTheory.QuadraticForms.Internal.KeysF
public import MathlibExt.NumberTheory.QuadraticForms.Internal.KeysG

/-!
# The complete list of canonical extensions

For each ternary stage the coefficient table is indexed separately, so the universal
claim reduces to checking the listed finite rows. It concerns every fourth vector that the
stage admits over its positive definite ternary matrix: the vector has the stage's test
norm, and the bordered determinant is positive.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Keys

/- Index tables in the order of the ternary steps. -/
def tables : List Keys :=
  [keys0, keys1, keys2, keys3, keys4, keys5, keys6,
   keys7, keys8, keys9, keys10, keys11, keys12, keys13,
   keys14, keys15, keys16, keys17, keys18, keys19, keys20,
   keys21, keys22, keys23, keys24, keys25, keys26, keys27,
   keys28, keys29, keys30, keys31, keys32, keys33, keys34]

/- Projecting to the first three generators recovers the full list of stages. -/
theorem tables_stages : tables.map Keys.stage = stages := rfl

/- The finite test has been carried out separately for each ternary form. -/
private theorem tables_checked : ∀ K ∈ tables, K.Valid := by
  simp only [tables, List.forall_mem_cons]
  exact ⟨valid0, valid1, valid2, valid3, valid4, valid5, valid6,
    valid7, valid8, valid9, valid10, valid11, valid12, valid13,
    valid14, valid15, valid16, valid17, valid18, valid19, valid20,
    valid21, valid22, valid23, valid24, valid25, valid26, valid27,
    valid28, valid29, valid30, valid31, valid32, valid33, valid34, by simp⟩

/- For an extension admitted by a listed stage with positive definite ternary part, the table
contains a row with the same key. -/
theorem select {S : Stage} (hs : S ∈ stages) {A : Extension} (ha : S.admits A)
    (ht : A.T.PosDef) : ∃ K ∈ tables, K.stage = S ∧ ∃ i < K.count, A.sameKey (K.row i) := by
  rw [← tables_stages] at hs
  obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hs
  exact ⟨K, hK, rfl, normalise (tables_checked K hK) ha ht⟩

end NumberTheory.QuadraticForms.Internal.Keys
