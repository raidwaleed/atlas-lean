/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.PlanarFanSweep

/-!
# Tests for bounded planarity certificates
-/

open SimpleGraph PlanarFan

example (G : SimpleGraph (Fin 0)) : G.IsPlanar := by
  rw [isPlanar_iff_fanOrders]
  exact ⟨Fin.val, Fin.val, ⟨Fin.val_injective, Fin.val_injective, fun v => Fin.elim0 v⟩,
    fun v => Fin.elim0 v⟩

-- The order values can serve as indices, without encoding any real coordinates.
example {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsPlanar) :
    ∃ t q : Fin n → Fin n, Orders G (fun a => t a) (fun a => q a) := by
  obtain ⟨t, q, ho, hb⟩ := (isPlanar_iff_fanOrders G).mp h
  simp only [Fintype.card_fin] at hb
  exact ⟨fun a => ⟨t a, (hb a).1⟩, fun a => ⟨q a, (hb a).2⟩, ho⟩
