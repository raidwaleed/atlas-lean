/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.DyadicFrame

/-!
# Crossing a selected line

The odd labels come with a kernel criterion and the dyadic labels with a
separate pairing test. In both cases the move produces a new point. Record the
reverse incidence at two immediately; the other incidences are transported by
the changes of parameter in the channels.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Neighbour.Diagram

local notation "Vec" => Fin 3 → ℤ

def available (D : Diagram) (p : ℕ) : Prop :=
  p.Prime ∧ D.aligned = true ∧
    if p = 2 then D.checkedTwo = true ∧ ∃ q, Dyadic.Form D.entry.stage.T q
    else ¬ (p : ℤ) ∣ D.entry.stage.T.det ∧
      ∀ i, D.form i ≠ D.entry.stage.T → (D.block i p).p = p ∧
        (D.block i p).check (D.form i) D.form D.entry.stage.T.det = true

theorem available_of_mem {D : Diagram} (h : D.check = true) (hal : D.aligned = true)
    {r : List ℤ} (hs : D.supported r = true) {s : ℤ} (hm : s ∈ r) : D.available s.natAbs := by
  have hh := List.all_eq_true.mp hs s hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, Receiver.det_eq] at hh
  refine ⟨hh.1.1, hal, ?_⟩
  rw [ite_eq_right hh.1.2.1]
  refine ⟨hh.1.2.2, fun i hi => ?_⟩
  obtain ⟨hi0, hi1⟩ := bounds hi
  have hlt : i - 1 < D.entry.others.length := by omega
  have he := eq_of_beq (List.all_eq_true.mp hh.2 (i-1) (List.mem_range.mpr hlt))
  have hmem : D.atPrime (i-1) s.natAbs ∈ D.row (i-1) := by
    unfold atPrime at he ⊢
    cases hf : (D.row (i-1)).find? (fun b => b.p == s.natAbs) with
    | none =>
      rw [hf] at he
      exact ((hh.1.1.ne_zero he.symm).elim)
    | some b => exact List.mem_of_find?_eq_some hf
  have hb := check_block h hlt hmem
  rw [Nat.sub_add_cancel hi0] at hb
  simp only [block, ite_eq_right hh.1.2.1]
  exact ⟨he, hb⟩

def crossed (D : Diagram) (i p t : ℕ) (u : Vec) : Prop :=
  let b := D.block i p
  let e := b.arrow t
  (p = 2 → D.root e.dst u p (b.back t)) ∧
    (p ≠ 2 → e.matᵀ * D.form e.dst * e.mat = (p : ℤ) ^ 2 • D.form i)

theorem root.move {D : Diagram} {i p t : ℕ} {z : Vec} {A : Extension}
    {m : ℕ} {w : ℤ} (ha : A.T = D.entry.stage.T) (hi : D.form i ≠ D.entry.stage.T)
    (hp : D.available p) (hz : Transit A m w (D.form i) z) (hr : D.root i z p t) :
    let e := (D.block i p).arrow t
    ∃ u, e.mat *ᵥ z = (p : ℤ) • u ∧ Transit A m w (D.form e.dst) u ∧ D.crossed i p t u := by
  obtain ⟨hpr, hal, hb⟩ := hp
  by_cases ho : p = 2
  · subst p
    rw [ite_eq_left rfl] at hb
    obtain ⟨hc, q, ht⟩ := hb
    rw [← ha] at ht
    obtain ⟨u, he, hu, hback⟩ := move_two ha ht hal hc hi hz hr
    exact ⟨u, by simpa using he, hu, fun _ => hback, fun hn => (hn rfl).elim⟩
  rw [ite_eq_right ho] at hb
  obtain ⟨he, hc⟩ := hb.2 i hi
  obtain ⟨hv, hu⟩ := Block.move_sound hc (i := t) (he.symm ▸ hr.1)
  have hd : ((D.block i p).arrow t).p = (p : ℤ) := congrArg Nat.cast he
  rw [← ha] at hv
  have huse := hu.usable (y := z) (by rw [hd]; simpa only [ite_eq_right ho] using hr.2)
  have hodd : IsCoprime ((D.block i p).arrow t).p 2 := by
    rw [hd]
    apply (Nat.prime_iff_prime_int.mp hpr).coprime_iff_not_dvd.mpr
    intro hdv
    have hnat : p ∣ 2 := Int.natCast_dvd_natCast.mp (by simpa using hdv)
    exact ho (((Nat.dvd_prime Nat.prime_two).mp hnat).resolve_left hpr.ne_one)
  have hdest := (aligned_det hal ((D.block i p).arrow t).dst).trans (congrArg Matrix.det ha.symm)
  obtain ⟨u, heq, hu'⟩ := hz.step hdest hv hodd huse
  rw [hd] at heq
  exact ⟨u, heq, hu', fun h => (ho h).elim, fun _ => by rw [← hd]; exact hv.2.2⟩

end NumberTheory.QuadraticForms.Internal.Neighbour.Diagram
