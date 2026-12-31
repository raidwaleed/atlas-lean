/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.RootRefutation

/-!
# Combining finite refutations into a transfer rule

Every signed list has its own elimination schedule. The odd part is checked
against the projective charts; the slot at two has a separate certificate.
For a direct move at two, all three incidences are required at the starting
point only, and no elimination schedule is used.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Neighbour

local notation "Vec" => Fin 3 → ℤ

def discharged (L : NetData) (rs : List (List ℤ)) : Prop :=
  ∀ r ∈ rs, ∃ s : Schedule, s.check L r = true

theorem discharged_of_verified {L : NetData} {rs : List (List ℤ)} {ss : List Schedule}
    (h : Schedule.verified L rs ss = true) : discharged L rs :=
  fun _ hr => Schedule.of_verified h hr

theorem discharged.append {L : NetData} {rs ts : List (List ℤ)} (h : discharged L rs)
    (k : discharged L ts) : discharged L (rs ++ ts) := List.forall_mem_append.mpr ⟨h, k⟩

structure Plan where
  directTwo : Bool
  rules : List (List ℤ)

namespace Plan

def permits (P : Plan) (g : ℤ) : Prop :=
  (P.directTwo = true ∧ Dyadic.Three g) ∨ ∃ r ∈ P.rules, ∀ s ∈ r, TestCase.accepts s g

def odd (r : List ℤ) : List ℤ := r.filter fun s => s.natAbs != 2

def supports (D : Diagram) (P : Plan) : Bool := P.rules.all fun r => D.supported (odd r)

def near (D : Diagram) : Bool := (List.range D.entry.others.length).all fun j =>
  (List.range 3).any fun t => ((D.block (j+1) 2).arrow t).dst == 0

def verified (P : Plan) (L : NetData) : Prop :=
  L.diagram.check = true ∧ L.diagram.aligned = true ∧
  L.channels.all (fun h => h.check L.diagram) = true ∧ supports L.diagram P = true ∧
  discharged L P.rules

variable {L : NetData} {P : Plan} {A : Extension} {m : ℕ} {w : ℤ}

theorem by_rule (h : P.verified L) (ha : A.T = L.diagram.entry.stage.T)
    (hu : A.uniqueMark w) {r : List ℤ} (hr : r ∈ P.rules)
    (htwo : (∃ s ∈ r, s.natAbs = 2) → L.diagram.available 2)
    (hq : ∀ s ∈ r, TestCase.accepts s (A.residual m w)) {i : ℕ} {z : Vec}
    (hz : Transit A m w (L.diagram.form i) z) : A.marked m w := by
  obtain ⟨hc, hal, hch, hs, hdis⟩ := h
  obtain ⟨sch, he⟩ := hdis r hr
  refine Schedule.returns ha hu ?_ hq hch he hz
  intro s hm
  by_cases h2 : s.natAbs = 2
  · rw [h2]
    exact htwo ⟨s, hm, h2⟩
  · exact Diagram.available_of_mem hc hal (List.all_eq_true.mp hs r hr)
      (List.mem_filter.mpr ⟨hm, by simp [h2]⟩)

theorem immediate {D : Diagram} (ha : A.T = D.entry.stage.T) (hu : A.uniqueMark w)
    (h2 : D.available 2) (hn : near D = true) {i : ℕ} {z : Vec}
    (hz : Transit A m w (D.form i) z) (hf : ∀ j, (4 : ℤ) ∣ (D.form i *ᵥ z) j) :
    A.marked m w := by
  by_cases hi : D.form i = D.entry.stage.T
  · rw [hi, ← ha] at hz
    exact hz.finish hu
  obtain ⟨h0, hle⟩ := Diagram.bounds hi
  have hx := List.all_eq_true.mp hn (i-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel h0] at hx
  obtain ⟨t, ht, hdest⟩ := List.any_eq_true.mp hx
  have hr : D.root i z 2 t := by
    refine ⟨Nat.le_of_lt_succ (List.mem_range.mp ht), ?_⟩
    rw [ite_eq_left rfl]
    exact Finset.dvd_sum fun j _ => (hf j).mul_left _
  obtain ⟨u, _, hv, _⟩ := Diagram.root.move ha hi h2 hz hr
  rw [eq_of_beq hdest, show D.form 0 = D.entry.stage.T by rfl, ← ha] at hv
  exact hv.finish hu

end Plan

end NumberTheory.QuadraticForms.Internal.Neighbour
