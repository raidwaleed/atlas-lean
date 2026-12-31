/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ThompsonSpreadOne.Partner
public import MathlibExt.GroupTheory.ThompsonSpreadOne.Capture

/-!
# Dynamics of the fixed partner

The cone `101` is forward invariant. Five steps suffice to reach it off the two extreme
three-bit cones. On those extremes the inverse inserts a bit, so `n` extra steps suffice
on the complement of the two extreme cones of depth `n`.
-/

@[expose] public noncomputable section
namespace ThompsonSpreadOne.Partner
open ThompsonV ThompsonV.Cantor Equiv

private abbrev Y := treeAction word

private theorem invariant : Set.MapsTo Y (cone Triple.third) (cone Triple.third) := by
  rintro _ ⟨q, rfl⟩
  rw [← cons_tail q]
  cases q 0 <;> rw [← cons_tail (tail q)] <;> cases tail q 0
  · exact ⟨pre [false, false, true] _, (branch (u := bits "10100") (v := bits "101001")
      (by decide) _).symm⟩
  · exact ⟨pre [false, true] (x0 _), (on_j _).symm⟩
  · exact ⟨pre [true, false] (iota [true] x0 _), (on_k _).symm⟩
  · exact ⟨pre [true, true, false] _, (branch (u := bits "10111") (v := bits "101110")
      (by decide) _).symm⟩

private theorem invariant_pow (n : ℕ) :
    Set.MapsTo (Y ^ n) (cone Triple.third) (cone Triple.third) := by
  induction n with
  | zero => intro _ h; simpa using h
  | succ n ih => rw [pow_succ']; exact invariant.comp ih

private def reaches : ℕ → List Bool → Bool
  | 0, w => decide (Triple.third <+: w)
  | n+1, w => decide (Triple.third <+: w) || rules.any fun z =>
      decide (z.1 <+: w) && reaches n (z.2 ++ w.drop z.1.length)

private theorem in_third {w : List Bool} (h : Triple.third <+: w) (q : Cantor) :
    pre w q ∈ cone Triple.third := by
  obtain ⟨s, rfl⟩ := h
  exact ⟨pre s q, (pre_append ..).symm⟩

private theorem reaches_sound (n : ℕ) {w : List Bool} (hn : reaches n w = true) (q : Cantor) :
    (Y ^ n) (pre w q) ∈ cone Triple.third := by
  induction n generalizing w with
  | zero => rw [pow_zero, Perm.one_apply]; exact in_third (of_decide_eq_true hn) q
  | succ n ih =>
    simp only [reaches, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      Bool.and_eq_true] at hn
    rcases hn with h | ⟨⟨u,v⟩, hr, ⟨s, rfl⟩, hs⟩
    · exact invariant_pow _ (in_third h q)
    · simp only [List.drop_left] at hs
      rw [pow_succ, Perm.mul_apply, (branch hr).append s q]
      exact ih hs

private theorem middle_three : Set.MapsTo (Y ^ 5 : Perm Cantor) (middle 3) (cone Triple.third) := by
  intro p hp
  have h {a b c d : Bool} (h₀ : [a,b,c] ≠ [false,false,false]) (h₁ : [a,b,c] ≠ [true,true,true]) :
      reaches 5 [a,b,c,d] = true := by
    revert h₀ h₁; cases a <;> cases b <;> cases c <;> cases d <;> decide
  have not_edge (d : Bool) : take 3 p ≠ List.replicate 3 d := by
    intro he
    have hm : p ∈ cone (List.replicate 3 d) := by
      refine ⟨drop 3 p, ?_⟩; rw [← he, pre_take_drop]
    cases d
    · exact hp (Or.inl hm)
    · exact hp (Or.inr hm)
  rw [← pre_take_drop 4 p]
  exact reaches_sound 5 (h (d := tail (tail (tail p)) 0) (not_edge false) (not_edge true))
    (drop 4 p)

private theorem pull_edge (d : Bool) (n : ℕ) :
    Rule (Y⁻¹ : Perm Cantor) (List.replicate (3+n) d) (List.replicate (4+n) d) := by
  have h : Rule Y (List.replicate 4 d) (List.replicate 3 d) := by
    cases d <;> exact branch (by decide)
  simpa only [List.replicate_add] using h.inv.append (List.replicate n d)

private theorem into_core (n : ℕ) : Set.MapsTo (Y ^ n) (middle (3+n)) (middle 3) := by
  induction n with
  | zero => intro _ h; simpa using h
  | succ n ih =>
    rw [pow_succ]
    apply ih.comp
    intro p hp he
    have h (d : Bool) (hd : Y p ∈ cone (List.replicate (3+n) d)) :
        p ∈ cone (List.replicate (3+(n+1)) d) := by
      obtain ⟨q, hq⟩ := hd
      refine ⟨q, ?_⟩
      have hi := pull_edge d n q
      rw [hq] at hi
      simpa [show 3 + (n+1) = 4 + n by omega] using hi.symm
    rcases he with he | he
    · exact hp (Or.inl (h false he))
    · exact hp (Or.inr (h true he))

/-- Every middle region of finite depth is pushed into `101` by one fixed power for that region. -/
theorem capture_middle (n : ℕ) :
    Set.MapsTo (treeAction word ^ (5+n)) (middle n) (cone Triple.third) := by
  rw [pow_add]
  apply middle_three.comp
  apply (into_core n).mono_left
  intro p hp he
  have sub (d : Bool) : cone (List.replicate (3+n) d) ⊆ cone (List.replicate n d) := by
    rintro _ ⟨q, rfl⟩
    rw [Nat.add_comm 3 n, List.replicate_add]
    exact ⟨_, (pre_append ..).symm⟩
  rcases he with he | he
  · exact hp (Or.inl (sub false he))
  · exact hp (Or.inr (sub true he))

end ThompsonSpreadOne.Partner
