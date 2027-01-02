/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Public announcements
-/
module

public import CSLibExt.Logics.Epistemic.Basic

/-!
# Public announcements

A public announcement of `φ` restricts attention to the `φ`-worlds,
expressed by the relativized satisfaction relation `SatAt`: knowledge steps
and common-knowledge paths stay inside the announced worlds. This file
proves the transport between relativized and ordinary satisfaction, the
reduction laws for atoms, implication, and knowledge (with the
announcement guard), and the relativized characterization of common
knowledge after an announcement (which is not a reduction law in the
formula language). Background: H. P. van Ditmarsch, W. van der Hoek and
B. Kooi, *Dynamic Epistemic Logic*, Springer, 2008; J. van Benthem,
J. van Eijck and B. Kooi, *Logics of communication and change*,
Information and Computation, 2006.
-/

@[expose] public section

namespace Cslib
namespace Epistemic

variable {World Atom Agent : Type*} (M : Model World Atom Agent)
  {φ ψ χ : Formula Atom Agent} {w : World}

/-- Worlds reachable by announced-steps are the start world or satisfy the announcement. -/
private theorem announce_reach {World Atom Agent : Type*} (M : Model World Atom Agent)
    (φ : Formula Atom Agent) (G : Set Agent) (w v : World)
    (h : Relation.ReflTransGen
      (fun a b => ∃ i ∈ G, Sat M φ b ∧ M.rel i a b) w v) :
    v = w ∨ Sat M φ v := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hStep _ =>
      obtain ⟨_, _, hPv, _⟩ := hStep
      exact Or.inr hPv

namespace SatAt

/-- Pointwise-equivalent world predicates give the same relativized
satisfaction, for every formula and world. -/
theorem congr {World Atom Agent : Type*} {M : Model World Atom Agent}
    {P Q : World → Prop} (hPQ : ∀ v, P v ↔ Q v)
    (ψ : Formula Atom Agent) (w : World) :
    SatAt M P ψ w ↔ SatAt M Q ψ w := by
  obtain rfl : P = Q := funext fun v => propext (hPQ v)
  rfl

end SatAt

/-- Unrestricted relativized satisfaction is ordinary satisfaction. -/
theorem satAt_true :
    SatAt M (fun _ => True) ψ w ↔ Sat M ψ w := by
  induction ψ generalizing w with
  | atom | bot => exact Iff.rfl
  | imp _ _ ihφ ihψ => exact imp_congr ihφ ihψ
  | know _ _ ih =>
      exact forall_congr' fun v => true_imp_iff.trans (imp_congr Iff.rfl ih)
  | common G _ ih =>
      have hr : (fun a b => ∃ i ∈ G, True ∧ M.rel i a b) = groupRel M G := by
        simp only [true_and]
        rfl
      exact forall_congr' fun v => imp_congr (by rw [hr]) ih
  | announce φ ψ ihφ _ =>
      exact imp_congr ihφ (SatAt.congr (fun v => by simp only [true_and, ihφ]) ψ w)

/-- Announcements at atoms are implications in the original model. -/
theorem sat_announce_atom {a : Atom} :
    Sat M (.announce φ (.atom a)) w ↔ (Sat M φ w → Sat M (.atom a) w) := Iff.rfl

/-- Announcements distribute over implication. -/
theorem sat_announce_imp :
    Sat M (.announce φ (.imp ψ χ)) w ↔
      Sat M (.imp (.announce φ ψ) (.announce φ χ)) w :=
  ⟨fun h hann hφ => h hφ (hann hφ), fun h hφ hψ => h (fun _ => hψ) hφ⟩

/-- Knowledge after an announcement: after announcing `φ`, agent `i`
knows `ψ` exactly when, if the announcement can be made, `i` knew that
`ψ` holds after the announcement. -/
theorem sat_announce_know {i : Agent} :
    Sat M (.announce φ (.know i ψ)) w ↔
      Sat M (.imp φ (.know i (.announce φ ψ))) w :=
  ⟨fun h hφw v hrel hφv => h hφw v hφv hrel,
    fun h hφw v hφv hrel => h hφw v hrel hφv⟩

/-- Common knowledge after an announcement: `announce φ (common G ψ)` holds at `w` iff,
when `φ` holds at `w`, `announce φ ψ` holds at every world reached from `w` by a group
path whose steps (by agents in `G`) each land in a world where `φ` holds. The guard is
`φ` at the starting world, and the path of length zero counts, so `w` is reached. -/
theorem sat_announce_common {G : Set Agent} :
    Sat M (.announce φ (.common G ψ)) w ↔
      (Sat M φ w → ∀ v, Relation.ReflTransGen
        (fun a b => ∃ i ∈ G, Sat M φ b ∧ M.rel i a b) w v →
          Sat M (.announce φ ψ) v) := by
  refine ⟨fun h hφw v hrtc _ => h hφw v hrtc, fun h hφw v hrtc => h hφw v hrtc ?_⟩
  exact (announce_reach M φ G w v hrtc).elim (fun h => h ▸ hφw) id

end Epistemic
end Cslib
