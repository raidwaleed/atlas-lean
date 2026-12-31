/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ThompsonSpreadOne.Localization
public import MathlibExt.GroupTheory.ThompsonSpreadOne.EndpointLengths

/-!
# From a local commutator subgroup to the kernel

An action supported strictly inside a cone has zero endpoint characters in that cone's
coordinates. A subgroup which can move supports there and contains the local derived group
therefore contains the whole kernel.
-/

@[expose] public noncomputable section
namespace ThompsonSpreadOne
open ThompsonV ThompsonV.Cantor CannonFloydParry Equiv

/-- The cone of streams beginning with `u`. -/
def cone (u : List Bool) : Set Cantor := Set.range (pre u)

/-- Streams off the two extreme cones at depth `n`. -/
def middle (n : ℕ) : Set Cantor := (cone (List.replicate n false) ∪
  cone (List.replicate n true))ᶜ

/-- A commutator-subgroup element is supported away from both ends. -/
theorem supported_middle {g : ThompsonGroupF} (hg : g ∈ commutator ThompsonGroupF) :
    ∃ n, Set.EqOn (treeAction g) id (middle n)ᶜ := by
  obtain ⟨n, hn⟩ := fixed_ends_of_mem hg
  refine ⟨n, ?_⟩
  intro p hp
  have h : p ∈ cone (List.replicate n false) ∪ cone (List.replicate n true) := by
    exact Classical.byContradiction hp
  rcases h with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact hn false q
  · exact hn true q

/-- If an element of `treeGroup` fixes every point outside the cone of `w ++ [false, true]`,
it belongs to the commutator subgroup of the copy of `treeGroup` on the cone of `w`. -/
theorem mem_local_derived {f : Perm Cantor} (hf : f ∈ treeGroup) (w : List Bool)
    (hs : Set.EqOn f id (cone (w ++ [false, true]))ᶜ) :
    f ∈ ⁅treeGroup.map (iota w), treeGroup.map (iota w)⁆ := by
  have hle : cone (w ++ [false, true]) ⊆ cone w := by
    rintro _ ⟨q, rfl⟩; exact ⟨_, (pre_append _ _ _).symm⟩
  obtain ⟨a, ha, he⟩ := extract_on_cone hf (w := w) (fun _ hp => hs (fun h => hp (hle h)))
  rw [← range_treeAction] at ha
  obtain ⟨g, rfl⟩ := ha
  have hfix (d : Bool) : Rule (treeAction g) (List.replicate 2 d) (List.replicate 2 d) := by
    intro q
    let p := pre (List.replicate 2 d) q
    have hn : pre w p ∉ cone (w ++ [false, true]) := by
      rintro ⟨r, hr⟩
      rw [pre_append, pre_inj] at hr
      have h₂ := congrArg (take 2) hr
      cases d <;> simp [p, take] at h₂
    have h := hs hn
    rw [he, iota_pre] at h
    exact pre_inj.mp h
  have hk : g ∈ commutator ThompsonGroupF := by
    rw [← ker_endpoints, MonoidHom.mem_ker]
    apply Prod.ext <;> apply Multiplicative.toAdd.injective
    · simpa using endpoint_of_rule (hfix false)
    · simpa using endpoint_of_rule (hfix true)
  rw [← Subgroup.map_commutator, ← range_treeAction, ← map_commutator_eq]
  exact ⟨_, ⟨g, hk, rfl⟩, he.symm⟩

/-- Conjugation takes an element supported in `I` into one supported in `J` when the conjugating
permutation takes `I` into `J`. -/
theorem conj_eqOn_compl {X : Type*} {f k : Perm X} {I J : Set X} (hf : Set.EqOn f id Iᶜ)
    (hk : Set.MapsTo k I J) : Set.EqOn (k * f * k⁻¹ : Perm X) id Jᶜ := by
  intro p hp
  have hn : k⁻¹ p ∉ I := fun h => hp (by simpa using hk h)
  change k (f (k⁻¹ p)) = p
  rw [hf hn]; exact k.apply_symm_apply _

/-- Suppose `H ≤ treeGroup` contains the derived subgroup of the copy of `treeGroup` on the cone
of `w`. If, for each `n`, an element of `H` sends `middle n` into the cone of `w ++ [false, true]`,
then `H` contains the `treeAction` image of the commutator subgroup of Thompson's group `F`. -/
theorem derived_le_of_capture {H : Subgroup (Perm Cantor)} (hH : H ≤ treeGroup) {w : List Bool}
    (hlocal : ⁅treeGroup.map (iota w), treeGroup.map (iota w)⁆ ≤ H)
    (hcap : ∀ n, ∃ k ∈ H, Set.MapsTo k (middle n) (cone (w ++ [false, true]))) :
    (commutator ThompsonGroupF).map treeAction ≤ H := by
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨n, hn⟩ := supported_middle hg
  obtain ⟨k, hk, hm⟩ := hcap n
  have ht : treeAction g ∈ treeGroup := range_treeAction ▸ ⟨g, rfl⟩
  have hc := hlocal (mem_local_derived (treeGroup.mul_mem (treeGroup.mul_mem (hH hk) ht)
    (treeGroup.inv_mem (hH hk))) w (conj_eqOn_compl hn hm))
  simpa [mul_assoc] using H.mul_mem (H.mul_mem (H.inv_mem hk) hc) hk

end ThompsonSpreadOne
