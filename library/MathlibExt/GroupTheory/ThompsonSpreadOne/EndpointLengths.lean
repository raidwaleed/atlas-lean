/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ThompsonSpreadOne.Abelianization
public import MathlibExt.GroupTheory.ThompsonSpreadOne.TreeAction
import MathlibExt.GroupTheory.HigmanInfiniteSimple.Codes

/-!
# Reading the endpoint characters from a tree diagram

On either extreme branch all bits agree. The source length minus the target length is
unchanged by a common caret expansion and adds under composition.
-/

@[expose] public section
namespace ThompsonSpreadOne
open ThompsonV ThompsonV.Cantor CannonFloydParry Equiv

private abbrev bitWord (d : Bool) (n : ℕ) := List.replicate n d

private theorem pad_rule {d : Bool} {f : Perm Cantor} {m n : ℕ}
    (h : Rule f (bitWord d m) (bitWord d n)) (k : ℕ) :
    Rule f (bitWord d (m+k)) (bitWord d (n+k)) := by
  simpa only [bitWord, List.replicate_add] using h.append (bitWord d k)

private def Germ (d : Bool) (f : Perm Cantor) (a : ℤ) : Prop :=
  ∃ m n : ℕ, Rule f (bitWord d m) (bitWord d n) ∧ a = (m : ℤ) - n

private theorem Germ.mul {d : Bool} {f g : Perm Cantor} {a b : ℤ} (hf : Germ d f a)
    (hg : Germ d g b) : Germ d (f*g) (a+b) := by
  obtain ⟨k, l, hk, rfl⟩ := hf
  obtain ⟨m, n, hm, rfl⟩ := hg
  have h₂ := pad_rule hk n
  rw [Nat.add_comm k n] at h₂
  exact ⟨m+k, l+n, (pad_rule hm k).comp h₂, by omega⟩

private theorem Germ.inv {d : Bool} {f : Perm Cantor} {a : ℤ} (hf : Germ d f a) :
    Germ d f⁻¹ (-a) := by
  obtain ⟨m, n, hm, rfl⟩ := hf
  exact ⟨n, m, hm.inv, by omega⟩

private theorem Germ.unique {d : Bool} {f : Perm Cantor} {a b : ℤ} (hf : Germ d f a)
    (hg : Germ d f b) : a = b := by
  obtain ⟨k, l, hk, rfl⟩ := hf
  obtain ⟨m, n, hm, rfl⟩ := hg
  have h₁ := pad_rule hk m
  rw [Nat.add_comm k m] at h₁
  have he := congrArg List.length (rule_unique h₁ (pad_rule hm k))
  simp only [bitWord, List.length_replicate] at he
  omega

private def charAt (d : Bool) : ThompsonGroupF →* Multiplicative ℤ :=
  (if d then MonoidHom.snd _ _ else MonoidHom.fst _ _).comp endpoints

private def withGerm (d : Bool) : Subgroup ThompsonGroupF where
  carrier := {g | Germ d (treeAction g) ((charAt d) g).toAdd}
  one_mem' := by exact ⟨0, 0, by simp [Rule], by simp⟩
  mul_mem' := by intro f g hf hg; simpa using (Germ.mul hf hg)
  inv_mem' := by intro f hf; simpa using (Germ.inv hf)

private theorem hasGerm (d : Bool) (g : ThompsonGroupF) :
    Germ d (treeAction g) ((charAt d) g).toAdd := by
  apply PresentedGroup.generated_by _ (withGerm d) _ g
  intro i
  change Germ d (treeAction (PresentedGroup.of i)) ((charAt d) (PresentedGroup.of i)).toAdd
  fin_cases i <;> cases d
  · exact ⟨1, 2, by simp [treeAction, liftPair_of, modelGens, Rule, bitWord], by decide⟩
  · exact ⟨2, 1, by simp [treeAction, liftPair_of, modelGens, Rule, bitWord], by decide⟩
  · exact ⟨1, 1, by simp [treeAction, liftPair_of, modelGens, Rule, bitWord, ← map_inv], by decide⟩
  · exact ⟨3, 2, by simp [treeAction, liftPair_of, modelGens, Rule, bitWord, ← map_inv], by decide⟩

/-- Logarithmic endpoint slope equals source length minus target length of an extreme branch. -/
theorem endpoint_of_rule {g : ThompsonGroupF} {d : Bool} {m n : ℕ}
    (h : Rule (treeAction g) (List.replicate m d) (List.replicate n d)) :
    (if d then (endpoints g).2 else (endpoints g).1).toAdd = (m : ℤ) - n := by
  cases d <;> exact (hasGerm _ g).unique ⟨m, n, h, rfl⟩

/-- A commutator-subgroup element fixes both extreme cones of some common depth pointwise. -/
theorem fixed_ends_of_mem {g : ThompsonGroupF} (hg : g ∈ commutator ThompsonGroupF) :
    ∃ n : ℕ, ∀ d : Bool, Rule (treeAction g) (List.replicate n d) (List.replicate n d) := by
  rw [← ker_endpoints, MonoidHom.mem_ker] at hg
  have fix (d : Bool) : ∃ n, Rule (treeAction g) (bitWord d n) (bitWord d n) := by
    obtain ⟨a, b, hab, he⟩ := hasGerm d g
    have hz : ((charAt d) g).toAdd = 0 := by cases d <;> simp [charAt, hg]
    have e : a = b := by omega
    exact ⟨a, e ▸ hab⟩
  obtain ⟨m, hm⟩ := fix false
  obtain ⟨n, hn⟩ := fix true
  refine ⟨m+n, ?_⟩
  intro d
  cases d with
  | false => exact pad_rule hm n
  | true => simpa [Nat.add_comm] using pad_rule hn m

end ThompsonSpreadOne
