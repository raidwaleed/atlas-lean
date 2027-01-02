/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.InnerAutomorphismQuotient

@[expose] public section

namespace MathlibExt.GroupTheory.CompleteGroupWanted

/-- **Complete group.** A group $G$ is complete precisely when the conjugation homomorphism
$G \to \operatorname{Aut}(G)$ is an isomorphism. This homomorphism sends each $g \in G$ to the
automorphism $h \mapsto ghg^{-1}$.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Definition 3.3, p. 44,
https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
def complete_group (G : Type*) [Group G] :
    { complete : Prop // complete ↔ ∃ e : G ≃* MulAut G, ∀ g : G, e g = MulAut.conj g } := by
  refine ⟨Function.Bijective (MulAut.conj : G →* MulAut G), ?_⟩
  constructor
  · intro h
    exact ⟨MulEquiv.ofBijective MulAut.conj h, fun _ ↦ rfl⟩
  · rintro ⟨e, he⟩
    exact (congrArg Function.Bijective (funext he)).mp e.bijective

end MathlibExt.GroupTheory.CompleteGroupWanted
