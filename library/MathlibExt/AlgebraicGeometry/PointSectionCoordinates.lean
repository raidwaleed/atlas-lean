/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GenericSectionMaps
import MathlibExt.AlgebraicGeometry.HitchinFamilyMap.LocalPull
import MathlibExt.AlgebraicGeometry.MarkedEvaluationTangentChainRule

/-!
# Coordinates of locally pulled-back sections

Suppose two sections of a module sheaf on target opens are related by a scalar on a
common smaller open. Along a scheme morphism, pull the sections back to source opens
mapping into their respective domains. On any common subopen mapping into the smaller
target open, the same relation holds with the pulled-back scalar.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.LineSectionBaseChange (pull_res pull_smul)
open MathlibExt.AlgebraicGeometry.MarkedHomEvaluationDifferentials (pb_eq)

namespace MathlibExt.AlgebraicGeometry.GenericSectionMaps

variable {X Y : Scheme.{0}}

/-- Suppose the restriction of a section of a module sheaf to a common subopen,
multiplied by a function `a` there, equals the restriction of a second section.
Pull both sections back along a scheme morphism to opens mapping into their respective
domains. On any common source subopen mapping into the common target subopen, the
pullback of `a` times the first restricted pullback equals the second restricted pullback. -/
public lemma localPullbackSection_smul_of_restrict (f : Y ⟶ X) {M : X.Modules}
    {U V W : X.Opens} (i : W ≤ U) (j : W ≤ V) (s : Γ(M,U)) (t : Γ(M,V))
    (a : Γ(X,W)) (ha : a • M.presheaf.map (homOfLE i).op s = M.presheaf.map (homOfLE j).op t)
    {U' V' W' : Y.Opens} (i' : W' ≤ U') (j' : W' ≤ V')
    (hU : U' ≤ f ⁻¹ᵁ U) (hV : V' ≤ f ⁻¹ᵁ V) (hW : W' ≤ f ⁻¹ᵁ W) :
    f.appLE W W' hW a • ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE i').op
        (localPullbackSection f M U U' hU s) =
      ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE j').op
        (localPullbackSection f M V V' hV t) := by
  rw [pb_eq, pb_eq, pull_res f M i i' hU hW s, pull_res f M j j' hV hW t,
    ← ha, pull_smul]

end MathlibExt.AlgebraicGeometry.GenericSectionMaps
