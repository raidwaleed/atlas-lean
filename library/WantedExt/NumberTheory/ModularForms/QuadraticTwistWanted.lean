/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.ModularForms.AtkinLehnerSlash
public import MathlibExt.NumberTheory.ModularForms.CharacterTwist
public import MathlibExt.NumberTheory.ModularForms.FrickeGamma0
public import MathlibExt.NumberTheory.ModularForms.NewSubspaceGamma0
public import MathlibExt.NumberTheory.ModularForms.QuadraticTwistTwistFunSlashFrickeGL

/-!
# Quadratic twists of weight-two newforms

Distinguish the finite sum of translates from the newform specified by its Hecke eigenvalues
outside a finite set. The level at which the sum transforms need not be the newform's level.

## References

The motivation is the quadratic twist formula in
[J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*
(§2.2, p. 313)][oesterle1985nombres] (not read; unverified). The targets below separate
Atkin–Lehner multiplicity one and the local eigenvalues from the remaining calculation with
`CuspForm.twistFun`; they are not attributed to that survey as separate results.
-/

open CongruenceSubgroup ModularFormClass
open scoped ModularForm

namespace CuspForm



end CuspForm
