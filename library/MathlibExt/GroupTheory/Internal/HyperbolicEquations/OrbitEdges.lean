/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.SimplicialGate
public import MathlibExt.GroupTheory.TreeAction.VertexStabilizers

/-!
# Connectedness of the graph induced by the vertices reachable from a point
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

open Set MulAction SimpleGraph

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {X : Type*}

-- Connectedness on the reachable component of a vertex.
theorem reachable_component (T : SimpleGraph X) (o : X) :
    (T.induce {x | T.Reachable o x}).Connected := by
  have he : {x | T.Reachable o x} = (T.connectedComponentMk o).supp := by
    ext x
    change T.Reachable o x ↔ x ∈ (T.connectedComponentMk o).supp
    rw [ConnectedComponent.mem_supp_iff, eq_comm, ConnectedComponent.eq]
  rw [he]
  exact (T.connectedComponentMk o).connected_toSimpleGraph

end MathlibExt.GroupTheory.Shortening.Internal
