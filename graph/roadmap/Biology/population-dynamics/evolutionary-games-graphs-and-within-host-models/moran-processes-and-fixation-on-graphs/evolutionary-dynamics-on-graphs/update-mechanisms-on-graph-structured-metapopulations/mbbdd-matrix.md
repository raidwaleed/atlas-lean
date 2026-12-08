# Mbbdd Matrix

Transition matrix of the MBBdd update on mutant sets: the entry at `(S, T)` is the sum of
the weights `mbbddWeight patch w lam r S u v` of the ordered pairs `(u, v)` of individuals for which
the offspring of `u`, replacing `v`, turns the mutant set `S` into `T`; the new set is `S ∪ {v}` if
`u ∈ S`, and `S \ {v}` otherwise.
