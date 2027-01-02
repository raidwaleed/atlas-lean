# The well-pointed local characterization of shallow cartesian assemblies

A locally small category $\mathcal C$ is equivalent to the category
$\mathbf{PAsm}(A,F_A)$ of partitioned assemblies over some shallow
cartesian discrete combinatory object if and only if it is a
well-pointed local category with a discrete generic object.

Here an assembly is a set $I$ with a label $\alpha:I\to A$. An arrow
to $(J,\beta)$ is a function $u:I\to J$ such that one partial tracker
in $F_A$ takes $\alpha(i)$ to $\beta(u(i))$ for every $i$. Shallowness
means that the fiber over a singleton is equivalent to the terminal
preorder. Cartesian means that the terminal map and the diagonal have
right adjoints in the locally preordered category of discrete
combinatory objects.

On the local-category side, $\mathcal C$ has finite limits and the
functor $\Gamma=\mathcal C(1,-)$ is faithful with a right adjoint
$\nabla$. An arrow is closed when its square for the unit
$\eta:1_{\mathcal C}\to\nabla\Gamma$ is a pullback. Every object has a
closed arrow to the generic object, and maps into that object descend
uniquely along closed arrows that are surjective on points.

The equivalence can be taken over sets: the underlying-set functor on
assemblies corresponds to $\Gamma$ up to natural isomorphism. No
functional completeness or weak local cartesian closedness is required.

## Depends on

- [Partitioned assemblies over a discrete combinatory object](partitioned-assemblies-over-a-dco.md)
- [Discrete combinatory objects](discrete-combinatory-objects.md)
- [Local categories](local-categories.md)
- [Functor](../../categories-and-functors/functor.md)
- [Equivalence of categories](../../categories-and-functors/isomorphisms-equivalences-and-transport/equivalence-of-categories.md)
- [Categories with finite limits](../../limits-and-colimits/limits-of-diagrams/finite-limits.md)
- [Terminal object](../../limits-and-colimits/shapes-of-limits/terminal-object.md)
- [Adjunction between functors](../../adjunctions-and-kan-extensions/adjunction.md)
- [The pullback condition for a commutative square](../../limits-and-colimits/shapes-of-limits/pullbacks-pushouts-and-cartesian-squares/the-pullback-condition-for-a-commutative-square/statement.md)

## Proof depends on

- [Descent of trackers from a discrete generic object](descent-of-trackers-from-a-discrete-generic-object.md)
- [A DCO is cartesian exactly when its family fibration has finite meets stable under reindexing](cartesian-dco-iff-fiberwise-finite-meets.md)
- [Constants and pairing with realized projections for shallow cartesian DCOs](shallow-cartesian-dco-iff-constants-and-realized-pairing.md)
- [A full, faithful and essentially surjective functor is an equivalence](../../categories-and-functors/isomorphisms-equivalences-and-transport/functor-as-equivalence.md)

## Expansion

For reconstruction, compare arrows over an arbitrary function of sets
and recover reindexing-stable meets. In the other direction, construct
finite limits and the right adjoint, then characterize closed arrows by
mutual tracking and prove discreteness of the identity labeling.

## Sources

The characterization is derived here in the setting of Frey's
partitioned assemblies. The references give context for the conventions.

- J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012) (not read; unverified).

- J. Frey, *Characterizing partitioned assemblies and realizability toposes*, [arXiv:1404.6997v2](https://arxiv.org/abs/1404.6997v2) (2018), §2.1, pp. 4–5 (not read; unverified), finite limits and the adjunction on p. 8 (not read; unverified), and Proposition 3.6 and its proof, pp. 9–10 (not read; unverified).
