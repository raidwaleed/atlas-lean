# Gluing weak equivalences of spans with one cofibration

Let $C_j\leftarrow A_j\xrightarrow{i_j}B_j$, for $j=0,1$, be spans
in a model category. Assume each $A_j$ and $C_j$ is cofibrant, meaning
that the arrow from the initial object is a cofibration, and both
$i_j$ are cofibrations. A map of these spans from $j=0$ to $j=1$
that is a weak equivalence at all three objects induces a weak
equivalence

$$
B_0\amalg_{A_0}C_0\longrightarrow B_1\amalg_{A_1}C_1.
$$

No cofibration condition on $A_j\to C_j$ or left properness assumption
on the model category is required.

## Depends on

- [Lifting and factorization for three map classes](../model-category-structures/lifting-and-factorization-for-three-map-classes.md)
- [Existence of a pullback](../../../../CategoryTheory/limits-and-colimits/shapes-of-limits/pullbacks-pushouts-and-cartesian-squares/pullbacks-of-cospans/existence-of-a-pullback.md): dually, the universal property of a pushout.

## Proof depends on

- [Existence of a pullback](../../../../CategoryTheory/limits-and-colimits/shapes-of-limits/pullbacks-pushouts-and-cartesian-squares/pullbacks-of-cospans/existence-of-a-pullback.md)
- [Limit of a diagram: a cone with the universal property](../../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/limit-of-diagram.md): dually, the colimit universal property for discrete diagrams.
- [A diagonal in every commutative square](../../../../CategoryTheory/morphism-and-object-properties/lifting-properties-and-factorization-systems/the-lifting-property-for-two-arrows/definition.md)
- [A lift makes an arrow a retract of its first factor](../../../../CategoryTheory/morphism-and-object-properties/lifting-properties-and-factorization-systems/weak-factorization-systems-and-the-retract-argum/retract-of-the-first-factor.md)

## Expansion

Factor the map from the coproduct of the spans to the second span.
Treat $C$ first, then $A$ over the new $C$, then $B$ relative to the
new $A$. Test each inclusion of a span into the resulting factor.

## Sources

The argument is derived here.
