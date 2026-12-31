# Support of localized component shares

Let $M$ be a proper complex Deligne–Mumford stack with a torus action of rank one. Let $j:Y\hookrightarrow M$ be an invariant closed substack and $F_l$ the connected fixed components of $M$, with inclusions $i_l$. Assume that pushforward from the fixed locus is an isomorphism after inverting the torus parameter for both $Y$ and $M$, and that the fixed locus of $Y$ is the inverse image of that of $M$. For a localized equivariant Chow class $\Gamma$ on $Y$, write

$$j_*\Gamma=\sum_l i_{l*}\eta_l.$$

Then $\eta_l$ comes by pushforward from $Y\times_M F_l$, so is zero if that intersection is empty. If an equivariant operational class $P$ on $M$ restricts to zero on all fixed components meeting $Y$ except possibly $F_0$, then

$$\int_Y j^*P\cap\Gamma=\int_{F_0}i_0^*P\cap\eta_0.$$

This is a statement about the integral, not the vanishing of the localized class when its integral is zero.

## Depends on

- [Equivariant Chow groups](../../../../../intersection-theory/equivariant-chow-groups-and-torus-localization/algebraic-equivariant-chow-models/equivariant-chow.md). Use rational coefficients and the dimension grading.
- [Localized equivariant Chow groups](../../../../../intersection-theory/equivariant-chow-groups-and-torus-localization/algebraic-equivariant-coefficient-models/localized-chow.md), inverting the torus parameter.

## Proof depends on

- The localization theorem for equivariant Chow groups of Deligne–Mumford stacks (Edidin–Graham, Kresch).
- The equivariant Chow projection formula for proper maps of Deligne–Mumford stacks, with a pulled-back operational class.
- Functoriality of proper pushforward in equivariant Chow groups.

## Expansion

Check the localization hypotheses for the stacks in the source. First localize on $Y$. Group its fixed pieces by their images in the $F_l$, then push to $M$. Uniqueness in the fixed-locus isomorphism on $M$ identifies the coefficients. Apply the projection formula before discarding the zero restrictions.

## Sources

- T. Graber and R. Vakil, *Hodge integrals and Hurwitz numbers via virtual localization*, DOI 10.1023/A:1021791611677, for the localization problem.
