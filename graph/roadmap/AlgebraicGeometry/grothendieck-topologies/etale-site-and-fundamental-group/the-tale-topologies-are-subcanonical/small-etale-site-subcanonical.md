# The small étale site is subcanonical

Let $X$ be a scheme.

1. The étale topology on the category of schemes is subcanonical: every representable presheaf
   $\operatorname{Hom}(-, T)$ is a sheaf.
2. The small étale topology on the category $X_{\mathrm{et}}$ of schemes étale over $X$ is
   subcanonical.
3. For every scheme $T$ over $X$, the presheaf $U \mapsto \operatorname{Hom}_X(U, T)$ on
   $X_{\mathrm{et}}$ is a sheaf; and for every scheme $T$, so is
   $U \mapsto \operatorname{Hom}(U, T)$.

## Proof sketch

The étale topology is coarser than the fpqc topology, which is subcanonical, so item 1 holds; the
small étale site carries the topology induced along the inclusion $X_{\mathrm{et}} \to (\mathrm{Sch}/X)$,
whose image is closed under the constructions the étale topology uses, which gives items 2 and 3.

## Sources

- the Stacks Project, Lemma 35.13.7 (Tag 023Q) and Lemma 59.15.8 (Tag 03O3), that representable presheaves on schemes satisfy the sheaf condition for the fpqc topology, and Section 34.4 (Tag 0214), the étale topology. The three items are derived from these here.
