# Frame consequence for ALC concepts

Let $R$ be a set of role names, and let $\mathrm{ALC}^{R}$ consist of the [ALC concepts](../../../alc-description-logic/concept.md) whose role names lie in $R$. For $C,D\in\mathrm{ALC}^{R}$, write $C\models_{\mathrm{fr}}D$ if for every $R$-frame $\mathcal F$, $\mathcal F\models C$ implies $\mathcal F\models D$, where $R$-frames and $\mathcal F\models C$ are as in [Frame validity for ALC concepts](alc-frame-validity.md). That is, for every $R$-frame $\mathcal F$, if $C^{\mathcal I}=\Delta^{\mathcal F}$ in every interpretation $\mathcal I$ based on $\mathcal F$, then $D^{\mathcal J}=\Delta^{\mathcal F}$ in every interpretation $\mathcal J$ based on $\mathcal F$.

See [Pointed frame validity for ALC concepts](alc-pointed-frame-validity.md).

## Remarks

Frame consequence compares frame validities, each of which independently quantifies over interpretations of concept names; it is not the implication $C^{\mathcal I}\subseteq D^{\mathcal I}$ in each interpretation.

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §5, p. 746 (semantic consequence and restriction to $R$).
