# Weakly group strategy-proof school-choice mechanism

In the school-choice model of the page [School choice with majority quotas and minority reserves](school-choice-with-minority-reserves.md), fix the students $S$, the schools $C$ with their priorities and capacities, and the minority students $S^m$, and also the quotas or reserves if the mechanism uses them. A *matching mechanism* $\varphi$ maps each profile $\succ_S = (\succ_s)_{s \in S}$ of strict student preferences to a matching $\varphi(\succ_S)$. Write $\varphi_s(\succ_S)$ for what student $s$ gets in it, a school or her outside option.

For a group $\hat S \subseteq S$ and reports $\succ'_{\hat S} = (\succ'_s)_{s \in \hat S}$, which are strict preferences, write $(\succ'_{\hat S}, \succ_{S \setminus \hat S})$ for the profile in which the members of $\hat S$ report $\succ'_{\hat S}$ and the other students report their preferences in $\succ_S$.

The mechanism $\varphi$ is *weakly group strategy-proof* if there are no profile $\succ_S$, nonempty group $\hat S \subseteq S$ and reports $\succ'_{\hat S}$ that make every member strictly better off, that is, with

$$\varphi_s(\succ'_{\hat S}, \succ_{S \setminus \hat S}) \succ_s \varphi_s(\succ_S) \qquad \text{for all } s \in \hat S.$$

See [Strategy-proof school-choice mechanism](strategy-proof-school-choice-mechanism.md) and [Strongly group strategy-proof school-choice mechanism](strongly-group-strategy-proof-school-choice-mechanism.md).

## Sources

- Isa E. Hafalir, M. Bumin Yenmez and Muhammed A. Yildirim, "Effective affirmative action in school choice", Theoretical Economics 8 (2013), 325–363, Section 2. The printed definition (p. 332) does not state the condition that the group is nonempty. <https://doi.org/10.3982/TE1135>
