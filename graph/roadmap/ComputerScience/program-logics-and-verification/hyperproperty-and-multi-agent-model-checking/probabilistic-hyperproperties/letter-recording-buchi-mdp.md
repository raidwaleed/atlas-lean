# Letter-recording MDP of a probabilistic Büchi automaton

Let $B=(Q,\Lambda,\delta,\mu,F)$ be a [rational probabilistic Büchi automaton](rational-probabilistic-buchi-automaton.md) with finite nonempty alphabet $\Lambda$, and let $q_0\in Q$. Take a marker $\bot\notin\Lambda$ and an accepting proposition $f$ distinct from the letter propositions, which are named by the letters of $\Lambda$.

The *letter-recording MDP* of $B$ with initial state $(q_0,\bot)$ is the [Markov decision process](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/mdp.md) with states $Q\times(\Lambda\cup\{\bot\})$, actions $\Lambda$, atomic propositions $\Lambda\cup\{f\}$ and the initial state $(q_0,\bot)$. For $q,q'\in Q$, $\eta\in\Lambda\cup\{\bot\}$, and $\alpha\in\Lambda$, action $\alpha$ is enabled at $(q,\eta)$; it leads to $(q',\alpha)$ with probability $\delta(q,\alpha,q')$ and to no state with a different second coordinate. The label of $(q,\eta)$ contains the letter proposition $\eta$ if $\eta\in\Lambda$, and it contains $f$ exactly when $q\in F$. There are no other labels. The state $q_0$ is arbitrary, and $\mu$ is not used in this definition.

See [Initial distribution of the letter-recording MDP](initial-distribution-of-the-letter-recording-mdp.md) for the distribution on these states that $\mu$ gives.

## Remarks

The source's claims beyond the statement above. In the source, the letter-recording MDP has the [initial distribution](initial-distribution-of-the-letter-recording-mdp.md) that $\mu$ gives, in place of a single initial state.

## Sources

- Rayna Dimitrova, Bernd Finkbeiner and Hazem Torfah, "Probabilistic Hyperproperties of Markov Decision Processes", ATVA 2020, doi:10.1007/978-3-030-59152-6_27, arXiv:2005.03362v3, Section 3.6, proof of Theorem 1, pp. 13–14.
