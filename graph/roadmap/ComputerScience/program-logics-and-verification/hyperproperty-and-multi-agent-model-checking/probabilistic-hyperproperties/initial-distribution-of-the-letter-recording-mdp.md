# Initial distribution of the letter-recording MDP

Let $B=(Q,\Lambda,\delta,\mu,F)$ be a [rational probabilistic Büchi automaton](rational-probabilistic-buchi-automaton.md), and take a marker $\bot\notin\Lambda$. The *initial distribution of the letter-recording MDP* of $B$ is the probability distribution on $Q\times(\Lambda\cup\{\bot\})$ that gives mass $\mu(q)$ to $(q,\bot)$ for every $q\in Q$, and mass zero to $(q,\alpha)$ for every $q\in Q$ and $\alpha\in\Lambda$.

See [Letter-recording MDP of a probabilistic Büchi automaton](letter-recording-buchi-mdp.md) for the Markov decision process on these states, defined there when $\Lambda$ is finite and nonempty.

## Sources

- Rayna Dimitrova, Bernd Finkbeiner and Hazem Torfah, "Probabilistic Hyperproperties of Markov Decision Processes", ATVA 2020, doi:10.1007/978-3-030-59152-6_27, arXiv:2005.03362v3, Section 3.6, proof of Theorem 1, p. 14.
