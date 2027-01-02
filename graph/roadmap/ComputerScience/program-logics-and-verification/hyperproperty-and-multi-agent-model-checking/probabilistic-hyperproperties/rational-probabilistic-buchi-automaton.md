# Rational probabilistic Büchi automaton

A *rational probabilistic Büchi automaton* $B=(Q,\Lambda,\delta,\mu,F)$ consists of

- a finite set $Q$ of states and a set $\Lambda$, the alphabet, whose elements are called letters;
- a rational number $\delta(q,\alpha,q')\ge 0$ for all $q,q'\in Q$ and $\alpha\in\Lambda$, the probability of moving from $q$ to $q'$ on reading $\alpha$, with $\sum_{q'\in Q}\delta(q,\alpha,q')=1$ for every $q\in Q$ and $\alpha\in\Lambda$;
- a rational number $\mu(q)\ge 0$ for every $q\in Q$, the initial probability of $q$, with $\sum_{q\in Q}\mu(q)=1$;
- a set $F\subseteq Q$ of accepting states.

The set $Q$ is nonempty, since the numbers $\mu(q)$ sum to $1$. The alphabet may be infinite or empty.

See [Letter-recording MDP of a probabilistic Büchi automaton](letter-recording-buchi-mdp.md) for a Markov decision process built from such an automaton.

## Sources

- Rayna Dimitrova, Bernd Finkbeiner and Hazem Torfah, "Probabilistic Hyperproperties of Markov Decision Processes", ATVA 2020, doi:10.1007/978-3-030-59152-6_27, arXiv:2005.03362v3, Section 3.6, proof of Theorem 1, p. 13, where the probabilities are real numbers in $[0,1]$.
