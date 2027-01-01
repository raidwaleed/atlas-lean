# Bayesian knowledge tracing model

Let $p_0$, $\ell$, $g$ and $s$ be real numbers, in applications the probabilities of initial mastery, of learning, of a guess and of a slip. The *Bayesian knowledge tracing model* with these parameters is the [hidden Markov model](hmm.md) with the states $0$ and $1$, the observations $0$ and $1$, the initial weights $\pi(0) = 1 - p_0$ and $\pi(1) = p_0$, and the transition and emission weights

$$
A=\begin{pmatrix}1-\ell&\ell\\0&1\end{pmatrix},
\qquad B=\begin{pmatrix}1-g&g\\s&1-s\end{pmatrix},
$$

with rows and columns in the order $0, 1$: $A$ has a row for the current state and a column for the next one, and $B$ has a row for the state and a column for the observation. The state $1$ means that the skill is learned and the observation $1$ is a correct response.

## Remarks

For $p_0, \ell, g, s \in [0, 1]$ all these weights are nonnegative and $\pi$ and every row of $A$ and $B$ have sum $1$, so the model is [normalized](../../hidden-markov-and-kalman-laws/observation-likelihood-normalization-for-hidden/normalized.md). This is not part of the definition.

Let the parameters lie in $[0, 1]$. In state $0$ a response is correct with probability $g$, a guess, and the skill is learned before the next opportunity with probability $\ell$. In state $1$ a response is incorrect with probability $s$, a slip, and the skill is never forgotten. Each response is emitted from the current state, before the learning transition. This is not part of the definition.

See [Mastery probabilities in Bayesian knowledge tracing](knowledge-tracing-mastery-probabilities.md) for the probability that the skill is learned given the responses so far.

## Sources

- B. van de Sande, [*Properties of the Bayesian Knowledge Tracing Model*](https://jedm.educationaldatamining.org/index.php/JEDM/article/download/35/pdf_27), Journal of Educational Data Mining 5(2) (2013), 1–10, February 2017 revision, §2, p. 2, for the parameters.
- S. Särkkä, [*Bayesian Filtering and Smoothing*](https://users.aalto.fi/~ssarkka/pub/cup_book_online_20131111.pdf#page=71), Cambridge University Press, 2013, author's copy, §4.1, pp. 51–53, Definition 4.1, Properties 4.1–4.2 and (4.7)–(4.9), for the state and observation laws.
