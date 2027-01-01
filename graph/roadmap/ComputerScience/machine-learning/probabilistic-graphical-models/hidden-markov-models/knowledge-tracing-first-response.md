# First response in Bayesian knowledge tracing

Take the [Bayesian knowledge tracing model](knowledge-tracing-model.md) with initial mastery, learning, guess and slip probabilities $p_0, \ell, g, s \in [0, 1]$, under its joint law of states and observations. Let $K_1$ and $K_2$ be the states at the first two opportunities, with value $1$ if the skill is learned, and let $O_1$ be the first response, with value $1$ if it is correct.

1. If $p_0(1-s) + (1-p_0)g > 0$, then

$$
P(K_1 = 1 \mid O_1 = 1) = q, \quad P(K_2 = 1 \mid O_1 = 1) = q + (1 - q)\ell, \qquad q = \frac{p_0(1-s)}{p_0(1-s) + (1-p_0)g}.
$$

2. If $p_0 s + (1-p_0)(1-g) > 0$, then

$$
P(K_1 = 1 \mid O_1 = 0) = q', \quad P(K_2 = 1 \mid O_1 = 0) = q' + (1 - q')\ell, \qquad q' = \frac{p_0 s}{p_0 s + (1-p_0)(1-g)}.
$$

## Remarks

The two denominators are the probabilities of a correct and of an incorrect first response. So each part asks that the response on which it conditions has positive probability. This is not part of the formal statement.

See [Bayesian knowledge tracing update and prediction](knowledge-tracing-update-and-prediction.md) for the same two steps after any number $j \ge 1$ of responses.

## Sources

- B. van de Sande, [*Properties of the Bayesian Knowledge Tracing Model*](https://jedm.educationaldatamining.org/index.php/JEDM/article/download/35/pdf_27#page=5), Journal of Educational Data Mining 5(2) (2013), 1–10, February 2017 revision, §4, p. 5, (8) and (9) for the two response cases and (10) for prediction.
