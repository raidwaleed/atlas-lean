# Coefficient characterisation of nested canalyzing functions

Let $n \ge 1$, let $\sigma$ be a permutation of $[n] = \{1, \dots, n\}$, and let $h : \mathbb{F}_2^n \to \mathbb{F}_2$ be a Boolean function.

- The function $h$ is *nested canalyzing* with respect to $\sigma$, canalyzing inputs $a_1, \dots, a_n \in \mathbb{F}_2$ and canalyzed outputs $b_1, \dots, b_n \in \mathbb{F}_2$ if $h = b_1$ when $x_{\sigma(1)} = a_1$; otherwise $h = b_2$ when $x_{\sigma(2)} = a_2$; ...; otherwise $h = b_n$ when $x_{\sigma(n)} = a_n$, and $h = \bar b_n = 1 + b_n$ if no variable takes its canalyzing value.
- For $S \subseteq [n]$ let $c_S = \sum_{T \subseteq S} h(\mathbf{1}_T)$, where $\mathbf{1}_T$ is the point with the coordinate $1$ at the elements of $T$ and $0$ elsewhere. These are the coefficients of the square-free polynomial $h = \sum_{S \subseteq [n]} c_S \prod_{i \in S} x_i$.
- For $S \ne \emptyset$ let $r_S^\sigma$ be the $\sigma$-largest element of $S$, that is, the $\sigma(k) \in S$ with the largest $k$, and let $[r_S^\sigma] = \{\sigma(1), \dots, r_S^\sigma\}$ be the completion of $S$.

**Theorem.** The function $h$ is nested canalyzing with respect to $\sigma$ for some inputs and outputs if and only if $c_{[n]} = 1$ and, for every nonempty proper subset $S \subsetneq [n]$,

$$c_S = c_{[r_S^\sigma]}\prod_{\sigma(i) \in [r_S^\sigma]\setminus S} c_{[n]\setminus\{\sigma(i)\}}.$$

See [Algebraic variety of nested canalyzing functions and nested canalyzing models fitting data](algebraic-variety-of-nested-canalyzing-functions-and-models-fitting-data.md) for the variety that these equations define.

## Remarks

The source prints "any proper subset", but $r_\emptyset^\sigma$ is undefined, and $c_\emptyset$ is unconstrained, since adding $1$ to a nested canalyzing function flips every $b_i$.

## Proof sketch

(outline; not compared with the source's proof)

Writing an NCF, that is, a nested canalyzing function, as nested products

$$h = b_1 + \sum_{k=1}^{n} d_k \prod_{i=1}^{k} (x_{\sigma(i)} + a_i), \qquad d_k = b_k + b_{k+1} \text{ for } k < n, \quad d_n = 1,$$

and expanding shows that the top coefficient $c_{[n]} = 1$ and each coefficient indexed by a nonempty proper subset factors through the coefficients $c_{[n]\setminus\{\sigma(i)\}}$ with $i < n$, which encode the canalyzing input values, and the prefix coefficients $c_{[r_S^\sigma]}$, which, together with these inputs, $c_\emptyset$ and the choice $a_n = 0$, determine the outputs; conversely such factorisations reassemble into the nested form.

## Sources

- Franziska Hinkelmann and Abdul Salam Jarrah, "Inferring Biologically Relevant Models: Nested Canalyzing Functions", *ISRN Biomathematics* 2012 (2012), 1–7, <https://doi.org/10.5402/2012/613174>. Preprint version: arXiv:1011.6064 (2010), Section 2 (definition and coefficient theorem), <https://doi.org/10.48550/arXiv.1011.6064>.
