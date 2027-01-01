# Complexity of reachability and attractors in most permissive Boolean networks

**Setting.** Let $n \ge 1$, let $\mathbb{B} = \{0, 1\}$ and let $f : \mathbb{B}^n \to \mathbb{B}^n$ be a Boolean network with the [most permissive (MP) semantics](most-permissive-semantics-and-completeness-for-refinements.md): its configurations are the elements of $\{0, \nearrow, \searrow, 1\}^n$, $\gamma(x)$ is the set of admissible Boolean interpretations of a configuration $x$, and a trajectory has zero or more transitions, each of which changes one component.

$f$ is **locally monotonic** if each $f_i$ is monotone in each of its arguments (no regulator acts both as activator and inhibitor of the same target). In the statements on complexity each $f_i$ is given by a propositional formula or a Boolean circuit, so that its value at a point of $\mathbb{B}^n$ is computed in linear time in the size of the input. For locally monotonic $f$ the input also says for each argument of each $f_i$ whether it is an activator ($f_i$ is nondecreasing in it) or an inhibitor ($f_i$ is nonincreasing in it).

A **trap space** of $f$ is a subcube $h \subseteq \mathbb{B}^n$ (some coordinates fixed, others free; so $h$ is not empty) closed under $f$, i.e. $f(z) \in h$ for all $z \in h$; it is **minimal** if it contains no other trap space. An **attractor** of the MP network is a minimal non-empty set of MP configurations closed under the transition relation.

**Statements.**

1. *Transition test.* Let $x$ be an MP configuration. Deciding whether the rules let component $i$ turn from $0$ or $\searrow$ to $\nearrow$ ($f_i(z) = 1$ for some $z \in \gamma(x)$), or from $1$ or $\nearrow$ to $\searrow$ ($f_i(z) = 0$ for some $z \in \gamma(x)$), is NP-complete in general (it is SAT), and takes linear time if $f$ is locally monotonic: for $f_i(z) = 1$ set dynamic activators to $1$ and dynamic inhibitors to $0$, and conversely for $f_i(z) = 0$. The moves from $\nearrow$ to $1$ and from $\searrow$ to $0$ are always enabled.
2. *Short witnesses.* If an MP trajectory exists between two MP configurations, one exists that visits at most $3n$ configurations, the first one included, and so has at most $3n - 1$ transitions. It is organized in three phases: Boolean states to dynamic states, switches between $\nearrow$ and $\searrow$, dynamic states to Boolean states, each component moving at most once per phase.
3. *Reachability.* Reachability between two Boolean configurations is decidable in polynomial time for locally monotonic $f$, and is in $\mathrm{P}^{\mathrm{NP}}$ in general. The algorithm explores at most quadratically many transitions, and $O(n)$ when the target lies in an attractor. For synchronous and asynchronous Boolean networks reachability is PSPACE-complete.
4. *Attractors.* The attractors of the MP network correspond one to one to the minimal trap spaces of $f$: the attractor of a minimal trap space $h$ is the set of all MP configurations $x$ with $\gamma(x) \subseteq h$, and its Boolean configurations are the elements of $h$. Deciding whether a configuration belongs to an attractor is in coNP for locally monotonic $f$ and in $\mathrm{coNP}^{\mathrm{coNP}}$ in general, versus PSPACE-complete for synchronous and asynchronous semantics. Deciding, for given configurations $x$ and $y$, whether $x$ belongs to an attractor and is reachable from $y$ has the same complexity as the attractor problem. Some attractor is reachable from every configuration, so the existential version is trivial.

## Remarks

The source's claims beyond the statement above. Minimal trap spaces can be enumerated with SAT or answer-set solvers, and in published models of bladder tumorigenesis and T-cell differentiation they matched the asynchronous attractors; reachable attractors of random scale-free networks with $10^5$ components were computed in under a minute.

## Proof sketch

**Item 1.** With $f_i$ a formula and all its arguments dynamic the question is the satisfiability of $f_i$ or of its negation, and a suitable $z$ is a certificate that is checked by one evaluation. In a locally monotonic network the extreme interpretation (all dynamic activators on, all dynamic inhibitors off) maximizes $f_i$ over $\gamma(x)$, and the opposite one minimizes it, so one evaluation decides the existence question.

**Item 2.** Let a trajectory lead from $x$ to $y$, and let $D$ be the set of the components that change on it. First turn the components of $D$ that are Boolean in $x$ to dynamic states, in the order of their first change on the trajectory: each of these moves is enabled, since at that moment every interpretation that was admissible on the trajectory still is. Now all components of $D$ are dynamic and the others have kept their state, so each interpretation that was admissible anywhere on the trajectory is admissible. Hence each component of $D$ can be switched, where necessary, to $\nearrow$ if $y_i \in \{1, \nearrow\}$ and to $\searrow$ if $y_i \in \{0, \searrow\}$: if it does not have this dynamic state already, it took it on the trajectory. Last, the components with $y_i$ Boolean settle. Only a component with $x_i = y_i \in \mathbb{B}$ moves three times. If $x \ne y$, some component has $x_i \ne y_i$ and moves at most twice, which gives at most $3n - 1$ transitions; if $x = y$, no transition is needed.

**Item 3.** Let $x, y \in \mathbb{B}^n$. Keep a set $L$ of components that may not leave their Boolean state, at first empty. From $x$ turn components outside $L$ to dynamic states as long as possible; let $W$ be the set of those that turn. This set does not depend on the order, since a turn only adds interpretations.

- If $x_i \ne y_i$ for some $i \notin W$, then $y$ is not reachable.
- Otherwise look for components $i \in W$ with $x_i = y_i$ that cannot be switched back, that is, with $f_i(z) \ne y_i$ for every admissible $z$. If there are any, no trajectory from $x$ to $y$ moves them: such a trajectory does not move $L$, so it admits only interpretations that are admissible now, and it would have to switch the component back. Add them to $L$ and restart. This happens at most $n$ times.
- If there are none, switch every $i \in W$ with $x_i = y_i$ back to the dynamic state that leads to $y_i$, and let all components of $W$ settle: $y$ is reached.

One run has at most $n$ transitions of the first phase, and the last run at most $2n$ more. The number of tests is polynomial in $n$, and each takes linear time for locally monotonic $f$ and one call of a SAT oracle in general.

With $L$ empty the components outside $W$ satisfy $f_i(z) = x_i$ for every admissible $z$, so the set of admissible interpretations at the end of the first run is a trap space $H(x)$, and it is the smallest one that contains $x$. Indeed, let $h'$ be a trap space that contains $x$. As long as all admissible interpretations lie in $h'$, a component $i$ that turns has $f_i(z) \ne x_i$ for some $z \in h'$, so coordinate $i$ is free in $h'$, and the interpretations stay in $h'$. Let $y$ lie in a minimal trap space $h$. If $y \notin H(x)$, then $y$ is not reachable. If $y \in H(x)$, then $h \subseteq H(x)$, since the intersection of the two is a trap space. For a coordinate $i$ that is fixed in $h$, $f_i = y_i$ on $h$. For one that is free in $h$, $f_i$ takes both values on $h$, since otherwise fixing it at the only value would give a smaller trap space. So every component of $W$ can be switched as needed, there is no restart, and $O(n)$ transitions suffice.

**Item 4.** Let $h$ be a minimal trap space and $C$ the set of the MP configurations $x$ with $\gamma(x) \subseteq h$. No transition leaves $C$, because a coordinate that is fixed in $h$ cannot change. From each element of $C$ a Boolean one is reached by settling moves. From a Boolean $x \in h$ one has $H(x) = h$, so all free coordinates of $h$ become dynamic together, each can then be given any of its four states, and all of $C$ is reached. So $C$ is an attractor. Conversely, every attractor contains a Boolean configuration $x$, the trap space $H(x)$ contains a minimal trap space $h$, and the elements of $h$ are reachable from $x$ by item 3, so the attractor is the one of $h$. The same argument shows that an attractor is reachable from every configuration.

For membership let $H(x)$, for any MP configuration $x$, be the smallest trap space that contains $\gamma(x)$; to compute it, start from $\gamma(x)$, keep every dynamic coordinate free, and free a fixed coordinate $i$ as long as $f_i(z) \ne x_i$ for some $z$ in the current subcube. Then $x$ belongs to an attractor if and only if $H(x)$ is minimal, that is, if $H(z) = H(x)$ for every $z \in H(x)$. If $\gamma(x) \subseteq h$ with $h$ minimal, then $H(x) \subseteq h$, so $H(x) = h$; a trap space smaller than $H(x)$ contains a $z$ with $H(z) \ne H(x)$. A point $z \in H(x)$ with $H(z) \ne H(x)$ is a certificate for the opposite. It is checked in polynomial time for locally monotonic $f$, and with a SAT oracle in general. If $x$ belongs to an attractor, then $x$ is reachable from $y$ if and only if $H(x) \subseteq H(y)$, by the argument at the end of item 3; so the problem on two configurations adds only this test, and for $y = x$ it is the membership problem itself.

## Depends on

- [Most permissive semantics of Boolean networks and completeness for refinements](most-permissive-semantics-and-completeness-for-refinements.md)

## Proof depends on

None.

## Sources

- L. Paulevé, J. Kolčák, T. Chatain, S. Haar, "Reconciling qualitative, abstract, and scalable modeling of biological networks", Nature Communications 11 (2020), 4256, Results ("Simpler computational complexity") and Supplementary Notes 1–2 (Theorems 3–4), <https://doi.org/10.1038/s41467-020-18112-5> (PMC7450094).
- H. Klarner, A. Bockmayr, H. Siebert, "Computing maximal and minimal trap spaces of Boolean networks", Natural Computing 14 (2015), 535–544, <https://doi.org/10.1007/s11047-015-9520-7>.
- Derived here: the description of the attractors by MP configurations in item 4, and the proof sketch.
