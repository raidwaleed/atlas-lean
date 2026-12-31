# Safety of a stateful network

Fix a [stateful network](stateful-network.md) and one of the four semantics: ordered or unordered, reverting or not. In the *initial configuration* every middlebox $m$ is in its initial state $\sigma_I(m)$ and every channel is empty. An *error configuration* is a [configuration](stateful-network-configuration.md) in which at least one middlebox is in its error state.

The network is *safe* under the semantics if no finite sequence of [steps](stateful-network-steps.md) of that semantics leads from the initial configuration to an error configuration. The empty sequence counts, so a network with a middlebox whose initial state is its error state is not safe.

The *safety verification problem* for a semantics asks, given a network, whether it is safe. As an input to an algorithm, a network is given by its finite sets and the transition tables of its middleboxes.

## Sources

- Kalev Alpernas, Roman Manevich, Aurojit Panda, Mooly Sagiv, Scott Shenker, Sharon Shoham and Yaron Velner, "Abstract Interpretation of Stateful Networks", in *Static Analysis (SAS 2018)*, Lecture Notes in Computer Science 11002, Springer, 2018, pp. 86–106, <https://doi.org/10.1007/978-3-319-99725-4_8>; arXiv:1708.05904v3, <https://arxiv.org/abs/1708.05904v3>: Section 3 ("Network Semantics": the safety verification problem) and Section 3.3 (unordered and reverting semantics), in the numbering of the arXiv version.
