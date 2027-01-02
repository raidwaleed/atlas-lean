# Querying a hierarchical navigable small-world index

An HNSW index supplies nested proximity graphs on database IDs: level zero contains all IDs and each higher level contains a subset of the preceding level. For a query, start at the designated entry point on the highest level. On each upper level, run a one-candidate search, following improving neighbors until there is no closer neighbor to expand, and descend from the best ID found.

On level zero use a search width $e_f\ge k$ rather than one. Keep a queue of discovered, unexpanded candidates ordered by distance and a bounded collection of the best $e_f$ discovered IDs. Expand the nearest candidate: mark each of its neighbors not yet visited as visited, and add that neighbor to both the queue and the retained collection exactly when fewer than $e_f$ IDs are retained or it is strictly closer to the query than the farthest retained ID; whenever more than $e_f$ IDs are then retained, drop the farthest. Stop once the queue is empty or the nearest candidate is strictly farther than the worst retained ID in a full set. Return the best $k$ retained IDs when at least $k$ were discovered (otherwise all of them). Use the database index to break ties only when choosing the nearest or farthest ID and ordering the output. Admission and stopping compare distances alone. The width bounds the retained set, **not** the number of distance evaluations; it is not a worst-case approximation factor.

## Depends on

- [Exact top-k neighbors in embedding space](top-k-neighbors-in-embedding-space.md)

## Background

- [Recall at k for approximate neighbor search](recall-at-k-for-approximate-search.md)
- [Locality-sensitive hashing index with L tables and a stopping rule](../../randomized-algorithms/sketching-streaming-and-similarity-hashing/approximate-near-neighbor-search/lsh-index.md)

## Sources

- Malkov and Yashunin, [*Efficient and robust approximate nearest neighbor search using Hierarchical Navigable Small World graphs*](https://arxiv.org/abs/1603.09320), algorithms 2 and 5 (search on one layer and $k$-NN query; locators from the arXiv copy read); journal version in IEEE Transactions on Pattern Analysis and Machine Intelligence 42(4):824–836 (2020), [doi:10.1109/TPAMI.2018.2889473](https://doi.org/10.1109/TPAMI.2018.2889473).
