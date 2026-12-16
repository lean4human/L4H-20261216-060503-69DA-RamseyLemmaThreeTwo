# Finding scattered vertices under a tournament weight cap

## Original statement

If a tournament weighting has maximum weight at most $1/(12h)$ for a positive integer $h$, its support contains $h$ vertices forming a scattered set at scale $12h$ as in Definition 3.1.

## Source or original work

Ai, Shi and Yuster state the result and give its context in the cited edition.

## Definitions and assumptions

Vertex sets are finite, and weights and capacities are real-valued. The ordered tournament, capacity, and candidate conditions are those stated at the cited locator.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Subdivided acyclic digraphs have linear oriented Ramsey numbers

https://arxiv.org/pdf/2612.22807v1

File SHA-256: 484dcde89600e6d0ef464a5fce612385cf99e00fb916ecfb420e864c913d3c17

Section 3, Lemma 3.2

Let $h$ be a positive integer and let $L=12h$. Let $p$ be a weighting of $T$ such that $p(z)\leq 1/L$ for every $z\in V$. Then $\operatorname{supp}(p)$ contains a $(p,L)$-scattered set of size $h$.
