# Superquadratic growth of sequences of primes with nondecreasing gaps

**Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer**

[Paper (PDF)](Erdos455.pdf) · [LaTeX source](Erdos455.tex) · [Formal proof](Lean/Theorem455.lean#L12-L17) · [Verification instructions](Lean/README.md)

## Result

[Erdős problem 455](https://www.erdosproblems.com/455) asks whether every strictly increasing sequence of primes with nondecreasing gaps grows faster than a quadratic. We give an affirmative answer. Theorem 1 on page 1 proves the following uniform estimate for finite sequences.

There is an absolute $N_0$ such that if $N\geq N_0$ and $q_0<\cdots<q_N$ are primes with $q_{i+2}-q_{i+1}\geq q_{i+1}-q_i$ for every $0\leq i\leq N-2$, then

$$q_N>N^2(\log\log N)^{1/16}.$$

Applying the bound to each sufficiently long initial segment of an infinite sequence gives $q_n/n^2\to+\infty$. Consecutive gaps may be equal.

## Reading the proof

The second differences are nonnegative integers. If the final term is too small, their mean on an interior interval is small, which bounds their entropy from above. But short strings of second differences also rule out possible residues of a prime and its next gap. Their information content gives a conflicting lower bound.

Sections 1 and 2 reduce the problem to a count of exceptional residue pairs. Section 3 samples affine lines at two scales. Sections 4 and 5 prove the required distribution estimates by a sieve for quadratic graphs and a determinant argument. The proof closes on page 13. References and acknowledgments appear on page 14.

The [finite bound](Lean/SharpResult.lean#L13-L20) and the [limit](Lean/Theorem455.lean#L12-L17) are both formalized. The proof uses Lean 4.34.1 and Mathlib with dependencies pinned in the project. See the [recorded checks](Lean/README.md#verification-record) for the statements, dependency audits and build records.

## Attribution

The mathematical paper is joint work of Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer. [Will Howe](https://github.com/H0W4RD-dev) initiated and directed the project and the Lean formalization. OpenAI Codex was used extensively to develop the argument, check the estimates, prepare the manuscript and implement the formal proof. The text was primarily AI-generated. A human has checked and understood part of the mathematical argument. The submission makes no claim of completed independent review.

The authors drew on preliminary work they shared on problem 455. The manuscript cites the entropy method for bounded-step walks on Gaussian primes and the analytic estimates used here. The [source credits](Lean/NOTICE.md) identify the inherited formalizations, their authors' notices, the revisions used and our modifications.

The manuscript and its LaTeX source are available under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). This license applies to the paper. See [Lean/licenses](Lean/licenses) for the licenses of third-party code.
