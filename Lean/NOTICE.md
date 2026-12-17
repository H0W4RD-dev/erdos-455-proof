# Sources and changes

This directory contains a formal proof of [Erdős problem 455](https://www.erdosproblems.com/455). It is independent of the maintainers of the problem, the libraries and the verifier. The executable proof of the implication specific to this question is in `Core455.lean`. Its analytic inputs are proved in the other Lean sources listed below. The printed source map `upstream.tsv` gives a local file and line for each regrouped upstream module. Original author notices in the adapted code have been retained.

## Analytic library

- [OpenAI, math](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean), commit `231fff3d84657fd4e36282e32c099d048bbe6b68`. See [the formalization scope](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/docs/003.md) and [the final theorem](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/NumberTheory/DirichletL/Nonvanishing.lean). License in `licenses/openai-math.txt`.
- [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/c39a751132c88b6e8080b74c74023fd95b3d8be0), commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`. License in `licenses/PrimeNumberTheoremAnd.txt`.
- [Adam Benenson, rellich-kondrachov](https://github.com/abenenson/rellich-kondrachov/tree/70f85d4c1bf99c6e7d61e8be4daa6f3664d08d23), commit `70f85d4c1bf99c6e7d61e8be4daa6f3664d08d23`. License in `licenses/rellich-kondrachov.txt`.

The external inputs follow the dependency pins of the OpenAI project. We traversed the imports of the Dirichlet nonvanishing theorem and collected sources in dependency order. We replaced individual Mathlib imports by `import Mathlib`, removed the other internal imports and grouped sources with explicit section boundaries and file markers. This reduces the number of Lean starts on a desktop. In `DirProof000.lean` and in the separate Chebyshev lemma in `DirProof003.lean`, we selected the parts of PrimeNumberTheoremAnd used here. We removed blueprint markup and unused material, including two incomplete lemmas and their unused corollary. The blueprint tool is unnecessary. In `DirProof001.lean` we used the [OpenAI compatibility patch for Lean 4.34.1](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/patches/rellich-kondrachov-lean4341.patch).

The files `DirProof002.lean` through `DirProof047.lean` contain the OpenAI argument. Grouping changes the parser and simplifier environment. The adaptations include separating adjacent tokens, qualifying ambiguous names, specifying coercions or the scalar field, and making some simplifier and cast steps explicit. In `DirProof043.lean` we increased the local heartbeat budget to 800000 for four expensive declarations. The final `OAI/NumberTheory/DirichletL/Nonvanishing.lean` retains the upstream theorem statements and proofs with the imports regrouped. All the regrouped modules are rebuilt from the included source. The repository supplies no compiled objects.

## Problem and libraries

The problem is [Erdős 455](https://www.erdosproblems.com/455). Compare the
[Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/7d1a8c9912747679d0093f6d1216420c33ee5ffa/FormalConjectures/ErdosProblems/455.lean).
The proof imports Mathlib and the source files in this directory. It does
not load an external declaration of the conjecture.

The [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612)
and its dependencies are recorded in `lake-manifest.json`.
