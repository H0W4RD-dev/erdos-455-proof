# Checking the proof of Erdős 455

## The statements

[Theorem455.lean](Theorem455.lean#L12-L17) proves `Bounty.target`. Its left side is `True`, the affirmative answer in the [original problem](https://www.erdosproblems.com/455). The right side is the proposition in the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/7d1a8c9912747679d0093f6d1216420c33ee5ffa/FormalConjectures/ErdosProblems/455.lean#L26-L32).

```lean
theorem target :
    True ↔
    ∀ (q : ℕ → ℕ), StrictMono q →
      (∀ n, Nat.Prime (q n) ∧ q (n+2) - q (n+1) ≥ q (n+1) - q n) →
      Filter.Tendsto (fun n => (q n : ℝ) / (n:ℝ)^2) Filter.atTop Filter.atTop :=
  Symbol.conclusion inputs
```

Strict increase makes subtraction in the natural numbers agree with the ordinary positive gaps. Equal successive gaps are allowed. The index starts at zero, and the single value at zero does not affect the limit. Both filters are at positive infinity and division is real.

[SharpResult.lean](SharpResult.lean#L13-L23) proves `Bounty.uniform_sixteenth`, Theorem 1 of the [paper](../Erdos455.pdf). For every sufficiently large natural number $N$, the hypotheses on $q$ are confined to the first $N+1$ terms. The threshold is uniform in $q$. The same file derives the limit from this bound in `Bounty.via_sixteenth`.

## Compile

Install [elan](https://github.com/leanprover/elan) and Git. From a fresh checkout at the repository root, run

```sh
cd Lean
lake exe cache get
lake build
lake env lean Audit455.lean
lake env lean AuditSharp.lean
lake env lean Trace455.lean
lake env lean TraceSharp.lean
```

The project pins Lean 4.34.1 and [Mathlib d13f23b7](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). The [manifest](lake-manifest.json) fixes all nine external packages. The default Lake target covers all 65 proof modules. No proof module imports the audit scripts or a declaration of the conjecture. The bundled analytic library is substantial, so allow time for compilation. Its sources and the changes made to them are described in [NOTICE.md](NOTICE.md).

## Verification record

The following records come from the authors' local Lean 4.34.1 builds. The [build table](checks/build.tsv) lists each file, elapsed time, source SHA-256 and compiler-output SHA-256. The source hashes of all 65 proof modules and four diagnostics, together with all four diagnostic outputs, were rechecked against those records when this edition was assembled. The earlier builds used Lean's command-line compiler with `autoImplicit=false` and a 65,536 KiB thread stack. The Lake configuration groups the same proof sources for reproduction.

| Result | Statement and axioms | Dependency audit | Reachable declarations |
|---|---|---|---:|
| Limit | [Audit455](checks/Audit455.txt) | [Trace455](checks/Trace455.txt) | 127,373 |
| Finite bound | [AuditSharp](checks/AuditSharp.txt) | [TraceSharp](checks/TraceSharp.txt) | 127,490 |

Both dependency audits found precisely `propext`, `Classical.choice` and `Quot.sound`. The two trace scripts walk the declarations reachable from the proofs and reject unexpected axioms, missing or unsafe declarations, and use of the source conjecture. A successful local check does not replace independent mathematical review.

## Proof map

1. [Core455.lean](Core455.lean) develops the entropy inequalities, counting estimates, determinant bounds, graph sieve and character argument. [The last reduction](Core455.lean#L8634-L8636) isolates the analytic inputs.
2. [Theorem455.lean](Theorem455.lean#L6-L17) supplies all four analytic inputs and closes the limit theorem. The nonvanishing result is proved in [Nonvanishing.lean](OAI/NumberTheory/DirichletL/Nonvanishing.lean) using the regrouped analytic library. The [module index](upstream.tsv) identifies the sources.
3. [Sixteenth.lean](Sixteenth.lean#L167-L177) combines the quantitative estimates and proves the implication to the limit. [SharpResult.lean](SharpResult.lean) supplies the inputs and exposes the finite theorem without auxiliary hypotheses.
