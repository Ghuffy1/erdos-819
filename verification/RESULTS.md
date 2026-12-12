# Verification record · 12 December 2026

**Local verdict.** The exact asymptotic for Erdős 819, JSP-000675, passed both builds. The theorem is unconditional. No public submission, award decision or priority claim was made.

| Item | Result |
| --- | --- |
| Theorem | Truncated.erdos_819 in TruncatedSums.lean |
| Compiler | Lean 4.19.0 for Windows x86-64, 6caaee842e9495688c1567e78c0e68dbb96942aa |
| Mathlib | c44e0c8ee63ca166450922a373c7409c5d26b00b |
| Discovery Lab | 485d1caace261acf19ab143928c54c26f7fd44c0, 41 modules supplying the proof of E819.seed |
| Main proof | 45 source modules in the import closure, 4 local and 41 third-party |
| Additional implication | Interval.lean was subsequently checked as a separate module in the final Lake build |
| Axioms reported | propext, Classical.choice, Quot.sound |
| Transitive diagnostic | 25,633 declarations visited, 48 in namespace Truncated, with decoding, loss monotonicity, and the finite theorem present |
| Excluded endpoints | E819.limit_f, E819.all_scales, E819.from_seed, E819.readout and E819.upper absent from the main dependency traversal |
| Admission checks | No admitted term, new axiom declaration, native decision procedure or placeholder in any proof file |
| Build diagnostics | 14 linter warnings in unchanged third-party modules in the final Lake transcript. No warnings from the new proof modules and no errors. |
| Identity | All 48 source and check files, toolchain pin, Lake configuration and manifest matched the copies used by the final build byte for byte. |

The direct build reconstructed all 45 main proof modules before the separate interval implication was added. The final Lake build used the pinned local package copies with a path override, reusing checked dependencies and building the additional module. Both runs used precompiled upstream toolchain and mathematical library files. The first run used a fresh project object directory. Each of the 41 finite-input objects matched the [upstream inventory](https://github.com/yukari-C-byte/erdos-problem-819/blob/485d1caace261acf19ab143928c54c26f7fd44c0/evidence/objects.tsv).

Theorems are checked by the compiler. Inspect.lean is an additional traversal of constants in types, values, and recursor rules, independent of the reported axiom lists. The principal claim is the theorem itself. An input-dependent implication for the longer proof is kept in Interval.lean and cannot supply the main result. The Jacobi-sum construction has received a mathematical review only.

Verification is local. The [official FAQ](https://www.hejustinsun.com/prize/faq) also requires the committee to assess authorship, statement fidelity, reproducibility and public priority. The local revision can be identified with `git rev-parse HEAD`. A local timestamp alone does not establish priority.
