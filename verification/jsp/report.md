# Erdős 819 · JSP-000675 · Proof verification

**Verification passed.** The unconditional theorem at `6f96d3046bfd1a40bde9b8958a702502212a2aa1` gives a sharp asymptotic for the exact maximum in Erdős 819. A second expression counts each eligible sum by existence of a representation. Its equality to the submitted expression was checked for all N. This is a local self-check using the [prize verification guidance](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/skills/lean-verify/SKILL.md), dated 12 December 2026.

| Question | Judgment | Decisive evidence |
| --- | --- | --- |
| Does the statement address the specified problem? | Yes | Same interval, cardinality, operation and maximum. See R1–R5 and [the comparison proof](TruncatedSums/AuditBridge.lean). |
| Did the specified commit pass? | Yes | [Clean source run](pristine/commands.jsonl), [target checks](first/checks/result.json) and [kernel replay](kernel/replay.log) succeeded. |
| Does the result fully solve the original problem? | Yes | The two-sided estimate gives ratio 1 to the real function N/2 for all N tending to infinity. The lower bound has no unproved premise. |
| Does it meet the guidance's Lean completeness criteria? | Meets | All cases covered. The main theorem uses only the three standard axioms listed below. |

## Version and scope

The checked local repository was `erdos-819`, root `/project`, branch `main`. Both the revision and the tip at check time were `6f96d3046bfd1a40bde9b8958a702502212a2aa1`. Branch ancestry passed. The later commit adding this evidence directory is outside the selected proof. The same Git object was checked in a second fresh clone at `/pristine`. See the [recorded HEAD](pristine/head.log). Target checks completed 2026-12-12 17:53 UTC. The [manifest](targets.json) has SHA-256 `1398f624323f64419d18bb99141ee7fd74c1b2cb223f06f7b9919f238b7a6594`.

The [catalog snapshot](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/catalog-0601-0700.md#JSP-000675) is the upstream main branch consulted on 12 December 2026. There was no hosted contribution PR at verification. PR URL, remote head and PR change detection are inapplicable. The later local catalog draft is outside the proof check. The links below are relative to the evidence checkout. The proof files they name are unchanged from the selected commit.

## Statement correspondence

In the notation of [Erdős problem 819](https://www.erdosproblems.com/819), set $[N]=\{1,\ldots,N\}$. Estimate

$$
f(N)=\max_{A\subseteq[N],\ |A|=\lfloor\sqrt N\rfloor}\#((A+A)\cap[N]).
$$

The solution is $f(N)\sim N/2$. See [Erdős and Freud, p. 204](https://doi.org/10.1016/0022-314X(91)90083-N), [Theorem 1.1 and Sections 2–3](../../paper/Sumsets.pdf#page=1) in the 12 December 2026 manuscript and the [statement map](../../STATEMENT.md). The [comparison statement](https://github.com/google-deepmind/formal-conjectures/blob/9bc65daced6ad17f08f3fada894af359ce75c38b/FormalConjectures/ErdosProblems/819.lean#L73-L82) asks for the asymptotic function. This proposed target specifies it explicitly and requires maintainer review.

[TruncatedSums.lean, lines 80–84](../../TruncatedSums.lean#L80-L84) expands the two definitions at [Deficit.lean, lines 13–14](../../Deficit.lean#L13-L14). The fully qualified target is `Truncated.erdos_819`.

```lean
theorem erdos_819 :
    (fun N : ℕ =>
      (((Finset.powersetCard (Nat.sqrt N) (Finset.Icc 1 N)).sup
        (fun A => ((A+A) ∩ Finset.Icc 1 N).card) : ℕ) : ℝ))
        ~[atTop] (fun N => (N:ℝ)/2) := optimal
```

| Requirement | Mathematical reading and verification |
| --- | --- |
| R1 · Range | `atTop` on the naturals treats all sufficiently large positive integers. The value at zero is harmless. No progression, prime-power or other restriction on N remains. |
| R2 · Inputs | `Icc 1 N` is inclusive. `powersetCard` requires exactly `Nat.sqrt N` distinct entries. For N = 0 the empty set is feasible, and for every N the square root is at most N. |
| R3 · Output | `Review819.count` filters the interval by the existence of two elements whose sum is the target. The witnesses may coincide. Extensionality and `Finset.mem_add` prove `Review819.scores`, giving one count per value. |
| R4 · Extremum | [Truncated.attained](../../Deficit.lean#L18-L27) supplies a feasible attaining set and domination over every competitor, for every N. `Review819.agrees` proves equality of maxima. |
| R5 · Estimate | `Review819.intended` transports the theorem to the existential definition. `Truncated.limit_half` checks convergence of f(N)/N to 1/2. The casts precede division, and N is eventually nonzero. |

The proof uses [Discovery Lab's finite theorem](../../vendor/DiscoveryLab/Seed819.lean) through `Truncated.cyclic_input`. [Decoding](../../Progressions.lean) identifies different rows and uses coprime strides to recover both indices. [Bounds](../../Bounds.lean) covers all sufficiently large widths. [Cardinality adjustment](../../Deficit.lean) controls the loss at the required size. Choosing the positive parameter at most ε/132 gives the lower bound. Counting unordered pairs with repetition yields the matching upper bound. See [optimal and the convergence argument](../../TruncatedSums.lean#L24-L84).

The imported finite result has its proof in the tree. The [dependency traversal](first/inspect.log) found it, the decoding and the loss argument among 25,633 declarations, 48 in the project namespace. It rules out the earlier limit theorem and the auxiliary conditional shortcut. The [interval implication](../../Interval.lean) is separate. The analytic construction in Theorem 1.2 is outside this formal claim. No additional Erdős problem is submitted.

## Execution and trust

| Item | Observed evidence |
| --- | --- |
| Isolation | Ubuntu 24.04.5 LTS userland on x86-64 WSL2 Linux 6.18.58.1. A chroot in separate mount, network, PID, IPC and UTS namespaces had no external network or host home. Read-only system bindings, fresh home, cleared environment, UID 64052, no new privileges. Each invocation had a 1,400-second timeout, 512-process cap, 1,100 CPU seconds per process, 2 GiB file limit and three Lean threads. This used a local filesystem environment without a container image. |
| Toolchain | [Linux release](https://github.com/leanprover/lean4/releases/tag/v4.19.0), standalone `/lean/bin`, Lean 4.19.0 at `6caaee842e9495688c1567e78c0e68dbb96942aa`, Lake 5.0.0-6caaee8. No Elan shim. [Observed archive digest](lean.sha256), [version](first/version.log), [toolchain](../../lean-toolchain). |
| Dependencies | [Manifest](../../lake-manifest.json) SHA-256 `a35730a96c16dcb2874f2adb6bcbb4df06141d87a10371ef0ce8ac5a9292da1b`. Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. All nine package Git revisions matched [before](first/dependencies-before.json) and [after](first/dependencies-after.json), without tracked changes. Standard external Mathlib cache products and pinned packages were prepared locally before isolation. No project build products were reused. |
| Build with comparison file present | `lake build` from `/project`, exit 0 in 113.74 s. All 68 submitted digests matched. [Build log](first/build.log) and [commands](first/commands.jsonl). The sole additional source was the untracked comparison module. No submitted module imports it. |
| Pristine build | `lake build` from `/pristine`, exit 0 in 108.17 s. No comparison module or other untracked files before or after. [Commands and timings](pristine/commands.jsonl) and [build](pristine/build.log). Explicit module build and fresh direct file, Check and Inspect checks all exited 0. |
| Diagnostics | 14 linter warnings in the included Discovery Lab sources concern unused variables and tactic style. They do not indicate missing proofs. [Check](first/check.log), [Inspect](first/inspect.log) and [extra definitions](details/extra.log) passed. |
| Automated targets | Official [audit.py](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/skills/lean-verify/scripts/audit.py), SHA-256 `5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`. Preflight, preparation and run exited 0. [Result](first/checks/result.json) records 3 of 3 targets, stable inputs and `standard_axioms_only`. Its semantic field is `not_determined` by design. The coverage analysis above is separate. |
| Replay | [Harness](Replay.lean) and [log](kernel/replay.log). Lean 4.19.0 `Environment.replay` started with only external imports. It found 1,723 constants across 46 project modules and the audit module. The replayer omits 638 unsafe or partial entries. [Inspect](../../Inspect.lean) rejects any such dependency reachable from the main theorem. All seven named theorems reappeared with matching types. Exit 0 in 17.31 s. |

Every target was built with `lake build +Module`, re-elaborated by `lake env lean` on its source, and examined by a generated file with `#check`, `#print` and `#print axioms`. All nine commands exited 0. The [main](first/checks/0000-2.log), [attainment](first/checks/0001-2.log) and [comparison](first/checks/0002-2.log) records respectively give

```text
'Truncated.erdos_819' depends on axioms: [propext, Classical.choice, Quot.sound]
'Truncated.attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review819.intended' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No placeholder, custom assumption or native-computation axiom occurs. No proof patch was used. The verification trusts Lean's kernel, the distribution and the upstream dependency artifacts. The replay uses the same kernel. The independently phrased counting test runs in Lean. No independent external checker or comparator run is claimed, as a compatible external toolchain was not established for this pin. Author identity, priority, maintainer acceptance and payment fall outside the verdict.

## Reproduction

Start with [the clean checkout instructions](../../REPRODUCE.md) and the proof revision above. Preserve the contents of this evidence directory outside that checkout. [DIGESTS](DIGESTS) covers the evidence itself. Use `sha256sum -c DIGESTS` from this directory. The original [SHA256SUMS](../../SHA256SUMS) covers the selected proof tree exclusive of that checksum file.

For the comparison and replay, work from the checked-out project root with the pinned packages available. Set `E` to the absolute path of this evidence directory. Use a disposable copy for the following extra checks.

```sh
mkdir -p TruncatedSums
cp "$E/TruncatedSums/AuditBridge.lean" TruncatedSums/AuditBridge.lean
lake build +TruncatedSums.AuditBridge
lake env lean TruncatedSums/AuditBridge.lean
lake env lean "$E/first/checks/Audit0000.lean"
lake env lean "$E/first/checks/Audit0001.lean"
lake env lean "$E/first/checks/Audit0002.lean"
lake env lean -j1 -s 65536 "$E/Extra.lean"
lake env lean -j1 -s 65536 --run "$E/Replay.lean"
```

For exact automation in a fresh isolated environment, use `/project` for the clean checkout, `/lean` for the matching compiler distribution and `/audit` for the audit inputs alone. Place the comparison file as above. Copy `targets.json`, `Extra.lean`, `Replay.lean`, `inside.py` and the pinned official `audit.py` into `/audit`. Prepare external packages before disconnecting the network. The output directories must be absent. The [runner](inside.py) invokes the actual commands recorded in [first](first/commands.jsonl), [kernel](kernel/commands.jsonl) and [details](details/commands.jsonl). For the second clone, put only the original submission and prepared dependencies in `/pristine` and copy [pristine.py](pristine.py) to `/audit`.

```sh
python3 /audit/inside.py first full
python3 /audit/inside.py kernel replay
python3 /audit/inside.py details extra
python3 /audit/pristine.py pristine verify
```

Inspect the [target result](first/checks/result.json) and individual exit codes even when the runner exits successfully. Empty source logs denote silent checks. The two project directories and /audit in these records are paths inside the disposable environment.

The packaged copies of Extra.lean, Replay.lean and inside.py omit one final empty line each. Appending a line feed restores the executed bytes. The comparison source, generated checks and logs retain their checked bytes.
