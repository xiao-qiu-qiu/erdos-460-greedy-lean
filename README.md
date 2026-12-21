# Oscillation and optimality gaps in the greedy coprimality problem of Erdős

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Dependencies](https://img.shields.io/badge/Dependencies-Mathlib-informational.svg)](lean/dependencies.json)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](lean/Audit.log)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

[中文说明](README_zh.md) · [English paper](paper/greedy.pdf) · [Chinese paper](paper/greedy_zh.pdf) · [Verification guide](verify/AGENT_VERIFY_GUIDE.md) · [Project index](https://github.com/xiao-qiu-qiu/lean4-open-problems)

For a fixed endpoint $n$, scan the distances $1\le d<n$ in increasing order. Keep a distance if its source $n-d$ is coprime to every previously retained source. The two conventions start with $n$ itself or with the empty set. Positive distances carry weight $1/d$.

**Part (ii) has a negative answer under both conventions.** Let $G_\pm(n)$ be the weight of the retained distances for which some prime $p\le d$ divides $n-d$. Write $L(n)$ for the complementary sum. At arbitrarily large common endpoints, $G_+$ and $G_-$ are simultaneously as small as desired while $L$ is as large as desired. At other arbitrarily large common endpoints, both $G$ sums exceed any prescribed bound. [Problem 460](https://www.erdosproblems.com/460)

## Two public theorems

- **Oscillation.** The complementary sum is the same for both scans. The total sums at adjacent endpoints differ by at most $1/2$ in the stated direction. Their divergence statements are equivalent, and part (iii) implies part (i). The proof can put the common troughs in the class $n\equiv-1\pmod{D!}$ for any prescribed $D$. [Main statement](lean/src/GreedyPublic.lean) · [Congruence refinement](lean/src/GreedyPublicTroughs.lean)
- **Sharp greedy loss.** For a prefix $3\le y<n$ set $H_r(y)=\sum_{p+r\le y}1/(p+r)$ over primes. The maximum improvement over the greedy choice, allowing $n$ to vary, is $\max(0,H_r(y)-1/r)$ with $r=1$ for the scan seeded at zero and $r=2$ for the other. These bounds first become positive at $y=14$ and $7$. When positive, equality for a given $n$ is possible exactly when every prime in the sum divides $n-r$. The two full-interval losses can be arbitrarily large at the same endpoint. [Statement and proof](lean/src/GreedyPublic.lean)

Parts (i) and (iii), including pointwise divergence of the unseeded total, remain open in this development.

## Sources and prior work

The scan definitions retain the copyright and modification notice from the pinned Formal Conjectures source. The paper discusses the indexing in the original literature and uses the explicit finite scan in that source. [Formal Conjectures #460](https://github.com/google-deepmind/formal-conjectures/blob/747e8ae5135dcbcf00a1092f13b6eceac30f0358/FormalConjectures/ErdosProblems/460.lean)

Sven Hardy Benson's earlier work includes the negative answer to part (ii), oscillation and a written zero-liminf argument. The present proof uses a weighted second moment in a prescribed congruence class. [Benson's Lean development](https://github.com/Svyable/erdos-460/tree/5f7c482b35809d8a544e7e65f3c7f34dd342ee48) · [Zero-liminf manuscript](https://github.com/Svyable/erdos-460/blob/01ee4f8194dbc16fc765d1f32b6b61180f316997/research/ElementaryZeroLiminf.md)

## Offline kernel replay

Install official Lean 4.36.0 and Python 3.10 or later. Download the binary-free kernel bundle from the tagged release, check the archive digest and run this command at the extracted root.

```sh
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

**[Erdos460-4.36.0-kernel.zip](https://github.com/xiao-qiu-qiu/erdos-460-greedy-lean/releases/tag/v1.0.0)** · 18.39 MB · Mathlib

- Archive SHA-256 is `3fa22b889d2a7498a810cd511dce1fe4f7bcfc54abead5d068a556ee39205cdf`.
- The audit covers 37 local modules and 2 native targets. The export contains 15,304 theorem entries. Its axioms are `Classical.choice, Quot.sound, propext`.
- [Statement and axiom audit](lean/Audit.log) · [Source build](lean/README.md) · [Extracted replay](lean/extracted-replay.log)

The script checks the digest, theorems and axioms and runs `leanchecker --from-export` in an empty working directory with `LEAN_PATH` unset. Successful replay prints `Lean default kernel accepts the solution` and `leanchecker exit 0`.

## Contributions

The new arguments, Lean formalization, manuscripts and verification tooling were developed primarily by AI systems under human direction. The cited results, earlier constructions and imported source code belong to their respective contributors. The verification logs record local runs by this project.
