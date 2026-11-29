# Bugeaud Problem 10.53

This project proves that uncountably many irrational numbers have continued-fraction entropy below log 2 and base-`b` entropy below log `b` for every integer base `b ≥ 2`. It also proves Temur’s explicit lower bound on the distance from `b^k ξ` to the nearest integer.

[Challenge.lean](Challenge.lean) contains the seven upstream definitions and the four theorem statements with `sorry` placeholders. [Solution.lean](Solution.lean) imports the checked proofs. Comparator checks the proofs against the challenge for these four declarations using Lean, NanoDa and con-ron. The statements and definitions come from the Apache-2.0 Formal Conjectures revision `f606af160664c5a10952e9a957b100a1cd45bbeb`.

## How the construction works

Each stage appends one of the continued-fraction blocks `1111` and `1211`. The two child intervals are sufficiently far apart that at least one avoids the scheduled rational grid. The powers of two dividing the stage number determine the base to handle. The bounded gap between successive stages for each base gives Temur’s quantitative lower bound. A zero block of sufficient length in the base expansion would violate that bound. Omitting that word gives the strict entropy inequality by subadditivity. On the continued-fraction side, only one digit per four can vary, giving an entropy bound of (log 2)/4.

For uncountability, fix an arbitrary sequence of reals. At the stages assigned to base 4, choose a child that excludes the next member of this sequence. The estimates for base 2 already cover every power of 4, so the constructed point meets all the orbit bounds and lies outside the given sequence. This proves the result without assuming that both children avoid the grid infinitely often. Computability is a further assertion in the paper, outside the four upstream signatures.

## Verification

The project uses Lean and Mathlib v4.35.0-rc2. Run `lake build` and `lake env leanchecker Solution`. The Linux Palomar check runs with `scripts/verify-comparator.sh` and the toolchain’s two bundled external kernels. To check the declaration bytes, run `python3 scripts/check-upstream.py /path/to/formal-conjectures` in a checkout containing the pinned revision. The local macOS run used the same three kernels with Comparator’s sandbox disabled because Bubblewrap is Linux-only. The full output is in [.lake/verification.txt](.lake/verification.txt).

## Sources

- Yann Bugeaud, *Distribution Modulo One and Diophantine Approximation*, Cambridge Tracts in Mathematics 193 (2012), Chapter 10.
- Faruk Temur, *Simultaneously small continued fraction entropy and base b entropy* (2026), Lemmas 1–2 and Theorem 1. [arXiv:2609.16362](https://arxiv.org/pdf/2609.16362)

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`Codex in Orca (GPT-6)`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
