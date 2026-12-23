# Lean 4 formalization of least-squares self-tuning regulation

**On the Global Stability and Optimality of the Unmodified LS-Based Self-Tuning Regulator with Unknown Input Gain**  
Zhaobo Liu · Shenzhen University

[Release r15](https://github.com/liuzhaobo-site/ls-str-lean/releases/tag/r15) · [Proof archive](https://github.com/liuzhaobo-site/ls-str-lean/releases/download/r15/TAC_STR-Lean-r15.zip) · [SHA-256](https://github.com/liuzhaobo-site/ls-str-lean/releases/download/r15/TAC_STR-Lean-r15.zip.sha256) · [Statement index](reports/verification_status.md) · [Verification report](reports/verification_report.md) · [中文说明](README.zh-CN.md)

## Mathematical scope

The main theorem establishes global stability and asymptotic tracking optimality for the unmodified least-squares self-tuning regulator under the assumptions in the manuscript. In particular, the estimated input gain is assumed to be nonzero at every finite time almost surely. The model orders may be overestimated. The proof requires neither coprimeness nor consistency of the gain estimate.

The formalization covers Theorem 1, Lemmas 1–7, Lemmas A.1, A.2 and B.1, both remarks and both cases of Example 1. Some formal proofs use alternative arguments. The [verification report](reports/verification_report.md) explains the correspondence between the manuscript and the Lean statements.

| Result | Lean source |
| --- | --- |
| Main statement and proof | [TAC.Performance](papers/TAC_STR/formal/TAC/Model.lean) · [TAC.performance11](papers/TAC_STR/formal/TAC/Complete11.lean) |
| Conditional nonexit estimate | [Lemma 2](papers/TAC_STR/formal/TAC/UniformLocal12.lean) |
| ARX estimates | [Lemmas 4–6](papers/TAC_STR/formal/TAC/Assembly12.lean) |
| FIR recursion and leverage | [Lemma 7](papers/TAC_STR/formal/TAC/Lemma712.lean) · [Leverage bound](papers/TAC_STR/formal/TAC/FirSharp15.lean) |
| Uniform martingale and matrix estimates | [Appendix A](papers/TAC_STR/formal/TAC/AppendixA15.lean) |
| Uniform maximal estimate and application | [Appendix B](papers/TAC_STR/formal/TAC/AppendixB15.lean) · [Stopped FIR process](papers/TAC_STR/formal/TAC/FirPhysical15.lean) |

## Reproduction

Install [elan](https://github.com/leanprover/elan), Git, Bash and Python 3.9 or later. Extract the attached proof archive or check out the `r15` tag. From the project root run

```bash
(cd common && lake exe cache get)
bash verify.sh
```

The project pins Lean 4.24.0 and [Mathlib at f897ebcf](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). The first command retrieves external dependencies. The verifier builds the local libraries and writes detailed results to `logs/`.

A clean build of the release archive passed all 4,018 Lake jobs. The verifier checked 482 target declarations and 3,779 historical statements. These sets overlap. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`. Lean checks the formal propositions. The comparison with the manuscript is a separate review.

## Version and attribution

For citations, use the [r15 release record](https://github.com/liuzhaobo-site/ls-str-lean/releases/tag/r15). The SHA-256 file applies to the named attachment `TAC_STR-Lean-r15.zip`. GitHub also generates archives of the repository with different packaging.

See [NOTICE.md](NOTICE.md) for attribution and licensing. The [October 2026 release](https://github.com/liuzhaobo-site/ls-str-lean/releases/tag/proofs-2026-10-24) and its [earlier manuscript](https://github.com/liuzhaobo-site/ls-str-lean/tree/eb95575b86de8a08904fff4f444cfee9a643487f/paper) are archived separately.

The `paper/` directory on the default branch preserves the October 2026 manuscript at its original URLs. The [r15 source tree](https://github.com/liuzhaobo-site/ls-str-lean/tree/r15) contains the formalization for the revised manuscript.
