# Qatlib Quantum Machine Learning

Lean 4 formalizations of results on quantum learning, with paper-level Metadata and reusable concepts. This pilot covers a pair of linked classical sample lower bounds for Pauli prediction.

The Lean proofs originate in the public [QuantumMachineLearning research repository](https://github.com/quantum-atlas-ai/quantum-machine-learning/tree/d2b777875305d442aca1f478cb954c91ac137ae9). The domain edition gives the selected modules their own namespace and pins the public Qatlib dependency. See [NOTICE](NOTICE) for attribution and [source provenance](workflow/source-provenance.json) for exact module mappings.

## Build

```bash
lake build
python3 -B scripts/check.py lint
python3 -B scripts/check.py audit
lake --no-build lean verification/SignedPauliConsumer.lean
```

## Metadata

Each paper has an independent record under `metadata/papers/`. The domain inventory is generated from compiled declarations. The two arXiv identities in `workflow/work-identities.json` pair these records with the corresponding central Qatlib entries. Each implementation keeps its own coverage assessment.

## 中文

本库使用 Lean 4 形式化量子学习论文中的数学结果，并维护论文 Metadata 与可复用的 Concepts。试点收录两篇有实际依赖的 Pauli 预测论文，覆盖其中与经典采样下界相关的部分。

代码来自已公开的研究仓固定提交。领域版保留许可和原作者归属，为选定模块建立独立命名空间，并固定公开 Qatlib 依赖。命令见上方。来源文件与改写后的文件均记录校验值。

每篇论文有独立 JSON 和四维覆盖评审。跨库作品表按 arXiv 与 DOI 关联中央记录及本仓实现。
