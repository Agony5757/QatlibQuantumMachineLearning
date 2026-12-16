# 量子机器学习

[English](README.md) · [规划 #4](https://github.com/quantum-atlas-ai/QatlibQuantumMachineLearning/issues/4) · [台账 #17](https://github.com/quantum-atlas-ai/QatlibQuantumMachineLearning/issues/17) · [Apache-2.0](LICENSE) · [NOTICE](NOTICE)

本仓研究量子学习中的样本下界、Pauli 预测、核方法和可训练性。 [论文索引](metadata/papers.json)有 91 条登记。部分论文只覆盖选定结论，范围与缺口见各篇记录。

新增形式化只面向原始研究论文。综述、调查文章、教程、讲义和教科书用于查找原始出处，保留引用和历史记录，不作为新的形式化目标。

各领域仓独立构建。Qatlib 提供通用定义、算法接口与 Zoo 论文。这里保留领域论文的原文主张和证明。跨论文引用可在 Metadata 查询，其他领域仓无需安装。[可选计算证书](https://github.com/quantum-atlas-ai/qatlib-certificates)按需领取。

[版本锁](workflow/baseline.json)固定 Qatlib v2026.12.10 和 Metadata v2026.12.10，数据格式为 v4。

## 实际调用

安装 [elan](https://github.com/leanprover/elan)，在仓库根目录按 [lean-toolchain](lean-toolchain) 和 [Lake 锁文件](lake-manifest.json) 构建指定模块。当前直接依赖只有 [Qatlib](https://github.com/quantum-atlas-ai/qatlib)。

```sh
python3 -B scripts/check.py plan --target QatlibQuantumMachineLearning.Papers.InfoLearnHKP21.WorstCasePauliLowerBound
python3 -B scripts/check.py cache --target QatlibQuantumMachineLearning.Papers.InfoLearnHKP21.WorstCasePauliLowerBound
lake build +QatlibQuantumMachineLearning.Papers.InfoLearnHKP21.WorstCasePauliLowerBound
```

```lean
import QatlibQuantumMachineLearning.Papers.InfoLearnHKP21.WorstCasePauliLowerBound
```

[消费者示例](verification/SignedPauliConsumer.lean) · 对 Hermitian 矩阵验证 Pauli 重叠平方和公式，再给出传统 Pauli 测量策略满足指定误差界时的样本数下界。

## 固定版论文

[原文清单](workflow/batch-sources.json)记录本例所选范围。需要 Python 3.11 以上版本。先从仓库根目录列单，再按相同选择批量下载并核对 SHA-256。

```sh
python3 -m venv ../QatlibQuantumMachineLearning-paper-tools
. ../QatlibQuantumMachineLearning-paper-tools/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python -B scripts/fetch_papers.py --list
python -B scripts/fetch_papers.py --download ../QatlibQuantumMachineLearning-papers
```

## 完整验收

首次构建还需准备锁定的上游。以下命令用于整仓验证，完整门禁见 [GitHub Actions](.github/workflows/verify.yml)。

```sh
python3 -B scripts/check.py lint
python3 -B scripts/check.py cache
lake build
python3 -B scripts/check.py audit
lake --no-build lean verification/SignedPauliConsumer.lean
```

部分 Pauli 预测模块源自 [QuantumMachineLearning](https://github.com/quantum-atlas-ai/quantum-machine-learning/tree/d2b777875305d442aca1f478cb954c91ac137ae9) · [来源映射](workflow/source-provenance.json)

[工具与上游版本](workflow/baseline.json) · [Metadata v4](metadata/manifest.json) · [Qatlib](https://github.com/quantum-atlas-ai/qatlib)
