# Qatlib Quantum Machine Learning

Lean 4 formalizations of results on quantum learning, with paper-level Metadata and reusable concepts. The pilot covers classical sample lower bounds for Pauli prediction, process shadow learning, kernel accuracy under feature sampling, and Haar gradient moments.

The original Pauli prediction modules come from the public [QuantumMachineLearning research repository](https://github.com/quantum-atlas-ai/quantum-machine-learning/tree/d2b777875305d442aca1f478cb954c91ac137ae9). The domain edition gives the selected modules their own namespace and pins the public Qatlib dependency. See [NOTICE](NOTICE) for attribution and [source provenance](workflow/source-provenance.json) for exact module mappings.

## Build

```bash
python3 -B scripts/check.py cache
lake build
python3 -B scripts/check.py lint
python3 -B scripts/check.py audit
lake --no-build lean verification/SignedPauliConsumer.lean
lake --no-build lean verification/LocalObservableBudgetConsumer.lean
```

## Metadata

Each paper has an independent record under `metadata/papers/`. The domain inventory is generated from compiled declarations. The arXiv identities in `workflow/work-identities.json` record each implementation and link the central Qatlib entries where applicable. Each implementation keeps its own coverage assessment.

The Metadata export also generates `metadata/reader/`. The catalog and per-Paper or per-Unit files let a browser fetch the relevant theorem statements and Notes from a single pinned GitHub revision.

## Frozen paper sources

The [batch source roster](workflow/batch-sources.json) records the selected papers and supporting references, including their fixed editions, QAtlas identities, reading targets and PDF digests. The [311-work inventory](workflow/intake-311.json) tracks individual decisions and proof obligations. The [roadmap](https://github.com/Agony5757/QatlibQuantumMachineLearning/issues/4) links to the active plan and acceptance ledger.

With Python 3.11 or newer, create a fresh environment and download the roster's original PDFs to a directory outside the checkout.

```sh
python3 -m venv ../qml-paper-tools
. ../qml-paper-tools/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python scripts/fetch_papers.py --list
python scripts/fetch_papers.py --download ../qml-papers
```

The downloader uses `qatlas parser <versioned-arxiv-id> -o <directory>` and verifies the PDF header and SHA-256 before keeping a file. It also verifies existing files on subsequent runs. The [source workflow](.github/workflows/paper-sources.yml) repeats the download in an empty directory when source inputs change.

To verify work identities separately on a new machine, log in to the QAtlas registry.

```sh
qatlas config set server_url https://qatlas.chenzhaoyun.com
qatlas auth login
python scripts/fetch_papers.py --check-registry
```

## 中文

本库使用 Lean 4 形式化量子学习论文中的数学结果，并维护论文 Metadata 与可复用的 Concepts。试点覆盖 Pauli 预测的经典采样下界、信道影子学习、核方法的特征采样准确率，以及 Haar 随机变分电路的梯度矩。

初始的 Pauli 预测模块来自已公开的研究仓固定提交。领域版保留许可和原作者归属，为选定模块建立独立命名空间，并固定公开 Qatlib 依赖。命令见上方。来源文件与改写后的文件均记录校验值。

Metadata 导出同时生成 `metadata/reader/`。网页可从同一固定 GitHub 版本读取目录，并按论文或 Unit 加载相关定理声明和 Note。

每篇论文有独立 JSON 和四维覆盖评审。跨库作品表按 arXiv 与 DOI 关联中央记录及本仓实现。
