# AGENTS.md

<!-- qatlib-domain-batch:begin -->
## Qatlib 领域仓

**本地测通，直接进 `main`。** 在独立工作树中按定理或单篇论文迭代。复用缓存，只编译改动模块，按需测试直接调用方。局部通过就快进推送，继续下一项。不开 PR，不等 CI、整仓编译或四维评分。输入没变就复用已有结果。

- 主线 CI 在后台运行。发现报错就直接在 `main` 修复，未完成项留在现有记录中，其他工作继续。
- 精确导入，唯一直接 Lake 依赖是 Qatlib。以原始研究为准，保留证明前提、原文版次和勘误。
- 集中验收时按实际提交补齐调用示例、零警告构建、lint、公理审计、Metadata v4 和四维评审。公理限 `propext`、`Classical.choice`、`Quot.sound`。已进主线与已验收分开记。

沿用现有规划与台账，具体方法自行判断。建仓与批量工作参考 [qatlib-domain-batch](https://github.com/quantum-atlas-ai/qatlib-dev/tree/main/.agents/skills/qatlib-domain-batch)。
<!-- qatlib-domain-batch:end -->
