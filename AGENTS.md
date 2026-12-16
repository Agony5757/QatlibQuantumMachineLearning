# AGENTS.md

<!-- qatlib-domain-batch:begin -->
## Qatlib 领域仓

按用户指定的范围工作，结合现有实现自行选择方法和验证步骤。论文批次与建仓使用 [qatlib-domain-batch](https://github.com/quantum-atlas-ai/qatlib-dev/tree/main/.agents/skills/qatlib-domain-batch)。沿用 GitHub Issues 中的规划与台账，保留历史和未完工作。

- 复用锁定的 Lean 和 Qatlib。领域仓独立构建，唯一直接 Lake 依赖是 Qatlib。精确导入，按模块取缓存，通用接口上提主库。
- 新增论文以原始研究为准。核对版次、原文与证明边界，保留取件清单、来源和勘误。按编译声明更新 Metadata v4 与四维评审，用工具生成索引。
- 通过 PR 交付，按当前提交核对适用检查。数学成果提供完整证明和实际调用，通过零警告构建、lint 和公理审计，公理限 `propext`、`Classical.choice`、`Quot.sound`。交付后记录结果与缺口。
<!-- qatlib-domain-batch:end -->
