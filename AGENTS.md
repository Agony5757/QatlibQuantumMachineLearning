# AGENTS.md

<!-- qatlib-domain-batch:begin -->
## Qatlib 领域仓

**快速迭代，主线尚不稳定。** 用独立工作树，复用缓存，只编译改动模块和必要调用方。局部测通并完成下列评审后直接快进推送 `main`，不开 PR，不等 CI。主线报错直接修复，输入未变就复用结果。

- 只选有原创、可形式化理论命题的研究论文。综述等仅作索引。按原文逐条提取主张，主动核查假设、证明和反例。原文错误是独立成果，在本仓 Paper 的 `errata` 中保留版次、定位、受影响 Claim、证据和修正范围。
- 推送前评整篇和每条 Claim，目标 A，B/C 写清缺口。D 不作为证明交付，也不代表原文错误。已验证的单项可先入主线，未完成项保留。反例与修正版单独记，不能算原命题已证。
- 精确导入，唯一直接 Lake 依赖是 Qatlib。集中验收复用已有证据，补齐调用、零警告构建、lint、公理审计和 Metadata v4。公理限 `propext`、`Classical.choice`、`Quot.sound`。

沿用现有规划与台账，具体方法自行判断。按 [qatlib-domain-batch](https://github.com/quantum-atlas-ai/qatlib-dev/tree/main/.agents/skills/qatlib-domain-batch) 提取、查错和评分。
<!-- qatlib-domain-batch:end -->
