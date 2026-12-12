# AGENTS.md

<!-- qatlib-domain-batch:begin -->
## 万篇计划领域仓开发规范

本仓开发请统一使用 `quantum-atlas-ai/qatlib-dev` 仓内 [`.agents/skills/qatlib-domain-batch`](https://github.com/quantum-atlas-ai/qatlib-dev/tree/main/.agents/skills/qatlib-domain-batch)（`main` 分支权威源）技能。每次使用 `qatlib-domain-batch` 建仓或续做时，先读取根 `AGENTS.md`，用技能的 `scripts/align_repository.py` 对齐本节。新仓在 Git 初始化后执行。保留本仓已有的构建、许可与并行工作约定。每次只操作选定仓库和本批自己的分支。

1. 在个人 GitHub 账号 `Agony5757/<Root>` 建公开独立仓，默认分支为 `main`，fetch/push 均用 SSH `origin`。仓名、Lake 包名与 Lean 根一致。新仓记录模板仓、提交、Lean、Qatlib 和 Metadata 工具锁。普通开发使用 `work/**` 和 PR。
2. GitHub Issues 是计划和状态的权威入口。长期保持一个「规划」和一个「台账」Issue。默认开启一个有明确范围的「短期计划」，只有两个互不重叠的可执行任务时才开启第二个。每次开始、交接与收口都核对数量。规划列目标、顺序、依赖和后续队列，短期计划写批次、论文版次、阅读顺序、原文义务、证明路线、验收条件与分支，台账追加按提交可回读的结果。三者互链，续做复用现有 Issue，完成的计划附证据并关闭。
3. Agent 自行按依赖、原文可用性和已有证明选择批次顺序及形式化路线。固定原文及所用附录摘要，逐条记录定位、模型、量词、依赖、目标、调用者和剩余义务。按本仓锁定 Qatlib 提交的 `CONTRIBUTING.md` 中 Paper 入库标准复核实际结果、精确导入、普通消费者、完整构建、lint、公理闭包和来源许可。
4. Lean 使用 `<Root>/Papers/<PaperId>/` 和精确模块导入，跨论文共享接口按仓规放置。根导入覆盖全部模块。使用严格 Lean 选项和零警告，公理限 `propext`、`Classical.choice`、`Quot.sound`。禁止占位证明、把结论作为前提或绕过内核。由普通消费者实际调用新结果。
5. 以固定 Metadata v4 schema 和编译声明库存登记 Paper、Unit、原文 Claim 与公开 FQN。索引与 reader 由工具生成。Agent 逐篇自行评定数学、渐近、电路和资源四维，用固定原文、经核实的编译 FQN、实际证明范围及缺口解释每个等级。适用但未证明为 D；原文无该维目标才用 N/A。使用技能的评分脚本，保存评审对应的 Lean SHA。
6. 针对候选 SHA 运行本仓全部门禁。满足计划及 Paper 交付要求后，默认自行合入本批 PR，无需再次询问。遵守已有保护与合并队列，核对受测 head；head 或集成输入变化后重新验证。随后核对实际 main SHA 的 CI、Metadata 库存及公开数据回读，把结果写入台账。
7. 登记本批自己创建的临时和开发分支。交付后核对合入内容、分支尖端、关联 PR 与工作树占用，清理自己用过的本地及远端分支，再复查远端引用。保护其他并行工作的分支及未集成提交。

8. 每批在仓内维护可移植的论文清单，注明已选范围、Paper ID、题名、QAtlas 作品 ID、固定版次、原件 URL、SHA-256 和阅读定位，与短期计划和已发表 Metadata 对账。根 README 给出新机器安装固定版 `qatlas-cli`、列单和批量下载的仓内命令。有固定 arXiv 版本时用 `qatlas parser <版本号> -o <目录>` 实取原始 PDF。每次调用先核清单，建仓或取件输入变化时从空缓存逐篇验摘要，在台账登记回执。
<!-- qatlib-domain-batch:end -->
