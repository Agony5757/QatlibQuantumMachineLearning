# AGENTS.md

<!-- qatlib-domain-batch:begin -->
## 万篇计划领域仓开发规范

本仓开发请统一使用 `quantum-atlas-ai/qatlib-dev` 仓内 [`.agents/skills/qatlib-domain-batch`](https://github.com/quantum-atlas-ai/qatlib-dev/tree/main/.agents/skills/qatlib-domain-batch)（`main` 分支权威源）技能。先读根 `AGENTS.md`。已有仓使用 `qatlib-domain-batch` 时先只读盘点并确定本轮选择，再用技能的 `scripts/align_repository.py` 对齐本节。新仓在 Git 初始化后对齐。保留本仓的构建、许可与协作约定。每次只操作选定仓库和本批自己的分支。

1. 在 GitHub 组织 `quantum-atlas-ai/<Root>` 建公开独立仓，保留迁移前的历史与台账，默认分支为 `main`，fetch/push 均用 SSH `origin`。仓名、Lake 包名与 Lean 根一致。新仓记录模板仓、提交、Lean、Qatlib 和 Metadata 工具锁。普通开发使用 `work/**` 和 PR。
2. GitHub Issues 是计划和状态的权威入口。初次无规划和台账时按技能模板建齐。已有规划或台账时，先问本轮沿用、仅重排、仅开空台账，还是收口后重做两者。有上一轮且说“从头开始执行”时，先问接着上次还是先收口再从零建台账并重新规划。选择未定前不写入，同轮不重复问。保留旧记录和未完义务。执行期间保持一个开启的规划、一个台账，默认一个短期计划，至多两个不重叠的短期计划。规划和短期计划互链并指向台账。空台账只设标题，首次实际交付时再追加回执和回链。每次开始、交接与收口核对数量。进入执行后，用户未另行指示时，每批验收完成就记账、自动开启并执行下一批，给前批附证据并关闭。沿用本轮选择，直到全部准入论文入库并通过总验收。终验后关闭最后一张短期计划，保留规划和台账。
3. 全量规划按已核清册保留批号，默认按领域、组内顺序每八篇一批，先补上游依赖，末批另做全部准入论文的入库总验收。短期计划列批次、原文版次、阅读顺序、证明路线、验收条件与分支。固定原文及所用附录摘要，逐条记录定位、模型、量词、依赖、目标、调用者和剩余义务。按本仓锁定 Qatlib 提交的 `CONTRIBUTING.md` 中 Paper 入库标准复核实际结果、精确导入、普通消费者、完整构建、lint、公理闭包和来源许可。
4. Lean 使用 `<Root>/Papers/<PaperId>/` 和精确模块导入，跨论文共享接口按仓规放置。根导入覆盖全部模块。各领域仓统一锁定 Lean 和 Qatlib，以 Qatlib 为唯一直接 Lake 依赖，禁止领域仓互相依赖。通用接口上提 Foundations 或 Concepts，文献互引在 Metadata 记录。按精确导入恢复缓存，缺件不得自动退回全库下载或编译。日常检查受影响目标和消费者，整仓验收保留完整门禁。使用严格 Lean 选项和零警告，公理限 `propext`、`Classical.choice`、`Quot.sound`。禁止占位证明、把结论作为前提或绕过内核。由普通消费者实际调用新结果。
5. 以固定 Metadata v4 schema 和编译声明库存登记 Paper、Unit、原文 Claim 与公开 FQN。索引与 reader 由工具生成。逐篇评定数学、渐近、电路和资源四维，用固定原文、经核实的编译 FQN、实际证明范围及缺口解释每个等级。适用但未证明为 D；原文无该维目标才用 N/A。使用技能的评分脚本，保存评审对应的 Lean SHA。
6. 针对候选 SHA 运行本仓全部门禁。满足计划及 Paper 交付要求后，默认自行合入本批 PR，无需再次询问。遵守已有保护与合并队列，核对受测 head；head 或集成输入变化后重新验证。随后核对实际 main SHA 的 CI、Metadata 库存及公开数据回读，把结果写入台账。
7. 登记本批自己创建的临时和开发分支。交付后核对合入内容、分支尖端、关联 PR 与工作树占用，清理自己用过的本地及远端分支，再复查远端引用。保护其他工作的分支及未集成提交。
8. 每批在仓内维护可移植的论文清单，注明已选范围、Paper ID、题名、QAtlas 作品 ID、固定版次、原件 URL、SHA-256 和阅读定位，与短期计划和已发表 Metadata 对账。根 README 给出新机器安装固定版 `qatlas-cli`、列单和批量下载的仓内命令。有固定 arXiv 版本时用 `qatlas parser <版本号> -o <目录>` 实取原始 PDF。每次调用先核清单，建仓或取件输入变化时从空缓存逐篇验摘要，交付时在台账登记回执。
<!-- qatlib-domain-batch:end -->
