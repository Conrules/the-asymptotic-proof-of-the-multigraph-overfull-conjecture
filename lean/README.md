# Stiebitz 多重图过满猜想的大阶 Lean 工程

本工程对应 [The Asymptotic Proof of the Multigraph Overfull Conjecture](../quarter-density-multigraphs.tex) 的大阶主定理与正则定理。证明对照所用的早期稿题为 *A Quarter-Density Threshold for Edge-Colouring Large Multigraphs*，其 SHA-256 为 `04c8ded30345eaa14016a4400b121fd925263138ca22f8501ab9ea43a9089197`。下表以定理标签和数学命题标识相关内容。

论文的大阶主定理、正则定理及原 Stiebitz 门槛的大阶结论均有完整且无额外数学假设的 Lean 证明。原稿路线的入口是 `Stiebitz.quarterDensity_manuscript_replayed`、`Stiebitz.regularLarge_manuscript_replayed` 和 `Stiebitz.stiebitzLarge_manuscript_replayed`，使用原稿的正则补全、环境边界染色、块内延拓及附录 A.2–A.3 的色盘构造。公开多重图正则染色路线的入口仍为 `Stiebitz.quarterDensity_theorem`、`Stiebitz.regularLarge_theorem` 和 `Stiebitz.stiebitzLarge_theorem`。 [原稿路线](Upstream/ManuscriptFullProof.lean) · [正则染色替代路线](Upstream/CFSRegularProof.lean)

每个边副本有独立标号。边端点的先后顺序仅用于表示，度数、重数、奇集边数和染色均按无向多重图解释。主定理的阶数阈值 `n₀` 对所有重数统一，正则定理的 `N ≤ 5q/μ + 19/4` 用整式 `4 * μ * N ≤ 20 * q + 19 * μ` 表示。`NoOverfull` 与 `OddCapacity` 在最大度上界下的等价已经证明。

## 论文对应与状态

| 原文位置 | Lean 声明或模块 | 核验状态 |
| --- | --- | --- |
| §1 主定理 `thm:main` | `quarterDensity_theorem` | 已完整核验精确陈述，包含 `4Δ = μn` 及重数统一的阶数阈值 |
| §1 原 Stiebitz 门槛 | `stiebitzLarge_theorem` | 已完整核验原门槛的大阶结论 |
| §2 正则补全 `lem:completion` | `boundedCompletion_theorem` | 已完整核验，含最大补边、紧奇集归约、亏度分列、循环分配、奇阶附加点与 `19/4` 加性界 |
| §3 正则染色 `thm:regular` | `regularLarge_manuscript_replayed`，`regularLarge_theorem` | 原稿路线与公开上游整数门槛路线均已核验 |
| §3 大临界前缀和最终保留块 | `outsideBoundaryExtension_theorem`，`seedPaletteExtension_theorem` | 两个精确命题均已完整核验，含普通块与二分块、同侧边贪心、平衡和块内精确色盘拼接 |
| §3 Goldberg–Seymour 引用 | [`Upstream/GoldbergSeymourProof.lean`](Upstream/GoldbergSeymourProof.lean) | 公开 Trellis 源证明已在同一工具链重放，模型桥接和 `goldbergSeymour_bound` 已通过公理审计 |
| 附录 A.1 加权分块 | `weightedBlock_theorem` | 已完整核验，从对称二重覆盖、有限细分、稀割与长游走到块的投影 |
| 附录 A.2 固定重数 | `fixedMultiplicityPalette_manuscript` | 已核验实际随机简单层的同时路径下界、缺额配对、全层择路修补及修补后保留的路径下界 |
| 附录 A.3 一致重数 | `uniformMultiplicityPalette_manuscript` | 已核验单次修补二分、任意深度的误差递推、重边支撑保持和实际叶层染色拼接 |
| 附录 B 一般边界染色 | `boundaryBasic_proof : BoundaryBasicTheorem` | 已完整核验，包含例外顶点在每种颜色中的覆盖 |
| 附录 B 环境边界染色 | `boundaryAmbient_theorem : BoundaryAmbientTheorem` | 已完整核验，包含有活动块时的无辅助类型五标签例外和无活动块分支 |
| 锐性附录 | `Petersen.general_coefficient_sharp`，`Petersen.regular_coefficient_sharp` | 已完整核验两族显式多重图、最大重数、奇集容量、边色数和渐近界 |

原稿路线调用经审计的 Goldberg–Seymour、环境边界定理和原稿的一致重数色盘构造。环境边界的无活动块分支从小顶点覆盖的逐星 Hall 染色独立推出。 [原稿总定理](Upstream/ManuscriptFullProof.lean) · [环境边界证明](Upstream/BoundaryAmbientProof.lean)

- A.2 从支撑游走构造奇路径、奇闭走与偶路径族，按边对计算平方影响量，再以有限乘积空间上的 McDiarmid 不等式和联合界选出同一套简单层。每个大小为 `a` 的占用层集合恰有 `a!` 个有标号注入原像，给出原稿抽样的占用层分布。多轮修补把所有带符号缺额配对，选择全局边对不相交的交替路径。Lean 逐步核验了每次转移的合法性、缓冲层的目标度数及修补后剩余的路径。最后调用原稿引用的 Chen–Folz–Shan 简单图色盘定理。 [抽样原像计数](StiebitzOverfull/PaletteLayerSample.lean) · [初始层选择](Upstream/PaletteFixedRandom.lean) · [多轮修补](StiebitzOverfull/PaletteScheduledTransfer.lean) · [固定重数定理](Upstream/PaletteFixedManuscript.lean)
- A.3 在每层舍入色桶与边对重数，再沿原始重边支撑修补两子层。每次分裂的重数偏差至多 `3/2`，沿分支累计偏差至多 `3`。所有叶层的实际边副本和色桶分别分割原图与原色集，一致容差和最小阶数的选择先于重数。 [单次修补二分](StiebitzOverfull/PaletteBisectionRepair.lean) · [叶层与一致参数](StiebitzOverfull/PaletteUniformBisection.lean)
- §3 直接构造普通块和二分块的未用色盘，检查度数、奇偶、两侧平衡和遗漏量，再按边副本嵌回原图。两处延拓共用经审计的多重图平衡引理。 [大临界前缀](Upstream/OutsideExtensionProof.lean) · [最终保留块](Upstream/SeedPaletteProof.lean)
- B 在实际边副本上重放初始缺一边染色、至多三种标记色、重分配后的标签割、共同奇标签配对、辅助边与修补库存、相容回路重染和遗漏边的三类回填。一般情形排除五标签例外。环境情形在有辅助类型时使用保留回路，在无辅助类型时用最小原始标签岸的正割余量构造供体回路。 [共同配对](Upstream/BoundarySelectedPairs.lean) · [交叉染色](Upstream/BoundaryCoreCrossing.lean) · [一般边界证明](Upstream/BoundaryBasicProof.lean) · [无辅助类型的吸收](Upstream/BoundaryAmbientDonorData.lean)

完整的 Lean 证明接入公开的 Chen–Folz–Shan 多重图正则结果 `Overfull.V64.regular_of_edmonds`。`CFSMultigraphBridge.lean` 将其更强的整数门槛转入本文模型。`CFSEdmondsProof.lean` 证明该上游使用的精确 Edmonds 命题可由 Goldberg–Seymour 推出。该推导先对加权边副本取下整，用染色控制未覆盖全图的颜色数，再利用单纯形紧性恢复精确匹配权重。纯本地推导见 `EdmondsApproximation.lean` 和 `EdmondsLimit.lean`，无外部参数的声明是 `Stiebitz.Multigraph.matchingLaw_of_oddCuts`。

## 构建与审计

项目使用 Lean `v4.33.1`，Mathlib 固定到 `0df444a360eaa60ab8c11dca51a86af692955474`。默认 Lake 入口聚合本地核验通过的模块。

本地隔离输出构建核验通过 `153/153` 个模块，包括 `Audit.lean`。Trellis 和 Chen–Folz–Shan 大阶定理的依赖闭包分别从源码构建了 684 和 321 个模块。附录 A.2–A.3 原稿路线、两处延拓及附录 B 两个边界引理的传递公理审计均通过，只使用 `propext`、`Classical.choice` 和 `Quot.sound`。

```powershell
lake exe cache get
lake build
lake env lean Audit.lean
```

工作区已有同版本 Mathlib 缓存时可离线重建。`Verify.ps1` 按导入顺序重新编译，开启警告即错误，然后运行类型与公理审计。默认使用本工程 `lake exe cache get` 得到的 `.lake/packages`，也可以通过 `-Packages` 指向另一个匹配版本的包缓存。

```powershell
./Verify.ps1
```

可另建空的 `$localArtifacts` 输出目录来重建本地依赖闭包。令 `$packages = (Resolve-Path .lake/packages).Path`，`$lean = Join-Path (lean --print-prefix) 'bin/lean.exe'`。以下并行命令核验根模块和 `Audit`，结果写入 `$localArtifacts/diagnostics.txt`。

```powershell
node ./Upstream/BuildSource.mjs . $localArtifacts $packages $lean Audit 3 -DwarningAsError=true
```

可选的 Goldberg–Seymour 核验使用 [Trellis 源码的固定提交](https://github.com/wpegden/goldberg_seymour/tree/88d98c1d1a59d1f1bf7c4eb58e73f3945f6daf12)。上游发布时固定 Lean 4.33.0，本工程用上述 4.33.1 和 Mathlib 缓存重编译其 `Tablet.ThmGS` 的依赖。指定已检出的源码、编译输出和 Lean 绝对路径即可重放。以下变量均指向现有目录或新编译输出位置。

```powershell
node ./Upstream/BuildSource.mjs $source $artifacts $packages $lean Tablet.ThmGS 8 -DautoImplicit=false
./Verify.ps1 -Packages $packages -GoldbergArtifacts $artifacts
```

Chen–Folz–Shan 的桥接使用 [公开 Lean 仓库的固定提交 `318aa42`](https://github.com/Altifina-Dev/overfull-lean/tree/318aa42fafb03caed4bfacd8c680791283c40fe3)。将该提交检出到新的 `$cfsSource` 目录，再使用 `PortCFS433.mjs` 将其工具链差异转入 4.33.1。原项目文件保持独立。从源码构建上游正则定理和重放本文定理的命令如下。

```powershell
node ./Upstream/PortCFS433.mjs $cfsSource
node ./Upstream/BuildSource.mjs $cfsSource $cfsArtifacts $packages $lean Overfull.V64BoundaryAlternative 8 -DwarningAsError=false
./Verify.ps1 -Packages $packages -GoldbergArtifacts $artifacts -CFSArtifacts $cfsArtifacts -CFSRegular
```

`-CFSRegular` 启用大阶主定理、指定色盘、两处延拓及原稿归约的审计。若只审核模型及 Edmonds 命题的桥接，可把上游构建根设为 `Overfull.V64MatchingDistribution`，运行 `Verify.ps1` 时只指定 `-CFSArtifacts`。

若核验附录 B 的两个精确引理，先在同一 `$cfsArtifacts` 中构建回路库存与例外吸收的附加依赖，再带上 `-BoundarySteps`。可用 `-BuildLibrary $localArtifacts` 把核验输出写入单独的构建目录。

```powershell
$boundaryRoots = 'FiveCircuitInventory', 'FiveCleanDonor', 'FiveClosePair', 'FiveCommonPair',
    'FivePaintedParity', 'FiveFinalBanks', 'FiveSinglePainting', 'FiveSelectDonor'
foreach ($root in $boundaryRoots) {
    node ./Upstream/BuildSource.mjs $cfsSource $cfsArtifacts $packages $lean "Overfull.$root" 8 -DwarningAsError=false
    if ($LASTEXITCODE -ne 0) { throw "Lean rejected Overfull.$root" }
}
./Verify.ps1 -Packages $packages -BuildLibrary $localArtifacts -GoldbergArtifacts $artifacts -CFSArtifacts $cfsArtifacts -CFSRegular -BoundarySteps
```

附录 A.2–A.3 的原稿证明使用 `-PaletteSteps`，其上游依赖包括已核验的有限乘积集中不等式与简单图色盘定理。与 `-CFSRegular` 和 `-BoundarySteps` 合用时，还会核验 `ManuscriptFullProof.lean` 的三个大阶结论。

```powershell
node ./Upstream/BuildSource.mjs $cfsSource $cfsArtifacts $packages $lean Overfull.V69BoundedDifferencesProduct 8 -DwarningAsError=false
node ./Upstream/BuildSource.mjs $cfsSource $cfsArtifacts $packages $lean Overfull.PaletteTheorem 8 -DwarningAsError=false
./Verify.ps1 -Packages $packages -BuildLibrary $localArtifacts -GoldbergArtifacts $artifacts -CFSArtifacts $cfsArtifacts -CFSRegular -BoundarySteps -PaletteSteps
```

审计允许 Lean 核心的 `propext`、`Classical.choice` 和 `Quot.sound`。本工程参考 Skupień 工程及图论论文 Lean 库的建模、拆分和核对流程。公开文献与公共代码均以只读来源使用。
