# The Next Riemann 合并记录

2026-12-18，已从 GitHub 重新拉取并比对主分支。此记录供两边同步使用。

| 合并 | main 提交 | 覆盖范围 |
|---|---|---|
| [PR #6](https://github.com/ArtificialZeng/The-Next-Riemann/pull/6) | [4d45384](https://github.com/ArtificialZeng/The-Next-Riemann/commit/4d453841b66a123d7c4f61960ae8a5c8d3ba6e6e) | 包含至 a3f5c02 的工作，10 号列首，第十一轮材料与 27 项复现 |
| [PR #7](https://github.com/ArtificialZeng/The-Next-Riemann/pull/7) | [d246d90](https://github.com/ArtificialZeng/The-Next-Riemann/commit/d246d90eabce459c80c1f6e9808c64c0adac68e9) | 包含 d412bd5 审读修订、第十二轮两份稿件及其检查，复现增至 29 项 |

本地 main 和 origin/main 都已到 d246d90。协作工作区仍在 arena/distance-decoherence-08-09，核验时停在 d412bd5。继续编辑前请先比对主分支。第十二轮已合入的材料无需从旧分支重复提交。公开的 DELIV-12.md 省去了末尾关于旧 PR 的本地交接段。

主分支的 README、ROADMAP 和 checks/README 都按 10（S*）、09（A+）、07（B+）、08、04、05、01、03、02（均 B）排列。06 已撤回。S* 为项目内部对潜在影响的评估。第 11、12 轮是研究轮次，不占用新猜想编号。

用 Python 3.13.5 在干净导出目录运行 `python3 -B checks/replay.py`，29 项记录逐字节一致。合并后 main 的 Git 树与测试版本相同，1,291 处相对文件链接通过存在性检查。复现只覆盖程序输出，没有给 09、10 或新证明稿增加数学审查结论。

下一次审读可先查 [DELIV-12 第 2、3 节](deliverables/DELIV-12.md)中的无穷远正规化和退化系数下的子式消元，再查[英文稿第 5 节](deliverables/all-cut-spectrum-barrier.md)的六点、七点相关项。审读 11B 早于这两份完整稿件，不能替代对它们的检查。
