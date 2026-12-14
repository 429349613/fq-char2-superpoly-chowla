# Part63 的数学目标与 Lean 依赖

固定 $h=T^2+T$ 时，二元域上的目标为 $n^2 N_n(h)/2^n\to\mathfrak S_2(h)$，其中 $N_n(h)$ 按首个首一不可约式计有序对。这一渐近式蕴含所有充分大次数上存在素对。参见[固定移位稿](../01-even-paper/F2-base/CHAIN.md)和[偶特征变移位稿](../01-even-paper/moving-even-target-CHAIN.md)。后者对每个固定 $q=2^a$ 要求误差对所有可容许非零低次靶一致。在奇特征里，同首项系数的两个首一式对应低次差，低次和则要求相反的首项系数。

## 证明的组成

1. `Part63CollarAlgebra` 和 `Part63MangoldtComplement` 涉及全体首一式的互补恒等式及中点零权，允许重因子。
2. 素轴、标签和重数涉及 `Part63AxisDeterminant`、`Part63RatioMultiplicity` 和 `Part63LongAxisBudget`。后者有单模块内核检查记录。
3. [非对角长轴](../01-even-paper/F2-base/micro.md)第 1–3、6 节使用同步 Plancherel、Hayes 无穷位估计、两种余项长度及标签恢复。固定二元移位的冻结模处理 $T^2$ 和平方满部分，符号计算用 Part41a、41c、41e。一般移位的处理见[扩域长轴稿](../01-even-paper/even-field-long-axis.md)第 7 节。
4. [低次对角](../01-even-paper/F2-base/root_low.md)与中段四路 Bonferroni 分解使用不同的估计。中段取 $K=24\lceil\log_2 n\rceil$，在 Cauchy 对角项中保留短标签。
5. [倒数能量角部](../01-even-paper/F2-base/root_corner.md)区分零分子与非零分子。主项计算还需两次分部求和、奇异级数正性及与实际 $\Lambda$ 的混合项。
6. [半度边界](../01-even-paper/F2-base/dual.md)分锁定和解锁两类，使用同步阈值及固定其他因子后的素数纤维估计。先固定 $\delta$ 令 $n\to\infty$，再令 $\delta\downarrow0$。
7. `Part58WallFinite`、`Part58WallPowers`、`Part63MangoldtComplement` 与 `Part63TwinAssembly` 涉及素数幂余项、实际有序计数和条件推论。

## 一致估计与外部输入

[MovingAnalyticObligations](lean/SuperPolyChar2/Part63MovingTwinAssembly.lean) 的 `compact` 与 `collar` 分别给出紧区主项和半度边界误差的量词。它们仍是最终推论的假设。`Part63MovingCompactSplit` 证明截断权的四项紧区分解、三项边界分解和特征二下两个混合项的合并。

`Part47cDirichletInput.Weil1948Inputs` 是关于有限模的显式命题。它没有给出含无穷位的 Hayes 特征平方根界的实例。`Part56NativeHasseSharp` 可用于一维 Kloosterman 估计，Hayes 谱所需的额外输入见[依赖分析](hayes-formal-dependency-map.md)。公理检查本身不能消去定理陈述中的假设。

[验证记录](../04-verification/README.md)列出工具版本、单模块检查、组合构建和历史诊断。
