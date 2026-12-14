# 函数域双素研究材料 · 2026 年 12 月 14 日

本目录收录同次数首一不可约多项式对的候选证明、复核记录和有限验证。作者、证明范围和来源见[研究存档说明](LOCK_NOTICE.md)。

## 主要结果与适用范围

* **偶特征。** [统一渐近式候选证明](01-even-paper/moving-even-target-CHAIN.md)考虑每个固定的 $q=2^a$，对所有可容许的 $0\ne h\in\mathbb F_q[T]$、$\deg h<n$ 一致计数。$q=2$ 时要求 $T(T+1)\mid h$，$q\ge4$ 时不需附加条件。证明使用 Weil–Rhin 界和一维 Kloosterman 和估计。该稿经内部复核，尚未经外部同行评审或完整 Lean 验证。范围限于同次数与低次靶。
* **小奇域。** 对固定差 $T^2+T$，[五元域构造](02-odd-and-t0118/odd-field-construction.md)给出充分大整数 $r$ 所对应的 $n=5^r-1$ 子列，并讨论奇数次扩域。次数 124 有直接验证。[三元域记录](02-odd-and-t0118/odd-field-f3-projective-referee.md)包含 363 次直接证书、$r=117$ 的压缩证书以及 $21\to273$ 时素数 313 的乘法阶反例。三素因子排除和乘法阶递推仍未解决。[Pellet 纤维分析](02-odd-and-t0118/odd-field-pellet-axis.md)给出局部界与反例。

## 验证范围

[Part63 依赖说明](03-lean-overlay/FORMALIZATION-STATE.md)区分精确恒等式和仍需证明的两条一致估计。[构建与公理记录](04-verification/README.md)列出历史审计、编译诊断和未完成的检查。有限计算检验指定实例与恒等式。

[SHA-256 清单](SHA256SUMS.txt)以本目录为根，覆盖除清单自身以外的存档文件，按 Git 保存的原始字节计算。
