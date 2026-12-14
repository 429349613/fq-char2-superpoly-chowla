# 函数域 1+1 研究存档 · 2026-12-14

**Changlong Du** (Independent Researcher) · [ORCID 0000-0002-2506-2270](https://orcid.org/0000-0002-2506-2270) · [GitHub 429349613](https://github.com/429349613)

研究分支 `cloud/even-char-twins-20261214` 以 `b043e1bbab75e5b879cc5148f8a2e52795516a6a` 为基线。本存档记录候选证明和分阶段验证的范围。

## 偶特征变靶 · 纸面候选证明

固定 $q=2^a$。对所有充分大的 $n$ 和所有可容许的非零靶 $h\in\mathbb F_q[T]$，$\deg h<n$，令 $N_n(h)$ 计数满足 $P+Q=h$ 的有序首一 $n$ 次不可约多项式对。[候选公式](01-even-paper/moving-even-target-CHAIN.md)为

$$
N_n(h) \sim \mathfrak S_q(h)\,\frac{q^n}{n^2} \qquad (n\to\infty),
$$

相对误差对 $h$ 一致趋零。$q=2$ 时要求 $T(T+1)\mid h$，$q\ge 4$ 时无额外条件。证明使用经典函数域 Weil–Rhin 界与一维 Kloosterman 和估计，属于非零 Weil 路线。候选稿已通过[内部交叉反审](01-even-paper/moving-field-cross-review.md)，尚未经外部同行评审。

## 小奇域 · 子列与有限证书

对 $h=T^2+T$，[F₅ 纸面复核](02-odd-and-t0118/odd-field-f5-referee.md)只覆盖充分大整数 $r$ 给出的次数子列 $n=5^r-1$。[F₃ 证书](02-odd-and-t0118/odd-field-f3-projective-referee.md)只验证有限个例。另收录[奇特征 Pellet 局部界与反例](02-odd-and-t0118/odd-field-pellet-axis.md)。不声称奇特征全次数结论。

## Lean 4 · Part63 的验证范围

[局部公理审计](04-verification/formal-part63-expanded-audit.log)覆盖 29 个模块、224 条声明，依赖限于 `propext`、`Classical.choice`、`Quot.sound`。[两条一致估计](03-lean-overlay/lean/SuperPolyChar2/Part63MovingTwinAssembly.lean)仍是显式假设，分别涉及紧区双符号项和半度边界。详细范围见[构建与公理记录](04-verification/README.md)。

[文件校验清单](SHA256SUMS.txt)覆盖本目录的存档材料。43 个 Part63 模块同时保存在[项目源码目录](../../lean/SuperPolyChar2/)。项目的两个 Lake 入口保留基线版本，相应的[模块列表](03-lean-overlay/lean/SuperPolyChar2.lean)和[公理检查入口](03-lean-overlay/lean/SuperPolyChar2/AxiomsCheck.lean)单独收录。
