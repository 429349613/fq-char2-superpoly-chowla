# Part63 构建与公理记录

本表记录 2026 年 12 月 14 日存档中的结果。完整的偶域变移位渐近式仍需[两条一致估计](../03-lean-overlay/FORMALIZATION-STATE.md)。

## 版本与证据

基线为 `b043e1bbab75e5b879cc5148f8a2e52795516a6a`，工具链为 Lean 4.36.0。历史校验覆盖 Lean 工具链校验和、文件完整性的 CRC 检查 和[十个依赖版本](formal-recovery-pinned-deps.log)，其中 Mathlib 为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，Char2Chowla 为 `14025b636c5397ba9719350473e1b0e2361b17de`。[缓存记录](formal-recovery-cache-summary.txt)显示 9,117 项下载与解压完成。

| 范围 | 记录 |
| --- | --- |
| 29 个模块的[公理检查](formal-part63-expanded-audit.lean) | [日志](formal-part63-expanded-audit.log)对应 224 条声明，其中 2 条不依赖公理，其余只使用三条标准公理的子集。 |
| Part63RayBucketVariance | [单模块记录及源码哈希](../03-lean-overlay/formal-ray-bucket-recovery.md)列出 6,054 项构建成功的结果。其后单模块重编也有通过记录。未见覆盖全部 9 项声明的新独立公理报告。 |
| Part63EvenPrimePhase | [14 项声明记录](../03-lean-overlay/formal-even-prime-phase-status.md)的公理依赖限于三条标准公理。拼接测试退出 1，后续单独测试没有完整结果。 |
| Part63MovingMangoldt | [构建日志](formal-moving-mangoldt-four-v2.log)记录 7,728 项构建成功。 |
| 实际奇异级数与最终计数 | 首次组合检查报告隐式域类型未定。添加显式参数后，[后续日志](formal-moving-actual-endpoint.log)没有完整结果。[单独加载诊断](formal-singular-recovery-standalone.log)保留命名空间和类型错误。 |
| 组合构建 | [严格构建日志](formal-recovery-lean-gate.log)未记录成功结束，进程中断时退出码为 130。存档没有 Part63MovingCompactSplit 的独立通过记录。 |

## 复核范围

在项目 `lean/` 目录中，可用以下命令检查相应目标。命令列出复核范围，表中记录给出实际完成情况。

```sh
lake --wfail build SuperPolyChar2.Part63Checked SuperPolyChar2.Part63RayBucketVariance SuperPolyChar2.Part63MovingActualSingular
lake --wfail build SuperPolyChar2.Part63MovingCompactSplit
```

[audit-after-recovery.py](audit-after-recovery.py) 支持用 `--project` 指定 Lean 项目目录，拒绝缺失或早于对应源码的编译产物。历史脚本 [verify-part63-recovery.sh](verify-part63-recovery.sh) 在构建成功后才进行公理检查。项目根模块和公理入口仍是基线版本，单独执行 `lake --wfail build SuperPolyChar2 AxiomsCheck` 无法覆盖所有 Part63 模块。

五元域次数 124 的有限核验见[五元域复核](../02-odd-and-t0118/odd-field-f5-referee.md)。三元域次数 363 的证书和 $21\to273$ 的乘法阶反例见[三元域复核](../02-odd-and-t0118/odd-field-f3-projective-referee.md)。
