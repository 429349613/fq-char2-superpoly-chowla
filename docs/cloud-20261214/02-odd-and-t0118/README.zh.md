# F₂[T] 固定移位 T²+T：论文证明稿及内部核验

**主稿**：[CHAIN.md](CHAIN.md)。它的目标结论比“所有充分大次数至少一对”更强：有序首一双不可约对数渐近于 S(T²+T)·2ⁿ/n²，其中 S≈3.33151354。这里给出纸面候选证明和有限验证。

阅读顺序：
1. [root_boundary.md](root_boundary.md)：全多项式 Λ 互补恒等式，分清带平方自由门和无门版本；最后采用无门切分，另保留有限的 h 单位门。
2. [micro.md](micro.md)：长轴联合 Bessel、Weyl 主项、半对角、附加短标签以及四路 Brun；包括所用局部恒等式的命名。
3. [root_low.md](root_low.md) 与 [root_corner.md](root_corner.md)：低次数双轴和半次线性小角。后者还保存仅支付外沿一部分时的备选约化，主稿使用完整双沿。
4. [dual.md](dual.md) §§3–6,8：锁定整类真实因子配置、可分离标签与均匀半次外沿，消除对随 n 变化的长轴门槛的依赖。
5. [referee.md](referee.md) 的 §3.1：独立倒数能量角点推导。其余章中的额外半次混合项或旧 S60 的修补是旁支，不是主稿新假设。

新解析链用经典有限域 Dirichlet/Hayes Weil 界、素数模一维 Kloosterman 界、特征二已形式化的局部符号与差分引理。它不依赖整数 GRH 或未证假设；也不宣称“零 Weil”。核对范围包括上游 Lean 的定理陈述，未包含上游全库重编或本稿的完整形式化。程序只检验有限代数和组合实例。

最小复算命令，在本目录：
- python3 -I -B root_endpoint.py
- python3 -I -B root_low.py
- python3 -I -B micro_check.py
- python3 -I -B micro_extra_check.py
- python3 -I -B independent_reaudit.py
- python3 -I -B dual.py

逐文件校验值见 [SHA256SUMS.txt](../SHA256SUMS.txt)。
