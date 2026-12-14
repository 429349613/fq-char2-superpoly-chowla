# 奇小域正面线：Pellet 双行临界纤维、重根与共同长支撑

**范围。** 固定奇特征 $p$，$q$ 为 $p$ 的幂，$K=\mathbf F_q$；$V_L=\{f\in K[T]:\deg f<L\}$。目标是固定移位 $0\ne h,\ \deg h<n$ 下两个首一不可约 $P,P+h$。奇特征中的低次靶是差 $(P+h)-P=h$，不是两个相同首项系数的首一多项式之和。本稿是局部估计与反审，**不是**所有大次数双素证明，不假设 $q$ 大，不把有限数据当渐近证据。下面的概率无特别说明均对未加权全层取。

**结论先行。** 奇域本身可给出强的双行局部平移估计（§2）、原始 $X$ 平均下的低临界层、共同大因子和大平方因子指数删减（§§3–5）。但只看单纤维、忽略平均不成立，且特征二的普通 Hayes 插入在第一个“条件余项是普通多项式盒”步骤就失败（§§6–7）。剩余问题是典型大临界因子的处理，并非非共享性本身。

## 1. 用有理导数锁定，而不是乘上有平方的多项式

$\pi$ 首一无平方，次数 $r$，允许 $\pi=1$；$D_i$ 首一，次数 $d_i$。$X$ 首一 $A$ 次，$F_i=D_i X+e_i$，$\deg e_i<A+d_i=n_i$，$n_i>0$。直接相关取 $D_1=D_2=1,e_1=0,e_2=h$。长轴 Cauchy 配对可取相同 $M,a_*$，$e_i=(D_i a_*+h)/M$，这里要用 $a_*\equiv-h/D_i\bmod M$，负号不可去掉。设
\[
 B_i=\pi D_i,\quad W_\pi(Z)=\pi Z'-\pi'Z,\quad
 C_i=B_i F_i'-B_i' F_i=D_i^2 W_\pi(X)+B_i e_i'-B_i'e_i.
\]
令 $m=\max(0,\lceil(A-r)/p\rceil)$。在 $X=X_0+\pi z^p,\ z\in V_m$ 上，$F_i=F_{i,0}+B_i z^p$，$C_i$ 不变。通常 $F_i'$ **不**固定；也不能用 $\mu(B_i^{p-1}F_i)$，因为 $p-1\ge2$。先要求 $(B_i,F_{i,0})=1$，它不随 $z$ 变化。若 $C_i=0$，则 $F_i\mid F_i'$，正次数迫使 $F_i'=0$，因此 $\mu(F_i)=0$。

省略下标写一行。记 $\chi_L$ 为有限域 $L$ 的二次特征，在 0 取 0。由 [Carmon–Rudnick (1.5)](https://arxiv.org/pdf/1205.1599) 的 Pellet 公式，以及 $F$ 首一时
$\operatorname{Res}(F,C)=\operatorname{Res}(F,B)\operatorname{Res}(F,F')$，
$\operatorname{Res}(F,B)=\operatorname{Res}(F_0,B)\ne0$，可得
\[
 \mu(F)=\varepsilon\!\!\prod_{P^e\parallel C,\ P\nmid B}\!\!
   \chi_{K_P}(z+t_P)^e,\quad K_P=K[T]/P,\quad
 t_P=(F_0/B\bmod P)^{1/p}.
\]
这里 $P$ 首一不可约，$\varepsilon=\pm1$ 是固定值。其精确表达式是
\[
 (-1)^{n_F}\chi_K\!\left(
 \frac{(-1)^{\binom{n_F}2+n_F\deg C}\operatorname{lc}(C)^{n_F}}
 {\operatorname{Res}(F_0,B)}\right)
 \prod_{P^e\parallel C,\ P\mid B}\chi_{K_P}(F_0)^e
 \prod_{P^e\parallel C,\ P\nmid B}\chi_{K_P}(B)^e .
\]
证明：交换结果式次序后逐个 $P$ 取范数，$\chi_K(Nu)=\chi_{K_P}(u)$，$p$ 次 Frobenius 保二次特征。**偶重因子仍有零点掩码**，不能直接删掉。这个导数转移属于 [Sawin–Shusterman Lemma 3.2 与 (4.9)–(4.12)](https://arxiv.org/pdf/1808.04001) 的机制，不声称是新发现；不调用该论文限大域的最终素数定理。

## 2. 同根未必同偏移；每一桶只需一次平移

若 $P\nmid B_1B_2$ 同时整除 $C_1,C_2$，令 $L=D_2 e_1-D_1 e_2$。则
\[
 t_{1,P}=t_{2,P}\ \Longleftrightarrow\ P\mid L
 \ \Longleftrightarrow\ P^2\mid L.
\]
第一步来自 $F_1/B_1-F_2/B_2=L/(\pi D_1D_2)$。两行在 $P$ 上均临界，故该有理函数的导数模 $P$ 消失；若函数本身也消失，则 $P\mid L'$，由可分性得第二步。若两个重数均奇，$Q=q^{\deg P}$，则局部完整和恰为
\[
 \sum_{z\in K_P}\chi_{K_P}(z+s)\chi_{K_P}(z+t)
 =\begin{cases}Q-1&s=t,\\-1&s\ne t.\end{cases}
\]
不同偏移时 $z\mapsto(z+s)/(z+t)$ 在 $z\ne-t$ 上双射至 $K_P\setminus\{1\}$。单行未共享奇重局部和是 0。完整和不等同于尚带其他临界因子的原和。

**有界桶引理。** 合并两行在某 $P$ 上的相同偏移，得到 $b\le2$ 个不同偏移，至少一个总重数为奇。设 $1\le\rho=\deg P\le m$。设所有其他因子（包括掩码）可拆成 $J$ 个模 $L_j$ 不变的有界函数 $g_j$，$|g_j|\le1$，$(P,L_j)=1,\ \deg L_j\le m-H$，$H>0$。令 $f$ 为目标 $P$ 上的实际局部因子，则
\[
 \left|\mathbb E_{z\in V_m} f(z)\prod_{j\le J}g_j(z)\right|^{2^J}
 \ \le\ b^2(3^J-1)q^{-\min(H,\rho)}
      + b2^J(q^{-\rho/2}+q^{-\rho}).
\]
固定 $J$ 且 $\rho,H\gg n$ 时有真指数节省。

证明：在第 $j$ 步对 $L_j V_{m-\deg L_j}$ 的均匀平移作 Cauchy–Schwarz；$g_j$（或其已有差分乘积）在该子群不变，故可去掉。每步只作一次差分，不使用特征二的三次消元。具体地 $|\mathbb E a(z)g_j(z)|^2\le\mathbb E_{u,z}a(z+u)\overline{a(z)}$；对先前平移用 Jensen。最终是 $2^J$ 个顶点的实二次特征乘积。每个独立平移在 $K_P$ 的原子质量至多 $q^{-\min(H,\rho)}$。两顶点中任一对偏移相撞，要求某非零 $\{-1,0,1\}^J$ 线性组合等于固定偏移差，按一个非零系数条件化即可用上面的并界。无撞时至少一个根有奇重数。$z$ 完全覆盖 $K_P$，对奇重部分用一元平方根界（[Carmon–Rudnick §2.1](https://arxiv.org/pdf/1205.1599)），其余被偶重零点掩掉的项至多 $b2^J$ 个。这里没有用多维谱或 Witt 相位。若所有非目标模数的最小公倍数次数 $\le m-\rho$，直接 CRT 即可得单目标零或异偏移 $-1/Q$ 的因子，不需 Weil。

## 3. 排除层一：低临界纤维的真实密度

有理函数导数零的核为 $K(T^p)=K(T)^p$（以 $1,T,\dots,T^{p-1}$ 作 $K(T^p)$ 基，$K$ 完美）。所以
\[
 \ker(W_\pi|_{V_A})=\pi V_m^p.
\]
确因 $W_\pi(Z)=0$ 则 $Z/\pi$ 是有理 $p$ 次幂。约分后分母既为 $p$ 次幂又整除无平方 $\pi$，故为单位。反向直接求导。$V_m^p$ 是 $\mathbf F_q$ 线性空间，哪怕 $q>p$ 时取 $p$ 次幂不是 $K$ 线性映射，像仍有 $q^m$ 个点。

固定 $\pi,D_i,e_i$，两个 $\deg C_i<2d_i$ 的候选之差被 $D_i^2$ 整除，只能相同。因此至多一个 $q^m$ 元纤维，比例 $\le q^{m-A}$。更一般，$\deg C_i<2d_i+u$ 的比例 $\le q^{m+u-A}$（$u\ge0$）。两行同时低当然也适用。典型次数却接近 $2d_i+r+A-1$：若 $p\nmid A-r$ 则恰为此值。即使首项消失，取 $1\le l\le A$，要求 $\deg C_i<2d_i+r+A-1-l$，则 $X$ 的 $A-1,\dots,A-l$ 项中 $j\not\equiv r\bmod p$ 的那些系数逐一由更高项决定（斜率 $j-r$ 非零），比例至多 $q^{-l+\lceil l/p\rceil}$。

## 4. 排除层二：共同长支撑，允许小因子堆叠与重模

设 $G$ 首一，$P^e\parallel G$。定义
\[
 L_\pi(G)=\sum_{P^e\parallel G}\deg P\cdot
 \begin{cases}
 e-\lfloor e/p\rfloor,&P\nmid\pi,\\
 e-\#\{0\le j<e:j\equiv1\bmod p\},&P\mid\pi .
 \end{cases}
\]
对任意 $A$，有真正的短盒秩下界
\[
 \operatorname{rank}_K(V_A\xrightarrow{W_\pi}K[T]/G)
 \ge \min(\lfloor A/p\rfloor,L_\pi(G)),\qquad L_\pi(G)\ge\lceil\deg G/2\rceil .
\]
若 $A\ge\deg G+\deg\operatorname{rad} G$，则秩恰为 $L_\pi(G)$。

证明：在 $K_P[t]/(t^{e+1})$ 用 $T=\alpha+t$，$\alpha$ 为 $P$ 的根。因 $P$ 可分，这给 $K[T]/P^{e+1}$ 的同构（核由根重数决定，维数相等），导数降一阶。若 $\pi$ 是单位，写 $Z=\pi Y$ 得 $\pi^2Y'$；若 $\pi=tu$ 且 $u$ 是单位，写 $Z=uY$ 得 $u^2(tY'-Y)$。数缺失的系数即得局部秩；CRT 合并。为把满秩推回短盒，令 $U$ 为模 $G$ 的乘 $T^p$ 算子，$\gamma_j=W_\pi(T^j)$，$0\le j<p$。因 $W_\pi(T^{ip+j})=U^i\gamma_j$，前 $b$ 块的张成空间若和前 $b+1$ 块相同则已 $U$ 不变，今后不再增长，故已等于全像。否则每块至少加一维。取 $b=\lfloor A/p\rfloor$ 即得。特别是任一素模 $P$，满秩为 $\deg P$，包括 $P\mid\pi'$ 的情形。

两行的固定差为
\[
 H_*=D_2^2 C_1-D_1^2 C_2
  =(D_1D_2)^2 W_\pi(e_1/D_1-e_2/D_2).
\]
若 $D_1,D_2$ 不同、同次、无平方，$(D_i,\pi e_i)=1$，则选 $P\mid D_1,\ P\nmid D_2$，差有简单极点，$W_\pi$ 在该处有二阶极点，因而 $H_*\ne0$。不需要 $D_1,D_2$ 互素。对共同 $M,a_*$ 的行，上式中的有理差为 $h(D_2-D_1)/(MD_1D_2)$。若两行斜率相同需另查 $H_*\ne0$，尤其 $\pi=1,h'=0$ 时不可照用。

若 $H_*\ne0$，$(D_1,D_2)=1$，则对任意 $b>0$，
\[
 \Pr(\deg\gcd(C_1,C_2)\ge b)
 \le\tau(H_*)q^{-\min(\lfloor A/p\rfloor,\lceil b/2\rceil)}.
\]
证明：实际公因子 $G$ 必整除固定 $H_*$。对每个 $P^e\parallel G$，选 $P\nmid D_i$ 的一行，$C_i\equiv0$ 对 $W_\pi(X)$ 指定唯一剩余类，CRT 合并后应用秩界，再取并。若两斜率均无平方且 $(D_i,\pi e_i)=1$，$P\mid D_i$ 时 $C_i\equiv-\pi D_i'e_i\ne0\bmod P$，故仍有同一界。一般斜率若有公因子 $D_*$，每个 $P^e$ 可保留 $e-2v_P(D_*)$ 的正部，因而可把 $b$ 换为 $(b-2\deg D_*)_+$。若仅数避开两斜率的公因子，完全不必作此损失。单个共同素因子 $\deg P\ge b$ 还可用 $O(\deg H_*/b)q^{-\min(\lfloor A/p\rfloor,b)}$。固定域、总次数 $O(n)$ 时 $\tau(H_*)=q^{o(n)}$，例如按 $\tfrac12\log_q n$ 分割小大素数即得。

## 5. 排除层三：单行的大重根

只计 $P\nmid B$。假设所有次数 $O(n)$，$A\ge p$，$L=\lfloor A/p\rfloor$，$b\ge1$。则
\[
 \Pr(\exists P\nmid B:\deg P\ge b,\ P^2\mid C)
 \ll q^{-L}+(1+n/b)q^{-\min(L,b)}.
\]
取 $X=X_*+R_0^p+TR_1^p+T^2R_2^p$，其余系数归入 $X_*$，$R_j$ 独立均匀跑 $V_L$。三列为 $\gamma_j=D^2W_\pi(T^j)$。在任意 $P\nmid B$ 处，三列 $(\gamma_j,\gamma_j')$ 组成秩 2 矩阵：在根处 $1,T,T^2$ 控制 0、1、2 阶 jet，因为 $2\ne0$；$W_\pi(Z)=\pi Z'-\pi' Z$ 和 $W_\pi(Z)'=\pi Z''-\pi''Z$ 独立，乘 $D^2$ 只作可逆三角变换。

若 $P^2\mid C$，选 $j$ 使 $P\nmid\gamma_j$。$P$ 必整除 $H_j=\gamma_j C'-\gamma_j'C$，而 $H_j$ 不含 $R_j$。每个可能的非零列 $j$ 都存在另一列 $k$ 使 $\gamma_j\gamma_k'-\gamma_j'\gamma_k\ne0$（对多项式分式域秩 2）。故 $H_j=0$ 作为多项式恒等式，固定 $R_k$ 以外的块后至多有一个 $R_k$，概率 $\le q^{-L}$。否则固定除 $R_j$ 外全部块后候选 $P$ 至多 $O(n/b)$ 个，每个命中概率 $\le q^{-\min(L,\deg P)}$。合并三列。

取 $8\le H\le A/4$。若避开 $B$ 的完整重复部分 $\prod_{e\ge2}P^e$ 的次数至少 $H$，要么有 $\deg P\ge H/4$ 的重根，要么将各幂分成 $P^2,P^3$ 块，能贪心取出次数 $j\in[H,2H]$ 的 squarefull 除子 $G$。后一情形 $A\ge\deg G+\deg\operatorname{rad}G$，且 $P\nmid B$，故 §4 给命中概率 $\le q^{-2j/3}$。每个 $j$ 次 squarefull 都能写成 $U^2V^3$，计数 $\le(j+1)q^{j/2}$；此部分概率 $\ll(H+1)q^{-H/6}$。因此在线性余量下也可指数删大重复支撑。**概率均对原始 $X$ 成立**；不能免费换成条件在稀薄见证事件后的相对概率。

## 6. 明确反例：逐纤维幂节省是假的

**直接移位。** $n=pm$，$Y$ 跑首一 $m$ 次。$F=Y^p+T$ 与 $F+1$ 的导数都等于 1，故 $\mu(F)\mu(F+1)=1$。另取 $h=T^2+T$，$F=Y^p+h$，$\alpha=-1/2$。两行的导数为 $2(T-\alpha)$ 与 $4(T-\alpha)$，在 $\alpha$ 两个偏移不同，故
\[
 \mathbb E_Y\mu(F)\mu(F+h)=-\chi_K(2)^n/q.
\]
这是因为两行固定符号乘积为 $\chi_K(8)^n$；$h(\alpha)\ne0$。若带 $1_{(F,h)=1}$，$m\ge3$ 时 CRT 独立给额外因子 $(1-1/q)^2$。

**不同大斜率，$h=T^2+T$。** 任取不可约 $\pi$ 次数 $r>1$，$s=r+2$，$\alpha=-1/2$。由 CRT 取首一 $s$ 次 $G_1$ 满足 $G_1^p\equiv-1/h\bmod\pi$，$G_1(\alpha)=0$。令 $G_2=G_1+\pi(T-\alpha)$，
$B_i=1+hG_i^p=\pi D_i$。因 $B_i'=h'G_i^p$，$B_i(\alpha)=1$ 且 $(B_i,G_i)=1$，所以 $B_i$ 均无平方。由差可见 $\gcd(B_1,B_2)=\pi$，且 $(D_i,\pi h)=1$。取 $Y$ 首一 $k=s$ 次，$X=\pi Y^p$，$F_i=D_iX+h$。有 $C_i=h'$，在 $\alpha$ 两行同值，结果式 $\operatorname{Res}(F_i,B_i)$ 相同（$B_i\equiv1\bmod h$）。于是
\[
 \mu(F_1)\mu(F_2)=1_{Y(\alpha)^p\ne-h(\alpha)},\qquad
 \mathbb E_Y 1_{(X,h)=1}\mu(F_1)\mu(F_2)=(1-1/q)^3 .
\]
无门控平均是 $1-1/q$。这在 Cauchy 后把 $X$ 放大到全层时有效；**原始外权若是 $\mu(X)$，本纤维全为零**。固定轴下的密度恰 $q^{k-(r+pk)}$，符合 §3。

**保留非零外权的 $\mathbf F_5$ 反例，$h=1$。** 令 $r=2^j$ 趋于无穷，$\pi=T^r-2$。任一根的乘法阶恰 $2^{j+2}$，且 $v_2(5^a-1)=2+v_2(a)$（奇次幂先看模 8，再逐次平方），故 $\pi$ 不可约。取 $L=\lfloor\log_5 r\rfloor-1$，$J$ 为所有次数 $\le L$ 首一素数之积，$\deg J\le\sum_{e=1}^L5^e\le r/4$。$G_1$ 取任意首一 $r$ 次 $J$ 倍数，$G_2=G_1+J$。令
\[
 D_i=2+\pi^2 G_i^5,\quad X=1+\pi Y^5,\quad F_i=D_iX+1,\quad
 \deg Y=2r,\quad d=7r,\ A=11r,\ n=18r.
\]
$\pi'=rT^{r-1}$，$T\mid J$（$r$ 足够大）。$D_i'=2\pi\pi'G_i^5$，故 $D_i$ 无平方；差为 $\pi^2J^5$，故 $D_1,D_2$ 互素。代入即得
\[
 C_i=-\pi'(D_i+4)^2 .
\]
$F_i\bmod D_i=1,\ F_i\bmod\pi=3$，所以两行固定结果式相同。唯一奇重的可能临界根 $T$ 上 $F_i(0)=3-4Y(0)$ 相同。因此 $\mu(F_1)\mu(F_2)$ 非负，且只有 $Y(0)=2$ 或某个 $P\mid D_i+4$ 同时整除 $F_i$ 时为零。$\mu(X)^2=1_{Y(0)\ne3}$。所有 $P\mid D_i+4$ 都有 $\deg P>L$，且避开 $\pi D_i$，给定 $P$ 的命中概率 $\le5^{-\min(2r,\deg P)}$。两行的并界为
$14r\,5^{-(L+1)}/(L+1)=O(1/\log r)$。故
\[
 \frac35-O(1/\log r)\le\mathbb E_Y\mu(X)^2\mu(F_1)\mu(F_2)\le\frac35.
\]
这是线性轴、高度 $d/n=7/18$、异标记且保留外权平方的真实逐纤维反例。它只占固定轴 $5^{-9r}$，并且重复临界部分极大，正是 §5 可删的情形；不能据此否定整体平均或双素猜想。

## 7. 第一处无法搬运的公式与下一项可证伪目标

给定另一轴 $\tau$，条件纤维 $X\mapsto X+\tau z^p$ 令
\[
 C_i\mapsto C_i+D_i^2(\pi\tau'-\pi'\tau) z^p.
\]
这**不是**普通 Hayes 余项 $C_i+R V_m$。即使固定步长在 $P$ 上为单位，模 $P^2$ 的 $z^p$ 也仅取 $|P|$ 个值而非 $|P|^2$（$m\ge2\deg P$），因为取决于 $z\bmod P$。对于避开步长的**无平方**模总次数 $\le m$，CRT 和 Frobenius 仍给精确均匀；不能混淆两者。例：$\pi=T,\tau=T+1,X=T^{pm}+\tau z^p$，$W_\pi(X)=-T^{pm}-z^p$，模 $T^2$ 只有常数。

更本质的是，由 §3 知当 $A\gg n$ 时以概率 $1-o(1)$ 有 $\deg C_i=2d_i+r+A-o(n)$，而 $m\simeq(A-r)/p$。若沿用“选小素因子组、使单行未选余项低于 $m-H$”的充分方案，所选总次数必须至少 $\deg C_i-m+H$，在 $p\ge3$ 已超出条件 CRT 的 $m$ 预算，即使 $d_i,r$ 很小也如此。这不证明其他平滑方案不可能。§§3–5 只排除了低维、共同和高重部分，不确保典型 $C_i$ **没有单个次数远大于 $m$ 的不可约因子**。因此 §2 尚不足以给全部 $X$ 的必需平均。

建议下一项只测真实无平方素数见证的双轴联合秩，而非普通射线。给出互素的见证模 $Q_1,Q_2$，避开相应斜率与两轴，$Q=Q_1Q_2$ 无平方。两行的条件可写成 $Z'-bZ\bmod Q$，其中 $b\equiv\pi'/\pi\bmod Q_1,\ b\equiv\tau'/\tau\bmod Q_2$。存在非零对偶关系当且仅当存在 $0\ne H$，$\deg H<2\deg Q-A$，满足
\[
 Q'H'+(bQ'-Q'')H\equiv0\bmod Q .
\]
证明：低于 $2\deg Q$ 的 $H$ 与 $Z\bmod Q^2$ 以 $HZ/Q^2$ 的 $T^{-1}$ 系数配对。该配对非退化，消去 $V_A$ 恰要求上述次数条件（用 $T^{2\deg Q-1-\deg H}$ 检出）。在单根 $\alpha$ 处取部分分式的一次极点系数，得到 $[HZ'+(H'-HQ''/Q')Z](\alpha)/Q'(\alpha)^2$。由 Hermite 插值，所用线性泛函恰只依赖 $Z'-bZ$ 当且仅当该同余成立。这是已推导的判据，**不是**对全部坏见证的计数估计；当 $\deg Q>A$ 时满射维数根本不足，不能用满秩替代所需的联合平均。

## 8. 复验

同目录执行 `python3 -I -B odd-field-pellet-axis-replay.py`。只用标准库；独立 $\mu$ 通过无平方测试及 Frobenius 固定空间维数，不用判别式。复验均为有限测试。

* $\mathbf F_3,n=7$ 与 $\mathbf F_5,n=6$，各枚举全层，移位 $1,T^2+T,T^2$。81+625 个导数纤维，8,748+62,500 次单行 $\mu$ 对照，6,561+46,875 对；共同同偏移 27+125、共同异偏移 198+1,474、单边 576+4,896 个临界素数事件。1,076 个小次共同奇重局部完整和测试，全部符合 $-1$ 或 $|P|-1$。
* 秩核验 5,328+42,160 次，其中重模 1,752+8,400 次；另有核维数 128 次。斜率 $\pi=T,D_i=T\pm1,h=1,A=p$ 时，$\deg\gcd(C_1,C_2)$ 在 $\mathbf F_3$ 的 27 行全为 0；$\mathbf F_5$ 的 3,125 行有 3,000 行为 0、125 行为 2。另检验 856 个活跃重根事件的消元式。
* $h=T^2+T$ 直接纤维 $m=3$：有符号和 $9/27,25/125$，加门控 $4/27,16/125$；异斜率 $n=26,42$ 的和 $54/81,500/625$，加门控 $24/81,320/625$。
* $\mathbf F_5$ 保外权算例 $r=2$ 取 $J=T$，$G_1=T^2,G_2=T^2+T$，$n=36$：625 行有 500 行 $\mu(X)^2=1$；无权乘积和 392、带外权平方和 296。该小参数不用于证明大 $r$ 极限。
