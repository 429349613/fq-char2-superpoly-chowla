# Hayes 平方根根界：精确缺口、两个严格的补齐路径与形式化最小依赖

**结论。** 本文针对任一固定有限域 \(K\)，\(|K|=q=2^a\)，首一 \(M\in K[T]\)（允许 \(M=1\)、重因子）、任意 \(k\ge0\)。所需的是实际联合射线多项式的每个**逆根**模至多 \(\sqrt q\)，不要求精确模二分。纸面上这是已有的 Weil–Rhin 定理；本项目已把它作为显式输入接到素数估计，该输入仍待形式化证明。下面给出一条只用一个几何分支下界的短纸证，及一条更适合复用泛特征 Lean 源码的分裂塔上界路线。**两条补口路径在本文件都是纸面论证，不是 Lean 验收。** 后者不需要一般曲线 Weil、绝对范数满射、相对范数满射、类域论或任何尚未证明的素数猜想。

## 1. 必须对齐的对象

记 \(G=G_K=(K[T]/M)^\times\times(1+ZK[Z]/Z^{k+1})\)，后一个因子指常数槽为 1 的截断单位。有限模为 1 时有限因子约定为平凡群。对首一 \(P\)，射线标签为 \((P\bmod M,\,Z^{\deg P}P(1/Z)\bmod Z^{k+1})\)。非单位上字符取零。字符串长 \(k\) 对应的无穷处幂是 **\(k+1\)**，而次数预算为 \(b=\deg M+k\)。这里必须使用完整模 \(M\)，不能只取根基，也不能用 \(\chi_1\chi_2\) 的一侧非主估计替代完整乘积。

\(j\ge1\) 时设
\[
 T_\chi(j)=\sum_{d\mid j} d\sum_{\deg P=d,\ P\ {\rm monic\ irreducible}}\chi(P)^{j/d}.
\]
非主时
\[
 L_\chi(t)=\sum_{0\le j<b}t^j\sum_{F\in\mathcal M_j}\chi(F)
 =\prod_{i=1}^{D_\chi}(1-\alpha_{\chi i}t),\quad
 D_\chi\le b-1,\quad
 T_\chi(j)=-\sum_i\alpha_{\chi i}^j .
\]
若 \(b=0\) 则没有非主字符。常数项 1 说明零不是多项式根；根 \(z\) 对应逆根 \(\alpha=z^{-1}\)。主字符不能套用：\(T_1(j)=q^j-\sum_{P\mid M,\ \deg P\mid j}\deg P\)，其 L 级数有极点。

[Gorodetsky, arXiv:1810.00483v2, §3.1.2、(3.5)–(3.9)、Lemma 3.1](https://arxiv.org/pdf/1810.00483#page=8) 给出非主时 \(|\alpha|\in\{1,\sqrt q\}\)，不要求本原、平方自由或固定低度。因而 \(|T_\chi(j)|\le(b-1)q^{j/2}\)，且
\[
 j\left|\sum_{\deg P=j}\chi(P)\right|
 \le (b-1)q^{j/2}+\sum_{d\le\lfloor j/2\rfloor,\ d\ge1}q^d
 \le(b+1)q^{j/2}.
\]
另删与某非零 \(D\) 不互素的素数最多 \(\deg D/j\) 个。若 \(b,\deg D=O(n),\,j\gg_\epsilon n\)，则每个见证因子成本 \(O_\epsilon(q^{j/2})\)，固定个数相乘平方为 \(O_\epsilon(q^{\sum j})\)。不把 \(j<b\) 误当满周期。下文的扩域次数和隐常数可以依赖 \(M,k\)：它们在反推根半径时完全消失，才允许随后令 \(M,k\) 随 \(n\) 变化。

## 2. 项目内已有什么

路径以 `lean/SuperPolyChar2/` 为根，定位以定理名为准。依赖核对覆盖 Part53RaySeries、RayPolynomial、RayEuler、RayPrime 和 Part63HayesPrimeInput 的编译产物，未重新构建全库。

- Part53HayesUnits:11–55、Part53RaySeries:15–17,32,93：定义商环、反转顶位、联合 Ray、真实纤维及满周期消失。Part53RayPolynomial:14–51：乘法、真实有限多项式系数。
- Part53RayEuler:64,133,164：monicSum_recurrence、trace_from_polynomial、ray_reciprocal_traces 已给出所有次数的逆根和，含负号和重数。:174,199,214 的 norm_trace_le 与 ray_spectral_radius 只给 \(|T|\le q^j\)、\(|\alpha|\le q\)。Part53FixedRayPrime.strict_radius 给每个固定字符 \(<q\)，**并非 \(\le\sqrt q\)**，也没有可直接代入线性增长模的误差。Part53RayPrincipal.trace_one 给主项，不能当作非主。
- Part53RayPrime:23,69：proper_prime_power_error、ray_prime_exceptional_error 已把真素数与素幂分开；其原始粗误差为 \(j q^{j/2}\)，参数 \(R\) 必须由外部根界提供。Part63HayesPrimeInput:22–25 定义 **HayesSqrtRoots K : Prop**，:31,45,59,80,125 给次数、逆根、迹及 \(k=0\) 到 Part47c.Weil1948Inputs 的桥；:183,217,235,258,281,298,321 处理尖锐素幂、素数、额外剔除、单位值域与桶 Bessel。带 \(H:\mathrm{HayesSqrtRoots}\ K\) 的定理即便三公理审计通过，仍是**以 H 为前提**。Part47cDirichletInput:88–92 也是 Prop 且仅有限模，方向不能反转。
- Part46lFixedPrimeProgressions:118 的 cesaro_mode 可用于下节；:162 的 reciprocal_norm_le_of_trace_bound 要求无常数、所有正整数、双侧模长，不能直接吃“仅足够大倍数的单侧实部”。

## 3. 两条路线共用的半径引理（无需 Kronecker）

有限族 \((\alpha_i)\) 若存在 \(s\ge1,C\ge0,R\)，使每个 \(r\ge R\) 满足
\[
 \Re\sum_i\alpha_i^{sr}\le C(\sqrt q)^{sr}, \tag{A}
\]
则每个 \(|\alpha_i|\le\sqrt q\)。空族平凡。反设 \(\rho=\max_i|\alpha_i|>\sqrt q\)，置 \(z_i=(\alpha_i/\rho)^s\)，取 \(|z_j|=1\)，令 \(u_r=\Re\sum_i z_i^r\)。用 \(0\le1+\Re z_j^r\le2\) 乘不等式得
\[
 u_r+\tfrac12\sum_i\Re\big[(z_i z_j)^r+(z_i\overline{z_j})^r\big]
 \le 2C((\sqrt q/\rho)^s)^r.
\]
左侧所有模式模长至多 1，实部 Cesàro 均值等于常量模式指示，且 \(z_j\overline{z_j}=1\) 贡献至少 \(1/2\)。右侧均值趋零，有限初段无影响，矛盾。这既适用于单个 \(\chi\)，也适用于全体非主字符的逆根不交并。亦可用 \(u_r+|u_r|\le2C\theta^r\) 先得平均绝对值趋零，再用 \(u_r^2\) 的正均值矛盾，但乘一个峰值模式更短。

共用的有限扩域字典：对 \(E=K_j=\mathbb F_{q^j}\)，好点为 \(x\in E,\ M(x)\ne0\)，令
\[
 g(x)=(T-x,1-xZ)\in G_E,\qquad
 N_{E/K}g(x)=\prod_{i=0}^{j-1}\sigma_q^i(g(x)).
\]
\(\sigma_q\) 只抬系数，固定 \(T,Z\)。若 \(x\) 的最小多项式为 \(P\)、次数 \(d\mid j\)，这个范数就是 \(P^{j/d}\) 的射线标签。有限域可分，每个该类 \(P\) 恰给 \(d\) 个点，坏点恰为 \(P\mid M\) 的点。因此
\[
 T_\chi(j)=\sum_{x\ {\rm good}}\chi(N_{E/K}g(x)). \tag{B}
\]
它不是把 \(T-x\) 直接代进基域字符。外部库 Core/NormFiber.sum_normLinear 可作字典部分参考，项目中仍需把 monicIrredFinsetK 和射线值域等式真正接上。

## 4. 路线甲：只用一条固定曲线的一个几何分支下界

在 \(U=\mathbb A^1_K\setminus Z(M)\) 上用 \(Y\in G\) 的各系数作变量，定义 \(C:\sigma_q(Y)=g(x)Y\)。每个 \(K_j\) 点必满足 \(N_{K_j/K}g(x)=1\)，且两解之商被 \(\sigma_q\) 固定，故每个纤维**最多** \(|G_K|\) 个解，根本不需要证明范数核等于 Lang 像。由 (B) 与有限群正交，
\[
 \#C(K_j)\le |G_K|\#\{x\ {\rm good}:N g(x)=1\}
 = q^j-\# Z(M)(K_j)-\sum_{\chi\ne 1,i}\alpha_{\chi i}^j. \tag{C}
\]

**核清分支与 Frobenius 循环。** 在 \(\bar K\) 分解 \(M=\prod_\gamma(T-\gamma)^{e_\gamma}\)，用局部坐标 \(U_\gamma=T-\gamma\)。记 \(Y_\gamma=\sum_{\ell<e_\gamma}y_{\gamma,\ell}U_\gamma^\ell\)，\(y_{\gamma,-1}=0\)。原方程在 \(\gamma\mapsto\gamma^q\) 一步给出
\[
 y_{\gamma,\ell}^{q}=(\gamma^q-x)y_{\gamma^q,\ell}+y_{\gamma^q,\ell-1}.
\]
必须保留这次轮换，不能对固定根只做系数升幂。每个轨道长 \(d\)，取 \(\gamma_t=\gamma_0^{q^t}\)，\(a_t=\gamma_{t+1}-x\) 是 \(U_{\bar K}\) 上单位。逐层按轨道消去后续坐标，回到首坐标的方程是 \(Y^{q^d}=A Y+B\)，
\(A=\prod_{t=0}^{d-1}a_t^{q^{d-1-t}}\) 为单位，\(B\) 只含低层变量。常数层 \(B=0\) 且 \(Y\ne0\)，所以用 \(Y^{q^d-1}=A\)，秩 \(q^d-1\)（包括秩 1）。更高层导数 \(-A\) 可逆，秩 \(q^d\)。其余坐标由单位 \(a_t\) 逐个唯一恢复。无穷位 \(b_0=1,\ b_i^q-b_i=-x b_{i-1}\)，每层秩 \(q\)、导数 \(-1\)。总秩
\[
 D=q^k\prod_{\text{轨道}}(q^d-1)q^{d(e_\gamma-1)}=|G_K|\ge1 .
\]
故 \(C_{\bar K}\to U_{\bar K}\) 有限 étale、非空。光滑曲线上不可约分支两两不交，任一几何分支既开又闭；其投影有限且 étale，像闭且开，故支配整个连通底。选一分支，由有限个代数系数可在某 \(K_s\) 定义，记为 \(C_0\)。无需全体几何连通。

**核清边界。** 将 \(\mathbb P^1\) 在该几何整函数域中正规化，得光滑射影曲线 \(\bar C_0/K_s\)，到直线的有限态射次数 \(D_0\le D\)。在 \(U\) 的原像**正好**为 \(C_0\)：原来有限且正规，已是该开集上的正规化。因而至多删去 \(D_0(1+\# Z(M)(\bar K))\le D(1+\deg M)\) 个几何点，且每个保留点在原 \(C\) 上唯一出现。边界不随扩域次数增长。没有另欠一个“重叠支”损失。

唯一深输入可取 [Bombieri, *Counting points on curves over finite fields*, §I](https://www.numdam.org/article/SB_1972-1973__15__234_0.pdf#page=2) 中一般 Weil 曲线下界：
\[
 \# C(K_{sr})\ \ge\ q^{sr}+1-2g(\bar C_0)q^{sr/2}-D(1+\deg M).
\]
与 (C) 结合得到 (A)，全体非主根同时受控。这里 \(s,D,g\) 只须固定有限，不需精算亏格。**本项目并未给出任意曲线 Weil 下界的 Lean 实例**；椭圆曲线 Hasse 或单 Kloosterman 不能补上此处。

如坚持 Artin 路线，另须构造对这组有限/无穷射线标签有正确 Frobenius 的几何阿贝尔覆盖，证明与该系数多项式的 Euler 因子恒等、主特征的几何极点及删除 \(M,\infty\) 的局部因子（未分歧删除项的逆根模为 1；分歧项按惯性不变量处理），再由曲线 Weil 排除其余大根。仅说“类域论等价”或只给本原有限模不够。(C) 省去了这个额外识别。

## 5. 路线乙（建议优先）：只用分裂塔的上界和一侧正权

[Zhang，作者说明及精确形式化陈述](https://rz.edu.pl/papers/hayes-characters-square-root-bound) 与 [论文 §§2–5](https://rz.edu.pl/html/hayes-characters-square-root-bound/) 以 \(\mathbb F_3\) 为最终底域；不能把其结果直接实例化到特征二。下面从其**泛特征**分裂塔计点上界出发，去掉绝对范数满射和相对范数满射两个中间要求。下列简化是这里的推导，非原文引文。

选偶数 \(s\ge2\) 使 \(F=\mathbb F_{q^s}\) 分裂 \(M\)，例如各不同不可约因子次数的乘积乘 2。记 \(Q=q^s=2^f\)，\(f=as\)，\(E=\mathbb F_{Q^r}\)，\(S=2^{fr/2}\)；\(\sigma=\sigma_Q\) 不再轮换中心。设
\[
 H_L=\prod_{\gamma\in Z(M)}(L[U]/U^{e_\gamma})^\times
       \times(1+ZL[Z]/Z^{k+1}),\qquad L=F,E .
\]
用 \(T=\gamma+U\) 作 CRT，\(G_L\simeq H_L\)。令 \(a(x)\) 为 \(g(x)\) 的分裂坐标，\(N_r a=\prod_{j<r}\sigma^j(a)\) 落在 \(H_F\)。\(N_0:H_F\to G_K\) 由 CRT 逆变换后取 \(\prod_{i<s}\sigma_q^i\) 给出；它在商环的降域成立，因为取模 \(M\) 的唯一次数代表被 \(\sigma_q\) 固定，顶位同理。只要同态和 \(N_0N_r a(x)=N_{E/K}g(x)\)，**不需要** \(N_0\) 满射。注意 \(N_0\) 不能在拆开的中心上忘记轮换。

令 \(B_h=\#\{x\ {\rm good}:N_r a(x)=h\}\)，\(J=|H_F|=Q^k\prod_\gamma (Q-1)Q^{e_\gamma-1}\)。若 \(B_h>0\)，选任一原像 \(x_0\)，令 \(c=a(x_0)\)。同纤维任意 \(x\) 都使 \(u=a(x)c^{-1}\) 满足 \(N_r u=1\)。每个截断因子单独令
\[
 U_0=1,\quad U_i=\prod_{j<i}\sigma^j u,\qquad
 Y(t)=\sum_{i=0}^{r-1}U_i^{-1} t^{Q^i}\quad(t\in E).
\]
由 \(U_r=1,\ t^{Q^r}=t\) 得 \(\sigma Y=uY\)。常数槽是非零多项式（一次项系数 1），次数 \(Q^{r-1}<|E|\)，故可选 \(t\) 使之非零，给出单位解。各因子允许不同 \(t\)；顶位因子的常数被 \(\sigma\) 固定，再除以该常数得到常数 1 的解。乘整个 \(H_F\) 得 \(J\) 个解。因而对每个实际有质量的 \(h\)，
\[
 J B_h\ \le\ \#\{(x,Y):x\ {\rm good},\ Y\in H_E,\ 
                   \sigma(Y)/Y=a(x)c^{-1}\}. \tag{D}
\]
空纤维直接估零。故无须为每个不出现的 \(h\) 构造 \(c_h\)，也无须证明整个相对范数满射。

**所需计点定理的完整接口。** 对每个这样的 \(c\in H_E\)（可依赖 \(r,h\)）及足够大 \(r\)，(D) 右侧至多
\[
 S^2+(2D_*+4)S+2J,\qquad
 D_*=1+J(t+1)\Big[Qk^2+\sum_\gamma(Q+Q(e_\gamma-1)^2)\Big],
\]
其中 \(t\) 为不同中心数，\(S\ge D_*^2+6D_*+5\)。这是分裂塔 Stepanov–Bombieri 上界，常数对扭曲统一；不是对未分裂的原曲线逐中心套界。\(Q=2^f\) 的特征参数须填 \(p=2\)，不可把 \(Q\) 本身填进 p。选大的偶数 \(s\) 是为 \(S\) 为整次 Frobenius，不要求所有扩域度。

**省去最重的底域范数满射。** 取任意非主 \(\chi\)，定义
\(w(h)=1-\Re(\chi\circ N_0)(h)\ge0\)。
正交给 \(\sum_h w(h)\le J\)：拉回为主时和为 0，非主时为 \(J\)。只需上界，故不必先证明拉回非主。结合 (B)、(D)，
\[
\begin{aligned}
 -\Re T_\chi(sr)
 &=\sum_h w(h) B_h-(S^2-t)\\
 &\le (2D_*+4)S+2J+t .
\end{aligned}
\]
这里 \(t\) 个不同中心都已在 \(F\)，重复根不按重数扣。由非主 \(T_\chi(sr)=-\sum_i\alpha_i^{sr}\) 得到 (A)，第 3 节完成半径结论。甚至当拉回是主角色时不等式仍成立；若主值真能一直发生，已与非主原多项式的迹矛盾。无须先排除。整个逻辑只在计点后取一侧实部，不能把 \(w\) 改成有符号实部再逐项乘上界。

### 5.1 源码复用精确范围

文献核对采用 [Zhang 的 palomar 固定修订 41ed23dbe570583c4152585598e7f11bce595778](https://github.com/ryzfsu/hayes-characters-square-root-bound/tree/41ed23dbe570583c4152585598e7f11bce595778)。该分支源文件在仓库根下 HayesCharacters/ 而非 main 的 lean/ 目录；代码 Apache-2.0，文章 CC BY 4.0。若移植必须保留其许可、署名和改动说明。本项核对只涉及源码阅读，未执行外部代码或编译该库。该预印本的最终声明为 ZMod 3、Lean 4.35.0-rc4；当前库是 4.36.0，外部通过不等于这里通过。

1. [MovedTowerPointBoundBridge:2480–2500](https://github.com/ryzfsu/hayes-characters-square-root-bound/blob/41ed23dbe570583c4152585598e7f11bce595778/HayesCharacters/MovedTowerPointBoundBridge.lean#L2480-L2500) 的 sum_splitLang_le_of_isDomain 是 (D) 右端的泛素特征上界。附加条件包括固定子域嵌入及基数、\(S\) 是当前特征的幂、上面的门槛、每个可用动坐标上的塔环为整环。内部 F3MomentsEngine:116 的 rationalPointCount_le 本身不要求三元域。
2. [ProductTowerDomain:678](https://github.com/ryzfsu/hayes-characters-square-root-bound/blob/41ed23dbe570583c4152585598e7f11bce595778/HayesCharacters/ProductTowerDomain.lean#L678) genericProductTower_isDomain 是泛特征，要求代数闭域、次数幂及中心互异。[MomentClosure:27–145](https://github.com/ryzfsu/hayes-characters-square-root-bound/blob/41ed23dbe570583c4152585598e7f11bce595778/HayesCharacters/MomentClosure.lean#L27-L145) 的比较单射与 genericClosureDomainHyp_proved 及 FullBoxMomentsClosure:31–35 的 GenericClosureDomainHyp 也是泛特征；拆出这些段落，再用 MovedTowerDomainDescent:160 的 movedTower_isDomain_of_closureGeneric 证明相应的整环性质。**不能**只引用塔上界而漏掉这个域性前提。
3. 上述 MovedTowerPointBoundBridge、ProductTowerDomain、MovedTowerDomainDescent 在该修订的仓库内 import 闭包共 19 个 Lean 文件、13,569 行，静态未见显式 ZMod 3 / CharP E 3 / GaloisField 3 实例约束；整棵仓库 59 个 .lean 文件、21,371 行。19 不含上一条需单独取出的比较段，也不含字典及项目桥。目录名 F3 不说明定理的真实量词；反过来不可将含 F3 的最终结果当作泛特征证明。
4. 可借 [Core/NormFiber:21–30](https://github.com/ryzfsu/hayes-characters-square-root-bound/blob/41ed23dbe570583c4152585598e7f11bce595778/HayesCharacters/Core/NormFiber.lean#L21-L30) 的 normLinear、sum_normLinear 做 (B) 的字典。仍须核对最小多项式幂与 Frobenius 乘积、有限模非单位为 0、反转顶位、射线值域和 tr / norm 记号。WildSplitCRTDict:1439 的 card_lang_fibre_eq 虽有泛 \(p,f\) 参数，仍直接带 ZMod 3 底域；WildQuotientNormSurj:460,937 的相应素幂与全模满射也固定特征三，不应原封调用。
5. **最小可并行模块**：① 一侧 Cesàro 半径与 IsRoot 反推；② (B) 的有限扩域字典；③ 泛截断单位范数核显式解及 \(J\) 个平移；④ \(N_0\) 降域同态、相容 CRT 与顶位字典；⑤ 移植泛计点闭包和比较单射，适配 (D)、域性和参数；⑥ 通过正权、(A) 构造 HayesSqrtRoots K，整合已有 trace / witness_bessel 接口。①③不需要等⑤。若走路线甲，⑤改为单分支 Weil 下界，③④可省，但要补相应几何与计数。脚本只检验②③④的有限样本。

## 6. 小型反审（不作为渐近证明）

取 \(K=\mathbb F_2,\ F=\mathbb F_4,\ M=(T^2+T+1)^2,\ k=2\)。选 \(\omega^2+\omega+1=0\)。对 \(P\) 单位，\(b_1,b_2\) 为前两顶位，使用 \(\chi(P)=(-1)^{\operatorname{Tr}_{4/2}(P'(\omega)/P(\omega))}i^{b_1+2b_2}\)。这同时使用非约化有限模和深度 2 的四阶顶位角色。有限槽的对数导数乘法变加法，顶位乘积的二进制进位与 \(b_1b_1'\) 项相消。直接遍历 \(H_F\) 的 2,304 个元素得 \(\sum_h w(h)=2,304\)。在每个命中类用首个 \(x_0\) 作扭曲，逐 \(x\) 核验三个截断因子显式解；用独立首一系数 Newton 递推核对 (B) 和正权恒等式。

|r|扩域模（二进制掩码）|好点数|命中类|最大类大小|\(T_\chi(2r)\)|
|---:|---:|---:|---:|---:|---:|
|1|0x7|2|2|1|0|
|2|0x13|14|8|2|6|
|3|0x43|62|22|3|−18i|
|4|0x11b|254|68|4|−18|
|5|0x409|1,022|206|5|−70i|
|6|0x1009|4,094|698|6|162|

6 个模分别遍历所有次数不超过一半的非恒定二元因子，均不可约。合计 5,448 个好点、1,004 个实有纤维、16,344 个因子解。小域不在塔计点渐近门槛内，此表不验证深估计、全域结论或 Lean 实例。

<details><summary>独立重放（Python 3，无第三方库）</summary>

```python
# Standalone finite audit; standard library only.
from itertools import product
from collections import Counter
def field(d):
    def rem(f,g):
        while f.bit_length()>=g.bit_length(): f^=g<<(f.bit_length()-g.bit_length())
        return f
    def mul(a,b):
        c=0
        while b:
            if b&1:c^=a
            b>>=1;a<<=1
            if a&N:a^=p
        return c
    def pw(a,n):
        y=1
        while n:
            if n&1:y=mul(y,a)
            n>>=1;a=mul(a,a)
        return y
    N=1<<d
    for p in range(N+1,2*N,2):
        if any(not rem(p,g) for g in range(2,1<<(1+d//2))):continue
        break
    else:raise AssertionError('field')
    return mul,pw,N,p
for r in range(1,7):
    m,pw,N,mod=field(2*r)
    sq=lambda a: m(a,a)
    inv=lambda a: pw(a,N-2)
    F=[i for i in range(N) if pw(i,4)==i]
    assert len(F)==4
    a,b=F[2:]
    assert sq(a)==b and sq(b)==a and a^b==1
    def tr(t):
        t=t^sq(t)
        assert t in (0,1)
        return t
    # h=(values at a,b and two first derivatives; two leading digits)
    def mul(x,y):
        A,A1,B,B1,c,d=x;P,P1,Q,Q1,e,f=y
        return (m(A,P),m(A1,P)^m(A,P1),m(B,Q),m(B1,Q)^m(B,Q1),c^e,d^f^m(c,e))
    def inverse(x):
        A,A1,B,B1,c,d=x
        return (inv(A),m(A1,sq(inv(A))),inv(B),m(B1,sq(inv(B))),c,d^sq(c))
    def frob(x):
        return tuple(pw(t,4) for t in x)
    def wt(x):
        A,A1,B,B1,c,d=x
        lin=m(A1,inv(A))^sq(m(B1,inv(B)))
        z0=tr(c);z1=tr(d)^m(c,sq(c))
        assert z1 in (0,1)
        return (1j)**(z0+2*z1+2*tr(lin))
    def make_y(U,top):
        # U=(u_0,u_1,...) known norm-one. Prescribe y by Hilbert 90.
        L=len(U)
        def times(A,B):
            H=[0]*L
            for i,a0 in enumerate(A):
                for j,b0 in enumerate(B[:L-i]):H[i+j]^=m(a0,b0)
            return H
        def fr(A):return [pw(t,4) for t in A]
        def recip(A):
            H=[inv(A[0])]+[0]*(L-1)
            for i in range(1,L):
                for j in range(i):H[i]^=m(H[0],m(A[i-j],H[j]))
            return H
        R=[1]+[0]*(L-1);V=U;arr=[]
        for i in range(r):
            arr.append(recip(R));R=times(R,V);V=fr(V)
        assert R==[1]+[0]*(L-1)
        for c in range(1,N):
            y=[0]*L;t=c
            for v in arr:
                for j in range(L):y[j]^=m(v[j],t)
                t=pw(t,4)
            if y[0]:break
        assert y[0]
        if top:y=[m(t,inv(y[0])) for t in y]
        assert fr(y)==times(U,y)
    grp=[t for t in product(F,repeat=6) if t[0] and t[2]]
    assert len(grp)==2304
    assert sum(1-wt(t).real for t in grp)==2304
    cnt=Counter();reps={}
    for x in range(N):
        if x in (a,b):continue
        t=(a^x,1,b^x,1,x,0)
        y=(1,0,1,0,0,0)
        for _ in range(r):y=mul(frob(y),t)
        assert frob(y)==y
        u=mul(t,inverse(reps.setdefault(y,t)))
        make_y(u[:2],False);make_y(u[2:4],False);make_y((1,)+u[4:],True)
        cnt[y]+=1
    # Full F2 polynomial Euler trace from its monic coefficients.
    def value(f):
        z=0;dz=0;j=f.bit_length()-1
        for t in reversed(range(j+1)):
            dz=m(dz,a)^z
            z=m(z,a)^((f>>t)&1)
        if not z:return 0
        return (1j)**((((f<<1)>>j)&1)+2*(((f<<2)>>j)&1)+2*tr(m(dz,inv(z))))
    c=[sum(value(f) for f in range(1<<j,2<<j)) for j in range(6)]+[0]*(2*r+1)
    T=[0]
    for j in range(1,2*r+1):T.append(j*c[j]-sum(c[j-i]*T[i] for i in range(1,j)))
    assert sum(n*wt(x) for x,n in cnt.items())==T[2*r]
    assert sum(n*(1-wt(x).real) for x,n in cnt.items())==N-2-T[2*r].real
    print(r,hex(mod),N-2,len(cnt),max(cnt.values()),T[2*r])
```

</details>
