# 变移位 h 的局部相位强反审

**量词。** K=F_q，q=2^f 固定，n→∞；每次取任意固定的非零 h=h_n∈K[T]、deg h<n。以下结论在这些 h 上一致，适用于通常的局部可容许子集；在同一求和内部 h 不得依赖 D、M、π、W 等变量。本稿只检查实际 μ 的长短轴、导子、掩码和局部相位，不自动给出其余全局步骤。

**结论。** 原固定移位草稿逐字推广会在三处出错：偏移多项式的次数、低端两导子不相交的证明、以及沿整模 h 冻结自由度。下列修补保留固定线性次数余量，不需要新增深层估计。没有据此发现对最终渐近命题的反例。

## 1. 最早失效式与导子首系数

设 X=DA，X+h=MF，(DM,h)=1，(D,M)=1，deg D=d、deg M=ℓ，a=n−d−ℓ，A=a*+MW，W 首一 a 次，a*=h/D mod M 的标准剩余（M=1 时取零）。则

    F=DW+h₂,     h₂=(Da*+h)/M.

**错误**：deg h₂<d。例：q=2，M=1，D=T³+T+1，h=T^{n−2}(T+1)，n≥5。h 非零、可容许且与 D 互素，然而 deg h₂=n−1。正确的统一上界是 deg h₂≤n−ℓ−1=a+d−1。对于低端两行 A=MW+a*, F=DW+h₂ 也只有相应的“比所在行最高次至少少一次”，不要求偏移小于斜率次数。

写某行 B=L W+b，L=s²Q 首一，Q 为首一无平方因子核（可与 s 不互素），deg b<a+deg L。令 r=deg π，π 首一不可约，a+r 奇，k=(a+r−1)/2，t=k+deg(sQ)。则

    πQB=E²+T C²,    C=sQ U_π(W)+v,
    U_π=√((πW)′),    v=√((πQb)′).

主乘积 πQB 首一且度 2t+1；πQb 的次数 ≤2t，最高可能的 2t 偶次项导数为零，故 deg v≤t−1，C 仍然首一 t 次，deg E≤t。这是对 deg h=n−1 也有效的必要核验。K≠F₂ 时分裂须逐系数开平方，不能把非首一 Δ 当成首一标签，详见 even-field-phase-audit.md。

又 (b,L)=1，因为Da*+Mb* = h（b*=h₂），各 L 与 h 互素。π∤L 时 C²≡πQ′ b mod Q 是单位；长轴上 b=h₂≡h/M mod Q。比较同一 Q 下两个射线标签时有 πh/M≡π′h/M′ mod Q，仍能消去固定 h；仅需 (h,Q)=1，不需 deg h 小。π∤B 的例外在全部 W 上概率 q^{-r}（a≥r），晚些沿 W=W₀+πx² 固定不变。就此 μ(B)=μ(πQ)μ(πQB)，在非平方自由 B 上也成立。

## 2. 两导子的共享目标：真实反例与修正

**低轴反例。** q=2，D=M=1，取任意与 T²+T 互素的不可约 π，度 r，取

    h=π(T²+T)²,    n>r+4,    n+r 奇.

该 h 是非零可容许移位。两行 C₀=√((πW)′)、C₁=√((π(W+h))′) 完全相同，因为 πh 是平方。即使满足 π∤W(W+h)，也不能使一个目标素只出现在第一行。此反例击穿“π∤DM 已经足够”及“h 必有一次线性因子”的简写，不是双素猜想反例。

**修复。** 选择 π∤DMh，且两轴均如此。π|h 的轴至多 n/r 条，占同次数轴的 O(n q^{-r})；r=⌈log₂ n⌉²+O(1) 时可达任意负次幂，r 为固定线性次数时指数小。对固定 D,M 不依赖 W。低轴交叉式

    [(s₁Q₁v₀+s₀Q₀v₁)/(s₀Q₀s₁Q₁)]² = (πh/(DM))′

右端非零，因为 π 处赋值为 1；即使 h 自身是平方亦然。长轴 Cauchy 比较 D_i=s²Q_i，Q₀≠Q₁，a* 共用，得到

    [(Q₁v₀+Q₀v₁)/(Q₀Q₁)]²
      = [πh(Q₀+Q₁)/(M Q₀Q₁)]′.

取仅在一个 Q_i 出现的素，由 (Q_i,πMh)=1 知分式在此有简单极点，导数非零。两式的交叉分子次数均 O(n)，因此同一目标素 P 同时整除两导子时只能来自 O(n) 个固定候选。P 的次数 ρ 是固定线性量，deg s≪ρ，且 C_i 在 Q_i 处为单位；对每个可行 P，均匀 U 命中的概率是 q^{-ρ}。总坏概率 O(n q^{-ρ})，不必假设 h 低次或无重因子。可从见证素集合统一剔除 P|h；每个线性次数仅少 O(n/ρ) 个素，对参考密度及射线 RH 估计都是可支付误差。

## 3. 严禁在低轴整模 h 冻结

以 h=T^{n−2}(T+1) 为例，整模 h 的次数几乎 n，但低轴 m=(a−r+1)/2 仅约 n/2。即使改整模 rad h 也可能失败：h=T(T+1)P，P 不可约度 n−3，则 deg rad h=n−1。前者说明整模冻结浪费，后者说明只改平方自由核仍不够。

长轴通过外部权 α(A) 乘 1_{(A,h)=1}，同时 β(D), c(M,·) 限制 D,M 为单位；无须沿纤维冻结 h。α 在固定 D mod M 的首次 Cauchy 之前只依赖 A=a*+MW，仍为可分输入。若有 S61 的粗糙核心，在展开前把带内 p|h 从素集合移除（在 J 上它们不可能整除任何变量）。这样才可在非负 T5 步骤丢 J 和使用异侧 CRT 互素性，改动 Euler 因子总量 O(n q^{-30u⁴})。

低轴方程如 §1，在合格的 U_π 纤维 W=W₀+πx²、x∈V_m 上取

    J=1_{(X,h)=1}=∑_{R|rad h} μ(R) 1_{R|A},
    A=a*+M(W₀+πx²).

由于 (πM,R)=1，R 平方自由，x↦x² 在 K[T]/R 上是双射，所以每个条件恰好给 x 的一个余类。度 ≤m 时占比 q^{-deg R}，否则至多 q^{-m}。令 t₀ 为小于所有目标素次数的固定正线性量，也小于可余出的分箱裕量。此时逐纤维

    E_x |J−∑_{R|rad h, deg R≤t₀} μ(R)1_{R|A}| ≤ τ(h) q^{−min(t₀+1,m)}.

对所有 deg h<n 一致 τ(h)=q^{o(n)}：按 (log_q n)/2 切开，小素有 O(√n) 个，每项至多 n+1；大素总重数 O(n/log_q n)。短 R 直接把原 Z=T²∏sqfull(C_i)² 扩为 ZR（可用最小公倍式），各余类中 J 的该项恒定，且目标 P∤ZR。费用只在指数小的好纤维分箱估计上乘 τ(h)。例如 d,e≤.11n，r=⌈log₂ n⌉²+O(1)，m≥.39n−o(n)，每行选择一个见证素度 deg L_i+⌊.02n⌋+O(1)，两度互异，总度 <m。残次 ≤m−.019n，H=⌊.001n⌋，t₀=⌊.001n⌋，deg ZR≤.005n+2，仍可保留 ≥H 的箱方向和目标完整叶；若使用其他见证参数，只取 t₀≤min(H,ρ₁/2) 即可。

**顺序关键**：上述展开只在两见证主项的好纤维上采用；S_err、π=τ、π|h、平方尾和纯多项式节省的 Cauchy 对角一直使用 |J|≤1，不能先花 q^{o(n)} 再仅凭任意负幂结账。未额外假设 h 单位类只有一个。

## 4. 有限反审（不外推渐近）

下列脚本对 F₂、n=12 的全部 1,023 个非零可容许 h 复算。2,046 个低轴里 254 个 π|h，14 个确实导子完全重合，剔除后无一重合；余下检查 17,608 个 R 类与 57,344 个 x 点。766 个样例中截断 J 并不精确，直接上界全部成立。长轴 2,205 个合格样例有 2,202 个不满足原 deg h₂<d，1,104 个 deg h=n−1，39 个 h 为平方，所有修复后的导子次数及交叉非零恒等式均通过。此为公式检查和明确反例，非任一极限论断的证据。

```python
from collections import Counter
from functools import lru_cache
def deg(a): return a.bit_length()-1
def mul(a,*xs):
    for b in xs:
        z=0
        while b:
            if b&1:z^=a
            a<<=1;b>>=1
        a=z
    return a
def dv(a,b):
    z=0
    while deg(a)>=deg(b):
        k=deg(a)-deg(b)
        z^=1<<k;a^=b<<k
    return z,a
def rem(a,b):return dv(a,b)[1]
def gcd(a,b):
    while b:a,b=b,rem(a,b)
    return a
def odd(a):
    z=0
    for i in range(1,deg(a)+1,2):z|=((a>>i)&1)<<(i//2)
    return z
@lru_cache(None)
def raddiv(a):
    ds=[(1,1)]
    for j in range(1,deg(a)//2+1):
        for p in range(1<<j,2<<j):
            if rem(a,p):continue
            ds += [(mul(d,p),-sgn) for d,sgn in ds]
            while not rem(a,p):a=dv(a,p)[0]
    if a>1:ds += [(mul(d,a),-sgn) for d,sgn in ds]
    return ds
n=12;W=1<<n;low=Counter();high=Counter()
for h0 in range(1,1<<(n-2)):
    h=mul(6,h0)
    assert deg(h)<n and not rem(h,6)
    for pi in (11,13):
        low['axis']+=1
        c0=odd(mul(pi,W));c1=odd(mul(pi,W^h))
        assert deg(c0)==deg(c1)==7
        if not rem(h,pi):
            low['removed pi|h']+=1
            if c0==c1:low['collapsed']+=1
            continue
        assert c0!=c1
        low['deg h = n-1']+=deg(h)==n-1
        low['h square']+=not odd(h)
        m=5;t=2
        xs=[W^mul(pi,x,x) for x in range(1<<m)]
        ds=raddiv(h)
        cut=0;full=0
        for R,sgn in ds:
            hits=sum(not rem(Y,R) for Y in xs)
            if deg(R)<=m:assert hits==1<<(m-deg(R))
            else:assert hits<=1
            if deg(R)<=t:cut+=sgn*hits
            full+=sgn*hits
        assert full==sum(gcd(Y,h)==1 for Y in xs)
        assert abs(full-cut)<=len(ds)*(1<<(m-t-1))
        low['mask classes']+=len(ds)
        low['mask points']+=len(xs)
        low['truncation not exact']+=cut!=full
    Q0=11;Q1=13
    for pi in (19,25,31):
        if gcd(mul(Q0,Q1,pi),h)!=1:continue
        X=1<<9
        v0=odd(mul(pi,Q0,h));v1=odd(mul(pi,Q1,h))
        c0=odd(mul(pi,Q0,mul(Q0,X)^h))
        c1=odd(mul(pi,Q1,mul(Q1,X)^h))
        assert deg(c0)==deg(c1)==9 and deg(v0)<9 and deg(v1)<9
        B=mul(Q1,v0)^mul(Q0,v1)
        assert B and B==odd(mul(pi,h,Q0,Q1,Q0^Q1))
        high['axis']+=1
        high['deg h2 >=d']+=deg(h)>=3
        high['deg h=n-1']+=deg(h)==n-1
        high['h square']+=not odd(h)
print(dict(low));print(dict(high))
```
