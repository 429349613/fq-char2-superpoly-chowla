# 全偶域第二审：真实 μ、绝对迹、完整 Δ 与首系数反例

**结论。** 设 K=F_q，q=2^f 固定，h∈K[T] 固定非零；只审查长轴及短轴的特征二局部机制，不假定全局端点成立。对首一乘积，Part41e → Part41a → Part41c 的三个接口确实支持普通有限偶域；局部阶段没有发现未付出的次数损失。但在 F₄ 已有两处**真实反例**：仅以首一化 Δ 作标签不能恢复第二根轴；把导子首一化却不缩放偶部也会改变 μ。按以下做法均可规避。尚未对新命题做 Lean 内核复编。

## 1. 两个首系数反例和修补

设 K=F₄=F₂[ω]/(ω²+ω+1)，h=T²+T，

    π=T³+ω,  τ₁=π+h,  τ₂=π+ωh.

三者均不可约（逐个代入 F₄ 四个元素无根）且与 h 互素。令 Δ(π,τ)=√((πτ)′)，平方根在 K[T] 中取。直接微分得

    Δ₁=T²+ω²,    Δ₂=ω²T²+ω=ω² Δ₁.

故 π 相同、首一化 Δ 相同、τ 不同。实际余类标签也可完全重合：r=3, a=6, k=4, m=2, D=T⁴+T²+ωT+ω² 不可约，M=1，U=T⁴。两轴给同一 ΔV₂，C=DU+√((πDh)′)，g₁=(C,Δ)=1，首一化有限模均为 DΔ₁，δ=r−1−deg Δ=0，C mod DΔ₁=ωT+T³+ω²T⁴。这里选择的是同一个 π 侧的标签；两组 τ 侧的匹配标签不必相同。这是“首一化后仍单射”的反例，不是 Bessel 估计反例。

**修补。** 分桶键保留原始多项式 Δ∈V_r∖{0}，桶数至多 q^r−1；只允许将用于 Hayes 字符的理想生成元首一化。固定 π 与**完整** Δ 后，若两 τ 给同一个值，则 π(τ₁+τ₂) 导数为零，由有限域完美性它是平方。因 π 不可约，π|τ₁+τ₂；又两者均首一同次，故相同。若坚持只用首一化 Δ，必须先承认原轴至多 q−1 重，然后按每个首系数拆桶或在 Bessel 中支付重数；固定 q 时仅为常数。

第二个反例：E=T+1, C=ωT。原多项式 E²+T C² 乘 ω 后是

    T³+ωT²+ω=(T+ω²)(T²+T+ω²),    μ=+1.

二次因子的常数项绝对迹为 1。若只将 C 改成 T，则得到 T³+T²+1，μ=−1（该三次式在 F₄ 无根）。正确归一化是 E 和 C 同除以首系数 c，即整行除以 c²；μ 对非零常数倍不变。这里必须区分“导子 C 首一归一”和“理想 (Δ) 生成元首一归一”。实际首一乘积的奇次行自动给首一 C，不需要另行缩放。

## 2. 真实 μ 行与平方冻结

令 V_j={deg<j}。对 B=Σ b_iT^i，记

    B₀=Σ √b_{2i} T^i,   B₁=Σ √b_{2i+1} T^i,   B=B₀²+T B₁².

分裂对加法线性，**不**对 K-标量线性；(cB)_i=√c B_i。U_π(W)=√((πW)′) 在 W→W+τ y² 时改变 Δy，恰好是 Δy 而非 Δ√y。π 不可约首一，deg π=r；W 首一度 a，a+r 为奇数，k=(a+r−1)/2，m=(a−r+1)/2>0。核是 π V_m²，有 q^m 个点，U_π 均匀覆盖 q^k 个首一值。π≠τ 的匹配余类有 q^{r−1} 个，每类两侧各 q^m 个点，直积是完整联合像；不要求 U_π 为 K-线性。这一点使 F₂ 的余类计数在 F_q 仍成立。

为避免混淆，用 Q 表示首一无平方因子核，L=s² Q，B=LW+b，(L,b)=1，deg b<deg L+a。要求 π∤LB。则 πQ 无平方因子且与 B 互素，因而

    μ(B)=μ(πQ) μ(πQB),    πQB=E²+T C²,
    C=sQ·U_π(W)+√((πQb)′),     deg C=k+deg(sQ).

这里也允许 (s,Q)≠1；乘积第一式在 B 非平方自由时仍为 0=0。πQB 首一奇次保证 deg E≤deg C 且 C 首一。W=W₀+πx² 沿纤维变动时 C 不动，E 变为 E₀+πsQx。C²≡πQ′ b mod Q，因此 (C,Q)=1。两不同短核 Q₀,Q₁ 的主轴交叉导数采用微分 π h (Q₀+Q₁)/(M Q₀Q₁)；按 (Q_i,πhM)=1，有仅在一侧出现的素因子处为一阶极点，所以不为零。低端双斜率的对应式为 (πh/(DM))′；排 π|DMh 后由 π 处奇赋值保证非零。这些论证不要求 h 是平方自由多项式。

冻结必须用

    Z=T² ∏ᵢ sqfull(C_i)²,    sqfull(C)=∏_{v_P(C)≥2} P^{v_P(C)}.

不是重素的无重根积，也不是除去所有平方的核。若 ΔE 为 sqfull(C)² 的倍数，则两个分裂分量的变化都是 sqfull(C) 的倍数，因 (A²B)_i=A B_i；由 Part41e 的周期公式，全部重素相位固定。T² 也显式保留，不能省去。允许以倍数扩充 Z 来冻结 h 单位掩码和两个 o(n) 次短标记条件；只须总次数 ≤4H+2+deg h+o(n)，且目标素 P 不整除新冻结模。对 K≠F₂，(X,h)=1 **并不等价**于 X≡1 mod h；冻结后应取实际单位指示，或按所有单位类分开，不能强设一类。沿 x≡x₀ mod Z，π∤B 的掩码已由 W=W₀+πx² 保证整条纤维恒定。以上论断给的是实际 μ，不是 λ 或输入只在无平方自由子集上成立的替代行。

## 3. 绝对迹与分箱三次叶

设 P∥C，E_P=K[T]/P，Q_P=|E_P|=q^{deg P}，取 t=T mod P，d=C₁ mod P≠0。真实简单素相位为

    0                                    若 P|E；
    (−1)^{Tr[(E₁+t^{1/4}d)^3/(d²√E)]}    否则。

Tr 是 E_P→F₂ 的**绝对迹**，E₁ 是上节逆 Frobenius 奇部，不能直接读取奇数项系数。即使 f 或 f·deg P 为偶数，Tr(1)=0 也不意味着 Tr 恒零。无穷位因子由奇次确定：

    (−1)^{1+ f·(l+cn(2l+1))},   l=deg C,
    cn(s)=binom(s,2)+binom(s,3)+binom(s,4) mod 2.

它可不同于 F₂ 时的号，但在每一冻结行上是常数。此式与重素常数来自 Part27a2B / Part41e，简单相位来自 Part27a3A。

对一个非目标箱 B₀，取可变参数 y 的子群 B₀V_{m₀−deg B₀}，其中 m₀=m−deg Z。箱内每个素的 E mod P 保持恒定，所以零点掩码不动；在非零点上分母不变，E₁ 是仿射加性函数。立方 x³=x·x² 在二元线性空间上次数至多 2，因此同一箱的三次差分等于 1。含零点的因子按 Part41a 拆为不变掩码乘单位扩展相位，不能把极点处的 0 当成 ±1。S=3×箱数，损失指数 2^S=8^{箱数}，不应替成 q^S。

目标取 P∥C₀，P∤C₁（此处下标表示行号），P∤πsQZ，所有非目标箱与 P 互素。每个箱的 pole 增量是相应移位乘非零斜率后在 E_P 取平方根；它是 F₂-线性，不必 K-线性。单次最大原子概率 q^{-min(deg P,m₀−deg B₀)}。若此最小维数均 ≥H，S 个独立抽样产生 F₂ 线性相关的概率 ≤(2^S−1)q^{-H}。保留 F₂ 张成空间 V，不把 2^S 个角点误换为 q^S 个。

独立情形分 y=y₀+Pz，要求 m₀−deg P≥deg P。叶斜率 A=πsQZP 恰有 P∥A；(Az)₁ mod P 满足其平方为 A′z mod P，故等重遍历 E_P。有极点时整叶为零；否则 η∉V，叶内三次系数为

    a=d^{-2} Σ_{v∈V} (η+v)^{-1}
     =d^{-2} L_V′(η)/L_V(η) ≠ 0,   L_V(X)=∏_{v∈V}(X+v).

L_V 是根互异的二元线性化多项式，导数为非零常数。完整和迹相位为 Tr(aw³+bw²+cw+e)。以 u 平移后，w 的线性系数在迹下化为 au²+√(au)。正交性要求该数为零，平方后得到 a²u⁴+au=0，至多 4 根，所以完整和平方 ≤4Q_P。于是好纤维给出

    [(2^S−1)q^{−H} + 2q^{−deg P/2}]^{1/2^S}.

当 S 固定，H 和 deg P 均有正线性下界时是指数节省。F₄ 本身可出现模长 4 的完整三次和；在小剩余域上没有无条件严格节省，必须保留目标素线性次数这一点。

## 4. 使用范围、来源与有限对抗试验

本审计对固定有限偶域、具有上述互素与次数余量的两行有效。若 h 随 n 增长，尤其 deg h 不再是 o(n)，本审计不担保冻结和分箱预算；不从本地引理推断整个分布结论。射线 RH、全局局部因子、对角和半端筛分别需要独立核查。

源码定位，均为固定版本：

- [Part27a1，逆平方根、分裂、μ](https://github.com/CappuChira/fq-char2-full-chowla-collapse/blob/14025b636c5397ba9719350473e1b0e2361b17de/lean/Char2Chowla/Part27a1FrobSplitAndMobiusFq.lean#L222-L413)；[Part27a2B，oddInfSignK 与奇次行](https://github.com/CappuChira/fq-char2-full-chowla-collapse/blob/14025b636c5397ba9719350473e1b0e2361b17de/lean/Char2Chowla/Part27a2BStickelbergerGlobalFq.lean#L786-L915)；[Part27a3A，绝对迹及 localPhiSimpleK](https://github.com/CappuChira/fq-char2-full-chowla-collapse/blob/14025b636c5397ba9719350473e1b0e2361b17de/lean/Char2Chowla/Part27a3ALocalPhaseAnd3StepFq.lean#L323-L416)。
- [Part41e 冻结及 odd_row_on_class](https://github.com/429349613/fq-char2-superpoly-chowla/blob/b043e1bbab75e5b879cc5148f8a2e52795516a6a/lean/SuperPolyChar2/Part41eFrozenRows.lean#L15-L67)；[Part41a 不变掩码与分箱](https://github.com/429349613/fq-char2-superpoly-chowla/blob/b043e1bbab75e5b879cc5148f8a2e52795516a6a/lean/SuperPolyChar2/Part41aInvariant.lean#L350-L491)；[Part41c 完整三次叶](https://github.com/429349613/fq-char2-superpoly-chowla/blob/b043e1bbab75e5b879cc5148f8a2e52795516a6a/lean/SuperPolyChar2/Part41cTargetCubic.lean#L423-L456)。

下附可复算 Python。对 μ 的真值用 K[T]/N 上 q 次幂固定子空间维数（平方自由时等于不同素因子个数），而非由相位式反推。F₄ 上 deg C=1…3 和 F₈ 上 deg C=1…2 的首一平方自由 C、所有 deg E≤deg C 共 42,304 行全部一致；故意把 t^{1/4} 写成 √t，分别错 4,888、12,480 行。重素类 496+1,984 次检查，其中 367+1,728 次处在非极点；均通过。对 F₄、F₈、F₁₆ 逐一枚举 a≠0、c，完整三次和最大模分别为 4、4、8。两处反例也纳入复算。有限检查仅验证代数接口。

```python
from itertools import product
from functools import lru_cache
from collections import Counter
def field(f):
    global b,q,cd,bb,mul0,iv,srt
    b=f;q=1<<f;bb=q-1;cd={2:7,3:11,4:19}[f]
    def mm(x,y):
        w=0
        while y:
            if y&1:w^=x
            y>>=1;x<<=1
            if x>=q:x^=cd
        return w
    mul0=[[mm(x,y)for x in range(q)]for y in range(q)]
    iv=[0]+[mul0[x].index(1)for x in range(1,q)]
    srt=[0]*q
    for x in range(q):srt[mm(x,x)]=x
    factors.cache_clear(); mu.cache_clear(); sc.cache_clear();sq.cache_clear();prime.cache_clear()
def deg(x):return (x.bit_length()-1)//b
def lc(x):return (x>>(b*deg(x))) if x else 0
@lru_cache(None)
def sc(x,w):
    r=0;i=0
    while x:
        r^=mul0[x&bb][w]<<i;x>>=b;i+=b
    return r
def monic(x):return sc(x,iv[lc(x)])
def mon(d):return range(1<<(b*d),2<<(b*d))
def mul(x,y):
    if x<y:x,y=y,x
    r=0;i=0
    while y:
        r^=sc(x,y&bb)<<i;y>>=b;i+=b
    return r
@lru_cache(None)
def sq(x):
    r=0;i=0
    while x:
        r|=mul0[x&bb][x&bb]<<i
        x>>=b;i+=2*b
    return r
def split(x,j):
    r=0;x>>=j*b;i=0
    while x:
        r|=srt[x&bb]<<i;x>>=2*b;i+=b
    return r
def dv(x,m):
    t=0;d=deg(m);inv=iv[lc(m)]
    while x and deg(x)>=d:
        z=(deg(x)-d)*b;k=mul0[lc(x)][inv]
        t|=k<<z;x^=sc(m,k)<<z
    return t,x
def rem(x,m):return dv(x,m)[1]
def gcd(x,y):
    while y:x,y=y,rem(x,y)
    return monic(x)
def power(x,e,m):
    t=1
    while e:
        if e&1:t=rem(mul(t,x),m)
        x=rem(sq(x),m);e>>=1
    return t
def trace(x,m):
    r=0
    for _ in range(b*deg(m)):r^=x;x=rem(sq(x),m)
    assert r in (0,1)
    return r
@lru_cache(None)
def factors(x):
    ds=[]
    for i in range(1,deg(x)//2+1):
        for p in mon(i):
            while rem(x,p)==0:
                ds.append(p);x=dv(x,p)[0]
    if x>1:ds.append(x)
    return Counter(ds)
@lru_cache(None)
def prime(x):return x in factors(x)
@lru_cache(None)
def mu(x):
    if gcd(x,split(x,1))!=1:return 0
    basis={};v=1;w=power(q,q,x)
    for j in range(deg(x)):
        col=v^(1<<(b*j));v=rem(mul(v,w),x)
        while col:
            i=deg(col)
            if i not in basis:
                basis[i]=monic(col);break
            col^=sc(basis[i],lc(col))
    return (-1)**(deg(x)-len(basis))
def fmt(x):
    return tuple((x>>(b*i))&bb for i in range(0,deg(x)+1))
from math import comb
def inf(d):
    m=2*d+1
    return (-1)**((1+b*(d+sum(comb(m,i) for i in (2,3,4))))%2)
def local(E,C,P,flaw=0):
    e=rem(E,P)
    if e==0:return 0
    size=q**deg(P)
    d=rem(split(C,1),P)
    B=rem(split(E,1),P)
    if flaw==1:
        root=power(q,size//2,P)
    else:
        root=power(power(q,size//2,P),size//2,P)
    num=B^rem(mul(root,d),P)
    den=rem(mul(sq(d),power(e,size//2,P)),P)
    assert den
    return (-1)**trace(rem(mul(power(num,3,P),power(den,size-2,P)),P),P)
def ordinary(ds):
    stats=Counter()
    for D in ds:
        sign=inf(D)
        for C in mon(D):
            ps=factors(C)
            if max(ps.values())>1:continue
            for E in range(q**(D+1)):
                N=sq(E)^(sq(C)<<b)
                actual=mu(N)
                pred=bad=sign
                for p in ps:
                    pred*=local(E,C,p)
                    bad*=local(E,C,p,1)
                assert actual==pred,(b,C,E,N,pred,actual,fmt(E),fmt(C))
                stats['rows']+=1
                stats['pole']+=actual==0
                stats['negative root']+=actual!=bad
    print(q,dict(stats))
def rep():
    C1=q^2
    C2=next(p for p in mon(5) if prime(p))
    C=mul(sq(C1),C2)
    Z=sq(mul(q,sq(C1)))
    assert deg(Z)==6 and deg(C)==7
    stats=Counter()
    for v in range(31):
        for y in range(q*q):
            E=v^mul(Z,y)
            N=sq(E)^(sq(C)<<b)
            actual=mu(N)
            sf=local(E,C,C2)
            stats['checks']+=1
            if not sf:
                assert not actual
                stats['R-pole']+=1
                continue
            if not rem(E,C1):
                assert not actual
                stats['sq-pole']+=1
                continue
            if y==0:base=actual*sf;assert base
            else: assert base==actual*sf
            stats['nonpole']+=1
            assert rem(E,Z)==v
    print(q,fmt(C),dict(stats))
for f in (2,3):
    field(f)
    ordinary(range(1,4 if f==2 else 3));rep()
field(2)
h=sq(q)^q
p=(q**3)^2
t1=p^h;t2=p^sc(h,2)
delta1=split(mul(p,t1),1);delta2=split(mul(p,t2),1)
assert all(prime(P) for P in (p,t1,t2))
assert delta1==monic(delta2) and delta1!=delta2 and delta2==sc(delta1,3)
D=283;U=q**4
assert prime(D)
C=mul(D,U)^split(mul(mul(p,D),h),1)
for Delta in (delta1,delta2):
    g=gcd(C,Delta)
    R=monic(mul(D,dv(Delta,g)[0]))
    assert (C,g,R,rem(C,R))==(72293,1,4742,840)
    assert {mul(Delta,w) for w in range(q**2)}=={mul(delta1,w) for w in range(q**2)}
print('delta collision',*(fmt(x) for x in (p,t1,t2,delta1,delta2)))
E=q^1
vals=[mu(sq(V)^(sq(W)<<b))for V,W in ((E,sc(q,2)),(E,q),(sc(E,iv[2]),q))]
assert vals==[1,-1,1]
print('leading-coefficient control',vals)
for f in (2,3,4):
    field(f);P=q
    peak=0
    def tr(x):
        return trace(x,P)
    for a in range(1,q):
        rad=[v for v in range(q) if mul0[a][mul0[v][v]]==srt[mul0[a][v]]]
        assert len(rad)<=4
        for c in range(q):
            z=sum((-1)**tr(mul0[a][mul0[t][mul0[t][t]]]^mul0[c][t]) for t in range(q))
            assert z*z<=4*q
            peak=max(peak,abs(z))
    print('cubic',q,q*(q-1),peak)
```
