# Part63RayBucketVariance 的源码校验与构建记录

模块 `lean/SuperPolyChar2/Part63RayBucketVariance.lean` 有 292 行、9 项公开定理。
旧快照的 83 行版本 SHA-256 是 `966f365986c51a0a53145ded865ad61dbe6c1be4217a810ffd83e325ad4e6c53`。
292 行版本与通过单模块构建的版本有相同的 SHA-256 值。
`e9bf06e2480d76c410f84142300693adbadcf25ca1f29d5c67fea8a74d8afdf1`。

在 Lean 4.36 下，`LEAN_NUM_THREADS=1 lake --wfail build SuperPolyChar2.Part63RayBucketVariance` 退出码为 0。构建记录末两行为

```text
✔ [6053/6054] Built SuperPolyChar2.Part63RayBucketVariance (355s)
Build completed successfully (6054 jobs).
```

这份记录覆盖单模块构建和源码校验。9 项声明重新导入后的独立公理审计尚无完整记录。`joint_ray_bucket_variance_saving` 在指定桶内 Fourier 表达与素段界假设下给出有限归一化方差界。其结论不包含一般双素渐近式。
