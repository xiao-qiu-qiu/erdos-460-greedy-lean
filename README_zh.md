# Erdős 第 460 题中的子和振荡与贪心损失

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Dependencies](https://img.shields.io/badge/Dependencies-Mathlib-informational.svg)](lean/dependencies.json)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](lean/Audit.log)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

[English](README.md) · [英文论文](paper/greedy.pdf) · [中文论文](paper/greedy_zh.pdf) · [复验指南](verify/AGENT_VERIFY_GUIDE.md) · [总仓库](https://github.com/xiao-qiu-qiu/lean4-open-problems/blob/main/README_zh.md)

固定端点 $n$，依次扫描距离 $1\le d<n$。当来源 $n-d$ 与此前所有入选来源都互素时，选取这个距离。带零版初始放入来源 $n$，去零版从空集出发。每个正距离的权重是 $1/d$。

**两版第（二）问的答案都是否定的。** 记 $G_\pm(n)$ 为入选距离中存在素数 $p\le d$ 整除 $n-d$ 的那些项的权重之和，$L(n)$ 为互补子和。存在任意大的共同端点，让两个 $G$ 同时任意小、$L$ 任意大。另有任意大的共同端点，让两个 $G$ 同时超过预先指定的界。[第 460 题](https://www.erdosproblems.com/460)

## 两条公开定理

- **共同振荡。** 两版互补子和相同。在相邻端点按定理中的方向比较，两版总和相差至多 $1/2$。二者的发散命题等价，第（三）问成立可推出第（一）问成立。对任意给定的 $D$，证明还能把共同低谷选在 $n\equiv-1\pmod{D!}$ 内。[主定理](lean/src/GreedyPublic.lean) · [同余加强](lean/src/GreedyPublicTroughs.lean)
- **前缀损失的锐界。** 固定 $3\le y<n$，对素数求和，记 $H_r(y)=\sum_{p+r\le y}1/(p+r)$。让端点变化，最优选择相比贪心前缀的最大增益为 $\max(0,H_r(y)-1/r)$。带零版取 $r=1$，去零版取 $r=2$，首次出现正增益的长度分别为 14 和 7。当上界为正时，在给定端点取等的充要条件是和式中的每个素数都整除 $n-r$。两版全区间损失可在同一端点同时任意大。[声明与证明](lean/src/GreedyPublic.lean)

第（一）、（三）问以及去零版总和的逐点发散性仍待解决。

## 题面和已有工作

扫描定义来自固定版本的 Formal Conjectures，源码保留版权和修改说明。论文核对了原始文献中的编号及零项约定，采用形式化题面的有限截断。[Formal Conjectures 第 460 题](https://github.com/google-deepmind/formal-conjectures/blob/747e8ae5135dcbcf00a1092f13b6eceac30f0358/FormalConjectures/ErdosProblems/460.lean)

Sven Hardy Benson 已给出第（二）问的否定答案、振荡结果和下极限为零的书面论证。这里的证明在预设同余类中估计加权二次矩。[在先形式化](https://github.com/Svyable/erdos-460/tree/5f7c482b35809d8a544e7e65f3c7f34dd342ee48) · [零下极限文稿](https://github.com/Svyable/erdos-460/blob/01ee4f8194dbc16fc765d1f32b6b61180f316997/research/ElementaryZeroLiminf.md)

## 离线内核复验

安装官方 Lean 4.36.0 和 Python 3.10 或以上版本。下载对应 Release 的跨平台内核包，校验压缩包摘要。解压后在根目录运行下列命令。

```sh
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

**[Erdos460-4.36.0-kernel.zip](https://github.com/xiao-qiu-qiu/erdos-460-greedy-lean/releases/tag/v1.0.0)** · 18.39 MB · Mathlib

- 压缩包 SHA-256 为 `3fa22b889d2a7498a810cd511dce1fe4f7bcfc54abead5d068a556ee39205cdf`。
- 审计覆盖 37 个本地模块和 2 个原生目标，导出闭包含 15,304 条定理记录。传递公理为 `Classical.choice, Quot.sound, propext`。
- [类型与公理](lean/Audit.log) · [源码构建](lean/README.md) · [解压后回放](lean/extracted-replay.log)

脚本核对摘要、定理和公理清单，在空工作目录中清除 `LEAN_PATH` 后调用 `leanchecker --from-export`。成功时输出 `Lean default kernel accepts the solution` 和 `leanchecker exit 0`。

## 贡献说明

人类负责选题和组织。本仓新增的数学推导、Lean 形式化、论文与复验工具主要由人工智能系统完成。引用的定理、已有构造和外部源码的贡献归各自作者。复验记录来自本项目的本地运行。
