# 研究台数学笔记

这里收录 Smart-turtle 在 [Goldbach 研究台](https://www.goldbach.tech/) 上选题后，与 OpenAI Codex 一起整理的数学论证和 Lean 形式化结果。题目来自朗兰兹纲领与样本压缩两个分台。本文集不主张证明了强哥德巴赫猜想。

每篇笔记给出研究台题号、论证范围及可复核的材料。纸笔稿、通过 Lean 内核检查的定理和研究台的整题验收分开记录。欢迎在相应的 PR 中指出具体公式、假设或代码行的问题。

## 已公开的形式化源码

[双点样本压缩](https://github.com/Smart-turtle/pair-compression-lean/tree/7f7e771e60d2b53a724fc0f829f6bf7e6c0862eb)证明了加入一条与基准相差至多三个坐标的新行时的压缩定理，并给出更一般的充分条件。
