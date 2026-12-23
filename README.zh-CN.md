# TAC 稿件的 Lean 4 形式化 · r15

主定理入口为 TAC/Complete11.lean 中的 TAC.performance11，完整命题见 TAC/Model.lean 中的 TAC.Performance。形式化工程位于 papers/TAC_STR/formal。

安装 elan、Git、Python 3.9 或更新版本及 Bash 后，在解压目录执行

    (cd common && lake exe cache get)
    ./verify.sh

Lean 4.24.0，Mathlib 固定为 f897ebcf72cd16f89ab4577d0c826cd14afaafc7。包内不含本项目编译产物。复验先核对依赖提交及工作树，再编译库，核验 482 条目标的完整类型、公理及本地依赖，并回归检查 3779 条历史声明。两份清单有交集。日志写入 logs/。可选参数 --verbose-history 额外打印全部历史证明。

r15 保留原有 473 条目标，增加 9 条声明。附录 A.1、A.2、B.1 的常数次序已明确。FIR 导出任意起点的实际停止过程估计和杠杆界 1。详见[对应表](reports/verification_status.md)、[中文复核报告](reports/verification_report_zh.md)及[许可说明](NOTICE.md)。
