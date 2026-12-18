# PeriLean

PeriLean 是基于 Lean 4 和 Mathlib 的近场动力学形式化验证项目。

当前仓库包含：

- `packages/SolidMechanics`：固体力学基础验证包。
- `verifications/BBPD`：独立的键型近场动力学 BB-PD 基础验证包，直接依赖固定版本的 Mathlib。
- `verifications/SBPD`：独立的通用态型近场动力学 SBPD 核心验证包，直接依赖固定版本的 Mathlib。
- `verifications/PDComposite`：独立的复合材料近场动力学扩展包，依赖 SBPD 核心接口，不依赖 BBPD 或 SolidMechanics。
- `verifications/FFTPDDO`：独立的快速傅里叶变换近场动力学微分算子（FFT-PDDO）验证包，直接依赖固定版本的 Mathlib。
- `verifications/PDCZM`：独立的 CUF-LW 层间近场动力学内聚区模型（PD-CZM）理论推导与形式化验证包，直接依赖固定版本的 Mathlib。

## 部署与编译环境配置清单

全部 5 个子包均固定使用 `leanprover/lean4:v4.36.0` 与 `Mathlib v4.36.0`（各包 `lake-manifest.json` 锁定依赖提交），**纯 CPU 运行，不需要 GPU**。

### 1. 硬件与磁盘预算

| 部署模式 | 占用说明 | 建议预留磁盘 | 建议内存 / CPU / GPU |
| --- | --- | --- | --- |
| 单包部署（云端实测 `FFTPDDO`） | **云端实测约 10.5–11.0 GB**（工具链 3.1 GB + `FFTPDDO/.lake/` 7.4 GB + 可选缓存 469 MB） | **≥ 20 GB** | 8–16 GB RAM，4+ 核，**无需 GPU** |
| 全量 5 包独立部署（各包独立 `.lake/`） | **约 40 GB**（按单包实测 7.4 GB × 5 + 工具链 3.1 GB 推算，并与本地全量部署反馈一致） | **≥ 55–60 GB**（在 40 GB 之上预留缓存、增量编译与日志余量） | 16 GB+ RAM，4–8+ 核，**无需 GPU** |

> 说明：`~/.cache/mathlib`（约 469 MB）为 `lake exe cache get` 的预编译 `.olean` 压缩缓存，可在全部子包构建完成后清理；`verifications/PDComposite` 通过相对路径 `../SBPD` 依赖 `SBPD`，全量部署时须保持仓库目录完整且先构建 `SBPD`。

### 2. 依赖与包清单

| 类别 | 组件 / 包 | 版本 / 说明 | 是否必需 |
| --- | --- | --- | --- |
| **操作系统** | Ubuntu 22.04 / 24.04 LTS（或兼容 Linux / Windows） | 推荐 Linux x86_64 备用服务器 | 必需 |
| **系统工具** | `git`、`curl`、`tar`、`zstd`、`ca-certificates`、`build-essential`（`gcc`/`clang`） | 拉取源码、解压 Mathlib 预编译缓存与 Lean 运行时链接 | 必需 |
| **Lean 工具链** | `elan` + `leanprover/lean4:v4.36.0`（含 `lean`、`lake`） | `~/.elan` 约 3.1 GB，全部 5 个子包共用 | 必需 |
| **Mathlib 核心** | `mathlib`（`v4.36.0`，`lake-manifest.json` 锁定） | 单包 `.lake/packages/mathlib` 约 7.0 GB | 必需 |
| **Mathlib 传递依赖** | `batteries`、`aesop`、`importGraph`、`proofwidgets`、`Qq`、`plausible`、`LeanSearchClient`、`Cli` | 共约 386 MB / 包，由 `lake` 自动拉取 | 必需（自动） |
| **子包间本地依赖** | `PDComposite` → `../SBPD` | 其余 4 个子包彼此独立，仅依赖 `mathlib` | 仅 `PDComposite` |
| **Python 数值环境** | Python 3.10+（含 `python3-venv`）、`numpy`、`scipy`、`matplotlib`、`psutil` | 仅用于 `verifications/FFTPDDO/scripts/` 数值验证与性能基准 | 可选（Lean 证明不需要） |

### 3. 备用 Linux 服务器部署与 5 包全量验证（仅 Lean 路径）

以下命令开启 `set -euo pipefail`，任意子包构建或公理校验失败都会立即中止并返回非零状态码：

```bash
set -euo pipefail

# 1. 安装基础系统工具（Ubuntu 22.04 / 24.04 / Debian）
sudo apt-get update
sudo apt-get install -y git curl tar zstd ca-certificates build-essential

# 2. 安装 elan 与 Lean 4.36.0 工具链
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
  | sh -s -- -y --default-toolchain leanprover/lean4:v4.36.0
export PATH="$HOME/.elan/bin:$PATH"
lean --version   # 应输出 Lean (version 4.36.0, ...)

# 3. 克隆仓库
git clone https://github.com/Fisfzy/Perilean.git
cd Perilean

# 4. 依次拉取 Mathlib 预编译缓存并构建全部 6 个包（先 SBPD 后 PDComposite）
for pkg in packages/SolidMechanics verifications/BBPD verifications/SBPD verifications/PDComposite verifications/FFTPDDO verifications/PDCZM; do
  echo "=== Building $pkg ==="
  (cd "$pkg" && lake exe cache get && lake build)
done

# 5. 运行公理审计并自动检查输出中不含 sorryAx
# 注意：lake env lean ...AxiomAudit.lean 默认只打印 #print axioms 结果，不会自动因 sorryAx 报错，需检查输出
audit_pkg() {
  local dir="$1" file="$2"
  echo "=== Auditing $dir/$file ==="
  local out
  out="$(cd "$dir" && lake env lean "$file")"
  printf '%s\n' "$out"
  if [[ "$out" == *sorryAx* ]]; then
    echo "ERROR: sorryAx detected in $dir/$file" >&2
    return 1
  fi
}

audit_pkg verifications/BBPD        PeriLean/BBPD/AxiomAudit.lean
audit_pkg verifications/SBPD        PeriLean/SBPD/AxiomAudit.lean
audit_pkg verifications/PDComposite PDComposite/AxiomAudit.lean
audit_pkg verifications/FFTPDDO     PeriLean/FFTPDDO/AxiomAudit.lean
audit_pkg verifications/PDCZM       PeriLean/PDCZM/AxiomAudit.lean
```

> 审计核对标准：上述输出应仅包含 Lean 标准公理 `[propext, Classical.choice, Quot.sound]`（以及不含任何 `sorryAx` 或自定义公理）。

### 4. （可选）Python 数值验证与基准环境

Lean 形式化证明不依赖 Python。如需运行 `verifications/FFTPDDO/scripts/` 下的 PDE 验证或性能基准脚本，建议在独立虚拟环境中安装（兼容 Ubuntu 24.04 的 PEP 668 限制）：

```bash
set -euo pipefail
sudo apt-get install -y python3-venv
python3 -m venv .venv
source .venv/bin/activate
python -m pip install --upgrade pip
python -m pip install numpy scipy matplotlib psutil
```

## SolidMechanics 构建

```powershell
cd packages/SolidMechanics
lake exe cache get
lake build
```

SolidMechanics 提供固体力学基础模块（张量、运动学、应力、材料本构、弹性静力学、梁、板、接触、断裂与热弹性）。

## BBPD 构建

```powershell
cd verifications/BBPD
lake build
```

工具链和 Mathlib 版本固定为 Lean 4.36.0 与 Mathlib v4.36.0。BBPD 当前覆盖有限粒子几何与运动学、PMB 成对力及其当前键方向展开、成对弯矩、离散线动量平衡、单键势能、断裂能标定恒等式和局部损伤边界。

## SBPD 构建

```powershell
cd verifications/SBPD
lake build
```

SBPD 当前提供有限粒子态型方程、论文应力测度与力态展开、形状张量、非局部变形梯度和离散线动量平衡。复材本构、`A/B/D`、弯矩结果、Hoffman 指标、断裂参数和损伤边界已移入独立的 PDComposite 包。

## PDComposite 构建

```powershell
cd verifications/PDComposite
lake build
lake env lean PDComposite/AxiomAudit.lean
```

PDComposite 承载复合材料态型 PD 的本构、铺层、弯矩、断裂和损伤形式化模块。

## FFTPDDO 构建

```powershell
cd verifications/FFTPDDO
lake build
lake env lean PeriLean/FFTPDDO/AxiomAudit.lean
```

FFTPDDO 承载快速傅里叶变换近场动力学微分算子的核心正交性、截断族域指示函数卷积等价、一维 DFT/FFT 零误差等价、断键 Sherman-Morrison-Woodbury 低秩更新、傅里叶符号 Taylor 阶数一致性与稳定性条件数形式化模块。

连续 Bochner 积分、球坐标标定积分、局部极限、时间积分稳定性和浮点求解器验证属于后续模块。

## PDCZM 构建

```powershell
cd verifications/PDCZM
lake build
lake env lean PeriLean/PDCZM/AxiomAudit.lean
```

PDCZM 承载 CUF-LW 层间近场动力学内聚区模型（PD-CZM）的完整形式化证明与理论审查模块：双线性标量本构与 Clausius-Duhem 耗散恒等式、非局部键度量正定性与 A1 节点峰值超调/邻点预损伤、A2 共同刚体运动不变性与精确单侧接触 KKT、B1 线性段凸性端点峰值定理与能量平衡、B2 四表面自平衡力与一致算法切线方向导数、A3 跨界半权面积恒等式、B3 宏观断裂能归一化与局部极限、C2 总力参数不可辨识性与 T7 解析反演，以及 C3.1–C3.5 五项反例。包内同时附带完整推导报告与独立 T0–T7 Python 数值复核脚本（`scripts/verify_cuf_lw_pd_czm.py`）。
