# Single-Edge Obstructions to Magnetic Flux Proliferation in Non-Abelian Quantum Doubles

This repository provides a **partial result** for **PC-13739** (*Can a single flux species produce the charge-constrained mixed quantum-double state?*, posed from Yang, Shi, and Lee, *Phys. Rev. X* **16**, 041002 (2026), `doi:10.1103/3bpt-f9pd`, and Sala, Alicea, and Verresen, *Phys. Rev. X* **15**, 031002 (2025), `doi:10.1103/5ywn-6d3q`), proving exact no-go theorems for two single-edge channel families, evaluating the $D_4$ kagome maximal-noise fixed point, and proving the cyclic Abelian converse.

## Summary of Results and Scope

- **Single-Edge Left-Shift Obstructions (`Theorems 5–7` and `Theorem 13`)**: For every finite non-Abelian group $G$ and every pure magnetic flux species $(C, \mathbf{1})$ ($C \in \mathrm{Cl}(G)$), factorized single-edge left-shift channels $\mathcal{E}_\mu = \bigotimes_{e \in E} \mathcal{E}_{e,\mu}$ supported in $\langle C \rangle$ with $\mu(C) > 0$ satisfy $\mathcal{E}_\mu(\rho_0) \neq \rho_e$ whenever $\mu(1_G) > 0$ on any loop-free orientation (covering every one-shot rate $p \in (0, 1)$ and the iterated fixed point $\mu_\infty = \mathrm{Unif}(\langle C \rangle)$, with $\mathrm{Re}\,\operatorname{Tr}(A_{v_-}^{\mathbf{1}}\mathcal{E}_\mu(\rho_0)) \le 1 - \mu(c_0)\mu(1_G)^{|E|-1}/|G| < 1$ for non-central $c_0 \in C$; `Theorems 6–7`). Under the **out-degree-$1$ orientation** hypothesis at $v_- = \mathrm{tail}(e_0)$ ($\mathrm{tail}(e) \neq v_-$ for all $e \neq e_0$), `Theorem 13` extends $\mathcal{E}_\mu(\rho_0) \neq \rho_e$ to all $p \in (0, 1]$ (including $p = 1$, $\mu(1_G) = 0$) and yields the size-independent bound $\operatorname{Tr}(A_{v_-}^{\mathbf{1}} \mathcal{E}_\mu(\rho_0)) \le 1 - \mu(C)/|G| < 1$. The out-degree-$1$ hypothesis is required for the $1 - \mu(C)/|G|$ bound even at $p < 1$ and for strict vertex violation at $p = 1$: on the parallel-oriented $D_4$ digon ($e_0, e_1 : 0 \to 1$, $C = \{s, r^2 s\}$), $\operatorname{Tr}(A_0^{\mathbf{1}}\mathcal{E}_{\mu_p}(\rho_0)) = 1 - p(1-p)$ (which equals $0.91 > 1 - 0.9/8 = 0.8875$ at $p = 0.9$, and equals $1$ at $p = 1$).
- **Single-Edge Gauge-Invariant CPTP Obstruction (`Theorems 11 & 12`)**: Every product $\mathcal{E} = \bigotimes_{e \in E} \mathcal{E}_e$ of single-edge gauge-invariant CPTP channels ($K_{e, \alpha} \in Z(\mathbb{C}[G]_e)$) is absorbed by central irrep pinching $\mathcal{E}^{\mathrm{YSL}}$ and, on every simple plaquette $p$ with connected exterior graph $(V, E \setminus \partial p)$, exhibits a strict Clebsch–Gordan plaquette purity and zero-flux excess $|G|^\ell \operatorname{Tr}_{\partial p}((\mathcal{E}(\rho_0)|_{\partial p})^2) \ge |G|\,\operatorname{Tr}(B_p^{\mathbf{1}} \mathcal{E}^{\mathrm{YSL}}(\rho_0)) > 1$ for every finite non-Abelian group $G$ (whereas $\|\rho_e|_{\partial p} - |G|^{-\ell} I_{\partial p}\|_1 = O(2^{-(|E|-|V|-\ell)}) \to 0$ in the thermodynamic bulk limit).
- **Exact Cyclic Abelian Converse (`Theorems 3 & 8`)**: A finite group $G$ admits a conjugacy class satisfying both $|C| = 1$ and $\langle C \rangle = G$ if and only if $G$ is cyclic (`Theorem 3`), in which case the iterated maximal-decoherence fixed point $\mu_\infty = \mathrm{Unif}(G)$ maps the sphere ground state identically onto $\rho_e$ (`Theorem 8`).
- **Official $D_4$ Entry Point (`Theorems 9 & 10`)**: In Kitaev's $\mathcal{D}(D_4)$, all five conjugacy classes generate proper subgroups of order $\le 4 < 8$ (`Theorem 9`). In the Sala–Alicea–Verresen kagome spin-$1/2$ realization of $D_4$ topological order at maximal noise $p_R = 1/2$, the exact channel fixed point $\rho_{1/2} = \mathcal{E}_R^X(|D_4\rangle\langle D_4|)$ satisfies $\operatorname{Tr}(A_{s_G} \rho_{1/2}) = \operatorname{Tr}(A_{s_B} \rho_{1/2}) = 1/4 < 1$ (electric-charge density $3/8$, zero-flux conditional expectation $1/4 < 1$) and $\operatorname{Tr}(B_{t_{G, B}} \rho_{1/2}) = 1$ (`Theorem 10`).
- **What Remains Open**: Both single-edge obstructions apply equally when all flux species are proliferated simultaneously (e.g., `Theorem 6` applies to $\mu = \mathrm{Unif}(G)$, giving $\operatorname{Tr}(A_{v_-}^{\mathbf{1}}\mathcal{E}_{\mathrm{Unif}(S_3)}(\rho_0)) = 1/2$ on the $S_3$ digon, and `Theorems 11–12` cover every product of single-edge gauge-invariant channels regardless of species). Separating single-species from all-species proliferation requires multi-edge gauge-invariant local channels (such as gauge-invariant pure-flux pair-creation channels on longer ribbons), which remain open.

## Package Contents

- `PROOF.md`: Self-contained mathematical proofs of Theorems 1–13 and the Lean 4 theorem correspondence table.
- `paper.tex`, `paper.pdf` (mirrored at `paper/main.tex`, `paper/main.pdf`): Publication manuscript and compiled date-stripped PDF (`Bo Chen`, `University of Hong Kong`).
- `AI_TRAJECTORY.md`, `trace/session_trace.jsonl`: Sanitized chronological AI trajectory summary and session event log.
- `lean/`: Lean 4.35.0 + Mathlib `v4.35.0` formalization (`lean/PC13739.lean`, `lean/lakefile.toml`, `lean/lean-toolchain`, `lean/lake-manifest.json`), compiled with `-DwarningAsError=true`.
- `lean_verification.log`: Compiler command and `#print axioms` audit for all 13 exported theorems in `lean/PC13739.lean`.
- `verify_pc13739.py`: Pure Python 3 standard-library exact `fractions.Fraction` verifier covering finite non-Abelian groups ($S_3, D_4, Q_8, A_4, S_4, A_5$), microscopic Kitaev quantum-double channels, the cyclic Abelian converse ($\mathbb{Z}_2, \mathbb{Z}_3, \mathbb{Z}_4$), the 12-qubit $D_4$ kagome star at $p_R = 1/2$, Schur central pinching and Clebsch–Gordan convolutions, and seven negative tamper controls (`N1`–`N7`).
- `check_output.txt`: Reference standard output from `verify_pc13739.py`.
- `CITATION.cff`: Citation metadata.
- `SHA256SUMS`: SHA-256 checksums for all files in the package.

## Reproduction Commands

### 1. Pure-Python Standard-Library Verification (`< 2s`)

```bash
python3 -I -B -W error verify_pc13739.py
```

### 2. Lean 4.35.0 Formal Verification

Inside `lean/` (with Lean `v4.35.0` and Mathlib `v4.35.0` available via `lake exe cache get`):

```bash
cd lean
lake env lean -DwarningAsError=true PC13739.lean
```

### 3. Manuscript Compilation and Checksum Validation

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
shasum -a 256 -c SHA256SUMS
```

## Verification Scope

In `lean/PC13739.lean` (compiled under Lean `v4.35.0` and Mathlib `v4.35.0` with `-DwarningAsError=true` and standard axioms `propext`, `Classical.choice`, `Quot.sound`), Theorems 1, 3, 4, 5, 6, 7, 8, 9, 11, and 13 — non-Abelian center index $[G : Z(G)] \ge 4$, cyclic group characterization, Kitaev quantum-double gauge projectors, central-flux plaquette deficit, non-central-flux vertex gauge violation, the universal arbitrary-group, arbitrary-lattice matrix density-operator no-go theorems (`single_flux_never_produces_rho_e` and `single_flux_never_produces_rho_e_full_noise_range`), the exact Abelian digon converse, $D_4$ proper normal closures, and orthogonal central pinching absorption and Frobenius purity contraction — are formalized in full generality. For Theorems 2, 10, and 12, `lean/PC13739.lean` machine-checks the exact conjugacy-class / recoupling inequality $(|C|-1)/|C|^2 \ge 1/(2|C|) > 0$, single-qubit involutive channel idempotence and 8-pattern $\mathbb{F}_2^3$ XOR charge expectations, and $\sum_R d_R^4 > |G|$ together with the exact $S_3, D_4$ Clebsch–Gordan ratios ($\ell = 2, 3$), while the Drinfeld-center Burnside decomposition, shortest-ribbon $(F_{\tau^*}^{(C, \mathbf{1})})_{i, i'}$ reduction, 12-qubit kagome $\mathrm{CZ}$-to-XOR stabilizer identity, and Schur bimodule / group-Fourier convolution are proved analytically in `PROOF.md` and `paper.pdf` and cross-checked in exact rational arithmetic in `verify_pc13739.py`.
