# No-Go Theorems for Single-Species Magnetic Flux Proliferation in Non-Abelian Quantum Doubles

This repository resolves **PC-13739** (*Can a single flux species produce the charge-constrained mixed quantum-double state?*, posed from Yang, Shi, and Lee, *Phys. Rev. X* **16**, 041002 (2026), `doi:10.1103/3bpt-f9pd`, and Sala, Alicea, and Verresen, *Phys. Rev. X* **15**, 031002 (2025), `doi:10.1103/5ywn-6d3q`), including the $D_4$ single-species maximal-noise Official Entry Point.

## Summary of Results

- **Answer: No.** For every finite non-Abelian group $G$ and every pure magnetic flux species $(C, \mathbf{1})$ ($C \in \mathrm{Cl}(G)$) of Kitaev's two-dimensional quantum double $\mathcal{D}(G)$, local incoherent proliferation of pairs of $(C, \mathbf{1})$ at maximal decoherence (both in one-shot decoherence across all noise rates $p \in (0, 1]$ and in the infinite-iteration channel fixed point $\mu_\infty = \mathrm{Unif}(\langle C \rangle)$) never produces the charge-constrained mixed state $\rho_e = P_{\mathrm{gauge}} / \operatorname{Tr}(P_{\mathrm{gauge}})$ (`Theorem 7` and `Theorem 13`).
- **Central vs. Non-Central Universal Dichotomy (`Theorems 1–6`)**:
  - When $|C| = 1$ ($r_C \in Z(G)$), the group center index satisfies $[G : Z(G)] \ge 4$, so non-central conjugacy classes $C' \subset G \setminus Z(G)$ always exist and retain $\operatorname{Tr}(B_{p_0}^{C'} \mathcal{E}_\mu(\rho_0)) = 0 < \operatorname{Tr}(B_{p_0}^{C'} \rho_e)$ (`Theorem 5`).
  - When $|C| \ge 2$ ($r_C \notin Z(G)$), fusing $(C^{-1}, \mathbf{1}) \otimes (C, \mathbf{1})$ in $\mathcal{Z}(\mathrm{Vec}_G)$ spans a $(|C| - 1)$-dimensional zero-flux nontrivial electric-charge subspace with two-pair recoupling probability $P_{\mathrm{charge}}(C) = (|C| - 1)/|C|^2 \ge 1/(2|C|) > 0$ (`Theorem 2`), forcing a strict violation of vertex gauge invariance $\operatorname{Tr}(A_{v_-}^{\mathbf{1}} \mathcal{E}_\mu(\rho_0)) < 1 = \operatorname{Tr}(A_{v_-}^{\mathbf{1}} \rho_e)$ even when $\langle C \rangle = G$ (`Theorem 6` and `Theorem 13`).
- **Exact Cyclic Abelian Converse (`Theorems 3 & 8`)**: A finite group $G$ admits a conjugacy class satisfying both $|C| = 1$ and $\langle C \rangle = G$ if and only if $G$ is cyclic (`Theorem 3`), in which case the iterated maximal-decoherence fixed point $\mu_\infty = \mathrm{Unif}(G)$ maps the sphere ground state identically onto $\rho_e$ (`Theorem 8`).
- **Official $D_4$ Entry Point (`Theorems 9 & 10`)**: In Kitaev's $\mathcal{D}(D_4)$, all five conjugacy classes generate proper subgroups of order $\le 4 < 8$ (`Theorem 9`). In the Sala–Alicea–Verresen kagome spin-$1/2$ realization of $D_4$ topological order at maximal noise $p_R = 1/2$, the exact channel fixed point $\rho_{1/2} = \mathcal{E}_R^X(|D_4\rangle\langle D_4|)$ satisfies $\operatorname{Tr}(A_{s_G} \rho_{1/2}) = \operatorname{Tr}(A_{s_B} \rho_{1/2}) = 1/4 < 1$ (electric-charge density $3/8$, zero-flux conditional expectation $1/4 < 1$) and $\operatorname{Tr}(B_{t_{G, B}} \rho_{1/2}) = 1$ (`Theorem 10`).
- **Single-Edge Gauge-Invariant CPTP No-Go (`Theorems 11 & 12`)**: Every product $\mathcal{E} = \bigotimes_{e \in E} \mathcal{E}_e$ of single-edge gauge-invariant CPTP channels ($K_{e, \alpha} \in Z(\mathbb{C}[G]_e)$) is absorbed by central irrep pinching $\mathcal{E}^{\mathrm{YSL}}$ and, on every simple plaquette $p$ with connected exterior graph $(V, E \setminus \partial p)$, exhibits a strict Clebsch–Gordan plaquette purity and zero-flux excess $|G|^\ell \operatorname{Tr}_{\partial p}((\mathcal{E}(\rho_0)|_{\partial p})^2) \ge |G|\,\operatorname{Tr}(B_p^{\mathbf{1}} \mathcal{E}^{\mathrm{YSL}}(\rho_0)) > 1$ for every finite non-Abelian group $G$ (whereas $\|\rho_e|_{\partial p} - |G|^{-\ell} I_{\partial p}\|_1 = O(2^{-(|E|-|V|-\ell)}) \to 0$ in the thermodynamic bulk limit).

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
