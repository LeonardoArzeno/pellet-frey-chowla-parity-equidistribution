# The Pellet?Frey?Chowla Root-Number Identity, Power-Saving Parity Equidistribution for Thickened Frey Curves Down to ? > 1/3, and Elementary Obstructions in the F_q[T] <-> Z Analogy

**Author:** Leonardo Arzeno ([ORCID 0009-0006-0536-4673](https://orcid.org/0009-0006-0536-4673))  
**Date:** December 26, 2026 (`v1.0.0`)  
**MSC 2020:** `Primary 11G05, 11N37; Secondary 11N36, 11T55, 11L05`  
**Repository:** https://github.com/LeonardoArzeno/pellet-frey-chowla-parity-equidistribution  
**Zenodo DOI:** [10.5281/zenodo.25671211](https://doi.org/10.5281/zenodo.25671211) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25671211.svg)](https://doi.org/10.5281/zenodo.25671211)

## Overview

Establishes exact Pellet?Frey?Chowla local root-number identities for the twin-prime Frey curve E^{(n,1)}: y^2 = x(x-n)(x+2) and its thickened family E^{(n,q0)}: y^2 = x(x-n)(x+2q0), with the underlying Jacobi?M?bius identities formally verified in Lean 4 without sorry. Proves minimality at p = 2, Kodaira type III, conductor N = 32 n q_0 (n+2q_0), and w_2 = (-2/n)(-1)^{((n+1)/2)((q_0-1)/2)} via Tate's algorithm and Halberstadt's Table 1 (independently checked numerically on 128 curves across all 64 odd classes mod 16), collapsing the global root number to w(E^{(n,q0)}) = -(-2q0/n) mu(q0) mu(n) mu(n+2q0). Combines this with the Heath-Brown K=3 + Double Poisson + Kuznetsov engine of doi:10.5281/zenodo.25643595 and Dokchitser?Dokchitser parity to yield power-saving 50/50 equidistribution of corank_{Z_2} Sel_{2^inf}(E^{(n,q0)}) mod 2 down to theta > 1/3, alongside Lean-4-verified companion encapsulation obstructions (T^3+71T+209) and the exact Buium?Borger p-derivation Legendre formula (-1)^{binom(omega_3(n), 2)}.

## Scope and Dependencies

Theorems 1.1, 1.2, and 1.4 are completely self-contained and unconditional (relying on Rohrlich 1993 and Halberstadt 1998, with core Jacobi?M?bius and companion encapsulation identities verified in Lean 4.32.0). Theorem 1.3 transfers the analytic engine of our companion preprint doi:10.5281/zenodo.25643595 (and Steps 2?3 of Paper 13) from Lambda to mu together with Dokchitser?Dokchitser (2010).

## Repository Contents & MD5 Checksums

| File | Size (bytes) | MD5 |
|---|---:|---|
| `paper/ArtigoB_Pellet_Frey_Chowla_Root_Number_Equidistribution_and_Function_Field_Analogy.pdf` | 570,218 | `96DA7F25E0344885371E96AC46AB9FC7` |
| `paper/ArtigoB_Pellet_Frey_Chowla_Root_Number_Equidistribution_and_Function_Field_Analogy.tex` | 35,113 | `9E44DA6B4DB9AB67C477DD1BAF3D459C` |
| `scripts/verify_pellet_frey_chowla.py` | 6,509 | `86A73A15875996F4C5F6D35715CE39B6` |
| `scripts/verify_w2_mod16_and_conductor.py` | 12,548 | `F46A9244740BD73D0B184A164F1C832D` |
| `scripts/test_representational_analogy.py` | 10,655 | `3624A88FFA008ED1232A7FEECFB64A39` |
| `scripts/audit_K4_all_bounds.py` | 10,321 | `46874CD0CB7675A6746D65853433D3D4` |
| `lean/lean-toolchain` | 24 | `4A7D2D4CEC0189B963296F1F0DCC2F1D` |
| `lean/lakefile.toml` | 216 | `84EBC63CDACA611F6E43B415017F807D` |
| `lean/lake-manifest.json` | 3,127 | `A74A664BF23C46E5CAEDA1EA698D639B` |
| `lean/TwinPrimesFF.lean` | 188 | `509D6A4E5EE111290AA373291513E9DF` |
| `lean/TwinPrimesFF/BarySorokerCore.lean` | 18,664 | `51D2FEC496DF83C75BF7464F7A664AAE` |
| `lean/TwinPrimesFF/HallPollack.lean` | 30,785 | `770F5C512062ABA56CD6D47C65A0814E` |
| `lean/TwinPrimesFF/MimoEncapsulation.lean` | 15,696 | `7BADD391F107BE84601F922B90E00219` |
| `lean/TwinPrimesFF/PelletFreyChowla.lean` | 12,828 | `C9FF08177EA9A5C6E9231CB78C690C76` |
| `lean/TwinPrimesFF/SawinShustermanCore.lean` | 19,788 | `CAC247C9E6A62EFF959B6ECBE40AD0EC` |

## Reproducing Verification & PDF

```bash
python scripts/verify_pellet_frey_chowla.py
python scripts/verify_w2_mod16_and_conductor.py
python scripts/test_representational_analogy.py
python scripts/audit_K4_all_bounds.py
cd lean && lake build
pdflatex -interaction=nonstopmode paper/ArtigoB_Pellet_Frey_Chowla_Root_Number_Equidistribution_and_Function_Field_Analogy.tex
pdflatex -interaction=nonstopmode paper/ArtigoB_Pellet_Frey_Chowla_Root_Number_Equidistribution_and_Function_Field_Analogy.tex
```

## License

Preprint and accompanying documentation are released under **CC BY 4.0**; verification scripts and Lean 4 sources are released under **MIT**.
