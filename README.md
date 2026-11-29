# HannayLean

Lean 4 formalization accompanying

C.-F. Kam and E.-J. Kuo, *The Hannay angle of a nonlinear spin diverges at the excited-state quantum phase transition* (submitted to New Journal of Physics).

The development proves the non-D-finiteness theorem of the supplementary material (the first statement of Theorem 1 in Section 3 of the main text) and the exact identity behind the finite-amplitude Hannay angle of Section 3. It compiles with no `sorry`, and every theorem listed below depends only on the three standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## The single hypothesis

Mathlib contains no theory of complete elliptic integrals. We define

```lean
ellK m = ∫ θ in 0..π/2, (1 - m sin² θ)^(-1/2)
```

and take the logarithmic expansion of DLMF 19.12.1, Eq. (S29) of the supplement, as an explicit hypothesis `DLMF_19_12_1`. It states that `K(1-t) = ½ ln(1/t) F(t) + H(t)` for `0 < t < 1`, with `F` and `H` real-analytic on `(-1, 1)` and `F(0) = 1`. The theorems on the top and the pendulum take this proposition as an argument. All other results are unconditional.

## What is proved

| Paper | Lean theorem | File |
|---|---|---|
| D-finite function, Eq. (S3), real and complex coefficients | `DFiniteOn`, `DFiniteOnC` | `Defs.lean` |
| Leading term of `P(T_q)1`, Eq. (S15), and `P(T_q)1 ≠ 0` | `Tq_poly_one_lowest`, `Tq_poly_one_ne_zero` | `Tq.lean` |
| `δ^k d^k/dδ^k = [θ]_k` and the Euler form, Eq. (S20) | `euler_iteratedDeriv`, `euler_expand` | `Euler.lean` |
| Closure under constants and complex coefficients, Section S2 | `dfinite_sub_const`, `dfiniteC_to_real` | `Euler.lean` |
| Leading-term rules of Section S3 and the nonvanishing of `Z`, Section S4 | `key_nonvanishing` | `LeadingTerm.lean` |
| Eq. (S17) and the integral of the period, Eq. (S18) | `integral_pow_mul_log_inv`, `exists_alpha_beta` | `Antideriv.lean` |
| General theorem of Section S4 (Theorem 2 of the main text), unconditional | `not_dfinite_S2`, `not_dfinite_S2_AB` | `Main.lean`, `Top.lean` |
| Change of variable, Eq. (S26) | `mu_identity_m`, `mu_identity_ratio`, `mu_identity_deriv` | `Top.lean` |
| Theorem 1 for the top, Section S5 | `theorem1_conditional` | `Top.lean` |
| Rational coefficients and inhomogeneous equations, Section S5 | `dfinite_of_rational`, `dfinite_of_inhomogeneous`, `theorem1_consequences` | `Consequences.lean` |
| The pendulum, Section S6 | `pendulum_conditional` | `Pendulum.lean` |
| `χ̇ = ω S_y`, Eq. (3), and `⟨S_y⟩ = ν/ω`, Eq. (4) | `chi_dot`, `Sy_mean` | `Identity.lean` |
| `E'' = -ρ'/ρ³` and `ΔΘ = -π(1 + E''/ω)`, Eq. (5) | `second_deriv_inverse`, `hannay_from_identity` | `Identity.lean` |
| Inversion of the action series and `𝒟_W = 1 + 3I cosh ψ`, Appendix E.1 | `series_inversion`, `series_DW` | `Identity.lean` |

The formal proof of Theorem 1 differs from the printed one in one step. The supplement extends the result from a neighbourhood of the separatrix to every interval of actions by real-analytic continuation of `E(I)`. The formal proof applies the general theorem on the whole range `0 < μ < 1` and thus needs no analyticity of `K`.

## What is not formalized

The following parts of the paper are not formalized.

- The Hannay angle itself, adiabatic averaging and action-angle theory. Mathlib has no framework for them. `hannay_from_identity` starts from the loop formula `ΔΘ = -π ∂_I⟨S_y⟩ - π`.
- The separatrix law, the stability wall `κ_s`, the second-order coefficients 15/4 and 17/16, the dressing factor `𝒟_g` of the classical metric and the origin of the factor 3. These need closed forms with Jacobi functions.
- The Frobenius coefficients `v₁` and `v₂`, which `series_inversion` takes from the main text.
- The closure of D-finite functions under algebraic substitution and the exclusion of Heun and hypergeometric representations. Neither the value `I_s = 8ω₀/π` nor the closed form of the pendulum action is formalized.
- The derivation of Section S7, which shows that the period has the logarithmic form at every compact separatrix through nondegenerate saddles of a real-analytic Hamiltonian, and the divergence law of the anharmonicity derived there.
- All numerical results, including the search for recurrences in Section S6.

## Building

The project uses Lean `v4.29.0` and Mathlib `v4.29.0` (see `lean-toolchain` and `lake-manifest.json`).

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

`Verify.lean` prints the axioms of every theorem in the table. The GitHub workflow runs the same commands and fails if any theorem depends on `sorryAx` or on an axiom other than the three standard ones.

## Verified state

With the pinned toolchain the build completes and `Verify.lean` reports 28 theorems, each depending only on `propext`, `Classical.choice` and `Quot.sound`.

## Use of AI

The Lean code was written with the AI assistant Claude (Anthropic) at the direction of the authors. The Lean kernel checks every proof independently of the assistant.

## License

Apache License 2.0, see `LICENSE`.

## Archive

A snapshot of this repository, together with the numerical code and data of the paper, is archived at https://doi.org/10.5281/zenodo.24641073.

## Citation

C.-F. Kam and E.-J. Kuo, *The Hannay angle of a nonlinear spin diverges at the excited-state quantum phase transition*, submitted to New Journal of Physics (2026).
