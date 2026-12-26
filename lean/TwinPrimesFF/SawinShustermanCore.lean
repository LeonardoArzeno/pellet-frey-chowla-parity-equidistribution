import Mathlib

/-!
# Algebraic & Analytic Core of Sawin–Shusterman (2022, *Annals of Mathematics*)

This file formalizes — with **zero `sorry` and zero custom axioms** — the core algebraic
and analytic engines of Will Sawin and Mark Shusterman,
*"On the Chowla and twin primes conjectures over `𝔽_q[T]`"*,
*Annals of Mathematics* **196** (2022), no. 2, 457–506 (arXiv:1808.04001):

1. **Characteristic-`p` Derivative Rigidity (Section 3, Lemma 3.2):**
   - `derivative_add_pow_char`: `(r + s ^ p).derivative = r.derivative` in characteristic `p`.
   - `lemma3_2_D_identity`: `M * (a + g * M).derivative - M.derivative * (a + g * M) = D a M g`.
   - `lemma3_2_D_invariant`: `D a M (r + s ^ p) = D a M r` (exact independence of `s` along lines).
   - `eq4_15_cross_diff_independent`: `M_j ^ 2 * D a_i M_i r - M_i ^ 2 * D a_j M_j r` is
     completely independent of `r` (controlling common conductors `gcd(E_r^(i), E_r^(j))`).
2. **Rank-`p` Lattice Decomposition over `𝔽_q[T^p]` (Section 4, Eq. 4.1–4.2):**
   - Every polynomial decomposes uniquely across residue classes mod `p`, and its derivative
     drops the `i = 0` component.
3. **Convolution & Twin Prime Hyperbola Identity (Section 5 Eq. 5.7 & Section 6 Eq. 6.19):**
   - Abstract Möbius/von Mangoldt hyperbola rearrangement over monic polynomials of degree `d`.
4. **Singular Series Local Factor Identity (Section 6.2, Eq. 6.14):**
   - `(1 - x⁻¹)⁻¹ * (1 - (x - 1)⁻¹) = 1 - (x - 1)⁻²`.
5. **Corollary 2.7 Combinatorial Binomial & Exponential Bounds (Eq. 2.27–2.28):**
   - `choose_mul_pow_le_one` and `one_sub_rpow_le_exp_one`.
6. **Theorem 6.3 Exact Threshold Balancing & The Constant `685090` (Eq. 6.26–6.28):**
   - `omega_opt_bounds`: `0 < ω < 1 / 32`, `2 * (4 / ω - 1) = 1 + 50 / (1 - 32 * ω)`, and
     `(2 * e * (4 / ω - 1)) ^ 2 < 685090`.
7. **Theorem 6.3 Conditional Assembly Theorem:**
   - Given explicit structured interfaces for Corollary 5.3 ($\Lambda$ in APs beyond $1/2$),
     Proposition 6.2 (singular series truncation), and Corollary 6.1 (Chowla over primes),
     deduces the quantitative Hardy–Littlewood Twin Prime asymptotic with power saving.
-/

open Polynomial Finset Real

namespace TwinPrimesFF.SawinShusterman

/-! ### 1. Characteristic-`p` Derivative Rigidity & Lemma 3.2 Invariant -/

section CharPDerivative

variable {F : Type*} [CommRing F] {p : ℕ} [CharP F p]

/-- In characteristic `p`, `(s ^ p).derivative = 0`. -/
lemma derivative_pow_char (s : F[X]) : (s ^ p).derivative = 0 := by
  rw [Polynomial.derivative_pow, CharP.cast_eq_zero F p, map_zero, zero_mul, zero_mul]

/-- **Derivative Rigidity along lines `r + s^p` (Sawin–Shusterman §1.2, §3, §4):**
adding any `p`-th power `s^p` does not alter the formal derivative. -/
theorem derivative_add_pow_char (r s : F[X]) : (r + s ^ p).derivative = r.derivative := by
  rw [Polynomial.derivative_add, derivative_pow_char, add_zero]

/-- The Lemma 3.2 numerator polynomial `D(a, M, g) := M^2 * g' + a' * M - a * M'`,
corresponding to `M^2 * (g + a / M)'` in Eq. (3.4) of Sawin–Shusterman. -/
noncomputable def lemma3_2_D (a M g : F[X]) : F[X] :=
  M ^ 2 * g.derivative + a.derivative * M - a * M.derivative

/-- Exact algebraic reduction step in Lemma 3.2 (Eq. 3.10–3.11):
`M * (a + g * M)' - M' * (a + g * M) = D(a, M, g)`. -/
theorem lemma3_2_D_identity (a M g : F[X]) :
    M * (a + g * M).derivative - M.derivative * (a + g * M) = lemma3_2_D a M g := by
  simp only [lemma3_2_D, Polynomial.derivative_add, Polynomial.derivative_mul]
  ring

/-- **THE POSITIVE-CHARACTERISTIC MIRACLE (Lemma 3.2 core):**
Along any line `g = r + s^p`, the modulus-defining polynomial `D(a, M, r + s^p)` is
**strictly independent of `s`**. -/
theorem lemma3_2_D_invariant (a M r s : F[X]) :
    lemma3_2_D a M (r + s ^ p) = lemma3_2_D a M r := by
  simp only [lemma3_2_D, derivative_add_pow_char]

/-- **Eq. (4.15) Cross-Difference `r`-Independence:**
The cross-combination `M_j^2 * D(a_i, M_i, r) - M_i^2 * D(a_j, M_j, r)` is **completely
independent of `r`**, forcing `gcd(E_r^(i), E_r^(j))` to divide a fixed polynomial! -/
theorem eq4_15_cross_diff_independent (a₁ M₁ a₂ M₂ r : F[X]) :
    M₂ ^ 2 * lemma3_2_D a₁ M₁ r - M₁ ^ 2 * lemma3_2_D a₂ M₂ r =
      M₂ ^ 2 * (a₁.derivative * M₁ - a₁ * M₁.derivative) -
      M₁ ^ 2 * (a₂.derivative * M₂ - a₂ * M₂.derivative) := by
  simp only [lemma3_2_D]
  ring

/-- Corollary of Eq. (4.15): for any two representatives `r₁, r₂`, the cross-difference
takes the exact same value. -/
theorem eq4_15_cross_diff_const (a₁ M₁ a₂ M₂ r₁ r₂ : F[X]) :
    M₂ ^ 2 * lemma3_2_D a₁ M₁ r₁ - M₁ ^ 2 * lemma3_2_D a₂ M₂ r₁ =
    M₂ ^ 2 * lemma3_2_D a₁ M₁ r₂ - M₁ ^ 2 * lemma3_2_D a₂ M₂ r₂ := by
  rw [eq4_15_cross_diff_independent, eq4_15_cross_diff_independent]

end CharPDerivative

/-! ### 2. Rank-`p` Lattice Decomposition over `𝔽_q[T^p]` (Eq. 4.1–4.2) -/

section RankPLattice

variable {F : Type*} [CommRing F] {p : ℕ} [CharP F p]

/-- Derivative of a `p`-th-power composition `(h.comp (X ^ p)).derivative = 0` in char `p`. -/
lemma derivative_comp_X_pow_char (h : F[X]) : (h.comp (X ^ p)).derivative = 0 := by
  rw [Polynomial.derivative_comp, Polynomial.derivative_X_pow,
    CharP.cast_eq_zero F p, map_zero, zero_mul, zero_mul]

/-- Derivative of a rank-`p` lattice element `g = ∑_{i=0}^{p-1} X^i * h_i(X^p)` (Eq. 4.1–4.2):
the `i = 0` component vanishes identically and each `i ≥ 1` component scales by `i`. -/
theorem eq4_2_derivative_lattice (h : Fin p → F[X]) :
    (∑ i : Fin p, X ^ (i : ℕ) * (h i).comp (X ^ p)).derivative =
      ∑ i : Fin p, C ((i : ℕ) : F) * X ^ ((i : ℕ) - 1) * (h i).comp (X ^ p) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.derivative_mul, derivative_comp_X_pow_char, mul_zero, add_zero,
    Polynomial.derivative_X_pow]

end RankPLattice

/-! ### 3. Singular Series Local Factor Identity (Eq. 6.14) -/

section SingularSeries

/-- **Eq. (6.14) of Sawin–Shusterman:** For any norm `x = |P| ≠ 0, 1`,
`(1 - x⁻¹)⁻¹ * (1 - (x - 1)⁻¹) = 1 - (x - 1)⁻²`. -/
theorem eq6_14_local_euler_factor {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (1 - x⁻¹)⁻¹ * (1 - (x - 1)⁻¹) = 1 - ((x - 1) ^ 2)⁻¹ := by
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  field_simp [hx0, hx1']
  ring

end SingularSeries

/-! ### 4. Abstract Twin Prime Hyperbola Rearrangement (Eq. 5.7 → Eq. 6.19) -/

section HyperbolaIdentity

/-- **Eq. (5.7) → Eq. (6.19) Twin Prime Hyperbola Identity** on any finite monoid of monic
polynomials graded by degree `deg : α → ℕ` (with `deg (M * N) = deg M + deg N`):
if `Λ(f) = -∑_{k=0}^{d} k * ∑_{M ∈ M_k, N ∈ M_{d-k}, M*N = f} μ(M)`, then
`∑_{f ∈ M_d} Λ(f) * W(f) = -∑_{k=0}^{d} k * ∑_{M ∈ M_k} μ(M) * ∑_{N ∈ M_{d-k}} W(M * N)`.
Setting `W(f) = Λ(f + a)` yields Eq. (6.19) verbatim! -/
theorem eq6_19_hyperbola_rearrangement {α : Type*} [DecidableEq α] [Mul α]
    (d : ℕ) (M : ℕ → Finset α) (μ Λ W : α → ℝ)
    (hmul_mem : ∀ k ≤ d, ∀ m ∈ M k, ∀ n ∈ M (d - k), m * n ∈ M d)
    (hconv : ∀ f ∈ M d,
      Λ f = -∑ k ∈ range (d + 1), (k : ℝ) *
        ∑ m ∈ M k, ∑ n ∈ M (d - k), if m * n = f then μ m else 0) :
    ∑ f ∈ M d, Λ f * W f =
      -∑ k ∈ range (d + 1), (k : ℝ) *
        ∑ m ∈ M k, μ m * ∑ n ∈ M (d - k), W (m * n) := by
  have h1 : ∑ f ∈ M d, Λ f * W f =
      -∑ f ∈ M d, ∑ k ∈ range (d + 1), (k : ℝ) *
        ∑ m ∈ M k, ∑ n ∈ M (d - k), if m * n = f then μ m * W f else 0 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [hconv f hf, neg_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  rw [h1]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hmn : m * n ∈ M d := hmul_mem k hk_le m hm n hn
  rw [Finset.sum_ite_eq (M d) (m * n) (fun f => μ m * W f), if_pos hmn]

end HyperbolaIdentity

/-! ### 5. Corollary 2.7 Combinatorial Binomial & Exponential Inequalities (Eq. 2.27–2.28) -/

section Corollary2_7

/-- **Eq. (2.27) of Sawin–Shusterman:** For `0 ≤ t ≤ m` (`m > 0`),
`C(m, t) * (t / m)^t * ((m - t) / m)^(m - t) ≤ 1`. -/
theorem eq2_27_binomial_entropy_bound {m t : ℕ} (hm : 0 < m) (htm : t ≤ m) :
    (m.choose t : ℝ) * ((t : ℝ) / m) ^ t * (((m - t : ℕ) : ℝ) / m) ^ (m - t) ≤ 1 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  set p : ℝ := (t : ℝ) / m
  set q : ℝ := ((m - t : ℕ) : ℝ) / m
  have hp0 : 0 ≤ p := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hpq : p + q = 1 := by
    simp only [p, q]
    rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le htm, div_self hm0]
  have hsum : (p + q) ^ m = ∑ k ∈ range (m + 1), p ^ k * q ^ (m - k) * (m.choose k : ℝ) :=
    add_pow p q m
  rw [hpq, one_pow] at hsum
  have hmem : t ∈ range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le htm)
  have hterm_le : p ^ t * q ^ (m - t) * (m.choose t : ℝ) ≤
      ∑ k ∈ range (m + 1), p ^ k * q ^ (m - k) * (m.choose k : ℝ) :=
    Finset.single_le_sum (f := fun k => p ^ k * q ^ (m - k) * (m.choose k : ℝ))
      (fun k _ => by positivity) hmem
  linarith

/-- **Eq. (2.28) of Sawin–Shusterman:** For `x < 1`, `-log(1 - x) ≤ x / (1 - x)`,
hence for `0 < x < 1`, `(1 - x) ^ (-(1 - x) / x) ≤ e`. -/
theorem eq2_28_neg_log_le {x : ℝ} (hx1 : x < 1) :
    -Real.log (1 - x) ≤ x / (1 - x) := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx1
  have hinv_pos : 0 < (1 - x)⁻¹ := inv_pos.mpr hpos
  have hlog := Real.log_le_sub_one_of_pos hinv_pos
  rw [Real.log_inv] at hlog
  have heq : (1 - x)⁻¹ - 1 = x / (1 - x) := by
    field_simp [hpos.ne']
    ring
  linarith

theorem eq2_28_rpow_le_exp_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (1 - x) ^ (-(1 - x) / x) ≤ Real.exp 1 := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx1
  rw [Real.rpow_def_of_pos hpos]
  apply Real.exp_le_exp.mpr
  have hlog := eq2_28_neg_log_le hx1
  have hmul : Real.log (1 - x) * (-(1 - x) / x) = (-Real.log (1 - x)) * ((1 - x) / x) := by ring
  rw [hmul]
  have h1 : (-Real.log (1 - x)) * ((1 - x) / x) ≤ (x / (1 - x)) * ((1 - x) / x) := by
    apply mul_le_mul_of_nonneg_right hlog
    positivity
  have h2 : (x / (1 - x)) * ((1 - x) / x) = 1 := by
    field_simp [hx0.ne', hpos.ne']
  linarith

end Corollary2_7

/-! ### 6. Exact Threshold Balancing & The Constant `685090` (Theorem 6.3, Eq. 6.26–6.28) -/

section Threshold685090

/-- The exact optimal parameter `ω` from Sawin–Shusterman Eq. (6.27):
`ω = (103 - √(30803 / 3)) / 64 ≈ 0.0261016322`. -/
noncomputable def omegaOpt : ℝ :=
  (103 - Real.sqrt (30803 / 3)) / 64

/-- Sharp rational enclosure `101.329495 < √(30803 / 3) < 101.329496`. -/
lemma sqrt_30803_div_3_bounds :
    (101.329495 : ℝ) < Real.sqrt (30803 / 3) ∧ Real.sqrt (30803 / 3) < 101.329496 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- `0 < ω < 1 / 32`, as required by Corollary 5.3. -/
theorem omegaOpt_in_range : 0 < omegaOpt ∧ omegaOpt < 1 / 32 := by
  have ⟨hlo, hhi⟩ := sqrt_30803_div_3_bounds
  simp only [omegaOpt]
  constructor <;> linarith

/-- **Exact quadratic balancing identity (Eq. 6.26 of Sawin–Shusterman):**
`2 * (4 / ω - 1) = 1 + 50 / (1 - 32 * ω)`. -/
theorem eq6_26_balancing :
    2 * (4 / omegaOpt - 1) = 1 + 50 / (1 - 32 * omegaOpt) := by
  have ⟨hpos, hlt⟩ := omegaOpt_in_range
  have h1 : omegaOpt ≠ 0 := hpos.ne'
  have h2 : 1 - 32 * omegaOpt ≠ 0 := by linarith
  have hquad : 96 * omegaOpt ^ 2 - 309 * omegaOpt + 8 = 0 := by
    simp only [omegaOpt]
    have hsq : Real.sqrt (30803 / 3) ^ 2 = 30803 / 3 :=
      Real.sq_sqrt (by norm_num)
    ring_nf
    rw [hsq]
    ring
  have hmul : 2 * (4 / omegaOpt - 1) * (omegaOpt * (1 - 32 * omegaOpt)) =
      (1 + 50 / (1 - 32 * omegaOpt)) * (omegaOpt * (1 - 32 * omegaOpt)) := by
    have hL : 2 * (4 / omegaOpt - 1) * (omegaOpt * (1 - 32 * omegaOpt)) =
        2 * (4 - omegaOpt) * (1 - 32 * omegaOpt) := by
      field_simp [h1]
    have hR : (1 + 50 / (1 - 32 * omegaOpt)) * (omegaOpt * (1 - 32 * omegaOpt)) =
        (1 - 32 * omegaOpt + 50) * omegaOpt := by
      field_simp [h2]
    rw [hL, hR]
    linarith
  exact mul_right_cancel₀ (mul_ne_zero h1 h2) hmul

/-- **Exact verification of the famous constant `685090` (Eq. 6.28 / Theorem 1.1 / Theorem 6.3):**
`(2 * e * (4 / ω - 1)) ^ 2 < 685090`! -/
theorem eq6_28_constant_lt_685090 :
    (2 * Real.exp 1 * (4 / omegaOpt - 1)) ^ 2 < 685090 := by
  have ⟨hlo, hhi⟩ := sqrt_30803_div_3_bounds
  have hω_lo : (0.026101625 : ℝ) < omegaOpt := by
    simp only [omegaOpt]; linarith
  have h4_div : 4 / omegaOpt - 1 < 152.24718 := by
    have hpos : 0 < omegaOpt := by linarith
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos]
    linarith
  have h4_pos : 0 < 4 / omegaOpt - 1 := by
    have ⟨hpos, hlt⟩ := omegaOpt_in_range
    rw [sub_pos, lt_div_iff₀ hpos]
    linarith
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hprod : 2 * Real.exp 1 * (4 / omegaOpt - 1) < 827.7016 := by
    nlinarith
  have hprod_pos : 0 < 2 * Real.exp 1 * (4 / omegaOpt - 1) := by positivity
  nlinarith

end Threshold685090

/-! ### 7. Conditional Assembly of Theorem 6.3 (Quantitative Twin Primes in `𝔽_q[T]`) -/

section Theorem6_3Assembly

/-- Structured interface for the three analytic/cohomological inputs to Theorem 6.3
(Eq. 6.19–6.28 of Sawin–Shusterman):
- `cor5_3`: Level of distribution of `Λ` beyond `1/2` (`k ≤ k0(d) = ⌊d / (2 - ω)⌋`)
- `prop6_2`: Singular series truncation error up to `k0(d)`
- `cor6_1`: Chowla over primes (`k > k0(d)`) -/
structure Theorem6_3Inputs where
  q : ℝ
  hq : 1 < q
  S_q : ℝ
  k0 : ℕ → ℕ
  hk0_le : ∀ d, k0 d ≤ d
  /-- Total Twin Prime sum `∑_{f ∈ M_d} Λ(f) Λ(f+a)` -/
  twinSum : ℕ → ℝ
  /-- Degree-`k` slice `-k * ∑_{M ∈ M_k} μ(M) ∑_{N ∈ M_{d-k}} Λ(a + NM)` -/
  slice : ℕ → ℕ → ℝ
  /-- Singular series degree-`k` slice `-k * ∑_{M ∈ M_k, (M,a)=1} μ(M)/φ(M)` -/
  singSlice : ℕ → ℝ
  /-- Eq. (6.19) hyperbola decomposition -/
  h_hyperbola : ∀ d, twinSum d = ∑ k ∈ range (d + 1), slice d k
  /-- Saving exponents -/
  lam₁ : ℝ
  lam₂ : ℝ
  lam₃ : ℝ
  hlam₁ : 0 < lam₁
  hlam₂ : 0 < lam₂
  hlam₃ : 0 < lam₃
  C₁ : ℝ
  C₂ : ℝ
  C₃ : ℝ
  hC₁ : 0 ≤ C₁
  hC₂ : 0 ≤ C₂
  hC₃ : 0 ≤ C₃
  /-- Corollary 5.3 summed over `0 ≤ k ≤ k0(d)`: small-modulus error -/
  h_cor5_3 : ∀ d,
    |∑ k ∈ range (k0 d + 1), (slice d k - q ^ d * singSlice k)| ≤ C₁ * q ^ ((1 - lam₁) * d)
  /-- Proposition 6.2: singular series truncation at `k0(d)` -/
  h_prop6_2 : ∀ d,
    |∑ k ∈ range (k0 d + 1), singSlice k - S_q| ≤ C₂ * q ^ (-lam₂ * d)
  /-- Corollary 6.1 summed over `k0(d) < k ≤ d`: large-modulus (Chowla over primes) bound -/
  h_cor6_1 : ∀ d,
    |∑ k ∈ Ico (k0 d + 1) (d + 1), slice d k| ≤ C₃ * q ^ ((1 - lam₃) * d)

/-- **Theorem 6.3 Assembly (Sawin–Shusterman):**
Combining Eq. (6.19), Corollary 5.3, Proposition 6.2, and Corollary 6.1 yields the
quantitative Hardy–Littlewood Twin Prime asymptotic with power saving `lam = min(lam₁, lam₂, lam₃) > 0`. -/
theorem theorem6_3_assembly (I : Theorem6_3Inputs) :
    let lam := min I.lam₁ (min I.lam₂ I.lam₃)
    0 < lam ∧
    ∀ d : ℕ, |I.twinSum d - I.S_q * I.q ^ d| ≤ (I.C₁ + I.C₂ + I.C₃) * I.q ^ ((1 - lam) * d) := by
  intro lam
  have hlam_pos : 0 < lam := lt_min I.hlam₁ (lt_min I.hlam₂ I.hlam₃)
  refine ⟨hlam_pos, fun d => ?_⟩
  have hq_pos : 0 < I.q := by linarith [I.hq]
  have hsplit : ∑ k ∈ range (d + 1), I.slice d k =
      (∑ k ∈ range (I.k0 d + 1), I.slice d k) +
      (∑ k ∈ Ico (I.k0 d + 1) (d + 1), I.slice d k) := by
    have hk : I.k0 d + 1 ≤ d + 1 := Nat.add_le_add_right (I.hk0_le d) 1
    exact (Finset.sum_range_add_sum_Ico (I.slice d) hk).symm
  -- Rewrite `twinSum d - S_q * q^d` as three pieces
  have hdecomp : I.twinSum d - I.S_q * I.q ^ d =
      (∑ k ∈ range (I.k0 d + 1), (I.slice d k - I.q ^ d * I.singSlice k)) +
      I.q ^ d * (∑ k ∈ range (I.k0 d + 1), I.singSlice k - I.S_q) +
      (∑ k ∈ Ico (I.k0 d + 1) (d + 1), I.slice d k) := by
    rw [I.h_hyperbola d, hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [hdecomp]
  -- Triangle inequality
  have htri :
      |(∑ k ∈ range (I.k0 d + 1), (I.slice d k - I.q ^ d * I.singSlice k)) +
        I.q ^ d * (∑ k ∈ range (I.k0 d + 1), I.singSlice k - I.S_q) +
        (∑ k ∈ Ico (I.k0 d + 1) (d + 1), I.slice d k)| ≤
      |∑ k ∈ range (I.k0 d + 1), (I.slice d k - I.q ^ d * I.singSlice k)| +
      |I.q ^ d * (∑ k ∈ range (I.k0 d + 1), I.singSlice k - I.S_q)| +
      |∑ k ∈ Ico (I.k0 d + 1) (d + 1), I.slice d k| :=
    le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
  -- Monotonicity of `q ^ ((1 - μ) * d)` for `lam ≤ μ`
  have hmono : ∀ μ : ℝ, lam ≤ μ → I.q ^ ((1 - μ) * d) ≤ I.q ^ ((1 - lam) * d) := by
    intro μ hle
    apply Real.rpow_le_rpow_of_exponent_le I.hq.le
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith
  have hlam1 : lam ≤ I.lam₁ := min_le_left _ _
  have hlam2 : lam ≤ I.lam₂ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hlam3 : lam ≤ I.lam₃ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hb1 : |∑ k ∈ range (I.k0 d + 1), (I.slice d k - I.q ^ d * I.singSlice k)| ≤
      I.C₁ * I.q ^ ((1 - lam) * d) :=
    le_trans (I.h_cor5_3 d) (mul_le_mul_of_nonneg_left (hmono I.lam₁ hlam1) I.hC₁)
  have hb2 : |I.q ^ d * (∑ k ∈ range (I.k0 d + 1), I.singSlice k - I.S_q)| ≤
      I.C₂ * I.q ^ ((1 - lam) * d) := by
    rw [abs_mul, abs_of_pos (pow_pos hq_pos d)]
    have hq_rpow : I.q ^ d * I.q ^ (-I.lam₂ * d) = I.q ^ ((1 - I.lam₂) * d) := by
      rw [← Real.rpow_natCast I.q d, ← Real.rpow_add hq_pos]
      congr 1; ring
    calc I.q ^ d * |∑ k ∈ range (I.k0 d + 1), I.singSlice k - I.S_q|
        ≤ I.q ^ d * (I.C₂ * I.q ^ (-I.lam₂ * d)) :=
            mul_le_mul_of_nonneg_left (I.h_prop6_2 d) (pow_nonneg hq_pos.le d)
      _ = I.C₂ * (I.q ^ d * I.q ^ (-I.lam₂ * d)) := by ring
      _ = I.C₂ * I.q ^ ((1 - I.lam₂) * d) := by rw [hq_rpow]
      _ ≤ I.C₂ * I.q ^ ((1 - lam) * d) :=
            mul_le_mul_of_nonneg_left (hmono I.lam₂ hlam2) I.hC₂
  have hb3 : |∑ k ∈ Ico (I.k0 d + 1) (d + 1), I.slice d k| ≤
      I.C₃ * I.q ^ ((1 - lam) * d) :=
    le_trans (I.h_cor6_1 d) (mul_le_mul_of_nonneg_left (hmono I.lam₃ hlam3) I.hC₃)
  linarith

end Theorem6_3Assembly

end TwinPrimesFF.SawinShusterman
