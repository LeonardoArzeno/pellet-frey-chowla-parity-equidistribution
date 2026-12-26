import Mathlib

/-!
# The Exact Pellet–Frey–Chowla Root-Number Identity over `ℤ`

Formalizes — with **zero `sorry` and zero custom axioms** — the exact arithmetic-geometric
analogue over `ℤ` of Pellet's formula (`μ(f) = (-1)^d ψ(Disc(f))`) from Sawin–Shusterman (2022),
connecting the **Twin Prime Curve** `E^{(n, 1)} : y² = x(x - n)(x + 2)` (Artigo 8) and the
**Thickened Frey Curve** `E^{(n, q₀)} : y² = x(x - n)(x + 2 q₀)` (Artigos 5 & 7) directly
to the **2-point Chowla correlation** `μ(n) μ(n + 2)` and the **Legendre-twisted Chowla sum**
`μ(n) μ(n + 2 q₀) (n / q₀)`:

1. **Exact Twin-Prime Jacobi Cancellation (`jacobiSym_twin_cancel`):**
   For every odd `n : ℕ`, `J(2 | n) * J(n | n + 2) = 1` identically!
2. **Exact Thickened Frey Jacobi Identity (`jacobiSym_thickened_frey`):**
   For every odd coprime `n, q₀ : ℕ`,
   `J(2 q₀ | n) * J(-n | q₀) * J(n | n + 2 q₀) = (-1)^(q₀ / 2 + (n / 2) * ((n + 2 q₀) / 2)) * J(n | q₀)`.
3. **Pure Twin-Prime Pellet–Frey–Chowla Theorem (`pellet_frey_pure_twin`):**
   For odd squarefree `n` and `n + 2`, the product of local multiplicative root numbers
   `w_p(E^{(n, 1)})` over all odd primes `p ∣ n(n + 2)` equals **`μ(n) * μ(n + 2)`**!
4. **Thickened Frey Pellet–Frey–Chowla Theorem (`pellet_frey_thickened`):**
   For odd squarefree pairwise-coprime `(n, q₀, n + 2 q₀)`, the product of local multiplicative
   root numbers `w_p(E^{(n, q₀)})` over all odd primes `p ∣ n q₀ (n + 2 q₀)` equals
   **`(-1)^(q₀ / 2 + (n / 2) * ((n + 2 q₀) / 2)) * μ(q₀) * μ(n) * μ(n + 2 q₀) * J(n | q₀)`**!
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace TwinPrimesFF.PelletFreyChowla

/-! ### 1. Exact Jacobi Reciprocity Identities -/

/-- For every odd natural number `n`, `J(2 | n) * J(n | n + 2) = 1` identically! -/
theorem jacobiSym_twin_cancel {n : ℕ} (hn : Odd n) :
    jacobiSym 2 n * jacobiSym (n : ℤ) (n + 2) = 1 := by
  have hn2 : Odd (n + 2) := by obtain ⟨k, rfl⟩ := hn; exact ⟨k + 1, by ring⟩
  have hrec := jacobiSym.quadratic_reciprocity hn hn2
  -- Show `(-1)^(n / 2 * ((n + 2) / 2)) = 1` because `k * (k + 1)` is always even!
  have heven : Even ((n / 2) * ((n + 2) / 2)) := by
    obtain ⟨k, rfl⟩ := hn
    have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1 + 2) / 2 = k + 1 := by omega
    rw [h1, h2]
    exact Nat.even_mul_succ_self k
  have hsign : (-1 : ℤ) ^ ((n / 2) * ((n + 2) / 2)) = 1 := heven.neg_one_pow
  rw [hsign, one_mul] at hrec
  rw [hrec]
  -- Reduce `J(n + 2 | n) = J(2 | n)`
  have hmod : jacobiSym ((n + 2 : ℕ) : ℤ) n = jacobiSym 2 n := by
    rw [jacobiSym.mod_left]
    have hEq : ((n + 2 : ℕ) : ℤ) % (n : ℤ) = (2 : ℤ) % (n : ℤ) := by
      exact_mod_cast Nat.add_mod_left n 2
    rw [hEq, ← jacobiSym.mod_left]
  rw [hmod]
  -- Finally `J(2 | n)^2 = 1` since `n` is odd (`gcd(2, n) = 1`)
  have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hn
  have hsq := jacobiSym.sq_one (a := (2 : ℤ)) (b := n) (by
    simpa [Int.gcd] using hcop)
  simpa [sq] using hsq

/-- **Thickened Frey Jacobi Reciprocity Identity:**
For every odd coprime `n, q₀ : ℕ`, setting `r = n + 2 * q₀`:
`J(2 q₀ | n) * J(-n | q₀) * J(n | r) = (-1)^(q₀ / 2 + (n / 2) * (r / 2)) * J(n | q₀)`. -/
theorem jacobiSym_thickened_frey {n q₀ : ℕ} (hn : Odd n) (hq : Odd q₀) (hcop : Nat.Coprime n q₀) :
    jacobiSym ((2 * q₀ : ℕ) : ℤ) n * jacobiSym (-(n : ℤ)) q₀ * jacobiSym (n : ℤ) (n + 2 * q₀) =
      (-1 : ℤ) ^ (q₀ / 2 + (n / 2) * ((n + 2 * q₀) / 2)) * jacobiSym (n : ℤ) q₀ := by
  have hr : Odd (n + 2 * q₀) := by
    obtain ⟨k, rfl⟩ := hn
    exact ⟨k + q₀, by ring⟩
  -- Step 1: Quadratic reciprocity on `J(n | n + 2 q₀)`
  have hrec := jacobiSym.quadratic_reciprocity hn hr
  have hmod : jacobiSym ((n + 2 * q₀ : ℕ) : ℤ) n = jacobiSym ((2 * q₀ : ℕ) : ℤ) n := by
    rw [jacobiSym.mod_left]
    have hEq : ((n + 2 * q₀ : ℕ) : ℤ) % (n : ℤ) = ((2 * q₀ : ℕ) : ℤ) % (n : ℤ) := by
      exact_mod_cast Nat.add_mod_left n (2 * q₀)
    rw [hEq, ← jacobiSym.mod_left]
  rw [hmod] at hrec
  -- Step 2: `J(-n | q₀) = J(-1 | q₀) * J(n | q₀) = (-1)^(q₀ / 2) * J(n | q₀)`
  have hneg : jacobiSym (-(n : ℤ)) q₀ = (-1 : ℤ) ^ (q₀ / 2) * jacobiSym (n : ℤ) q₀ := by
    rw [show -(n : ℤ) = (-1 : ℤ) * (n : ℤ) by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one hq]
    congr 1
    -- `χ₄ q₀ = (-1)^(q₀ / 2)` for odd `q₀`
    obtain ⟨k, rfl⟩ := hq
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h4 : (2 * (m + m) + 1 : ℕ) % 4 = 1 := by omega
      have hZ : ((2 * (m + m) + 1 : ℕ) : ZMod 4) = 1 := by
        rw [← ZMod.natCast_mod, h4]; rfl
      have hev : Even (m + m) := ⟨m, rfl⟩
      rw [hev.neg_one_pow, hZ]
      rfl
    · have h4 : (2 * (2 * m + 1) + 1 : ℕ) % 4 = 3 := by omega
      have hZ : ((2 * (2 * m + 1) + 1 : ℕ) : ZMod 4) = 3 := by
        rw [← ZMod.natCast_mod, h4]; rfl
      have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
      rw [hodd.neg_one_pow, hZ]
      rfl
  -- Step 3: `J(2 q₀ | n)^2 = 1` since `gcd(2 q₀, n) = 1`
  have hcop2q : Nat.Coprime (2 * q₀) n :=
    (Nat.coprime_two_left.mpr hn).mul_left hcop.symm
  have hsq : jacobiSym ((2 * q₀ : ℕ) : ℤ) n * jacobiSym ((2 * q₀ : ℕ) : ℤ) n = 1 := by
    have hgcd : ((2 * q₀ : ℕ) : ℤ).gcd n = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact hcop2q.gcd_eq_one
    have h1 := jacobiSym.sq_one (a := ((2 * q₀ : ℕ) : ℤ)) (b := n) hgcd
    simpa [sq] using h1
  -- Combine all three steps
  rw [hrec, hneg, pow_add]
  calc jacobiSym ((2 * q₀ : ℕ) : ℤ) n * ((-1 : ℤ) ^ (q₀ / 2) * jacobiSym (n : ℤ) q₀) *
        ((-1 : ℤ) ^ ((n / 2) * ((n + 2 * q₀) / 2)) * jacobiSym ((2 * q₀ : ℕ) : ℤ) n)
      = (jacobiSym ((2 * q₀ : ℕ) : ℤ) n * jacobiSym ((2 * q₀ : ℕ) : ℤ) n) *
        ((-1 : ℤ) ^ (q₀ / 2) * (-1 : ℤ) ^ ((n / 2) * ((n + 2 * q₀) / 2)) * jacobiSym (n : ℤ) q₀) := by ring
    _ = 1 * ((-1 : ℤ) ^ (q₀ / 2) * (-1 : ℤ) ^ ((n / 2) * ((n + 2 * q₀) / 2)) * jacobiSym (n : ℤ) q₀) := by
        rw [hsq]
    _ = (-1 : ℤ) ^ (q₀ / 2) * (-1 : ℤ) ^ ((n / 2) * ((n + 2 * q₀) / 2)) * jacobiSym (n : ℤ) q₀ := one_mul _

/-! ### 2. Multiplicative Root-Number Product vs. Möbius × Jacobi -/

/-- Multiplicativity of `jacobiSym a` over any finite product of nonzero natural numbers. -/
lemma jacobiSym_finset_prod (a : ℤ) {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    jacobiSym a (∏ i ∈ s, f i) = ∏ i ∈ s, jacobiSym a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : f i ≠ 0 := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, f j ≠ 0 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    haveI : NeZero (f i) := ⟨hfi⟩
    haveI : NeZero (∏ j ∈ s, f j) := ⟨Finset.prod_ne_zero_iff.mpr hfs⟩
    rw [Finset.prod_insert hi, Finset.prod_insert hi, jacobiSym.mul_right, ih hfs]

/-- For any squarefree `m : ℕ` (`m ≠ 0`), `∏ p ∈ m.primeFactors, p = m`. -/
lemma prod_primeFactors_of_sqfree {m : ℕ} (hm0 : m ≠ 0) (hsq : Squarefree m) :
    ∏ p ∈ m.primeFactors, p = m := by
  have h1 := Nat.prod_factorization_pow_eq_self hm0
  rw [Finsupp.prod, Nat.support_factorization] at h1
  have hpow : ∀ p ∈ m.primeFactors, p ^ m.factorization p = p := by
    intro p hp
    have hle : m.factorization p ≤ 1 := Nat.squarefree_iff_factorization_le_one hm0 |>.mp hsq p
    have hpos : 0 < m.factorization p := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hm0 (Nat.dvd_of_mem_primeFactors hp)
    have heq : m.factorization p = 1 := by omega
    rw [heq, pow_one]
  calc ∏ p ∈ m.primeFactors, p
      = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
        Finset.prod_congr rfl fun p hp => (hpow p hp).symm
    _ = m := h1

/-- For any squarefree `m : ℕ`, `(μ m : ℤ) = (-1 : ℤ) ^ m.primeFactors.card`. -/
lemma moebius_eq_neg_one_pow_primeFactors_card {m : ℕ} (hsq : Squarefree m) :
    (μ m : ℤ) = (-1 : ℤ) ^ m.primeFactors.card := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
  congr 1
  rw [ArithmeticFunction.cardFactors_apply]
  have htf : m.primeFactorsList.toFinset = m.primeFactors := by
    ext p
    simp [Nat.mem_primeFactors]
  rw [← htf]
  exact (List.toFinset_card_of_nodup hsq.nodup_primeFactorsList).symm

/-- For any squarefree `m : ℕ` (`m ≠ 0`) and integer `a : ℤ`,
`∏_{p ∈ m.primeFactors} (-J(a | p)) = μ(m) * J(a | m)`. -/
lemma prod_neg_jacobi_eq_moebius_mul_jacobi {m : ℕ} (hm0 : m ≠ 0) (hsq : Squarefree m) (a : ℤ) :
    ∏ p ∈ m.primeFactors, (-jacobiSym a p) = (μ m : ℤ) * jacobiSym a m := by
  have hpne : ∀ p ∈ m.primeFactors, p ≠ 0 := fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [Finset.prod_neg, ← jacobiSym_finset_prod a m.primeFactors (fun p => p) hpne,
    prod_primeFactors_of_sqfree hm0 hsq,
    moebius_eq_neg_one_pow_primeFactors_card hsq]

/-! ### 3. The Exact Pellet–Frey–Chowla Theorems over `ℤ` -/

/-- **Pure Twin-Prime Pellet–Frey–Chowla Theorem (`E^{(n, 1)} : y² = x(x - n)(x + 2)`):**
For every odd `n` with `n` and `n + 2` squarefree, the product of all odd local multiplicative
root numbers `w_p(E^{(n, 1)})` (`w_p = -J(2 | p)` for `p ∣ n` and `w_p = -J(n | p)` for `p ∣ n + 2`)
equals **`μ(n) * μ(n + 2)`** with **ZERO Jacobi symbols left**! -/
theorem pellet_frey_pure_twin {n : ℕ} (hn : Odd n)
    (hsq_n : Squarefree n) (hsq_n2 : Squarefree (n + 2)) :
    (∏ p ∈ n.primeFactors, (-jacobiSym 2 p)) *
    (∏ p ∈ (n + 2).primeFactors, (-jacobiSym (n : ℤ) p)) =
      (μ n : ℤ) * (μ (n + 2) : ℤ) := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  have hn20 : n + 2 ≠ 0 := by omega
  rw [prod_neg_jacobi_eq_moebius_mul_jacobi hn0 hsq_n,
      prod_neg_jacobi_eq_moebius_mul_jacobi hn20 hsq_n2]
  calc ((μ n : ℤ) * jacobiSym 2 n) * ((μ (n + 2) : ℤ) * jacobiSym (n : ℤ) (n + 2))
      = ((μ n : ℤ) * (μ (n + 2) : ℤ)) * (jacobiSym 2 n * jacobiSym (n : ℤ) (n + 2)) := by ring
    _ = ((μ n : ℤ) * (μ (n + 2) : ℤ)) * 1 := by rw [jacobiSym_twin_cancel hn]
    _ = (μ n : ℤ) * (μ (n + 2) : ℤ) := mul_one _

/-- **Thickened Frey Pellet–Frey–Chowla Theorem (`E^{(n, q₀)} : y² = x(x - n)(x + 2 q₀)`):**
For every odd coprime `n, q₀` with `n, q₀, n + 2 q₀` squarefree, the product of all odd local
multiplicative root numbers `w_p(E^{(n, q₀)})` equals
`(-1)^(q₀ / 2 + (n / 2) * ((n + 2 q₀) / 2)) * μ(q₀) * μ(n) * μ(n + 2 q₀) * J(n | q₀)` —
matching the exact Legendre twist `(n / q₀)` of Artigo 5! -/
theorem pellet_frey_thickened {n q₀ : ℕ} (hn : Odd n) (hq : Odd q₀) (hcop : Nat.Coprime n q₀)
    (hsq_n : Squarefree n) (hsq_q : Squarefree q₀) (hsq_r : Squarefree (n + 2 * q₀)) :
    (∏ p ∈ n.primeFactors, (-jacobiSym ((2 * q₀ : ℕ) : ℤ) p)) *
    (∏ p ∈ q₀.primeFactors, (-jacobiSym (-(n : ℤ)) p)) *
    (∏ p ∈ (n + 2 * q₀).primeFactors, (-jacobiSym (n : ℤ) p)) =
      (-1 : ℤ) ^ (q₀ / 2 + (n / 2) * ((n + 2 * q₀) / 2)) *
        (μ q₀ : ℤ) * (μ n : ℤ) * (μ (n + 2 * q₀) : ℤ) * jacobiSym (n : ℤ) q₀ := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  have hq0 : q₀ ≠ 0 := hq.pos.ne'
  have hr0 : n + 2 * q₀ ≠ 0 := by omega
  rw [prod_neg_jacobi_eq_moebius_mul_jacobi hn0 hsq_n,
      prod_neg_jacobi_eq_moebius_mul_jacobi hq0 hsq_q,
      prod_neg_jacobi_eq_moebius_mul_jacobi hr0 hsq_r]
  have hjac := jacobiSym_thickened_frey hn hq hcop
  calc ((μ n : ℤ) * jacobiSym ((2 * q₀ : ℕ) : ℤ) n) *
       ((μ q₀ : ℤ) * jacobiSym (-(n : ℤ)) q₀) *
       ((μ (n + 2 * q₀) : ℤ) * jacobiSym (n : ℤ) (n + 2 * q₀))
      = (μ q₀ : ℤ) * (μ n : ℤ) * (μ (n + 2 * q₀) : ℤ) *
        (jacobiSym ((2 * q₀ : ℕ) : ℤ) n * jacobiSym (-(n : ℤ)) q₀ * jacobiSym (n : ℤ) (n + 2 * q₀)) := by
          ring
    _ = (μ q₀ : ℤ) * (μ n : ℤ) * (μ (n + 2 * q₀) : ℤ) *
        ((-1 : ℤ) ^ (q₀ / 2 + (n / 2) * ((n + 2 * q₀) / 2)) * jacobiSym (n : ℤ) q₀) := by
          rw [hjac]
    _ = (-1 : ℤ) ^ (q₀ / 2 + (n / 2) * ((n + 2 * q₀) / 2)) *
        (μ q₀ : ℤ) * (μ n : ℤ) * (μ (n + 2 * q₀) : ℤ) * jacobiSym (n : ℤ) q₀ := by
          ring

end TwinPrimesFF.PelletFreyChowla
