import Mathlib

/-!
# MIMO Polynomial Encapsulation of Integers (Degree-0 DC Embedding)

Formalizes — with **zero `sorry` and zero custom axioms** — the exact algebraic behavior of
encapsulating an integer `n ∈ ℤ` (a degree-0 constant) into a monic polynomial
`P_{n, c}(T) = T^d + c_{d-1} T^{d-1} + ... + c_1 T + n ∈ ℤ[T]` and passing it through the
MIMO prime-channel bank `Φ_z : ℤ[T] → ∏_{p ≤ z} 𝔽_p[T]`:

1. **Why pure degree `d = 0` cannot enter Sawin–Shusterman (`const_not_irreducible_over_field`):**
   Every constant polynomial `C a` over a field `F` is either `0` or a unit, hence **never**
   irreducible, and its derivative vanishes identically.
2. **Exact Lossless Unencapsulation at `T = 0` (`unencap_encapPoly`):**
   For `d ≥ 1`, evaluating `P_{n,c}(0) = n` and `(P_{n,c} + 2)(0) = n + 2` recovers the integers
   with zero carries.
3. **Exact Prime-Channel Divisibility Equivalence (`mimo_channel_dvd_iff_X_dvd`):**
   For every prime `p` and `d ≥ 1`:
   `(p : ℤ) ∣ n ↔ (X : (ZMod p)[X]) ∣ (encapPoly d c n).map (Int.castRingHom (ZMod p))`.
4. **Exact Unencapsulation Soundness Theorem (`mimo_encapsulation_twin_prime_soundness`):**
   If `d ≥ 2`, `n ≥ 2`, and for every prime `p` with `p * p ≤ n + 2`, BOTH
   `(encapPoly d c n) mod p` and `(encapPoly d c n + 2) mod p` are irreducible in `(ZMod p)[X]`,
   then **`n.Prime ∧ (n + 2).Prime`** (unencapsulating at `T = 0` yields a genuine integer twin prime!).
5. **Exact Primorial Obstruction Theorem (`primorial_window_obstruction_209`):**
   At `z = 7` (`P(7) = 210 > 49 = 7²`), `n = 209 = 11 * 19` is composite, yet there exists an
   explicit global cubic `P(T) = T^3 + c_2 T^2 + c_1 T + 209 ∈ ℤ[T]` whose reductions in ALL 4
   channels `𝔽_2[T], 𝔽_3[T], 𝔽_5[T], 𝔽_7[T]` are twin irreducibles — proving formally that
   channel-wise irreducibility up to `z` only guarantees `z`-roughness unless the CRT lift is
   independently forced into `[2, z²]`.
-/

open Polynomial Finset

namespace TwinPrimesFF.MimoEncapsulation

/-! ### 1. Pure Degree-0 Obstruction over Any Field -/

/-- A degree-0 (constant) polynomial `C a` over a field `F` is **never** irreducible
(it is either `0` or a unit) and its derivative is `0`. -/
theorem const_not_irreducible_over_field {F : Type*} [Field F] (a : F) :
    ¬ Irreducible (C a : F[X]) ∧ (C a : F[X]).derivative = 0 := by
  refine ⟨?_, Polynomial.derivative_C⟩
  intro hirr
  by_cases ha : a = 0
  · subst ha; simp at hirr
  · exact hirr.not_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha))

/-! ### 2. Degree-`d` MIMO Companion Encapsulation & Exact Unencapsulation at `T = 0` -/

/-- Encapsulate an integer `n` as the degree-0 (DC) constant term of a monic degree-`d`
polynomial `P_{n, c}(T) = T^d + ∑_{i=1}^{d-1} c_i T^i + n ∈ ℤ[T]`. -/
noncomputable def encapPoly (d : ℕ) (c : ℕ → ℤ) (n : ℤ) : ℤ[X] :=
  X ^ d + (∑ i ∈ Finset.Ico 1 d, C (c i) * X ^ i) + C n

/-- Unencapsulation recovers the degree-0 integer mode by evaluation at `T = 0`. -/
def unencap (P : ℤ[X]) : ℤ := P.eval 0

/-- Exact lossless round-trip on the integer `n` for any `d ≥ 1`. -/
theorem unencap_encapPoly {d : ℕ} (hd : 1 ≤ d) (c : ℕ → ℤ) (n : ℤ) :
    unencap (encapPoly d c n) = n := by
  simp only [unencap, encapPoly, eval_add, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul]
  have h0d : (0 : ℤ) ^ d = 0 := zero_pow (by omega)
  have hsum : ∑ i ∈ Finset.Ico 1 d, c i * (0 : ℤ) ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    rw [zero_pow (by omega), mul_zero]
  rw [h0d, hsum, add_zero, zero_add]

/-- Twin arm unencapsulation: `(P_{n,c} + 2)(0) = n + 2`. -/
theorem unencap_encapPoly_add_two {d : ℕ} (hd : 1 ≤ d) (c : ℕ → ℤ) (n : ℤ) :
    unencap (encapPoly d c n + C 2) = n + 2 := by
  simp only [unencap, eval_add, eval_C]
  exact congrArg (· + 2) (unencap_encapPoly hd c n)

/-! ### 3. Exact Prime-Channel Divisibility Equivalence & Unencapsulation Soundness -/

/-- Channel projection `ℤ[X] → (ZMod p)[X]`. -/
noncomputable def channelProj (p : ℕ) (P : ℤ[X]) : (ZMod p)[X] :=
  P.map (Int.castRingHom (ZMod p))

/-- The lower-degree tail `∑_{i=1}^{d-1} c_i X^i + C n` has degree strictly less than `d`. -/
lemma degree_encapTail_lt {d : ℕ} (hd : 1 ≤ d) (c : ℕ → ℤ) (n : ℤ) :
    ((∑ i ∈ Finset.Ico 1 d, C (c i) * X ^ i) + C n).degree < (d : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro k hk
  simp only [coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_C]
  have hk0 : k ≠ 0 := by omega
  rw [if_neg hk0, add_zero]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hid : i < d := (Finset.mem_Ico.mp hi).2
  have hki : k ≠ i := by omega
  rw [if_neg hki, mul_zero]

lemma encapPoly_monic {d : ℕ} (hd : 1 ≤ d) (c : ℕ → ℤ) (n : ℤ) :
    (encapPoly d c n).Monic := by
  have hlow : ((∑ i ∈ Finset.Ico 1 d, C (c i) * X ^ i) + C n).degree < (X ^ d : ℤ[X]).degree := by
    rw [degree_X_pow]
    exact degree_encapTail_lt hd c n
  have hrew : encapPoly d c n = X ^ d + ((∑ i ∈ Finset.Ico 1 d, C (c i) * X ^ i) + C n) := by
    simp [encapPoly, add_assoc]
  rw [hrew]
  exact (monic_X_pow d).add_of_left hlow

lemma encapPoly_natDegree {d : ℕ} (hd : 1 ≤ d) (c : ℕ → ℤ) (n : ℤ) :
    (encapPoly d c n).natDegree = d := by
  have hlow : ((∑ i ∈ Finset.Ico 1 d, C (c i) * X ^ i) + C n).degree < (X ^ d : ℤ[X]).degree := by
    rw [degree_X_pow]
    exact degree_encapTail_lt hd c n
  have hrew : encapPoly d c n = X ^ d + ((∑ i ∈ Finset.Ico 1 d, C (c i) * X ^ i) + C n) := by
    simp [encapPoly, add_assoc]
  rw [hrew]
  have hdeg := Polynomial.degree_add_eq_left_of_degree_lt hlow
  rw [degree_X_pow] at hdeg
  exact Polynomial.natDegree_eq_of_degree_eq_some hdeg

/-- The degree of `channelProj p (encapPoly d c n)` is `d` for any prime `p`. -/
lemma natDegree_channelProj_encapPoly {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) (c : ℕ → ℤ) (n : ℤ) :
    (channelProj p (encapPoly d c n)).natDegree = d := by
  rw [channelProj, (encapPoly_monic hd c n).natDegree_map, encapPoly_natDegree hd c n]

/-- **Exact MIMO Channel Divisibility Equivalence:**
For any `p : ℕ` and degree `d ≥ 1`,
`(p : ℤ) ∣ n` in `ℤ` if and only if `X ∣ (P_{n,c} mod p)` in `(ZMod p)[X]`. -/
theorem mimo_channel_dvd_iff_X_dvd {p d : ℕ} (hd : 1 ≤ d) (c : ℕ → ℤ) (n : ℤ) :
    ((p : ℤ) ∣ n) ↔ (X : (ZMod p)[X]) ∣ channelProj p (encapPoly d c n) := by
  rw [Polynomial.X_dvd_iff, channelProj, Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero]
  change ((p : ℤ) ∣ n) ↔ (unencap (encapPoly d c n) : ZMod p) = 0
  rw [unencap_encapPoly hd c n, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- If `d ≥ 2` and `channelProj p (encapPoly d c n)` is irreducible in `(ZMod p)[X]`,
then `p` cannot divide `n`. -/
theorem not_dvd_of_channel_irreducible {p d : ℕ} [hp : Fact p.Prime] (hd : 2 ≤ d)
    (c : ℕ → ℤ) (n : ℤ) (hirr : Irreducible (channelProj p (encapPoly d c n))) :
    ¬ ((p : ℤ) ∣ n) := by
  intro hdvd
  have hd1 : 1 ≤ d := by omega
  have hXdvd : (X : (ZMod p)[X]) ∣ channelProj p (encapPoly d c n) :=
    (mimo_channel_dvd_iff_X_dvd hd1 c n).mp hdvd
  obtain ⟨Q, hQ⟩ := hXdvd
  rcases hirr.isUnit_or_isUnit hQ with hXu | hQu
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hXu
    simp at hdeg
  · have hQdeg := Polynomial.natDegree_eq_zero_of_isUnit hQu
    have hXne : (X : (ZMod p)[X]) ≠ 0 := Polynomial.X_ne_zero
    have hQne : Q ≠ 0 := hQu.ne_zero
    have hdeg := natDegree_channelProj_encapPoly (p := p) hd1 c n
    rw [hQ, Polynomial.natDegree_mul hXne hQne, Polynomial.natDegree_X, hQdeg] at hdeg
    omega

/-- **Exact MIMO Encapsulation Soundness Theorem for Integer Twin Primes:**
Let `d ≥ 2` and `n ≥ 2`. If `P(T) = encapPoly d c n` has BOTH `P mod p` and `(P + 2) mod p`
irreducible in `(ZMod p)[X]` for every prime channel `p` with `p^2 ≤ n + 2`, then
unencapsulating at `T = 0` rigorously yields a **twin prime pair `(n, n + 2)` in `ℕ`**! -/
theorem mimo_encapsulation_twin_prime_soundness {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (c : ℕ → ℤ)
    (hbank : ∀ p : ℕ, (hp : p.Prime) → p * p ≤ n + 2 →
      haveI : Fact p.Prime := ⟨hp⟩
      Irreducible (channelProj p (encapPoly d c (n : ℤ))) ∧
      Irreducible (channelProj p (encapPoly d c ((n + 2 : ℕ) : ℤ)))) :
    n.Prime ∧ (n + 2).Prime := by
  have hprime_of_nodvd : ∀ m : ℕ, 2 ≤ m →
      (∀ p : ℕ, p.Prime → p * p ≤ m → ¬ p ∣ m) → m.Prime := by
    intro m hm hno
    by_contra hnot
    have hfac := Nat.minFac_prime (by omega : m ≠ 1)
    have hle : m.minFac * m.minFac ≤ m := by
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hnot
      simpa [sq] using hsq
    exact hno m.minFac hfac hle (Nat.minFac_dvd m)
  constructor
  · refine hprime_of_nodvd n hn fun p hp hpp hdvd => ?_
    haveI : Fact p.Prime := ⟨hp⟩
    have hirr := (hbank p hp (by omega)).1
    exact not_dvd_of_channel_irreducible hd c (n : ℤ) hirr (Int.ofNat_dvd.mpr hdvd)
  · refine hprime_of_nodvd (n + 2) (by omega) fun p hp hpp hdvd => ?_
    haveI : Fact p.Prime := ⟨hp⟩
    have hirr := (hbank p hp hpp).2
    exact not_dvd_of_channel_irreducible hd c ((n + 2 : ℕ) : ℤ) hirr (Int.ofNat_dvd.mpr hdvd)

/-! ### 4. Exact Primorial Obstruction Counterexample (`P(T) = T^3 + 71 T + 209`) -/

/-- A monic degree-3 polynomial over a field `F` with no roots in `F` is irreducible! -/
lemma irreducible_cubic_of_no_roots {F : Type*} [Field F] {f : F[X]}
    (hdeg : f.natDegree = 3) (hnoroot : ∀ x : F, f.eval x ≠ 0) :
    Irreducible f := by
  have hf0 : f ≠ 0 := by intro h; subst h; simp at hdeg
  have hfnunit : ¬ IsUnit f := by
    intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨hfnunit, fun g h hgh => ?_⟩
  have hg0 : g ≠ 0 := by intro h0; subst h0; simp at hgh; exact hf0 hgh
  have hh0 : h ≠ 0 := by intro h0; subst h0; simp at hgh; exact hf0 hgh
  have hsum : g.natDegree + h.natDegree = 3 := by
    rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, hdeg]
  have hno1 : ∀ q : F[X], q ∣ f → q.natDegree ≠ 1 := by
    intro q hqf hq1
    have hq0 : q ≠ 0 := by intro h0; subst h0; simp at hq1
    obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one (by
      rw [Polynomial.degree_eq_natDegree hq0, hq1]; rfl)
    obtain ⟨s, rfl⟩ := hqf
    apply hnoroot r
    rw [Polynomial.eval_mul, hr, zero_mul]
  have hg1 : g.natDegree ≠ 1 := hno1 g ⟨h, hgh⟩
  have hh1 : h.natDegree ≠ 1 := hno1 h ⟨g, by rw [mul_comm]; exact hgh⟩
  have hcase : g.natDegree = 0 ∨ h.natDegree = 0 := by omega
  rcases hcase with hg0d | hh0d
  · left
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hg0, hg0d]; rfl
  · right
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hh0, hh0d]; rfl

/-- Helper: degree of `X^3 + C a * X + C b` over a field is `3`. -/
lemma natDegree_depressed_cubic {F : Type*} [Field F] (a b : F) :
    (X ^ 3 + C a * X + C b : F[X]).natDegree = 3 := by
  have hlow : (C a * X + C b : F[X]).natDegree < (X ^ 3 : F[X]).natDegree := by
    rw [natDegree_X_pow]
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ (by simp))
    calc (C a * X : F[X]).natDegree
        ≤ (C a : F[X]).natDegree + (X : F[X]).natDegree := natDegree_mul_le
      _ = 1 := by simp
      _ < 3 := by omega
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt hlow, natDegree_X_pow]

/-- **Exact Primorial Obstruction Theorem (`z = 7`, `P(7) = 210 > 49 = 7²`):**
For the explicit global cubic `P(T) = T^3 + 71 T + 209 ∈ ℤ[T]`,
1. `unencap P = 209` and `unencap (P + 2) = 211`;
2. BOTH `P mod p` and `(P + 2) mod p` are **simultaneously irreducible** in **ALL 4** prime
   channels `p ∈ {2, 3, 5, 7}` (`p ≤ 7`);
3. YET `209 = 11 * 19` is **COMPOSITE** in `ℕ` (because `209 > 7² = 49`)! -/
theorem primorial_window_obstruction_209 :
    let P : ℤ[X] := X ^ 3 + C 71 * X + C 209
    unencap P = 209 ∧
    unencap (P + C 2) = 211 ∧
    ¬ (209 : ℕ).Prime ∧
    (Irreducible (channelProj 2 P) ∧ Irreducible (channelProj 2 (P + C 2))) ∧
    (Irreducible (channelProj 3 P) ∧ Irreducible (channelProj 3 (P + C 2))) ∧
    (Irreducible (channelProj 5 P) ∧ Irreducible (channelProj 5 (P + C 2))) ∧
    (Irreducible (channelProj 7 P) ∧ Irreducible (channelProj 7 (P + C 2))) := by
  intro P
  have hun1 : unencap P = 209 := by simp [unencap, P]
  have hun2 : unencap (P + C 2) = 211 := by simp [unencap, P]
  have hcomp : ¬ (209 : ℕ).Prime := by
    have heq : (209 : ℕ) = 11 * 19 := by norm_num
    rw [heq]
    exact Nat.not_prime_mul (by norm_num) (by norm_num)
  have hproj : ∀ (p : ℕ) (a b : ℤ),
      channelProj p (X ^ 3 + C a * X + C b) =
        (X ^ 3 + C (a : ZMod p) * X + C (b : ZMod p) : (ZMod p)[X]) := by
    intro p a b
    simp [channelProj, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X]
  have hno5a : ∀ x : ZMod 5, x ^ 3 + 71 * x + 209 ≠ 0 := by decide
  have hno5b : ∀ x : ZMod 5, x ^ 3 + 71 * x + 211 ≠ 0 := by decide
  have hno7a : ∀ x : ZMod 7, x ^ 3 + 71 * x + 209 ≠ 0 := by decide
  have hno7b : ∀ x : ZMod 7, x ^ 3 + 71 * x + 211 ≠ 0 := by decide
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hproj2 : ∀ (p : ℕ),
      channelProj p (P + C 2) = (X ^ 3 + C (71 : ZMod p) * X + C (211 : ZMod p) : (ZMod p)[X]) := by
    intro p
    have hP2 : P + C 2 = X ^ 3 + C 71 * X + C 211 := by
      simp only [P, add_assoc, ← map_add]; norm_num
    rw [hP2, hproj]
    simp only [Int.cast_ofNat]
  have hcub : ∀ (p : ℕ) [Fact p.Prime] (a b : ZMod p),
      (∀ x : ZMod p, x ^ 3 + a * x + b ≠ 0) →
      Irreducible (X ^ 3 + C a * X + C b : (ZMod p)[X]) := by
    intro p _ a b hno
    refine irreducible_cubic_of_no_roots (natDegree_depressed_cubic a b) fun x => ?_
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
    exact hno x
  have h2 : Irreducible (channelProj 2 P) ∧ Irreducible (channelProj 2 (P + C 2)) := by
    rw [show channelProj 2 P = X ^ 3 + C (71 : ZMod 2) * X + C (209 : ZMod 2) from by
          simpa [P] using hproj 2 71 209, hproj2 2]
    exact ⟨hcub 2 71 209 (by decide), hcub 2 71 211 (by decide)⟩
  have h3 : Irreducible (channelProj 3 P) ∧ Irreducible (channelProj 3 (P + C 2)) := by
    rw [show channelProj 3 P = X ^ 3 + C (71 : ZMod 3) * X + C (209 : ZMod 3) from by
          simpa [P] using hproj 3 71 209, hproj2 3]
    exact ⟨hcub 3 71 209 (by decide), hcub 3 71 211 (by decide)⟩
  have h5 : Irreducible (channelProj 5 P) ∧ Irreducible (channelProj 5 (P + C 2)) := by
    rw [show channelProj 5 P = X ^ 3 + C (71 : ZMod 5) * X + C (209 : ZMod 5) from by
          simpa [P] using hproj 5 71 209, hproj2 5]
    exact ⟨hcub 5 71 209 hno5a, hcub 5 71 211 hno5b⟩
  have h7 : Irreducible (channelProj 7 P) ∧ Irreducible (channelProj 7 (P + C 2)) := by
    rw [show channelProj 7 P = X ^ 3 + C (71 : ZMod 7) * X + C (209 : ZMod 7) from by
          simpa [P] using hproj 7 71 209, hproj2 7]
    exact ⟨hcub 7 71 209 hno7a, hcub 7 71 211 hno7b⟩
  exact ⟨hun1, hun2, hcomp, h2, h3, h5, h7⟩

end TwinPrimesFF.MimoEncapsulation
