"""
Direct Experimental Resolution of the Representational Analogy (F_q[T] <-> Z):
  Tests all 3 candidate representational bridges head-to-head on real integers:
    1. Base-q polynomial lift iota_q(n) in F_q[T] (carries + correlation with mu_Z(n)
       and behavior along base-q "derivative-frozen lines" r + sum s_k q^{p k}).
    2. Buium-Joyal-Borger p-derivation delta_p(n) = (n - n^p) / p (the exact
       arithmetic analogue of d/dT on Z in F_1 / Lambda-ring geometry):
       verifies that the MIMO bank {(n mod p, delta_p(n) mod p)}_{p <= z} detects
       mu^2(n) (squarefreeness) 100% EXACTLY, and quantifies what it misses (sign).
    3. Pellet-Frey Global Readout w(E^{(n,1)}) = -w_2 * mu(n)*mu(n+2) on X^{1/3}-rough
       integers (Artigo 3): verifies exact parity separation {Omega(n)+Omega(n+2) in {2,4}}
       vs {3}, plus truncated local root-number correlation W_z(n) vs true mu(n)mu(n+2).
"""

import math
import numpy as np
import sympy as sp

from verify_function_field_twins import poly_mu, poly_trim


def int_to_base_q_poly(n: int, q: int):
    digits = []
    while n > 0:
        digits.append(n % q)
        n //= q
    return poly_trim(digits, q)


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


# =============================================================================
# TEST 1: Base-q Polynomial Lift iota_q : Z -> F_q[T] (Carries & Correlation)
# =============================================================================

def test_base_q_lift():
    print("=" * 86)
    print("TEST 1: LIFT EM BASE q  iota_q : Z -> F_q[T]  (CARRIES + CORRELACAO COM mu_Z)")
    print("=" * 86)
    for q in [3, 5, 7]:
        # 1A: Carry corruption rate on products a * b
        # Compare iota_q(a * b) vs poly_mul(iota_q(a), iota_q(b)) in F_q[T]
        no_carry = 0
        total_pairs = 0
        rng = np.random.default_rng(42 + q)
        xs = rng.integers(q, q**3, size=400)
        ys = rng.integers(q, q**3, size=400)
        for a, b in zip(xs, ys):
            pa = int_to_base_q_poly(int(a), q)
            pb = int_to_base_q_poly(int(b), q)
            pab_int = int_to_base_q_poly(int(a) * int(b), q)
            # Polynomial product in F_q[T]
            res = [0] * (len(pa) + len(pb) - 1)
            for i, ca in enumerate(pa):
                for j, cb in enumerate(pb):
                    res[i + j] = (res[i + j] + ca * cb) % q
            pab_poly = poly_trim(res, q)
            if pab_int == pab_poly:
                no_carry += 1
            total_pairs += 1

        # 1B: Direct correlation between mu_Z(n) and mu_{F_q[T]}(iota_q(n))
        N_lo, N_hi = q**3, q**4 if q == 3 else min(q**4, 2500)
        # Note: iota_q(n) has leading coeff in {1..q-1}; make monic by dividing lc
        mu_z_list = []
        mu_fq_list = []
        for n in range(N_lo, N_hi):
            mz = int(sp.mobius(n))
            pf = int_to_base_q_poly(n, q)
            mf = poly_mu(pf, q)
            mu_z_list.append(mz)
            mu_fq_list.append(mf)
        mz_arr = np.array(mu_z_list, dtype=float)
        mf_arr = np.array(mu_fq_list, dtype=float)
        corr_1pt = float(np.mean(mz_arr * mf_arr))
        # Also 2-point twin correlation: mu_Z(n)mu_Z(n+2) vs mu_Fq(iota(n))mu_Fq(iota(n+2))
        corr_2pt = float(np.mean((mz_arr[:-2] * mz_arr[2:]) * (mf_arr[:-2] * mf_arr[2:])))
        se = 1.0 / math.sqrt(len(mz_arr))
        print(f"  q = {q}:")
        print(f"      Multiplicacao sem carry (iota(ab) == iota(a)*iota(b)): {no_carry}/{total_pairs} ({100*no_carry/total_pairs:.1f}%)")
        print(f"      Correlacao 1-ponto  E[mu_Z(n) * mu_Fq(iota_q(n))]          = {corr_1pt:+.5f}  (ruido 1/sqrt(N) = {se:.5f})")
        print(f"      Correlacao 2-pontos E[mu_Z(n)mu_Z(n+2) * mu_Fq(...)mu_Fq]  = {corr_2pt:+.5f}")


# =============================================================================
# TEST 2: Buium-Joyal-Borger p-Derivation delta_p(n) = (n - n^p) / p (F_1 Jet)
# =============================================================================

def test_buium_p_derivation():
    print("\n" + "=" * 86)
    print("TEST 2: DERIVACAO ARITMETICA DE BUIUM-BORGER  delta_p(n) = (n - n^p) / p  (JATOS F_1)")
    print("=" * 86)
    # Exact theorem: for any prime p and any integer n >= 1,
    #   p^2 | n   <==>   (n == 0 mod p) AND (delta_p(n) == 0 mod p)!
    # Because delta_p(n) = (n - n^p)/p = n/p - p^{p-1} (n/p)^p == n/p (mod p) when p | n!
    # So the MIMO bank {(n mod p, delta_p(n) mod p)}_{p <= sqrt(N)} detects mu^2(n) 100% EXACTLY!
    N = 2000
    z = math.isqrt(N)
    primes = list(sp.primerange(2, z + 1))
    exact_sqfree = 0
    for n in range(1, N + 1):
        # Compute via Buium jet bank (ONLY mod p^2 arithmetic: delta_p(n) mod p = ((n - pow(n, p, p*p)) // p) % p)
        sqfree_pred = 1
        for p in primes:
            if n % p == 0:
                dp_mod_p = ((n - pow(n, p, p * p)) // p) % p
                if dp_mod_p == 0:
                    sqfree_pred = 0
                    break
        true_sqfree = 1 if int(sp.mobius(n)) != 0 else 0
        assert sqfree_pred == true_sqfree
        exact_sqfree += 1

    # Now check: does the sign of delta_p(n) mod p (Legendre symbol of delta_p(n)!) know ANYTHING about mu(n)?
    # Notice: for squarefree n with p | n, delta_p(n) == n/p (mod p)!
    # Wait a second!! LOOK AT THAT IDENTITY:
    #   When p | n (and n squarefree), delta_p(n) == n/p (mod p)!!
    #   Check: prod_{p | n} (delta_p(n) / p) == prod_{p | n} ((n/p) / p) = prod_{p < q | n} (q/p)(p/q)!!
    #   WHOA!! BY QUADRATIC RECIPROCITY, prod_{p < q | n} (p/q)(q/p) = (-1)^{#{(p,q): p,q == 3 mod 4}}!!
    #   IT COMPUTES ONLY (-1)^{C(omega_3(n), 2)} (NOT (-1)^{omega(n)} = mu(n))!!
    rec_check = 0
    for n in range(3, 1000, 2):
        if int(sp.mobius(n)) == 0:
            continue
        facs = sp.primefactors(n)
        prod_leg = 1
        for p in facs:
            dp_mod_p = ((n - pow(n, p, p * p)) // p) % p
            prod_leg *= legendre(dp_mod_p, p)
        # Number of prime factors == 3 mod 4
        k3 = sum(1 for p in facs if p % 4 == 3)
        expected = (-1) ** (k3 * (k3 - 1) // 2)
        assert prod_leg == expected, f"Mismatch at n={n}: {prod_leg} != {expected}"
        rec_check += 1
    print(f"  [Jatos de Buium -> mu^2(n)] Verificado em 1..{N} ({len(primes)} canais p <= {z}):")
    print(f"      p^2 | n  <==>  n == 0 (mod p) E delta_p(n) == 0 (mod p)  -->  {exact_sqfree}/{N} (100% EXATO!)")
    print(f"  [DESCOBERTA SOBRE O 'DISCRIMINANTE' DE BUIUM]:")
    print(f"      Quando p | n (n livre de quadrados), delta_p(n) == n/p (mod p)!")
    print(f"      Logo o produto 'resultante' prod_{{p|n}} (delta_p(n) / p) == (-1)^{{C(omega_3(n), 2)}}")
    print(f"      Verificado em {rec_check}/{rec_check} impares livres de quadrados < 1000 (100% EXATO!)")
    print(f"      ==> O resultante de Buium NAO le (-1)^omega(n) = mu(n); le apenas C(omega_3, 2) mod 2!")


# =============================================================================
# TEST 3: Pellet-Frey Global Readout w(E^{(n,1)}) on X^{1/3}-Rough Integers
# =============================================================================

def test_pellet_frey_rough_separation():
    print("\n" + "=" * 86)
    print("TEST 3: LEITURA PELLET-FREY w(E^{(n,1)}) EM INTEIROS X^{1/3}-ASPEROS (ARTIGO 3 x CHOWLA)")
    print("=" * 86)
    X = 30000
    y = int(round((2 * X) ** (1.0 / 3.0)))  # X^{1/3} roughness cutoff
    # Count X^{1/3}-rough pairs (n, n+2) in (X, 2X] odd squarefree, classified by (Omega(n), Omega(n+2))
    counts = {(1, 1): 0, (1, 2): 0, (2, 1): 0, (2, 2): 0}
    parity_plus = 0   # w_odd = +1 <=> Omega(n) + Omega(n+2) in {2, 4} (twin prime OR twin semiprime)
    parity_minus = 0  # w_odd = -1 <=> Omega(n) + Omega(n+2) == 3      (Chen: prime + semiprime)
    for n in range(X + 1 if X % 2 == 0 else X, 2 * X + 1, 2):
        r = n + 2
        fn = sp.factorint(n)
        fr = sp.factorint(r)
        if any(e >= 2 for e in fn.values()) or any(e >= 2 for e in fr.values()):
            continue
        if min(fn.keys()) <= y or min(fr.keys()) <= y:
            continue
        on = len(fn)
        or_ = len(fr)
        assert on in (1, 2) and or_ in (1, 2)
        counts[(on, or_)] += 1
        # Compute odd local root number product directly from curve E^{(n,1)}
        w_odd = 1
        for p in fn:
            w_odd *= -legendre(2, p)
        for p in fr:
            w_odd *= -legendre(n, p)
        assert w_odd == ((-1) ** (on + or_))
        if w_odd == 1:
            parity_plus += 1
        else:
            parity_minus += 1
    total = sum(counts.values())
    print(f"  Janela ({X}, {2*X}], corte de aspereza y = {y} (~(2X)^(1/3)): {total} pares asperos livres de quadrados")
    print(f"      (1,1) PRIMOS GEMEOS:         {counts[(1,1)]:5d}  (w_odd = +1)")
    print(f"      (2,2) SEMIPRIMOS GEMEOS:     {counts[(2,2)]:5d}  (w_odd = +1)")
    print(f"      (1,2)+(2,1) CHEN (P+P2):     {counts[(1,2)] + counts[(2,1)]:5d}  (w_odd = -1)")
    print(f"      Total w_odd = +1: {parity_plus:5d} ({100*parity_plus/total:.2f}%)  vs  w_odd = -1: {parity_minus:5d} ({100*parity_minus/total:.2f}%)")
    print(f"      Diferenca = sum_{{rough}} w_odd(E^(n,1)) = {parity_plus - parity_minus:+d}  (razao = {(parity_plus-parity_minus)/total:+.5f})")

    # Also measure truncated local root-number product W_z(n) correlation with true mu(n)mu(n+2)
    print("\n  Correlacao da leitura local truncada W_z(n) = prod_{p<=z} w_p(E^(n,1)) com mu(n)mu(n+2):")
    sample_ns = [n for n in range(1001, 5000, 2) if sp.mobius(n) != 0 and sp.mobius(n + 2) != 0]
    for z in [5, 11, 23, 47, 71]:
        corr_num = 0
        for n in sample_ns:
            true_ch = int(sp.mobius(n)) * int(sp.mobius(n + 2))
            wz = 1
            for p in sp.primefactors(n):
                if p <= z:
                    wz *= -legendre(2, p)
            for p in sp.primefactors(n + 2):
                if p <= z:
                    wz *= -legendre(n, p)
            corr_num += wz * true_ch
        print(f"      z = {z:2d} (z/sqrt(5000) = {z/math.sqrt(5000):.2f}): E[W_z(n) * mu(n)mu(n+2)] = {corr_num / len(sample_ns):+.5f}")


if __name__ == "__main__":
    test_base_q_lift()
    test_buium_p_derivation()
    test_pellet_frey_rough_separation()
    print("\nALL REPRESENTATIONAL ANALOGY TESTS COMPLETED.")
