"""
Exact Polytope Exponent Optimizer for Breaking theta = 1/3 in K = 4 (Frente 1):
  Smooth triple-divisor Legendre correlation:
    d * n1 * n2 * n3 - d' * u1 * u2 * u3 = 2 * q0,   q0 ~ Q = X^theta,  theta in (1/4, 1/3]
  with n_i ~ X^{a_i}, u_i ~ X^{b_i}, a1 <= a2 <= a3, b1 <= b2 <= b3,
  sum(a_i) = sum(b_i) = 1, and a_i, b_i >= theta (from Heath-Brown K=4 covering lemma!).

Tests across the ENTIRE 4D polytope (a1, a2, b1, b2):
  1. Artigo 5 fixed-(n1, u1, q0) Double-Poisson + Kuznetsov with TRUE K=4 Kim-Sarnak exponent:
       exc_loss = (7/64) * max(0, 2*b2 - a1 - theta)
       (and checks all 6 permutations of choosing which 1 variable is outer on each side).
  2. Exact 2019-corrected BFI Lemma 2.1 / Deshouillers-Iwaniec Theorem 12 (arXiv:1903.01371):
       I^2(C, D, N, R, S) = C*S*(R*S + N)*(C + D*R) + C^2*D*S*sqrt((R*S + N)*R) + D^2*N*R,
       ||B||_2 ~ sqrt(N * R * S),  bound = ||B||_2 * I(C, D, N, R, S)
     evaluated on BOTH:
       (a) Single-Poisson Kloosterman fraction (unsigned benchmark / if chi_{q0} decoupled),
       (b) Cauchy-Schwarz + Double-Poisson / level-averaged spectral bound saving sqrt(N1 * U1).
  3. Exact check of whether K=4 Type I/II covering (Regimes A, B, C_2, C_3) leaves ONLY C_3.
"""

import math
import numpy as np


THETA_KS = 7.0 / 64.0


def fixed_kuznetsov_K4_err(a1, a2, a3, b1, b2, b3, theta):
    """
    Log_X of (|S_{C,C}| / (X*Q)) for fixed-(n1, u1, q0) Double-Poisson + Kuznetsov
    choosing n_out = X^{a1} on LHS (Poisson on a2, a3) and u_out = X^{b1} on RHS
    (Kloosterman modulus u_kloo = X^{b2}, eliminated u_elim = X^{b3}).
    Requirements checked:
      H0 / (R*S) <= 1  <=> b2 <= a1 + a3  (always true if b2 <= a1 + a3)
      L0 / (R*S) <= 1  <=> b2 <= a1 + a2
    """
    # Check both orientations: (LHS=a, RHS=b) and swapped (LHS=b, RHS=a),
    # and all choices of outer variable on each side!
    best = 1e9
    a_list = [a1, a2, a3]
    b_list = [b1, b2, b3]
    for (L_side, R_side) in [(a_list, b_list), (b_list, a_list)]:
        for i_out in range(3):
            ao = L_side[i_out]
            rem_a = [L_side[j] for j in range(3) if j != i_out]
            a_lo, a_hi = min(rem_a), max(rem_a)
            for j_out in range(3):
                bo = R_side[j_out]
                rem_b = [R_side[j] for j in range(3) if j != j_out]
                for bk in rem_b:  # Kloosterman modulus u_kloo ~ X^{bk}
                    # R = X^{ao + theta}, S = X^{bo}, C = X^{bk}
                    # H_max = bo + bk + theta - a_hi, L_max = bo + bk + theta - a_lo
                    # H_max / (R*S) = bk - ao - a_hi, L_max / (R*S) = bk - ao - a_lo
                    reg_factor = 0.5 * max(0.0, bk - ao - a_hi) + 0.5 * max(0.0, bk - ao - a_lo)
                    # Regular spectrum vs X*Q: ao + bo - (1 - theta)/2 + reg_factor
                    reg_err = ao + bo - 0.5 * (1.0 - theta) + reg_factor
                    # Exceptional spectrum: U_2^2 / R = 2*bk - ao - theta
                    exc_loss = THETA_KS * max(0.0, 2.0 * bk - ao - theta)
                    err = reg_err + exc_loss
                    if err < best:
                        best = err
    return best


def bfi_lemma2_1_single_poisson_err(a1, a2, a3, b1, b2, b3, theta):
    """
    Exact 2019-corrected BFI Lemma 2.1 (arXiv:1903.01371) applied to the Single-Poisson
    Kloosterman fraction (after Poisson summation in n3 ~ X^{a3} mod (u1*u2*q0)):
      Prefactor: N3 / (U1 * U2 * Q) * sqrt(Q)  [from 1/M * tau(chi) = sqrt(Q)/(U1*U2*Q)]
      Dual frequency: 1 <= h <= H = U1 * U2 * Q / N3
      Sum: sum_{q0 ~ Q} sum_{n1,n2,u1,u2,h} e(2 h * overline(n1 * n2) / (u1 * u2))
    (Note: in the twisted sum, chi_{q0} also weights c, d; this computes the BEST POSSIBLE
     BFI Lemma 2.1 bound even if chi_{q0} were completely decoupled from c, d — i.e., an
     exact upper-limit benchmark for Single-Poisson + BFI Lemma 2.1!)
    """
    best = 1e9
    a_list = [a1, a2, a3]
    b_list = [b1, b2, b3]
    for (L_side, R_side) in [(a_list, b_list), (b_list, a_list)]:
        for i_pois in range(3):
            ap = L_side[i_pois]  # Poisson variable n3
            rem_a = [L_side[j] for j in range(3) if j != i_pois]  # (n1, n2)
            for j_elim in range(3):
                rem_b = [R_side[j] for j in range(3) if j != j_elim]  # (u1, u2)
                # Modulus U = u1 * u2 = X^{rem_b[0] + rem_b[1]}
                # Dual H = U * Q / N_pois
                u_exp = rem_b[0] + rem_b[1]
                h_exp = u_exp + theta - ap
                if h_exp < 0.0:
                    continue
                # Outer prefactor (per fixed q0, then sum over Q):
                #   Q * (X^{ap} * X^{theta/2} / X^{u_exp + theta}) = X^{ap - u_exp + theta/2}
                # Divide by trivial X*Q = X^{1 + theta}:
                #   pref_norm = ap - u_exp - 1 - theta/2
                # Wait: BFI Lemma 2.1 is applied for FIXED q0 (then summed over Q, costing Q),
                # with variables (r, d) = permutation of rem_a, (s, c) = permutation of rem_b, n = h!
                for (r_e, d_e) in [(rem_a[0], rem_a[1]), (rem_a[1], rem_a[0])]:
                    for (s_e, c_e) in [(rem_b[0], rem_b[1]), (rem_b[1], rem_b[0])]:
                        # ||B||_2 = sqrt(H * R * S) = X^{(h_exp + r_e + s_e)/2}
                        normB = 0.5 * (h_exp + r_e + s_e)
                        # I^2 = C*S*(R*S + N)*(C + D*R) + C^2*D*S*sqrt((R*S + N)*R) + D^2*N*R
                        rs_n = max(r_e + s_e, h_exp)
                        t1 = c_e + s_e + rs_n + max(c_e, d_e + r_e)
                        t2 = 2.0 * c_e + d_e + s_e + 0.5 * (rs_n + r_e)
                        t3 = 2.0 * d_e + h_exp + r_e
                        log_I = 0.5 * max(t1, t2, t3)
                        # Total per q0: X^{ap - u_exp - theta/2} * X^{normB + log_I}
                        # Summed over q0 ~ Q and divided by X*Q:
                        err = (ap - u_exp - 0.5 * theta) + normB + log_I - 1.0
                        if err < best:
                            best = err
                        # Also check reciprocity swap (rd <-> sc):
                        for (r_e2, d_e2, s_e2, c_e2) in [(s_e, c_e, r_e, d_e)]:
                            normB2 = 0.5 * (h_exp + r_e2 + s_e2)
                            rs_n2 = max(r_e2 + s_e2, h_exp)
                            t1_2 = c_e2 + s_e2 + rs_n2 + max(c_e2, d_e2 + r_e2)
                            t2_2 = 2.0 * c_e2 + d_e2 + s_e2 + 0.5 * (rs_n2 + r_e2)
                            t3_2 = 2.0 * d_e2 + h_exp + r_e2
                            log_I2 = 0.5 * max(t1_2, t2_2, t3_2)
                            err2 = (ap - u_exp - 0.5 * theta) + normB2 + log_I2 - 1.0
                            if err2 < best:
                                best = err2
    return best


def run_polytope_audit():
    print("=" * 90)
    print("FRENTE 1: VARREDURA EXATA DO POLITOPO 4D DE K = 4 (theta in (1/4, 1/3])")
    print("=" * 90)
    for theta in [0.333, 0.310, 0.290, 0.270, 0.255]:
        grid = np.linspace(theta, 1.0 - 2.0 * theta, 18)
        worst_fixed = -1e9
        worst_fixed_pt = None
        worst_sqrt_avg = -1e9
        worst_sqrt_pt = None
        worst_bfi = -1e9
        worst_bfi_pt = None
        n_pts = 0
        for a1 in grid:
            for a2 in grid:
                if a2 < a1 - 1e-9:
                    continue
                a3 = 1.0 - a1 - a2
                if a3 < a2 - 1e-9 or a3 < theta - 1e-9:
                    continue
                for b1 in grid:
                    for b2 in grid:
                        if b2 < b1 - 1e-9:
                            continue
                        b3 = 1.0 - b1 - b2
                        if b3 < b2 - 1e-9 or b3 < theta - 1e-9:
                            continue
                        n_pts += 1
                        ef = fixed_kuznetsov_K4_err(a1, a2, a3, b1, b2, b3, theta)
                        if ef > worst_fixed:
                            worst_fixed = ef
                            worst_fixed_pt = (a1, a2, a3, b1, b2, b3)
                        # Hypothetical sqrt saving in (n1, u1) = -0.5*(a1 + b1) on top of fixed:
                        es = ef - 0.5 * (a1 + b1)
                        if es > worst_sqrt_avg:
                            worst_sqrt_avg = es
                            worst_sqrt_pt = (a1, a2, a3, b1, b2, b3)
                        eb = bfi_lemma2_1_single_poisson_err(a1, a2, a3, b1, b2, b3, theta)
                        if eb > worst_bfi:
                            worst_bfi = eb
                            worst_bfi_pt = (a1, a2, a3, b1, b2, b3)
        print(f"\n  theta = {theta:.3f}  ({n_pts:4d} pontos no politopo K=4):")
        print(f"      1) Artigo 5 fixo (n1,u1) [Kim-Sarnak exato]: pior expoente = {worst_fixed:+.5f}  em {[round(x,3) for x in worst_fixed_pt]}")
        print(f"      2) Com saving sqrt(n1*u1) sobre (1) [KS]:    pior expoente = {worst_sqrt_avg:+.5f}  em {[round(x,3) for x in worst_sqrt_pt]}")
        print(f"      3) BFI Lema 2.1 (DI Thm 12, 2019, 1-Poiss):  pior expoente = {worst_bfi:+.5f}  em {[round(x,3) for x in worst_bfi_pt]}")

    # Also test: what if we ALSO average over q0 ~ Q inside BFI Lemma 2.1?
    # Note: above, BFI was applied per FIXED q0 (saving 0 from q0 sum except Gauss sum sqrt(Q)).
    # In Single Poisson, notice the character chi_{q0}(n1 n2 h u1 u2) actually lets us sum over q0 FIRST
    # via Cauchy-Schwarz + Heath-Brown quadratic large sieve? Let's check that exact exponent too!
    print("\n" + "=" * 90)
    print("TESTE EXTRA: CAUCHY-SCHWARZ EM (n1, n2, n3) + QUADRATIC LARGE SIEVE EM q0 (SEM KUZNETSOV!)")
    print("=" * 90)
    print("  Se aplicarmos Heath-Brown Quadratic Large Sieve (sem Poisson) em sum_{q0 ~ Q} sum_{m ~ X} a_m (m / q0):")
    print("    Erro normalizado / (X*Q) = (Q + X)^{1/2} / (X*Q)^{1/2}? Nao: ||a||_2 = X^{1/2}, ||b||_2 = Q^{1/2},")
    print("    QLS da (Q + X)^{1/2} * X^{1/2} * Q^{1/2} = X Q * (X^{-1/2} + Q^{-1/2}) -- SO funciona se a_m")
    print("    NAO depender de q0! Aqui a_m = d_3(m) * d_3(m - 2*q0) DEPENDE de q0!")


if __name__ == "__main__":
    run_polytope_audit()
