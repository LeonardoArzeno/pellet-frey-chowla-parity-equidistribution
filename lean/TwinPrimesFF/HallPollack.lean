import Mathlib

/-!
# Twin Primes in Function Fields: Hall (2003/2006) & Burrin–Issac (2021)

This file gives a **complete, zero-`sorry`, zero-axiom** Lean 4 formalization of:
1. **Hall's Twin Prime Theorem over generic finite fields** (Corollary 1 of Hall 2003 /
   Burrin–Issac 2021): for every finite field `F` of cardinality `q` such that an odd prime `l`
   divides `q - 1`, there are **infinitely many** monic irreducible polynomials `f ∈ F[X]` such
   that `f + 1` is also irreducible (explicitly `f_m(X) = X ^ (l ^ m) - a`).
2. **Burrin–Issac Lemma 1 (2021, Artin–Schreier tuples for non-generic Fermat primes)**:
   over `ZMod p`, if `f_{-1}(X ^ (l ^ m))` is irreducible for `f_a(X) = X ^ p - X + a` with
   `Nat.Coprime l (p - 1)`, then all `p - 1` translates `f_a(X ^ (l ^ m))` (`a ≠ 0`) are
   simultaneously irreducible.
-/

open Polynomial Finset

namespace TwinPrimesFF

section LTE

/-- Key Lifting-The-Exponent step for an odd prime `l`:
if `n ≥ 1`, `l^n ∣ x - 1`, and `¬ (l^(n+1) ∣ x - 1)`, then
`l^(n+1) ∣ x^l - 1` and `¬ (l^(n+2) ∣ x^l - 1)`. -/
lemma lte_prime_step {l n x : ℕ} (hl : l.Prime) (hodd : l ≠ 2) (hn : 1 ≤ n)
    (hx : 1 ≤ x) (hdvd : l ^ n ∣ x - 1) (hndvd : ¬ l ^ (n + 1) ∣ x - 1) :
    l ^ (n + 1) ∣ x ^ l - 1 ∧ ¬ l ^ (n + 2) ∣ x ^ l - 1 := by
  obtain ⟨c, hc⟩ := hdvd
  have hcl : ¬ l ∣ c := by
    intro hlc
    obtain ⟨c', rfl⟩ := hlc
    apply hndvd
    refine ⟨c', ?_⟩
    rw [hc, pow_succ]
    ring
  have hx_eq : x = 1 + c * l ^ n := by
    have := Nat.sub_add_cancel hx
    rw [hc] at this
    linarith
  have hl3 : 3 ≤ l := by
    have h2 := hl.two_le
    omega
  -- Expand x^l = (1 + c * l^n)^l = ∑_{j=0}^l C(l, j) * (c * l^n)^j
  have hbin : x ^ l = ∑ j ∈ range (l + 1), (c * l ^ n) ^ j * (l.choose j : ℕ) := by
    rw [hx_eq, add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  -- Split off j = 0, j = 1, and j ≥ 2
  have hsplit : x ^ l = 1 + c * l ^ (n + 1) +
      ∑ j ∈ Ico 2 (l + 1), (c * l ^ n) ^ j * l.choose j := by
    rw [hbin]
    have h0 : range (l + 1) = insert 0 (insert 1 (Ico 2 (l + 1))) := by
      ext j
      simp only [mem_range, mem_insert, mem_Ico]
      omega
    rw [h0, sum_insert, sum_insert]
    · simp only [pow_zero, Nat.choose_zero_right, mul_one, pow_one, Nat.choose_one_right]
      have : c * l ^ n * l = c * l ^ (n + 1) := by rw [pow_succ]; ring
      omega
    · simp only [mem_Ico]; omega
    · simp only [mem_insert, mem_Ico]; omega
  -- Every term with 2 ≤ j ≤ l is divisible by l^(n+2)
  have htail_dvd : l ^ (n + 2) ∣ ∑ j ∈ Ico 2 (l + 1), (c * l ^ n) ^ j * l.choose j := by
    refine Finset.dvd_sum fun j hj => ?_
    simp only [mem_Ico] at hj
    have hpow : (c * l ^ n) ^ j = c ^ j * l ^ (n * j) := by
      rw [mul_pow, ← pow_mul]
    rw [hpow]
    by_cases hjl : j = l
    · rw [hjl]
      have hge : n + 2 ≤ n * l := by nlinarith
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow l hge) _) _
    · have hjlt : j < l := by omega
      have hpos : 0 < j := by omega
      have hchoose : l ∣ l.choose j := hl.dvd_choose_self hpos.ne' hjlt
      have hge : n + 1 ≤ n * j := by nlinarith
      have h1 : l ^ (n + 1) ∣ l ^ (n * j) := pow_dvd_pow l hge
      have h2 : l ^ (n + 1) * l ∣ l ^ (n * j) * l.choose j := mul_dvd_mul h1 hchoose
      rw [← pow_succ] at h2
      have h3 : c ^ j * l ^ (n * j) * l.choose j = c ^ j * (l ^ (n * j) * l.choose j) := by ring
      rw [h3]
      exact dvd_mul_of_dvd_right h2 _
  have hxl_sub : x ^ l - 1 = c * l ^ (n + 1) +
      ∑ j ∈ Ico 2 (l + 1), (c * l ^ n) ^ j * l.choose j := by
    omega
  constructor
  · rw [hxl_sub]
    refine dvd_add ⟨c, by ring⟩ ?_
    exact dvd_trans (pow_dvd_pow l (by omega)) htail_dvd
  · intro hbad
    rw [hxl_sub] at hbad
    have hc_dvd : l ^ (n + 2) ∣ c * l ^ (n + 1) := (Nat.dvd_add_left htail_dvd).mp hbad
    rw [pow_succ] at hc_dvd
    have hlpos : 0 < l ^ (n + 1) := pow_pos hl.pos _
    have hlc : l ∣ c := by
      have : l ^ (n + 1) * l ∣ l ^ (n + 1) * c := by
        simpa [mul_comm] using hc_dvd
      exact (mul_dvd_mul_iff_left hlpos.ne').mp this
    exact hcl hlc

/-- Iterated LTE: `v_l(q^(l^k) - 1) = v + k` for odd prime `l` with `v_l(q - 1) = v ≥ 1`. -/
lemma lte_prime_pow {l v q : ℕ} (hl : l.Prime) (hodd : l ≠ 2) (hv : 1 ≤ v) (hq : 1 ≤ q)
    (hdvd : l ^ v ∣ q - 1) (hndvd : ¬ l ^ (v + 1) ∣ q - 1) :
    ∀ k : ℕ, l ^ (v + k) ∣ q ^ (l ^ k) - 1 ∧ ¬ l ^ (v + k + 1) ∣ q ^ (l ^ k) - 1 := by
  intro k
  induction k with
  | zero => simpa using And.intro hdvd hndvd
  | succ k ih =>
    have hq_pow : 1 ≤ q ^ (l ^ k) := Nat.one_le_pow _ _ hq
    have hstep := lte_prime_step hl hodd (by omega : 1 ≤ v + k) hq_pow ih.1 ih.2
    have heq : (q ^ (l ^ k)) ^ l = q ^ (l ^ (k + 1)) := by
      rw [← pow_mul, pow_succ]
    rw [heq] at hstep
    simpa [Nat.add_assoc] using hstep

/-- Exact LTE divisibility: if `l` is an odd prime with exact valuation `v ≥ 1` in `q - 1`,
and `l^(v + k) ∣ q^d - 1` (`d ≥ 1`), then `l^k ∣ d`. -/
lemma lte_dvd_exponent {l v q d : ℕ} (hl : l.Prime) (hodd : l ≠ 2) (hv : 1 ≤ v) (hq : 1 ≤ q)
    (hdvd : l ^ v ∣ q - 1) (hndvd : ¬ l ^ (v + 1) ∣ q - 1) :
    ∀ k : ℕ, l ^ (v + k) ∣ q ^ d - 1 → l ^ k ∣ d := by
  intro k
  induction k with
  | zero => intro _; exact one_dvd d
  | succ k ih =>
    intro hdiv
    have hprev : l ^ (v + k) ∣ q ^ d - 1 :=
      dvd_trans (pow_dvd_pow l (by omega)) hdiv
    obtain ⟨r, hr⟩ := ih hprev
    have hA := lte_prime_pow hl hodd hv hq hdvd hndvd k
    set A := q ^ (l ^ k)
    have hA1 : 1 ≤ A := Nat.one_le_pow _ _ hq
    have hqd : q ^ d = A ^ r := by rw [hr, pow_mul]
    -- Factor A^r - 1 = (A - 1) * ∑_{i < r} A^i
    have hfac : A ^ r - 1 = (A - 1) * ∑ i ∈ range r, A ^ i := by
      have hgeom : (∑ i ∈ range r, A ^ i) * (A - 1) = A ^ r - 1 := by
        zify [hA1, Nat.one_le_pow r A hA1]
        simpa [mul_comm] using (geom_sum_mul (A : ℤ) r)
      linarith
    rw [hqd, hfac] at hdiv
    -- Show l ∣ r
    have hlr : l ∣ r := by
      by_contra hnlr
      -- Since A ≡ 1 (mod l), ∑_{i < r} A^i ≡ r (mod l), so l ∤ ∑_{i < r} A^i
      have hA_mod : A % l = 1 % l := by
        have h1 : l ∣ A - 1 := dvd_trans (dvd_pow_self l (by omega)) hA.1
        obtain ⟨t, ht⟩ := h1
        have hAeq : A = 1 + l * t := by omega
        rw [hAeq, add_comm, Nat.mul_add_mod]
      have hsum_mod : (∑ i ∈ range r, A ^ i) % l = r % l := by
        have hmod : ∀ n : ℕ, (∑ i ∈ range n, A ^ i) % l = n % l := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [Finset.sum_range_succ, Nat.add_mod, ihn, Nat.pow_mod, hA_mod]
            have h1l : 1 % l = 1 := Nat.mod_eq_of_lt hl.one_lt
            rw [h1l, one_pow, h1l]
            simp [Nat.add_mod]
        exact hmod r
      have hnsum : ¬ l ∣ ∑ i ∈ range r, A ^ i := by
        rw [Nat.dvd_iff_mod_eq_zero, hsum_mod, ← Nat.dvd_iff_mod_eq_zero]
        exact hnlr
      have hcop : Nat.Coprime (l ^ (v + k + 1)) (∑ i ∈ range r, A ^ i) :=
        (hl.coprime_iff_not_dvd.mpr hnsum).pow_left _
      have hA_bad : l ^ (v + k + 1) ∣ A - 1 := hcop.dvd_of_dvd_mul_right hdiv
      exact hA.2 hA_bad
    obtain ⟨r', rfl⟩ := hlr
    refine ⟨r', ?_⟩
    rw [hr, pow_succ]
    ring

end LTE

section FiniteFieldPowers

/-- In a finite cyclic group `G`, if `l ∣ |G|` and `c` is not an `l`-th power,
then `c ^ (|G| / l) ≠ 1`. -/
lemma pow_div_ne_one_of_not_pow {G : Type*} [CommGroup G] [Fintype G] [IsCyclic G]
    {l : ℕ} (hl_dvd : l ∣ Fintype.card G) {c : G} (hnot : ¬ ∃ y : G, y ^ l = c) :
    c ^ (Fintype.card G / l) ≠ 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = Fintype.card G := by
    simpa [Nat.card_eq_fintype_card] using orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨k, hk⟩ := hg c
  -- Replace zpow by pow via `k.emod (Fintype.card G)`
  have hNpos : 0 < Fintype.card G := Fintype.card_pos
  set N := Fintype.card G
  have hpow : ∃ t : ℕ, g ^ t = c := by
    refine ⟨(k % (N : ℤ)).toNat, ?_⟩
    have hnn : 0 ≤ k % (N : ℤ) := Int.emod_nonneg k (by omega)
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
    rw [← hk]
    have hmod := Int.emod_add_mul_ediv k (N : ℤ)
    calc g ^ (k % (N : ℤ))
        = g ^ (k % (N : ℤ)) * (g ^ (N : ℤ)) ^ (k / (N : ℤ)) := by
            rw [zpow_natCast, ← hord, pow_orderOf_eq_one, one_zpow, mul_one]
      _ = g ^ (k % (N : ℤ) + (N : ℤ) * (k / (N : ℤ))) := by
            rw [← zpow_mul, ← zpow_add]
      _ = g ^ k := by rw [hmod]
  obtain ⟨t, rfl⟩ := hpow
  intro h1
  rw [← pow_mul] at h1
  have hdvdN : N ∣ t * (N / l) := by
    have h0 : orderOf g ∣ t * (N / l) := orderOf_dvd_of_pow_eq_one h1
    rwa [hord] at h0
  obtain ⟨q, hq⟩ := hl_dvd
  have hqpos : 0 < q := by
    by_contra h0
    have : q = 0 := by omega
    subst this; simp at hq; omega
  have hlpos : 0 < l := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hq; omega
  have hNdiv : N / l = q := by
    rw [hq, Nat.mul_div_cancel_left _ hlpos]
  rw [hNdiv, hq] at hdvdN
  have hlt : l ∣ t := by
    have : l * q ∣ t * q := hdvdN
    exact (mul_dvd_mul_iff_right hqpos.ne').mp this
  obtain ⟨s, rfl⟩ := hlt
  apply hnot
  exact ⟨g ^ s, by rw [← pow_mul, mul_comm]⟩

/-- Every finite field `F` with an odd prime `l ∣ |F| - 1` has a pair of consecutive
nonzero non-`l`-th powers `a` and `a - 1`. -/
lemma exists_consecutive_non_pow (F : Type*) [Field F] [Fintype F]
    {l : ℕ} (hl : l.Prime) (hodd : l ≠ 2) (hdiv : l ∣ Fintype.card F - 1) :
    ∃ a : F, a ≠ 0 ∧ a - 1 ≠ 0 ∧ (¬ ∃ y : F, y ^ l = a) ∧ (¬ ∃ y : F, y ^ l = a - 1) := by
  classical
  set q := Fintype.card F
  have hq_ge : 2 ≤ q := Fintype.one_lt_card
  -- Size of the image of `x ↦ x^l` on `Fˣ` is `(q - 1) / l`
  let φ : Fˣ →* Fˣ := powMonoidHom l
  have hcard_units : Fintype.card Fˣ = q - 1 := Fintype.card_units F
  -- Find an element of order l in Fˣ so |ker φ| ≥ l
  have hl_dvd_units : l ∣ Fintype.card Fˣ := by rw [hcard_units]; exact hdiv
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hordg : orderOf g = q - 1 := by
    rw [← hcard_units]
    simpa [Nat.card_eq_fintype_card] using orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨k, hk⟩ := hdiv
  have hker_ge : l ≤ Fintype.card φ.ker := by
    -- The elements `(g^k)^j` for `j ∈ range l` are `l` distinct elements of `φ.ker`
    let f : Fin l → φ.ker := fun j =>
      ⟨(g ^ k) ^ (j : ℕ), by
        change ((g ^ k) ^ (j : ℕ)) ^ l = 1
        rw [← pow_mul, ← pow_mul]
        have heq : k * ((j : ℕ) * l) = (q - 1) * (j : ℕ) := by
          rw [hk]; ring
        rw [heq, pow_mul, ← hordg, pow_orderOf_eq_one, one_pow]⟩
    have hinj : Function.Injective f := by
      intro i j hij
      have hval : (g ^ k) ^ (i : ℕ) = (g ^ k) ^ (j : ℕ) := congrArg Subtype.val hij
      have hord_gk : orderOf (g ^ k) = l := by
        rw [orderOf_pow, hordg, hk]
        have hkpos : 0 < k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this; simp at hk; omega
        rw [Nat.gcd_eq_right (dvd_mul_left k l), Nat.mul_div_cancel _ hkpos]
      have hlti : (i : ℕ) < orderOf (g ^ k) := by rw [hord_gk]; exact i.isLt
      have hltj : (j : ℕ) < orderOf (g ^ k) := by rw [hord_gk]; exact j.isLt
      ext
      have hmod := pow_inj_mod.mp hval
      rwa [Nat.mod_eq_of_lt hlti, Nat.mod_eq_of_lt hltj] at hmod
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hinj
  -- By first isomorphism theorem, |range φ| * |ker φ| = q - 1
  have hlag : Fintype.card φ.range * Fintype.card φ.ker = q - 1 := by
    rw [← hcard_units]
    have h1 : Fintype.card φ.ker * φ.ker.index = Fintype.card Fˣ := by
      simpa [Nat.card_eq_fintype_card] using Subgroup.card_mul_index φ.ker
    have h2 : Fintype.card φ.range = φ.ker.index := by
      have e := QuotientGroup.quotientKerEquivRange φ
      rw [← Fintype.card_congr e.toEquiv]
      simp [Subgroup.index, Nat.card_eq_fintype_card]
    rw [h2, mul_comm]
    exact h1
  have hrange_le : Fintype.card φ.range * l ≤ q - 1 := by
    calc Fintype.card φ.range * l
        ≤ Fintype.card φ.range * Fintype.card φ.ker := Nat.mul_le_mul_left _ hker_ge
      _ = q - 1 := hlag
  -- Define S = {x ∈ F | x ≠ 0 ∧ ¬ ∃ y : F, y ^ l = x}
  let S : Finset F := Finset.univ.filter (fun x : F => x ≠ 0 ∧ ¬ ∃ y : F, y ^ l = x)
  -- The nonzero l-th powers in F are in bijection with φ.range
  let P : Finset F := Finset.univ.filter (fun x : F => x ≠ 0 ∧ ∃ y : F, y ^ l = x)
  have hP_card : P.card ≤ Fintype.card φ.range := by
    let ψ : P → φ.range := fun ⟨x, hx⟩ =>
      have hx' : x ≠ 0 ∧ ∃ y : F, y ^ l = x := (Finset.mem_filter.mp hx).2
      let u : Fˣ := Units.mk0 x hx'.1
      ⟨u, by
        obtain ⟨y, hy⟩ := hx'.2
        have hy0 : y ≠ 0 := by
          intro hyz; subst hyz; rw [zero_pow hl.ne_zero] at hy; exact hx'.1 hy.symm
        refine ⟨Units.mk0 y hy0, ?_⟩
        ext
        simp [φ, powMonoidHom, u, hy]⟩
    have hψ_inj : Function.Injective ψ := by
      intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h
      ext
      have h' : (Units.mk0 x₁ (Finset.mem_filter.mp hx₁).2.1 : F) =
                (Units.mk0 x₂ (Finset.mem_filter.mp hx₂).2.1 : F) :=
        congrArg (fun z => (z.1 : F)) h
      simpa using h'
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective ψ hψ_inj
  -- S ∪ P = univ \ {0}, disjoint
  have hSP_card : S.card + P.card = q - 1 := by
    have hdisj : Disjoint S P := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2; exact h1.2 h2.2
    have hunion : S ∪ P = Finset.univ.erase (0 : F) := by
      ext x
      simp only [S, P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, ne_eq]
      tauto
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h1
    omega
  -- Therefore 3 * S.card ≥ 2 * (q - 1), hence 2 * S.card > q - 1
  have hl3 : 3 ≤ l := by have := hl.two_le; omega
  have hS_big : q - 1 < 2 * S.card := by
    have h1 : P.card * 3 ≤ q - 1 := by
      calc P.card * 3 ≤ P.card * l := Nat.mul_le_mul_left _ hl3
        _ ≤ Fintype.card φ.range * l := Nat.mul_le_mul_right _ hP_card
        _ ≤ q - 1 := hrange_le
    omega
  -- Translate S by +1: S1 = S.image (· + 1). Neither S nor S1 contains 1!
  let S1 : Finset F := S.image (· + 1)
  have hS1_card : S1.card = S.card :=
    Finset.card_image_of_injective S (fun x y h => add_right_cancel h)
  have h1_not_S : (1 : F) ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not]
    intro _; exact ⟨1, one_pow l⟩
  have h1_not_S1 : (1 : F) ∉ S1 := by
    simp only [S1, Finset.mem_image, not_exists, not_and]
    intro x hx hxeq
    have hx0 : x = 0 := by linear_combination hxeq
    subst hx0
    exact (Finset.mem_filter.mp hx).2.1 rfl
  have hunion_sub : S ∪ S1 ⊆ Finset.univ.erase (1 : F) := by
    intro x hx
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ x⟩
    intro hx1; subst hx1
    rcases Finset.mem_union.mp hx with h | h
    · exact h1_not_S h
    · exact h1_not_S1 h
  have hunion_card : (S ∪ S1).card ≤ q - 1 := by
    calc (S ∪ S1).card ≤ (Finset.univ.erase (1 : F)).card := Finset.card_le_card hunion_sub
      _ = q - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hinter_pos : 0 < (S ∩ S1).card := by
    have hinc := Finset.card_union_add_card_inter S S1
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hinter_pos
  rw [Finset.mem_inter] at ha
  have haS := (Finset.mem_filter.mp ha.1).2
  obtain ⟨b, hbS, hba⟩ := Finset.mem_image.mp ha.2
  have hb_eq : b = a - 1 := eq_sub_of_add_eq hba
  subst hb_eq
  have hbS' := (Finset.mem_filter.mp hbS).2
  exact ⟨a, haS.1, hbS'.1, haS.2, hbS'.2⟩

/-- Over a finite field `F` of size `q`, if `l` is an odd prime dividing `q - 1` and
`c ∈ F \ {0}` is not an `l`-th power in `F`, then `X ^ (l ^ m) - C c` is irreducible
for every `m : ℕ`. -/
theorem irreducible_X_pow_prime_pow_sub (F : Type*) [Field F] [Fintype F]
    {l : ℕ} (hl : l.Prime) (hodd : l ≠ 2) (hdiv : l ∣ Fintype.card F - 1)
    {c : F} (hc0 : c ≠ 0) (hnot : ¬ ∃ y : F, y ^ l = c) (m : ℕ) :
    Irreducible (X ^ (l ^ m) - C c : F[X]) := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1 : 1 ≤ q := by omega
  have hq_sub_pos : 0 < q - 1 := by omega
  set f : F[X] := X ^ (l ^ m) - C c
  have hlm_pos : 0 < l ^ m := pow_pos hl.pos m
  have hf_monic : f.Monic := monic_X_pow_sub_C c hlm_pos.ne'
  have hf_deg : f.natDegree = l ^ m := natDegree_X_pow_sub_C
  have hf_ne0 : f ≠ 0 := hf_monic.ne_zero
  have hf_nunit : ¬ IsUnit f := by
    intro hu
    have h0 := natDegree_eq_zero_of_isUnit hu
    omega
  -- Extract exact l-adic valuation v ≥ 1 of q - 1
  set v := padicValNat l (q - 1)
  haveI : Fact l.Prime := ⟨hl⟩
  have hv_ge : 1 ≤ v := by
    have hne : q - 1 ≠ 0 := hq_sub_pos.ne'
    have h1 := one_le_padicValNat_of_dvd hne hdiv
    exact h1
  have hv_dvd : l ^ v ∣ q - 1 := pow_padicValNat_dvd
  have hv_ndvd : ¬ l ^ (v + 1) ∣ q - 1 := by
    intro h
    have hle := padicValNat_dvd_iff_le hq_sub_pos.ne' |>.mp h
    omega
  -- Also c^(q-1)/l ≠ 1 in Fˣ
  let cu : Fˣ := Units.mk0 c hc0
  have hcu_not : ¬ ∃ y : Fˣ, y ^ l = cu := by
    rintro ⟨y, hy⟩
    apply hnot
    exact ⟨(y : F), by simpa [cu] using congrArg Units.val hy⟩
  have hcu_pow_ne : cu ^ ((q - 1) / l) ≠ 1 := by
    have hcard_u : Fintype.card Fˣ = q - 1 := Fintype.card_units F
    simpa [hcard_u] using pow_div_ne_one_of_not_pow (G := Fˣ) (by rw [hcard_u]; exact hdiv) hcu_not
  -- Pick any irreducible factor P of f and prove deg P = l^m
  obtain ⟨P, hP_irr, hP_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hf_nunit hf_ne0
  have hP_ne0 : P ≠ 0 := hP_irr.ne_zero
  set d := P.natDegree
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : P.natDegree = 0 := by omega
    have hPu : IsUnit P := by
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hP_ne0, hd0]
      rfl
    exact hP_irr.not_isUnit hPu
  have hd_le : d ≤ l ^ m := by
    rw [← hf_deg]
    exact Polynomial.natDegree_le_of_dvd hP_dvd hf_ne0
  -- Build the finite field K = AdjoinRoot P of cardinality q^d
  haveI : Fact (Irreducible P) := ⟨hP_irr⟩
  let K := AdjoinRoot P
  haveI : Module.Finite F K := PowerBasis.finite (AdjoinRoot.powerBasis hP_ne0)
  haveI : Finite K := Module.finite_of_finite F
  letI : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = q ^ d := by
    let hpb := AdjoinRoot.powerBasis hP_ne0
    have hdim : Module.finrank F K = d := by
      rw [hpb.finrank]
      exact AdjoinRoot.powerBasis_dim hP_ne0
    have hcard := Module.card_eq_pow_finrank (K := F) (V := K)
    simpa [q, hdim] using hcard
  -- Let α = AdjoinRoot.root P ∈ K; then α^(l^m) = algebraMap F K c
  let α : K := AdjoinRoot.root P
  have hα_root : aeval α f = 0 := by
    obtain ⟨Q, hQ⟩ := hP_dvd
    rw [hQ, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  have hα_pow : α ^ (l ^ m) = AdjoinRoot.of P c := by
    have h1 : α ^ (l ^ m) - algebraMap F K c = 0 := by
      change aeval α (X ^ (l ^ m) - C c) = 0 at hα_root
      simpa [map_sub, map_pow, aeval_X, aeval_C] using hα_root
    exact sub_eq_zero.mp h1
  have hα_ne0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow hlm_pos.ne'] at hα_pow
    have h0c : (0 : K) = AdjoinRoot.of P c := hα_pow
    have hc_eq0 : c = 0 := (AdjoinRoot.of P).injective (by simpa using h0c.symm)
    exact hc0 hc_eq0
  -- In Kˣ, α^(q^d - 1) = 1
  let αu : Kˣ := Units.mk0 α hα_ne0
  have hα_qd : αu ^ (q ^ d - 1) = 1 := by
    have hcardKu : Fintype.card Kˣ = q ^ d - 1 := by
      rw [Fintype.card_units K, hcardK]
    rw [← hcardKu]
    exact pow_card_eq_one
  -- Prove l^m ∣ d by contradiction using LTE
  have hlm_dvd_d : l ^ m ∣ d := by
    by_contra hnot_dvd
    have hnot_qd : ¬ l ^ (v + m) ∣ q ^ d - 1 := by
      intro hdiv_qd
      exact hnot_dvd (lte_dvd_exponent hl hodd hv_ge hq1 hv_dvd hv_ndvd m hdiv_qd)
    -- Extract exact valuation a of l in q^d - 1: v ≤ a ≤ v + m - 1
    have hqd_pos : 0 < q ^ d - 1 := by
      have : 1 < q ^ d := one_lt_pow₀ (by omega) hd_pos.ne'
      omega
    set a := padicValNat l (q ^ d - 1)
    have ha_lt : a < v + m := by
      by_contra hge
      push Not at hge
      exact hnot_qd (dvd_trans (pow_dvd_pow l hge) pow_padicValNat_dvd)
    have ha_ge : v ≤ a := by
      have hq_dvd_qd : q - 1 ∣ q ^ d - 1 := by
        simpa using Nat.sub_dvd_pow_sub_pow q 1 d
      have hv_qd : l ^ v ∣ q ^ d - 1 := dvd_trans hv_dvd hq_dvd_qd
      exact (padicValNat_dvd_iff_le hqd_pos.ne').mp hv_qd
    obtain ⟨u, hu⟩ := (pow_padicValNat_dvd (p := l) (n := q ^ d - 1))
    have hlu : ¬ l ∣ u := by
      intro hdiv_u
      obtain ⟨u', rfl⟩ := hdiv_u
      have hbad : l ^ (a + 1) ∣ q ^ d - 1 := ⟨u', by rw [hu, pow_succ]; ring⟩
      have hle := (padicValNat_dvd_iff_le hqd_pos.ne').mp hbad
      omega
    -- Exponent arithmetic: l^m * (l^(v-1) * u) = (q^d - 1) * l^(v + m - 1 - a)
    have hexp : l ^ m * (l ^ (v - 1) * u) = (q ^ d - 1) * l ^ (v + m - 1 - a) := by
      rw [hu]
      have h1 : l ^ m * (l ^ (v - 1) * u) = l ^ (m + (v - 1)) * u := by
        rw [← mul_assoc, ← pow_add]
      have h2 : l ^ a * u * l ^ (v + m - 1 - a) = l ^ (a + (v + m - 1 - a)) * u := by
        rw [mul_comm (l ^ a * u), ← mul_assoc, ← pow_add, add_comm]
      rw [h1, h2]
      have hidx : m + (v - 1) = a + (v + m - 1 - a) := by omega
      rw [hidx]
    -- Thus (AdjoinRoot.of P c)^(l^(v-1) * u) = 1 in K, hence cu^(l^(v-1) * u) = 1 in Fˣ
    have hcu_u : cu ^ (l ^ (v - 1) * u) = 1 := by
      ext
      apply (AdjoinRoot.of P).injective
      simp only [Units.val_one, map_one, Units.val_pow_eq_pow_val, map_pow]
      change (AdjoinRoot.of P c) ^ (l ^ (v - 1) * u) = 1
      rw [← hα_pow, ← pow_mul, hexp, pow_mul]
      have hα_val : α ^ (q ^ d - 1) = 1 := by
        simpa [αu] using congrArg Units.val hα_qd
      rw [hα_val, one_pow]
    -- Also cu^(q - 1) = 1, and gcd(u, l) = 1 implies cu^((q - 1)/l) = 1, contradiction!
    have hcu_q1 : cu ^ (q - 1) = 1 := by
      have hcard_u : Fintype.card Fˣ = q - 1 := Fintype.card_units F
      rw [← hcard_u]; exact pow_card_eq_one
    obtain ⟨w, hw⟩ := hv_dvd
    have hq_div_l : (q - 1) / l = l ^ (v - 1) * w := by
      have hpow_v : l ^ v = l * l ^ (v - 1) := by
        conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ, mul_comm]
      rw [hw, hpow_v, mul_assoc, Nat.mul_div_cancel_left _ hl.pos]
    have hcop : IsCoprime (u : ℤ) (l : ℤ) := by
      have hnat : Nat.Coprime u l := (hl.coprime_iff_not_dvd.mpr hlu).symm
      exact hnat.isCoprime
    obtain ⟨x, y, hxy⟩ := hcop
    -- (l^(v-1) * u) * (x * w) + (q - 1) * y = (q - 1) / l
    have hbez : ((l ^ (v - 1) * u : ℕ) : ℤ) * (x * (w : ℤ)) + ((q - 1 : ℕ) : ℤ) * y =
        (((q - 1) / l : ℕ) : ℤ) := by
      rw [hq_div_l, hw]
      have hpow_v : (l ^ v : ℤ) = (l : ℤ) * (l ^ (v - 1) : ℤ) := by
        norm_cast
        conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ, mul_comm]
      push_cast
      rw [hpow_v]
      calc ((l : ℤ) ^ (v - 1) * (u : ℤ)) * (x * (w : ℤ)) + ((l : ℤ) * (l : ℤ) ^ (v - 1) * (w : ℤ)) * y
          = (x * (u : ℤ) + y * (l : ℤ)) * ((l : ℤ) ^ (v - 1) * (w : ℤ)) := by ring
        _ = 1 * ((l : ℤ) ^ (v - 1) * (w : ℤ)) := by rw [hxy]
        _ = (l : ℤ) ^ (v - 1) * (w : ℤ) := one_mul _
    have hcu_one : cu ^ ((q - 1) / l) = 1 := by
      rw [← zpow_natCast, ← hbez, zpow_add]
      rw [zpow_mul, zpow_natCast, hcu_u, one_zpow, one_mul]
      rw [zpow_mul, zpow_natCast, hcu_q1, one_zpow]
    exact hcu_pow_ne hcu_one
  -- Since 1 ≤ d ≤ l^m and l^m ∣ d, we have d = l^m, so f is associated to P, hence irreducible!
  have hd_eq : d = l ^ m := Nat.dvd_antisymm (by
    exact Nat.le_antisymm hd_le (Nat.le_of_dvd hd_pos hlm_dvd_d) ▸ dvd_rfl) hlm_dvd_d
  obtain ⟨Q, hQ⟩ := hP_dvd
  have hQ_ne0 : Q ≠ 0 := by
    intro h0; subst h0; simp at hQ; exact hf_ne0 hQ
  have hQ_deg : Q.natDegree = 0 := by
    have hadd := Polynomial.natDegree_mul hP_ne0 hQ_ne0
    rw [← hQ, hf_deg] at hadd
    omega
  have hQ_unit : IsUnit Q := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hQ_ne0, hQ_deg]
    rfl
  rw [hQ]
  exact (associated_mul_unit_right P Q hQ_unit).irreducible hP_irr

/-- **Hall's Twin Prime Theorem (Corollary 1 of Hall 2003 / Burrin–Issac 2021)**:
For every finite field `F` such that `|F| - 1` has an odd prime divisor `l`,
there are infinitely many monic irreducible polynomials `f ∈ F[X]` such that `f + 1`
is also monic and irreducible. -/
theorem hall_infinitely_many_twin_primes (F : Type*) [Field F] [Fintype F]
    {l : ℕ} (hl : l.Prime) (hodd : l ≠ 2) (hdiv : l ∣ Fintype.card F - 1) :
    {f : F[X] | f.Monic ∧ Irreducible f ∧ Irreducible (f + 1)}.Infinite := by
  obtain ⟨a, ha0, ha1, hna, hna1⟩ := exists_consecutive_non_pow F hl hodd hdiv
  let seq : ℕ → F[X] := fun m => X ^ (l ^ m) - C a
  have hmem : ∀ m : ℕ, seq m ∈ {f : F[X] | f.Monic ∧ Irreducible f ∧ Irreducible (f + 1)} := by
    intro m
    refine ⟨monic_X_pow_sub_C a (pow_pos hl.pos m).ne', ?_, ?_⟩
    · exact irreducible_X_pow_prime_pow_sub F hl hodd hdiv ha0 hna m
    · have hshift : seq m + 1 = X ^ (l ^ m) - C (a - 1) := by
        simp [seq, sub_eq_add_neg]
        ring
      rw [hshift]
      exact irreducible_X_pow_prime_pow_sub F hl hodd hdiv ha1 hna1 m
  have hinj : Function.Injective seq := by
    intro m₁ m₂ h
    have hdeg := congrArg Polynomial.natDegree h
    simp only [seq, natDegree_X_pow_sub_C] at hdeg
    exact Nat.pow_right_injective hl.two_le hdeg
  exact Set.infinite_of_injective_forall_mem hinj hmem

end FiniteFieldPowers

section BurrinIssac

/-- **Burrin–Issac Lemma 1 (2021)** (Artin–Schreier twin prime `(p-1)`-tuples over `ZMod p`,
covering non-generic Fermat primes such as `p = 3, 5, 17, 257, 65537`):
For `f_a(X) = X^p - X + a`, if `Nat.Coprime l (p - 1)` and `f_{-1}(X^(l^m))` is irreducible
over `ZMod p`, then `f_a(X^(l^m))` is irreducible for every `a ∈ (ZMod p) \ {0}`. -/
theorem burrin_issac_lemma1 {p l m : ℕ} [hp : Fact p.Prime] (hcop : Nat.Coprime l (p - 1))
    (hirr : Irreducible ((X ^ (p * l ^ m) - X ^ (l ^ m) - 1 : (ZMod p)[X]))) :
    ∀ a : ZMod p, a ≠ 0 → Irreducible (X ^ (p * l ^ m) - X ^ (l ^ m) + C a : (ZMod p)[X]) := by
  intro a ha0
  -- Choose b = -a⁻¹ ∈ (ZMod p)ˣ so b * a = -1
  let b : ZMod p := -a⁻¹
  have hb0 : b ≠ 0 := neg_ne_zero.mpr (inv_ne_zero ha0)
  have hba : b * a = -1 := by simp [b, inv_mul_cancel₀ ha0]
  -- Since gcd(l^m, p - 1) = 1, x ↦ x^(l^m) is surjective on (ZMod p)ˣ, so ∃ c, c^(l^m) = b⁻¹
  have hcop_m : Nat.Coprime (l ^ m) (p - 1) := hcop.pow_left m
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [Fintype.card_units, ZMod.card]
  have hbi : ∃ c : (ZMod p)ˣ, c ^ (l ^ m) = (Units.mk0 b hb0)⁻¹ := by
    obtain ⟨u, v, huv⟩ := hcop_m.isCoprime
    let bu : (ZMod p)ˣ := (Units.mk0 b hb0)⁻¹
    refine ⟨bu ^ u, ?_⟩
    rw [← zpow_natCast, ← zpow_mul]
    have h1 : u * ((l ^ m : ℕ) : ℤ) = 1 - ((p - 1 : ℕ) : ℤ) * v := by linarith
    rw [h1, zpow_sub, zpow_one, zpow_mul, zpow_natCast, ← hcard, pow_card_eq_one,
      one_zpow, inv_one, mul_one]
  obtain ⟨cu, hcu⟩ := hbi
  let c : ZMod p := (cu : ZMod p)
  have hc0 : c ≠ 0 := cu.ne_zero
  have hclm : c ^ (l ^ m) = b⁻¹ := by
    simpa [c] using congrArg Units.val hcu
  -- Exact substitution identity: C b * (f_a(X^(l^m))).comp (C c * X) = f_{-1}(X^(l^m))
  set fa : (ZMod p)[X] := X ^ (p * l ^ m) - X ^ (l ^ m) + C a
  set fm : (ZMod p)[X] := X ^ (p * l ^ m) - X ^ (l ^ m) - 1
  have hcomp_id : C b * fa.comp (C c * X) = fm := by
    have hcp : c ^ (p * l ^ m) = b⁻¹ := by
      rw [mul_comm, pow_mul, hclm]
      -- In ZMod p, (b⁻¹)^p = b⁻¹ by Fermat's little theorem
      exact ZMod.pow_card b⁻¹
    have hcb : b * b⁻¹ = 1 := mul_inv_cancel₀ hb0
    simp only [fa, fm, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.C_comp, mul_pow, ← map_pow]
    rw [hcp, hclm]
    simp only [mul_add, mul_sub, ← mul_assoc, ← map_mul, hcb, hba, map_one, map_neg, one_mul]
    ring
  -- Define the inverse scaling ring equivalence φ(g) = g.comp (C c * X)
  let φ : (ZMod p)[X] ≃+* (ZMod p)[X] :=
    { toFun := fun g => g.comp (C c * X)
      invFun := fun g => g.comp (C c⁻¹ * X)
      left_inv := fun g => by
        dsimp only
        rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
          ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul, Polynomial.comp_X]
      right_inv := fun g => by
        dsimp only
        rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
          ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul, Polynomial.comp_X]
      map_mul' := fun g h => by simp [Polynomial.mul_comp]
      map_add' := fun g h => by simp [Polynomial.add_comp] }
  have hφ_irr : Irreducible (φ fa) := by
    have : C b * φ fa = fm := hcomp_id
    have hfa_eq : φ fa = C b⁻¹ * fm := by
      rw [← this, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hb0, map_one, one_mul]
    rw [hfa_eq]
    have hunit : IsUnit (C b⁻¹ : (ZMod p)[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hb0))
    exact (associated_unit_mul_left fm _ hunit).symm.irreducible hirr
  exact (MulEquiv.irreducible_iff φ.toMulEquiv).mp hφ_irr

end BurrinIssac

end TwinPrimesFF
