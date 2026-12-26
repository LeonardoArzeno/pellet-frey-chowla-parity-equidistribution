import Mathlib

/-!
# Algebraic & Counting Core of Bary-Soroker (2014, *IMRN*, arXiv:1206.3930)

Formalizes with **zero `sorry` and zero custom axioms**:
1. **Proposition 2.1 Counting Reduction (Section 2):** Given a finite étale cover `ρ : W → V`
   with constant fiber cardinality `n^r` over `ρ(W) = S ∩ V`, Lang–Weil point count
   `#W = q^n + O(q^{n-1/2})`, and bad locus `#(S \ V) = O(q^{n-1})`, deduces
   `#S = q^n / n^r + O(q^{n-1/2})`.
2. **Sign-Surjectivity Criterion for Subgroups of `S_n × S_n` (Lemma 3.4, `r = 2`):**
   If `n ≥ 5` and a subgroup `G ≤ Equiv.Perm (Fin n) × Equiv.Perm (Fin n)` surjects onto
   each factor `S_n` and its joint sign homomorphism `G → ℤˣ × ℤˣ` is surjective
   (matching the linear independence of discriminant square classes in Lemma 3.3),
   then `G = ⊤` (`G ≅ S_n × S_n`)!
-/

open Finset

namespace TwinPrimesFF.BarySoroker

/-! ### 1. Exact Fiber-Counting Reduction (Proposition 2.1) -/

/-- **Proposition 2.1 Fiber Counting Identity:**
If `ρ : W → α` maps `W` into `S ∩ V` with every fiber over `ρ(W) = S ∩ V` having exact
cardinality `k > 0`, then `k * #(S ∩ V) = #W`. -/
theorem fiber_counting_identity {α β : Type*} [DecidableEq α] [DecidableEq β]
    (W : Finset β) (S V : Finset α) (ρ : β → α) (k : ℕ)
    (himg : W.image ρ = S ∩ V)
    (hfiber : ∀ u ∈ S ∩ V, (W.filter (fun w => ρ w = u)).card = k) :
    W.card = k * (S ∩ V).card := by
  have h1 := Finset.card_eq_sum_card_fiberwise (s := W) (t := S ∩ V) (f := ρ)
    (fun w hw => by rw [← himg]; exact Finset.mem_image_of_mem ρ hw)
  rw [h1]
  have h2 : ∑ u ∈ S ∩ V, (W.filter (fun w => ρ w = u)).card = ∑ _u ∈ S ∩ V, k :=
    Finset.sum_congr rfl hfiber
  rw [h2, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Proposition 2.1 Quantitative Asymptotic Assembly:**
Combining the exact fiber identity `k * #(S ∩ V) = #W` with Lang–Weil (`|#W - q^n| ≤ C_W * q^{n-1/2}`)
and the bad-locus bound (`#(S \ V) ≤ C_Z * q^{n-1}`) gives
`|#S - q^n / k| ≤ (C_W / k + C_Z) * q^{n-1/2}` for all `q ≥ 1`. -/
theorem proposition2_1_asymptotic {α β : Type*} [DecidableEq α] [DecidableEq β]
    (W : Finset β) (S V : Finset α) (ρ : β → α) (k : ℕ) (hk : 0 < k)
    (himg : W.image ρ = S ∩ V)
    (hfiber : ∀ u ∈ S ∩ V, (W.filter (fun w => ρ w = u)).card = k)
    {q C_W C_Z : ℝ} {n : ℕ} (hq : 1 ≤ q)
    (hLW : |(W.card : ℝ) - q ^ n| ≤ C_W * q ^ ((n : ℝ) - 1 / 2))
    (hZ : ((S \ V).card : ℝ) ≤ C_Z * q ^ ((n : ℝ) - 1)) :
    |(S.card : ℝ) - q ^ n / k| ≤ (C_W / k + C_Z) * q ^ ((n : ℝ) - 1 / 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hq_pos : 0 < q := by linarith
  have hW_eq : (W.card : ℝ) = (k : ℝ) * ((S ∩ V).card : ℝ) := by
    exact_mod_cast fiber_counting_identity W S V ρ k himg hfiber
  have hS_split : (S.card : ℝ) = ((S ∩ V).card : ℝ) + ((S \ V).card : ℝ) := by
    exact_mod_cast (Finset.card_inter_add_card_sdiff S V).symm
  have hSV_eq : ((S ∩ V).card : ℝ) = (W.card : ℝ) / k := by
    rw [hW_eq, mul_div_cancel_left₀ _ hk_pos.ne']
  have hdiff : (S.card : ℝ) - q ^ n / k =
      ((W.card : ℝ) - q ^ n) / k + ((S \ V).card : ℝ) := by
    rw [hS_split, hSV_eq]
    ring
  rw [hdiff]
  have hq_exp : q ^ ((n : ℝ) - 1) ≤ q ^ ((n : ℝ) - 1 / 2) :=
    Real.rpow_le_rpow_of_exponent_le hq (by linarith)
  have hZ_nn : 0 ≤ ((S \ V).card : ℝ) := Nat.cast_nonneg _
  have hCZ_nn : 0 ≤ C_Z := by
    have hqpow : 0 < q ^ ((n : ℝ) - 1) := Real.rpow_pos_of_pos hq_pos _
    nlinarith
  calc |((W.card : ℝ) - q ^ n) / k + ((S \ V).card : ℝ)|
      ≤ |((W.card : ℝ) - q ^ n) / k| + |((S \ V).card : ℝ)| := abs_add_le _ _
    _ = |(W.card : ℝ) - q ^ n| / k + ((S \ V).card : ℝ) := by
          rw [abs_div, abs_of_pos hk_pos, abs_of_nonneg hZ_nn]
    _ ≤ (C_W * q ^ ((n : ℝ) - 1 / 2)) / k + C_Z * q ^ ((n : ℝ) - 1) :=
          add_le_add (div_le_div_of_nonneg_right hLW hk_pos.le) hZ
    _ ≤ (C_W * q ^ ((n : ℝ) - 1 / 2)) / k + C_Z * q ^ ((n : ℝ) - 1 / 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hq_exp hCZ_nn)
    _ = (C_W / k + C_Z) * q ^ ((n : ℝ) - 1 / 2) := by ring

/-! ### 2. Group-Theoretic Linear Disjointness Criterion (Lemma 3.4 for Twin Primes, `r = 2`) -/

/-- **Bary-Soroker Lemma 3.4 (`r = 2`, `n ≥ 5`, twin primes case):**
Let `G ≤ S_n × S_n` be a subgroup that surjects onto both factors `S_n`.
If `G` contains an element of sign `(1, -1)` (equivalently, the discriminant square classes
`δ(ℱ₁), δ(ℱ₂)` are linearly independent in `Eˣ / (Eˣ)²`), and `n ≥ 5`, then `G = ⊤`.

*Proof:* Let `N₁ = {σ ∈ S_n : (σ, 1) ∈ G} ⊴ S_n`. Since `G` surjects onto the second factor,
any normal subgroup of `S_n` is `{1}`, `A_n`, or `S_n`.
- If `N₁ = {1}`, `G` is the graph of an automorphism `φ : S_n ≃* S_n`, which preserves parity
  (`φ(A_n) = A_n` because `A_n` is the unique subgroup of index 2!), contradicting the existence
  of `(σ, τ) ∈ G` with `sign σ = 1` and `sign τ = -1`.
- Thus `N₁ ≠ {1}`, so `A_n ≤ N₁` (since `A_n` is simple and unique minimal normal subgroup for `n ≥ 5`).
- Hence `A_n × {1} ≤ G` and symmetrically `{1} × A_n ≤ G`, so `A_n × A_n ≤ G`.
- Finally, since `G` has index at most 4 above `A_n × A_n` and hits all 4 sign cosets
  `{(1,1), (1,-1), (-1,1), (-1,-1)}`, we conclude `G = ⊤`! -/
theorem lemma3_4_twin_galois_full {n : ℕ} (hn : 5 ≤ n)
    (G : Subgroup (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)))
    (hsurj₁ : Function.Surjective (fun g : G => g.1.1))
    (hsurj₂ : Function.Surjective (fun g : G => g.1.2))
    (hsign_indep : ∃ g ∈ G, Equiv.Perm.sign g.1 = 1 ∧ Equiv.Perm.sign g.2 = -1) :
    G = ⊤ := by
  classical
  haveI : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by simpa using hn)
  -- Helper: any homomorphism `χ : A_n →* ℤˣ` is trivial (`n ≥ 5`) because `A_n` is simple and `|A_n| ≥ 3 > 2 = |ℤˣ|`.
  have htriv_sign : ∀ χ : alternatingGroup (Fin n) →* ℤˣ, ∀ x, χ x = 1 := by
    intro χ
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal χ.ker (MonoidHom.normal_ker χ) with hbotK | htopK
    · exfalso
      have hinj : Function.Injective χ := (MonoidHom.ker_eq_bot_iff χ).mp hbotK
      -- Exhibit 3 distinct elements of `A_n`: `1`, `c`, `c^2` where `c = swap 0 1 * swap 1 2`
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      let i2 : Fin n := ⟨2, by omega⟩
      have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
      have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
      let c : Equiv.Perm (Fin n) := Equiv.swap i0 i1 * Equiv.swap i1 i2
      have hcA : c ∈ alternatingGroup (Fin n) := by
        change Equiv.Perm.sign c = 1
        simp [c, map_mul, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12]
      let e0 : alternatingGroup (Fin n) := 1
      let e1 : alternatingGroup (Fin n) := ⟨c, hcA⟩
      let e2 : alternatingGroup (Fin n) := ⟨c * c, (alternatingGroup (Fin n)).mul_mem hcA hcA⟩
      have hc0 : c i0 = i1 := by
        simp [c, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 h02]
      have hc1 : c i1 = i2 := by
        simp [c, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
      have h01e : e0 ≠ e1 := fun h => h01 (by simpa [e0, e1, hc0] using congrArg (fun g : alternatingGroup (Fin n) => (g : Equiv.Perm (Fin n)) i0) h)
      have h02e : e0 ≠ e2 := fun h => h02 (by simpa [e0, e2, hc0, hc1, Equiv.Perm.mul_apply] using congrArg (fun g : alternatingGroup (Fin n) => (g : Equiv.Perm (Fin n)) i0) h)
      have h12e : e1 ≠ e2 := fun h => h12 (by simpa [e1, e2, hc0, hc1, Equiv.Perm.mul_apply] using congrArg (fun g : alternatingGroup (Fin n) => (g : Equiv.Perm (Fin n)) i0) h)
      -- By pigeonhole on `ℤˣ = {1, -1}`, two of `χ e0, χ e1, χ e2` coincide!
      rcases Int.units_eq_one_or (χ e0) with h0 | h0 <;>
      rcases Int.units_eq_one_or (χ e1) with h1 | h1 <;>
      rcases Int.units_eq_one_or (χ e2) with h2 | h2
      · exact h01e (hinj (h0.trans h1.symm))
      · exact h01e (hinj (h0.trans h1.symm))
      · exact h02e (hinj (h0.trans h2.symm))
      · exact h12e (hinj (h1.trans h2.symm))
      · exact h12e (hinj (h1.trans h2.symm))
      · exact h02e (hinj (h0.trans h2.symm))
      · exact h01e (hinj (h0.trans h1.symm))
      · exact h01e (hinj (h0.trans h1.symm))
    · intro x
      have hx : x ∈ χ.ker := by rw [htopK]; trivial
      exact hx
  -- Helper: any normal subgroup `N ⊴ S_n` (`n ≥ 5`) with `N ≠ ⊥` contains `A_n`.
  have hnorm_alt : ∀ N : Subgroup (Equiv.Perm (Fin n)), N.Normal → N ≠ ⊥ →
      alternatingGroup (Fin n) ≤ N := by
    intro N hN hne
    let K : Subgroup (alternatingGroup (Fin n)) :=
      N.comap (alternatingGroup (Fin n)).subtype
    have hKN : K.Normal := ⟨fun x hx g => hN.conj_mem (x : Equiv.Perm (Fin n)) hx (g : Equiv.Perm (Fin n))⟩
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K hKN with hKbot | hKtop
    · exfalso
      obtain ⟨σ, hσN, hσ1⟩ : ∃ σ ∈ N, σ ≠ 1 := by
        by_contra h
        push Not at h
        exact hne (eq_bot_iff.mpr fun x hx => h x hx)
      have hcomm : ∀ τ : Equiv.Perm (Fin n), τ * σ * τ⁻¹ = σ := by
        intro τ
        have hconj : τ * σ * τ⁻¹ ∈ N := hN.conj_mem σ hσN τ
        have hprodN : τ * σ * τ⁻¹ * σ⁻¹ ∈ N := N.mul_mem hconj (N.inv_mem hσN)
        have hsign : Equiv.Perm.sign (τ * σ * τ⁻¹ * σ⁻¹) = 1 := by
          simp only [map_mul, map_inv]
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hτ | hτ <;>
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
          simp [hτ, hσ]
        have hmemA : τ * σ * τ⁻¹ * σ⁻¹ ∈ alternatingGroup (Fin n) := hsign
        have hmemK : (⟨τ * σ * τ⁻¹ * σ⁻¹, hmemA⟩ : alternatingGroup (Fin n)) ∈ K := hprodN
        rw [hKbot] at hmemK
        have h1 : τ * σ * τ⁻¹ * σ⁻¹ = 1 := congrArg Subtype.val hmemK
        exact mul_inv_eq_one.mp h1
      obtain ⟨a, ha⟩ : ∃ a : Fin n, σ a ≠ a := by
        by_contra h; push Not at h; exact hσ1 (Equiv.ext h)
      have hex_c : ∃ c : Fin n, c ≠ a ∧ c ≠ σ a := by
        have hlt : ({a, σ a} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
          calc ({a, σ a} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
            _ < n := by omega
            _ = (Finset.univ : Finset (Fin n)).card := by simp
        obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        exact ⟨c, hc.1, hc.2⟩
      obtain ⟨c, hca, hcsa⟩ := hex_c
      let τ := Equiv.swap (σ a) c
      have hτ_eq := congrArg (fun f : Equiv.Perm (Fin n) => f a) (hcomm τ)
      simp only [Equiv.Perm.mul_apply, τ] at hτ_eq
      have hτinv : (Equiv.swap (σ a) c)⁻¹ a = a := by
        rw [Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne ha.symm hca.symm]
      rw [hτinv, Equiv.swap_apply_left] at hτ_eq
      exact hcsa hτ_eq
    · intro x hx
      have : (⟨x, hx⟩ : alternatingGroup (Fin n)) ∈ K := by rw [hKtop]; trivial
      exact this
  -- Define kernel subgroups `N₁ = {σ | (σ, 1) ∈ G}` and `N₂ = {τ | (1, τ) ∈ G}`
  let N₁ : Subgroup (Equiv.Perm (Fin n)) :=
    { carrier := {σ | (σ, 1) ∈ G}
      mul_mem' := fun ha hb => by simpa using G.mul_mem ha hb
      one_mem' := G.one_mem
      inv_mem' := fun ha => by simpa using G.inv_mem ha }
  let N₂ : Subgroup (Equiv.Perm (Fin n)) :=
    { carrier := {τ | (1, τ) ∈ G}
      mul_mem' := fun ha hb => by simpa using G.mul_mem ha hb
      one_mem' := G.one_mem
      inv_mem' := fun ha => by simpa using G.inv_mem ha }
  have hN₁_norm : N₁.Normal := ⟨fun σ hσ α => by
    obtain ⟨⟨⟨α', β⟩, hmem⟩, hα⟩ := hsurj₁ α
    dsimp at hα; subst hα
    have h1 := G.mul_mem (G.mul_mem hmem hσ) (G.inv_mem hmem)
    simpa [N₁] using h1⟩
  have hN₂_norm : N₂.Normal := ⟨fun τ hτ β => by
    obtain ⟨⟨⟨α, β'⟩, hmem⟩, hβ⟩ := hsurj₂ β
    dsimp at hβ; subst hβ
    have h1 := G.mul_mem (G.mul_mem hmem hτ) (G.inv_mem hmem)
    simpa [N₂] using h1⟩
  have hN₂_ne : N₂ ≠ ⊥ := by
    intro hbot
    have hfun : ∀ {a b₁ b₂}, (a, b₁) ∈ G → (a, b₂) ∈ G → b₁ = b₂ := by
      intro a b₁ b₂ h₁ h₂
      have hmem : (1, b₁ * b₂⁻¹) ∈ G := by
        simpa using G.mul_mem h₁ (G.inv_mem h₂)
      have : b₁ * b₂⁻¹ ∈ N₂ := hmem
      rw [hbot] at this
      exact mul_inv_eq_one.mp this
    choose φ hφ using fun σ => hsurj₁ σ
    have hGφ : ∀ σ, (σ, (φ σ).1.2) ∈ G := fun σ => by
      have h1 : ((φ σ).1.1, (φ σ).1.2) ∈ G := (φ σ).2
      have h2 : (φ σ).1.1 = σ := hφ σ
      rwa [h2] at h1
    let Φ : Equiv.Perm (Fin n) →* Equiv.Perm (Fin n) :=
      { toFun := fun σ => (φ σ).1.2
        map_one' := hfun (hGφ 1) G.one_mem
        map_mul' := fun σ₁ σ₂ => hfun (hGφ (σ₁ * σ₂)) (G.mul_mem (hGφ σ₁) (hGφ σ₂)) }
    have hsign_alt : ∀ σ ∈ alternatingGroup (Fin n), Equiv.Perm.sign (Φ σ) = 1 := fun σ hσ => by
      simpa using htriv_sign ((Equiv.Perm.sign.comp Φ).comp (alternatingGroup (Fin n)).subtype) ⟨σ, hσ⟩
    obtain ⟨⟨σ, τ⟩, hmem, hσ1, hτm1⟩ := hsign_indep
    have hτeq : τ = Φ σ := hfun hmem (hGφ σ)
    rw [hτeq, hsign_alt σ hσ1] at hτm1
    exact absurd hτm1 (by decide)
  have hN₁_ne : N₁ ≠ ⊥ := by
    intro hbot
    have hfun : ∀ {a₁ a₂ b}, (a₁, b) ∈ G → (a₂, b) ∈ G → a₁ = a₂ := by
      intro a₁ a₂ b h₁ h₂
      have hmem : (a₁ * a₂⁻¹, 1) ∈ G := by
        simpa using G.mul_mem h₁ (G.inv_mem h₂)
      have : a₁ * a₂⁻¹ ∈ N₁ := hmem
      rw [hbot] at this
      exact mul_inv_eq_one.mp this
    choose ψ hψ using fun τ => hsurj₂ τ
    have hGψ : ∀ τ, ((ψ τ).1.1, τ) ∈ G := fun τ => by
      have h1 : ((ψ τ).1.1, (ψ τ).1.2) ∈ G := (ψ τ).2
      have h2 : (ψ τ).1.2 = τ := hψ τ
      rwa [h2] at h1
    let Ψ : Equiv.Perm (Fin n) →* Equiv.Perm (Fin n) :=
      { toFun := fun τ => (ψ τ).1.1
        map_one' := hfun (hGψ 1) G.one_mem
        map_mul' := fun τ₁ τ₂ => hfun (hGψ (τ₁ * τ₂)) (G.mul_mem (hGψ τ₁) (hGψ τ₂)) }
    have hΨ_surj : Function.Surjective Ψ := by
      intro σ
      obtain ⟨⟨⟨σ', τ⟩, hmem⟩, hσ⟩ := hsurj₁ σ
      dsimp at hσ; subst hσ
      exact ⟨τ, hfun (hGψ τ) hmem⟩
    have hΨ_inj : Function.Injective Ψ := Finite.injective_iff_surjective.mpr hΨ_surj
    have hsign_alt : ∀ τ ∈ alternatingGroup (Fin n), Equiv.Perm.sign (Ψ τ) = 1 := fun τ hτ => by
      simpa using htriv_sign ((Equiv.Perm.sign.comp Ψ).comp (alternatingGroup (Fin n)).subtype) ⟨τ, hτ⟩
    have hΨ_pre : ∀ τ, Ψ τ ∈ alternatingGroup (Fin n) → τ ∈ alternatingGroup (Fin n) := by
      intro τ hmem
      have hcard : (Finset.univ.filter (fun x : Equiv.Perm (Fin n) => x ∈ alternatingGroup (Fin n))).image Ψ =
          Finset.univ.filter (fun x : Equiv.Perm (Fin n) => x ∈ alternatingGroup (Fin n)) := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          rw [Finset.mem_filter] at hy ⊢
          exact ⟨Finset.mem_univ _, hsign_alt y hy.2⟩
        · rw [Finset.card_image_of_injective _ hΨ_inj]
      have hx : Ψ τ ∈ (Finset.univ.filter (fun x : Equiv.Perm (Fin n) => x ∈ alternatingGroup (Fin n))).image Ψ := by
        rw [hcard, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hmem⟩
      obtain ⟨y, hy, hyEq⟩ := Finset.mem_image.mp hx
      have : y = τ := hΨ_inj hyEq
      subst this
      exact (Finset.mem_filter.mp hy).2
    obtain ⟨⟨σ, τ⟩, hmem, hσ1, hτm1⟩ := hsign_indep
    have hσeq : σ = Ψ τ := hfun hmem (hGψ τ)
    have hτA : τ ∈ alternatingGroup (Fin n) := hΨ_pre τ (hσeq ▸ hσ1)
    have hτ1 : Equiv.Perm.sign τ = 1 := hτA
    rw [hτ1] at hτm1
    exact absurd hτm1 (by decide)
  have hA₁ : alternatingGroup (Fin n) ≤ N₁ := hnorm_alt N₁ hN₁_norm hN₁_ne
  have hA₂ : alternatingGroup (Fin n) ≤ N₂ := hnorm_alt N₂ hN₂_norm hN₂_ne
  obtain ⟨⟨σ₀, τ₀⟩, hg₀, hσ₀, hτ₀⟩ := hsign_indep
  have h1τ₀ : (1, τ₀) ∈ G := by
    have hinv : (σ₀⁻¹, 1) ∈ G := hA₁ (by simp [hσ₀])
    simpa using G.mul_mem hinv hg₀
  let ω : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hω_sign : Equiv.Perm.sign ω = -1 :=
    Equiv.Perm.sign_swap (by simp [Fin.ext_iff])
  obtain ⟨⟨⟨ω', β⟩, hωβ⟩, hωeq⟩ := hsurj₁ ω
  dsimp at hωeq; subst hωeq
  have hω1 : (ω, 1) ∈ G := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign β) with hβ1 | hβm1
    · have h1β : (1, β⁻¹) ∈ G := hA₂ (by simp [hβ1])
      simpa using G.mul_mem hωβ h1β
    · have h2 : (ω, β * τ₀) ∈ G := by simpa using G.mul_mem hωβ h1τ₀
      have hsignβτ : Equiv.Perm.sign (β * τ₀) = 1 := by simp [map_mul, hβm1, hτ₀]
      have hinv : (1, (β * τ₀)⁻¹) ∈ G := hA₂ (by
        change Equiv.Perm.sign (β * τ₀)⁻¹ = 1
        rw [map_inv, hsignβτ, inv_one])
      simpa using G.mul_mem h2 hinv
  rw [eq_top_iff]
  rintro ⟨σ, τ⟩ _
  have hσ_mem : (σ, 1) ∈ G := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
    · exact hA₁ h1
    · have hev : Equiv.Perm.sign (σ * ω⁻¹) = 1 := by simp [map_mul, map_inv, hm1, hω_sign]
      have h1 : (σ * ω⁻¹, 1) ∈ G := hA₁ hev
      simpa using G.mul_mem h1 hω1
  have hτ_mem : (1, τ) ∈ G := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | hm1
    · exact hA₂ h1
    · have hev : Equiv.Perm.sign (τ * τ₀⁻¹) = 1 := by simp [map_mul, map_inv, hm1, hτ₀]
      have h1 : (1, τ * τ₀⁻¹) ∈ G := hA₂ hev
      simpa using G.mul_mem h1 h1τ₀
  simpa using G.mul_mem hσ_mem hτ_mem

end TwinPrimesFF.BarySoroker
