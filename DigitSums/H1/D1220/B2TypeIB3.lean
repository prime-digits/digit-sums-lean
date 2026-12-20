import Mathlib
import DigitSums.H1.D1220.B2Small

/-!
# D1220.B2 — node N_I′ `TypeIConvLevel` from Theorem 1.1(b3) (`SpecB1B5.SpecB3_typeI`)

Paper 1 v4.3, proof of `thm:level-signed`, ll.2022–2031: "In `eq:full-level-wf`, truncating
`|λ_q| > n^{B₁}` costs `O(N n^{4C₀²+4-B₁})` via `|λ_q| ≤ τ_{2C₀}(q)` and
`Σ_{q ≤ Q₀} τ_{2C₀}(q)²/q ≪ n^{4C₀²}`, after which `ν^♭_I` reduces ... to
Theorem `thm:typeI-level-one` (with `max(C₀,9)` for `C₀`, `U₀Q₀ ≤ N^{1/2-ε+4δ₀}`, and
`A + B₁` for `A`)."

Proved here: `typeIConvLevel_of_b3 : (∀ b r d C0 ε A, SpecB3_typeI b r d C0 ε A) → TypeIConvLevel`.

* rows `K = G² U³ W ≤ W n^{2B} N^{3δ₀}` and `Q ≤ N^{1/2-ε}` give `K Q ≤ N^{1-ε/2}` as soon as
  `W n^{2B} ≤ N^{1/2}`; (b3) is applied with `ε/2`, `C₀ = 5` (`|α_k| ≤ τ₅(k)`), `A + B₁`;
* the moduli with `|λ_q| > n^{B₁}` cost `n^{-B₁} Σ_q τ_{C₀}(q)² |Δ_q|`, bounded by the row
  structure (`norm_typeIDisc_le`) and `Σ τ_{C₀}² (1/q + 1/φ(q) + 1) ≪ n^{2C₀²}`;
* the finitely many small `n` (where `W n^{2B} > N^{1/2}`) are bounded crudely via
  `τ_k(m) ≤ m^k` (`N ≤ N₀` there).
-/

namespace D1220.B2

open SpecB1B5 Finset

/-! ## 1. Elementary inputs -/

lemma tauK_le_pow (k m : ℕ) (hm : 1 ≤ m) : tauK k m ≤ m ^ k := by
  induction k generalizing m with
  | zero => simp only [tauK, pow_zero]; split_ifs <;> simp
  | succ k ih =>
    rw [dv_tauK_succ]
    calc ∑ d ∈ m.divisors, tauK k d ≤ ∑ d ∈ m.divisors, m ^ k :=
          Finset.sum_le_sum fun d hd => (ih d (Nat.pos_of_mem_divisors hd)).trans
            (Nat.pow_le_pow_left (Nat.divisor_le hd) k)
      _ = m.divisors.card * m ^ k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m * m ^ k := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self m)
      _ = m ^ (k + 1) := by ring

lemma le_maxUnitNorm' {q a : ℕ} {g : ℕ → ℂ} (ha : a < q) (hc : Nat.Coprime a q) :
    ‖g a‖ ≤ maxUnitNorm q g := by
  unfold maxUnitNorm
  have : ‖g a‖₊ ≤ ((Finset.range q).filter (fun a => Nat.Coprime a q)).sup (fun a => ‖g a‖₊) :=
    Finset.le_sup (f := fun a => ‖g a‖₊) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hc⟩)
  exact_mod_cast this

lemma maxUnitNorm_congr' {q : ℕ} {g h : ℕ → ℂ} (hgh : ∀ a, a < q → Nat.Coprime a q → g a = h a) :
    maxUnitNorm q g = maxUnitNorm q h := by
  unfold maxUnitNorm
  congr 1
  refine Finset.sup_congr rfl fun a ha => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
  rw [hgh a (Finset.mem_range.mp h1) h2]

lemma coprime_mod_of_coprime {q x : ℕ} (h : Nat.Coprime q x) : Nat.Coprime (x % q) q := by
  unfold Nat.Coprime; rw [← Nat.gcd_rec q x]; exact h

lemma nat_le_pow_self {b n : ℕ} (hb : 2 ≤ b) : n ≤ b ^ n :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hb n)

/-- `Σ_{q ≤ Q} τ_j(q)²/φ(q) ≤ (1 + log Q)^{2j²}`. -/
lemma sum_tauK_sq_div_totient_le (Q j : ℕ) :
    ∑ q ∈ Icc 1 Q, (tauK j q : ℝ) ^ 2 / Nat.totient q ≤ Lg Q ^ (2 * j * j) := by
  have hg := sum_tauK_mul_le (fun q => (tauK j q : ℝ) * (tauK 2 q : ℝ))
    (fun _ => by positivity) (by simp [dv_tauK_at_one])
    (fun d e => by
      have h1 := tauK_mul_le_real j d e
      have h2 := tauK_mul_le_real 2 d e
      calc (tauK j (d * e) : ℝ) * (tauK 2 (d * e) : ℝ)
          ≤ ((tauK j d : ℝ) * tauK j e) * ((tauK 2 d : ℝ) * tauK 2 e) :=
            mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
        _ = _ := by ring) Q j
  have h2 : ∑ q ∈ Icc 1 Q, (tauK j q : ℝ) * (tauK 2 q : ℝ) / q ≤ Lg Q ^ (2 * j) :=
    sum_tauK_mul_tauK_div_le Q j 2
  calc ∑ q ∈ Icc 1 Q, (tauK j q : ℝ) ^ 2 / Nat.totient q
      ≤ ∑ q ∈ Icc 1 Q, (tauK j q : ℝ) * ((tauK j q : ℝ) * (tauK 2 q : ℝ)) / q := by
        refine Finset.sum_le_sum fun q hq => ?_
        have h := inv_totient_le (Finset.mem_Icc.mp hq).1
        have h0 : (0 : ℝ) ≤ (tauK j q : ℝ) ^ 2 := by positivity
        calc (tauK j q : ℝ) ^ 2 / Nat.totient q = (tauK j q : ℝ) ^ 2 * (1 / Nat.totient q) := by ring
          _ ≤ (tauK j q : ℝ) ^ 2 * ((tauK 2 q : ℝ) / q) := mul_le_mul_of_nonneg_left h h0
          _ = _ := by ring
    _ ≤ (∑ q ∈ Icc 1 Q, (tauK j q : ℝ) * (tauK 2 q : ℝ) / q) ^ j := hg
    _ ≤ (Lg Q ^ (2 * j)) ^ j :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) h2 j
    _ = _ := by rw [← pow_mul]

/-- The `q`-sum with the squared weight `τ_C(q)²`. -/
theorem qsum_sq_le (Q C : ℕ) (X Y Z : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) :
    ∑ q ∈ Icc 1 Q, (tauK C q : ℝ) ^ 2 * (X / q + Y / Nat.totient q + Z)
      ≤ (X + Y + Z * Q) * Lg Q ^ (2 * C * C) := by
  have hL : Lg Q ^ (C * C) ≤ Lg Q ^ (2 * C * C) := pow_le_pow_right₀ (one_le_Lg Q) (by nlinarith)
  have h1 := sum_tauK_sq_div_le Q C
  have h2 := sum_tauK_sq_div_totient_le Q C
  have h3 : ∑ q ∈ Icc 1 Q, (tauK C q : ℝ) ^ 2 ≤ Q * Lg Q ^ (C * C) := by
    calc ∑ q ∈ Icc 1 Q, (tauK C q : ℝ) ^ 2 ≤ ∑ q ∈ Icc 1 Q, (Q : ℝ) * ((tauK C q : ℝ) ^ 2 / q) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq1 := Finset.mem_Icc.mp hq
          have hq' : (0 : ℝ) < q := by exact_mod_cast hq1.1
          rw [mul_div_assoc', le_div_iff₀ hq', mul_comm]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq1.2) (by positivity)
      _ = Q * ∑ q ∈ Icc 1 Q, (tauK C q : ℝ) ^ 2 / q := by rw [Finset.mul_sum]
      _ ≤ Q * Lg Q ^ (C * C) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have e : ∑ q ∈ Icc 1 Q, (tauK C q : ℝ) ^ 2 * (X / q + Y / Nat.totient q + Z)
      = X * ∑ q ∈ Icc 1 Q, (tauK C q : ℝ) ^ 2 / q
        + Y * ∑ q ∈ Icc 1 Q, (tauK C q : ℝ) ^ 2 / Nat.totient q
        + Z * ∑ q ∈ Icc 1 Q, (tauK C q : ℝ) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [e]
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  calc X * ∑ q ∈ Icc 1 Q, (tauK C q : ℝ) ^ 2 / q
        + Y * ∑ q ∈ Icc 1 Q, (tauK C q : ℝ) ^ 2 / Nat.totient q
        + Z * ∑ q ∈ Icc 1 Q, (tauK C q : ℝ) ^ 2
      ≤ X * Lg Q ^ (2 * C * C) + Y * Lg Q ^ (2 * C * C) + Z * (Q * Lg Q ^ (2 * C * C)) := by
        gcongr
        · exact h1.trans hL
        · exact h3.trans (mul_le_mul_of_nonneg_left hL hQ)
    _ = _ := by ring

/-! ## 2. The Type I discrepancy by its rows -/

/-- `|typeIDisc(q,a)| ≤ N Λ/q + (N Λ + K Λ)/φ(q) + K Λ`, `Λ = (1 + log K)^5`, for rows
`‖β_u‖ ≤ τ₅(u)`, `|F| ≤ 1`, `[L,R) ⊆ [1,N)`. -/
lemma norm_typeIDisc_le (F : ℕ → ℂ) (hF : ∀ m, ‖F m‖ ≤ 1) (L R N K : ℕ) (hR : R ≤ N)
    (β : ℕ → ℂ) (hβ : ∀ u, ‖β u‖ ≤ (tauK 5 u : ℝ)) (q a : ℕ) (hq : 1 ≤ q) :
    ‖typeIDisc F (Ico L R) K β q a‖ ≤ (N * Lg K ^ 5) / q
      + (N * Lg K ^ 5 + K * Lg K ^ 5) / Nat.totient q + K * Lg K ^ 5 := by
  unfold typeIDisc
  have hφ : (0 : ℝ) ≤ 1 / (Nat.totient q : ℝ) := by positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hNR : (R : ℝ) ≤ N := by exact_mod_cast hR
  have hterm : ∀ u ∈ (Icc 1 K).filter (fun u => Nat.Coprime u q),
      ‖β u * ((∑ m ∈ (Ico L R).filter (fun m => u ∣ m ∧ m % q = a % q), F m) -
        ((Nat.totient q : ℂ)⁻¹ * ∑ m ∈ (Ico L R).filter (fun m => u ∣ m ∧ Nat.Coprime m q), F m))‖
      ≤ (tauK 5 u : ℝ) * ((N : ℝ) / (u * q) + 1 + (1 / Nat.totient q) * ((N : ℝ) / u + 1)) := by
    intro u hu
    obtain ⟨hu1, hcop⟩ := Finset.mem_filter.mp hu
    have hu1' := (Finset.mem_Icc.mp hu1).1
    rw [norm_mul]
    refine mul_le_mul (hβ u) ?_ (norm_nonneg _) (Nat.cast_nonneg _)
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans ?_
      refine le_trans (Finset.sum_le_sum fun m _ => hF m) ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      refine (card_dvd_mod_le u q a L R hu1' hq hcop).trans ?_
      gcongr
    · rw [norm_mul, norm_inv, Complex.norm_natCast, ← one_div]
      apply mul_le_mul_of_nonneg_left _ hφ
      refine (norm_sum_le _ _).trans ?_
      refine le_trans (Finset.sum_le_sum fun m _ => hF m) ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have h := card_dvd_mod_le u 1 0 L R hu1' le_rfl (Nat.coprime_one_right _)
      simp only [Nat.mod_one, and_true, Nat.cast_one, mul_one] at h
      have hsub : (((Ico L R).filter (fun m => u ∣ m ∧ Nat.Coprime m q)).card : ℝ)
          ≤ (((Ico L R).filter (fun m => u ∣ m)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (fun m hm => by
          simp only [mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.1⟩)
      refine hsub.trans (h.trans ?_)
      gcongr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  refine (sum_filter_le_Icc K _ _ fun u _ => by positivity).trans ?_
  have hs1 := sum_tauK_div_le K 5
  have hs2 := sum_tauK_le K 5
  have e : ∑ u ∈ Icc 1 K, (tauK 5 u : ℝ) * ((N : ℝ) / (u * q) + 1 + (1 / Nat.totient q) * ((N : ℝ) / u + 1))
      = (N / q + (1 / Nat.totient q) * N) * ∑ u ∈ Icc 1 K, (tauK 5 u : ℝ) / u
        + (1 + 1 / Nat.totient q) * ∑ u ∈ Icc 1 K, (tauK 5 u : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    field_simp
    ring
  rw [e]
  have hA : 0 ≤ (N : ℝ) / q + (1 / Nat.totient q) * N := by positivity
  have hB : (0 : ℝ) ≤ 1 + 1 / Nat.totient q := by positivity
  calc (N / q + (1 / Nat.totient q) * N) * ∑ u ∈ Icc 1 K, (tauK 5 u : ℝ) / u
        + (1 + 1 / Nat.totient q) * ∑ u ∈ Icc 1 K, (tauK 5 u : ℝ)
      ≤ (N / q + (1 / Nat.totient q) * N) * Lg K ^ 5 + (1 + 1 / Nat.totient q) * (K * Lg K ^ 5) :=
        add_le_add (mul_le_mul_of_nonneg_left hs1 hA) (mul_le_mul_of_nonneg_left hs2 hB)
    _ = _ := by field_simp; ring

/-! ## 3. Crude bounds and the small-`n` range -/

lemma typeI_abs_le (α : ℕ → ℤ) (hα : ∀ k, |(α k : ℝ)| ≤ (tauK 5 k : ℝ)) (m : ℕ) (hm : 1 ≤ m) :
    |∑ k ∈ m.divisors, (α k : ℝ)| ≤ (m : ℝ) ^ 6 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => hα k).trans ?_
  have h : (∑ k ∈ m.divisors, (tauK 5 k : ℝ)) = (tauK 6 m : ℝ) := by
    rw [dv_tauK_succ]; push_cast; rfl
  rw [h]
  exact_mod_cast tauK_le_pow 6 m hm

lemma typeI_mass_le (α : ℕ → ℤ) (hα : ∀ k, |(α k : ℝ)| ≤ (tauK 5 k : ℝ)) (L R N : ℕ)
    (hL : 1 ≤ L) (hR : R ≤ N) :
    ∑ m ∈ Ico L R, |∑ k ∈ m.divisors, (α k : ℝ)| ≤ (N : ℝ) ^ 7 := by
  calc ∑ m ∈ Ico L R, |∑ k ∈ m.divisors, (α k : ℝ)| ≤ ∑ m ∈ Ico L R, (N : ℝ) ^ 6 :=
        Finset.sum_le_sum fun m hm => by
          have hm' := Finset.mem_Ico.mp hm
          refine (typeI_abs_le α hα m (by omega)).trans ?_
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : m ≤ N)) _
    _ = (Ico L R).card * (N : ℝ) ^ 6 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * (N : ℝ) ^ 6 := by
        gcongr
        rw [Nat.card_Ico]; exact_mod_cast (by omega : R - L ≤ N)
    _ = (N : ℝ) ^ 7 := by ring

/-- Either `W n^P ≤ N^c`, or `N ≤ N₀`. -/
lemma eventually_or_bounded {b : ℕ} (hb : 2 ≤ b) (W : ℝ) (hW : 0 ≤ W) (P : ℕ) (c : ℝ)
    (hc : 0 < c) : ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ n : ℕ, 1 ≤ n →
      W * (n : ℝ) ^ P ≤ ((b ^ n : ℕ) : ℝ) ^ c ∨ ((b ^ n : ℕ) : ℝ) ≤ N0 := by
  obtain ⟨C1, hC1, h1⟩ := poly_le_exp hb (P : ℝ) (c / 2) (Nat.cast_nonneg _) (by positivity)
  refine ⟨(W * C1 + 1) ^ (2 / c) + 1, by
    have : 0 ≤ (W * C1 + 1) ^ (2 / c) := by positivity
    linarith, fun n hn => ?_⟩
  by_cases h : W * (n : ℝ) ^ P ≤ ((b ^ n : ℕ) : ℝ) ^ c
  · exact Or.inl h
  · right
    push_neg at h
    set N : ℝ := ((b ^ n : ℕ) : ℝ) with hN
    have hN0 : 0 < N := by rw [hN]; positivity
    have hp := h1 n hn
    rw [Real.rpow_natCast] at hp
    have hc2 : N ^ c = N ^ (c / 2) * N ^ (c / 2) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    have hpos : 0 < N ^ (c / 2) := Real.rpow_pos_of_pos hN0 _
    have h3 : N ^ (c / 2) * N ^ (c / 2) < W * C1 * N ^ (c / 2) := by
      rw [← hc2]
      calc N ^ c < W * (n : ℝ) ^ P := h
        _ ≤ W * (C1 * N ^ (c / 2)) := mul_le_mul_of_nonneg_left hp hW
        _ = _ := by ring
    have h4 : N ^ (c / 2) < W * C1 + 1 := by
      have := lt_of_mul_lt_mul_right h3 hpos.le
      linarith
    have h5 : N = (N ^ (c / 2)) ^ (2 / c) := by
      rw [← Real.rpow_mul hN0.le]; field_simp; rw [Real.rpow_one]
    have h6 : N ≤ (W * C1 + 1) ^ (2 / c) := by
      rw [h5]; exact Real.rpow_le_rpow hpos.le h4.le (by positivity)
    linarith

/-- In the bounded range, `X ≤ M` gives `X ≤ M N₀^A · N n^{-A}`. -/
lemma bounded_absorb {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) (A : ℝ) (hA : 0 < A) (N0 : ℝ)
    (hN0 : ((b ^ n : ℕ) : ℝ) ≤ N0) (X M : ℝ) (hM : 0 ≤ M) (hX : X ≤ M) :
    X ≤ M * N0 ^ A * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hN1 : (1 : ℝ) ≤ ((b ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow n b (by omega)
  have hnN : (n : ℝ) ≤ N0 := (by exact_mod_cast nat_le_pow_self hb : (n : ℝ) ≤ ((b ^ n : ℕ) : ℝ)).trans hN0
  have h1 : 1 ≤ N0 ^ A * (n : ℝ) ^ (-A) := by
    rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hn0 _)]
    exact Real.rpow_le_rpow hn0.le hnN hA.le
  calc X ≤ M := hX
    _ = M * 1 * 1 := by ring
    _ ≤ M * (N0 ^ A * (n : ℝ) ^ (-A)) * ((b ^ n : ℕ) : ℝ) := by gcongr
    _ = _ := by ring

/-! ## 4. The row cutoff `K` -/

/-- `K = G² U³ W`, the row cutoff of `TypeIRows`. -/
noncomputable def Kcut (b r B : ℕ) (δ0 : ℝ) (n : ℕ) : ℕ :=
  n ^ B * n ^ B * Ucut b n δ0 * Ucut b n δ0 * Ucut b n δ0 * Wof b r

lemma Kcut_bounds {b r B n : ℕ} (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 100)
    (hcase : (Wof b r : ℝ) * (n : ℝ) ^ (2 * B) ≤ ((b ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 2))
    (Q : ℕ) (hQ : (Q : ℝ) ≤ ((b ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - ε)) :
    (Kcut b r B (ε / 10) n : ℝ) ≤ ((b ^ n : ℕ) : ℝ) ∧
    (Kcut b r B (ε / 10) n : ℝ) * Q ≤ ((b ^ n : ℕ) : ℝ) ^ (1 - ε / 2) ∧
    (Kcut b r B (ε / 10) n : ℝ) * Q ≤ ((b ^ n : ℕ) : ℝ) := by
  set N : ℝ := ((b ^ n : ℕ) : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Nat.one_le_pow n b (by omega)
  have hN0 : 0 < N := by linarith
  have hU : (Ucut b n (ε / 10) : ℝ) ≤ N ^ (ε / 10) := Nat.floor_le (by positivity)
  have hU0 : (0 : ℝ) ≤ Ucut b n (ε / 10) := Nat.cast_nonneg _
  have hK : (Kcut b r B (ε / 10) n : ℝ) ≤ N ^ ((1 : ℝ) / 2 + 3 * ε / 10) := by
    have e : N ^ ((1 : ℝ) / 2 + 3 * ε / 10)
        = N ^ ((1 : ℝ) / 2) * (N ^ (ε / 10) * N ^ (ε / 10) * N ^ (ε / 10)) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring
    rw [e]
    unfold Kcut
    push_cast
    calc (n : ℝ) ^ B * (n : ℝ) ^ B * (Ucut b n (ε / 10) : ℝ) * (Ucut b n (ε / 10) : ℝ)
          * (Ucut b n (ε / 10) : ℝ) * (Wof b r : ℝ)
        = ((Wof b r : ℝ) * (n : ℝ) ^ (2 * B)) * ((Ucut b n (ε / 10) : ℝ)
          * (Ucut b n (ε / 10) : ℝ) * (Ucut b n (ε / 10) : ℝ)) := by ring
      _ ≤ _ := by gcongr
  have hK1 : N ^ ((1 : ℝ) / 2 + 3 * ε / 10) ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans (Real.rpow_one N).le
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hKQ : (Kcut b r B (ε / 10) n : ℝ) * Q ≤ N ^ (1 - ε / 2) := by
    calc (Kcut b r B (ε / 10) n : ℝ) * Q
        ≤ N ^ ((1 : ℝ) / 2 + 3 * ε / 10) * N ^ ((1 : ℝ) / 2 - ε) :=
          mul_le_mul hK hQ hQ0 (by positivity)
      _ = N ^ (1 - 7 * ε / 10) := by rw [← Real.rpow_add hN0]; congr 1; ring
      _ ≤ N ^ (1 - ε / 2) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  refine ⟨hK.trans hK1, hKQ, hKQ.trans ?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans (Real.rpow_one N).le

/-! ## 5. The two displays -/

lemma zero_notMem_discInterval {L R : ℕ} (hL : 1 ≤ L) : 0 ∉ discInterval L R := by
  simp only [discInterval, Finset.mem_Ico]; omega

lemma mass_delta_le_two (f : ℕ → ℝ) (F : ℕ → ℂ) (hF : ∀ m, ‖F m‖ ≤ 1) (I : Finset ℕ)
    (q a : ℕ) (hq : 1 ≤ q) (M : ℝ) (hM : ∑ m ∈ I, |f m| ≤ M) :
    ‖deltaDisc f F I q a‖ ≤ 2 * M := by
  have hM0 : 0 ≤ M := le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) hM
  refine (norm_deltaDisc_le_mass f F hF I q a M hM).trans ?_
  have hφ : (1 : ℝ) ≤ Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq
  have : M / Nat.totient q ≤ M := div_le_self hM0 hφ
  rw [zero_div, zero_add]; linarith

/-- **N_I′, unfactored display**, from (b3). -/
theorem typeIConv_unf (hB3 : ∀ b r d C0 : ℕ, ∀ ε A : ℝ, SpecB3_typeI b r d C0 ε A)
    (b r d : ℕ) (ε A : ℝ) (hb : 2 ≤ b) (hr : 2 ≤ r) (hd : 1 ≤ d) (hε : 0 < ε)
    (hε1 : ε < 1 / 100) (hA : 0 < A) (B : ℕ) (α : ℕ → ℕ → ℤ) (hα : TypeIRows b r B (ε / 10) α) :
    LevelThirdUnfn (fun n m => ∑ k ∈ m.divisors, (α n k : ℝ)) b r d ε A := by
  obtain ⟨C3, hC3, h3⟩ := hB3 b r d 5 (ε / 2) A hb hr hd (by norm_num) (by linarith)
    (by linarith) hA
  obtain ⟨N0, hN0, hev⟩ := eventually_or_bounded hb (Wof b r : ℝ) (Nat.cast_nonneg _) (2 * B)
    (1 / 2) (by norm_num)
  have hN0' : 0 ≤ N0 := by linarith
  refine ⟨C3 + 2 * N0 ^ 8 * N0 ^ A, by positivity, ?_⟩
  intro n hn t Q Qs vs hQ hQs L R hL hLR hR
  set N : ℝ := ((b ^ n : ℕ) : ℝ) with hNdef
  have hN1 : 1 ≤ N := by rw [hNdef]; exact_mod_cast Nat.one_le_pow n b (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hNA : 0 ≤ N * (n : ℝ) ^ (-A) := by positivity
  set Qn := ⌊N ^ ((1 : ℝ) / 3 - ε)⌋₊ with hQndef
  have hQn : (Qn : ℝ) ≤ N ^ ((1 : ℝ) / 2 - ε) :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  set F := polyCellTest b r n t Q Qs vs
  have hF : ∀ m, ‖F m‖ ≤ 1 := norm_polyCellTest_le' b r n t Q Qs vs
  rcases hev n hn with hcase | hcase
  · obtain ⟨_, hK2, _⟩ := Kcut_bounds (r := r) (B := B) hb hε hε1 hcase Qn hQn
    have heq : ∀ q ∈ (Finset.Icc 1 Qn).filter (fun q => Nat.Coprime q (radNat (b * r))),
        maxUnitNorm q (fun a => deltaDisc (fun m => ∑ k ∈ m.divisors, (α n k : ℝ)) F
          (discInterval L R) q a)
        = maxUnitNorm q (fun a => typeIDisc F (discInterval L R) (Kcut b r B (ε / 10) n)
          (fun u => ((α n u : ℝ) : ℂ)) q a) := by
      intro q hq
      have hq1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      exact maxUnitNorm_congr' fun a _ hc =>
        delta_conv_eq_typeIDisc (fun k => (α n k : ℝ)) (Kcut b r B (ε / 10) n)
          (fun k hk => by simp [(hα n k).1 hk]) F (discInterval L R)
          (zero_notMem_discInterval hL) q a hq1 hc
    rw [Finset.sum_congr rfl heq]
    have hmain := h3 n hn t Q Qs vs hQ hQs L R hL hLR hR (Kcut b r B (ε / 10) n) Qn
      (fun u => ((α n u : ℝ) : ℂ)) (by exact_mod_cast hK2)
      (fun u => by rw [Complex.norm_real, Real.norm_eq_abs]; exact (hα n u).2)
    refine hmain.trans ?_
    have : 0 ≤ 2 * N0 ^ 8 * N0 ^ A * (N * (n : ℝ) ^ (-A)) := by positivity
    nlinarith
  · -- small `n`: crude bound
    have hM := typeI_mass_le (α n) (fun k => (hα n k).2) L R (b ^ n) hL hR
    have hQN : (Qn : ℝ) ≤ N :=
      hQn.trans ((Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans (Real.rpow_one N).le)
    have hcrude : ∑ q ∈ (Finset.Icc 1 Qn).filter (fun q => Nat.Coprime q (radNat (b * r))),
        maxUnitNorm q (fun a => deltaDisc (fun m => ∑ k ∈ m.divisors, (α n k : ℝ)) F
          (discInterval L R) q a) ≤ 2 * N0 ^ 8 := by
      calc ∑ q ∈ (Finset.Icc 1 Qn).filter (fun q => Nat.Coprime q (radNat (b * r))),
          maxUnitNorm q (fun a => deltaDisc (fun m => ∑ k ∈ m.divisors, (α n k : ℝ)) F
            (discInterval L R) q a)
          ≤ ∑ q ∈ (Finset.Icc 1 Qn).filter (fun q => Nat.Coprime q (radNat (b * r))),
              2 * N ^ 7 := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hq1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
            exact maxUnitNorm_le' (by positivity) fun a =>
              mass_delta_le_two _ F hF _ q a hq1 _ hM
        _ ≤ ∑ q ∈ Finset.Icc 1 Qn, 2 * N ^ 7 :=
            sum_filter_le_Icc _ _ _ fun _ _ => by positivity
        _ = Qn * (2 * N ^ 7) := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
        _ ≤ N * (2 * N ^ 7) := mul_le_mul_of_nonneg_right hQN (by positivity)
        _ = 2 * N ^ 8 := by ring
        _ ≤ 2 * N0 ^ 8 := by gcongr
    have hb2 := bounded_absorb hb hn A hA N0 hcase _ (2 * N0 ^ 8) (by positivity) hcrude
    have : 0 ≤ C3 * N * (n : ℝ) ^ (-A) := by positivity
    calc _ ≤ 2 * N0 ^ 8 * N0 ^ A * N * (n : ℝ) ^ (-A) := hb2
      _ ≤ _ := by nlinarith

/-- **N_I′, well-factorable display**, from (b3), with the truncation `|λ_q| > n^{B₁}`. -/
theorem typeIConv_wf (hB3 : ∀ b r d C0 : ℕ, ∀ ε A : ℝ, SpecB3_typeI b r d C0 ε A)
    (b r d C0 : ℕ) (ε A : ℝ) (hb : 2 ≤ b) (hr : 2 ≤ r) (hd : 1 ≤ d) (hC0 : 1 ≤ C0) (hε : 0 < ε)
    (hε1 : ε < 1 / 100) (hA : 0 < A) (B : ℕ) (α : ℕ → ℕ → ℤ) (hα : TypeIRows b r B (ε / 10) α) :
    LevelHalfWFn (fun n m => ∑ k ∈ m.divisors, (α n k : ℝ)) b r d C0 ε A := by
  set P : ℕ := 5 + 2 * C0 * C0 with hP
  set B1 : ℕ := P + ⌈A⌉₊ with hB1
  have hB1' : (P : ℝ) + A ≤ B1 := by
    have := Nat.le_ceil A; rw [hB1]; push_cast; linarith
  obtain ⟨C3, hC3, h3⟩ := hB3 b r d 5 (ε / 2) (A + B1) hb hr hd (by norm_num) (by linarith)
    (by linarith) (by positivity)
  have hlb : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
  obtain ⟨Cf, hCf, habs⟩ := absorb hb A hA P B1 hB1' (1 / 2) (by norm_num)
    (4 * (1 + Real.log b) ^ P) (by positivity)
  obtain ⟨N0, hN0, hev⟩ := eventually_or_bounded hb (Wof b r : ℝ) (Nat.cast_nonneg _) (2 * B)
    (1 / 2) (by norm_num)
  have hN0' : 0 ≤ N0 := by linarith
  refine ⟨C3 + Cf + 2 * N0 ^ (8 + C0) * N0 ^ A, by positivity, ?_⟩
  intro n hn t Q Qs vs hQ hQs L R hL hLR hR a ha Q0 lam hQ01 hQ0 hwf
  set N : ℝ := ((b ^ n : ℕ) : ℝ) with hNdef
  have hN1 : 1 ≤ N := by rw [hNdef]; exact_mod_cast Nat.one_le_pow n b (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hNA : 0 ≤ N * (n : ℝ) ^ (-A) := by positivity
  set Qn := ⌊Q0⌋₊ with hQndef
  have hQn : (Qn : ℝ) ≤ N ^ ((1 : ℝ) / 2 - ε) := (Nat.floor_le (by linarith)).trans hQ0
  have hQN : (Qn : ℝ) ≤ N :=
    hQn.trans ((Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans (Real.rpow_one N).le)
  set F := polyCellTest b r n t Q Qs vs
  have hF : ∀ m, ‖F m‖ ≤ 1 := norm_polyCellTest_le' b r n t Q Qs vs
  set f : ℕ → ℝ := fun m => ∑ k ∈ m.divisors, (α n k : ℝ) with hfdef
  set S := (Finset.Icc 1 Qn).filter (fun q => Nat.Coprime q (radNat (b * r)) ∧ Nat.Coprime q a.natAbs)
  have hstep : ‖∑ q ∈ S, lam q * deltaDisc f F (discInterval L R) q (a.natAbs % q)‖
      ≤ ∑ q ∈ S, ‖lam q‖ * ‖deltaDisc f F (discInterval L R) q (a.natAbs % q)‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun q _ => norm_mul _ _))
  have hlam : ∀ q ∈ S, ‖lam q‖ ≤ (tauK C0 q : ℝ) := fun q hq =>
    wf_lam_le hQ01 hwf q (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  show ‖∑ q ∈ S, lam q * deltaDisc f F (discInterval L R) q (a.natAbs % q)‖ ≤ _
  refine hstep.trans ?_
  rcases hev n hn with hcase | hcase
  · obtain ⟨hK1, hK2, hK3⟩ := Kcut_bounds (r := r) (B := B) hb hε hε1 hcase Qn hQn
    set K := Kcut b r B (ε / 10) n
    set β : ℕ → ℂ := fun u => ((α n u : ℝ) : ℂ)
    have hβ : ∀ u, ‖β u‖ ≤ (tauK 5 u : ℝ) := fun u => by
      simp only [β]; rw [Complex.norm_real, Real.norm_eq_abs]; exact (hα n u).2
    have hΔ : ∀ q ∈ S, deltaDisc f F (discInterval L R) q (a.natAbs % q)
        = typeIDisc F (discInterval L R) K β q (a.natAbs % q) := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
      have hq1' := (Finset.mem_Icc.mp hq1).1
      exact delta_conv_eq_typeIDisc (fun k => (α n k : ℝ)) K
        (fun k hk => by simp [(hα n k).1 hk]) F (discInterval L R)
        (zero_notMem_discInterval hL) q _ hq1' (coprime_mod_of_coprime hq2.2)
    have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun q => ‖lam q‖ ≤ (n : ℝ) ^ B1)
      (fun q => ‖lam q‖ * ‖deltaDisc f F (discInterval L R) q (a.natAbs % q)‖)).symm
    rw [hsplit]
    have hnB1 : (0 : ℝ) < (n : ℝ) ^ B1 := by positivity
    -- small `λ`: Theorem (b3)
    have hsmall : ∑ q ∈ S.filter (fun q => ‖lam q‖ ≤ (n : ℝ) ^ B1),
        ‖lam q‖ * ‖deltaDisc f F (discInterval L R) q (a.natAbs % q)‖ ≤ C3 * N * (n : ℝ) ^ (-A) := by
      calc ∑ q ∈ S.filter (fun q => ‖lam q‖ ≤ (n : ℝ) ^ B1),
            ‖lam q‖ * ‖deltaDisc f F (discInterval L R) q (a.natAbs % q)‖
          ≤ ∑ q ∈ S.filter (fun q => ‖lam q‖ ≤ (n : ℝ) ^ B1), (n : ℝ) ^ B1 *
              maxUnitNorm q (fun a => typeIDisc F (discInterval L R) K β q a) := by
            refine Finset.sum_le_sum fun q hq => ?_
            obtain ⟨hqS, hql⟩ := Finset.mem_filter.mp hq
            obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hqS
            have hq1' := (Finset.mem_Icc.mp hq1).1
            rw [hΔ q hqS]
            exact mul_le_mul hql (le_maxUnitNorm' (Nat.mod_lt _ (by omega))
              (coprime_mod_of_coprime hq2.2)) (norm_nonneg _) hnB1.le
        _ ≤ ∑ q ∈ (Finset.Icc 1 Qn).filter (fun q => Nat.Coprime q (radNat (b * r))),
              (n : ℝ) ^ B1 * maxUnitNorm q (fun a => typeIDisc F (discInterval L R) K β q a) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => by
              have : 0 ≤ maxUnitNorm q (fun a => typeIDisc F (discInterval L R) K β q a) :=
                NNReal.coe_nonneg _
              positivity
            intro q hq
            obtain ⟨hqS, _⟩ := Finset.mem_filter.mp hq
            obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hqS
            exact Finset.mem_filter.mpr ⟨hq1, hq2.1⟩
        _ = (n : ℝ) ^ B1 * ∑ q ∈ (Finset.Icc 1 Qn).filter (fun q => Nat.Coprime q (radNat (b * r))),
              maxUnitNorm q (fun a => typeIDisc F (discInterval L R) K β q a) := by
            rw [Finset.mul_sum]
        _ ≤ (n : ℝ) ^ B1 * (C3 * N * (n : ℝ) ^ (-(A + B1))) := by
            gcongr
            exact h3 n hn t Q Qs vs hQ hQs L R hL hLR hR K Qn β (by exact_mod_cast hK2) hβ
        _ = C3 * N * (n : ℝ) ^ (-A) := by
            rw [Real.rpow_neg hn0.le, Real.rpow_neg hn0.le, Real.rpow_add hn0, Real.rpow_natCast]
            field_simp
    -- large `λ`: truncation
    set Λ : ℝ := Lg K ^ 5
    have hΛ0 : 0 ≤ Λ := pow_nonneg (Lg_nonneg K) 5
    have hlarge : ∑ q ∈ S.filter (fun q => ¬ ‖lam q‖ ≤ (n : ℝ) ^ B1),
        ‖lam q‖ * ‖deltaDisc f F (discInterval L R) q (a.natAbs % q)‖
        ≤ Cf * N * (n : ℝ) ^ (-A) := by
      have hKN : K ≤ b ^ n := by exact_mod_cast hK1
      have hQNn : Qn ≤ b ^ n := by
        have h2 : (Qn : ℝ) ≤ ((b ^ n : ℕ) : ℝ) := hQN
        exact_mod_cast h2
      have hLK : Λ ≤ ((n : ℝ) * (1 + Real.log b)) ^ 5 :=
        pow_le_pow_left₀ (Lg_nonneg K) ((Lg_mono hKN).trans (Lg_pow_le hb hn)) 5
      have hLQ : Lg Qn ^ (2 * C0 * C0) ≤ ((n : ℝ) * (1 + Real.log b)) ^ (2 * C0 * C0) :=
        pow_le_pow_left₀ (Lg_nonneg Qn) ((Lg_mono hQNn).trans (Lg_pow_le hb hn)) _
      calc ∑ q ∈ S.filter (fun q => ¬ ‖lam q‖ ≤ (n : ℝ) ^ B1),
            ‖lam q‖ * ‖deltaDisc f F (discInterval L R) q (a.natAbs % q)‖
          ≤ ∑ q ∈ S.filter (fun q => ¬ ‖lam q‖ ≤ (n : ℝ) ^ B1),
              (1 / (n : ℝ) ^ B1) * ((tauK C0 q : ℝ) ^ 2 *
                ((N * Λ) / q + (N * Λ + K * Λ) / Nat.totient q + K * Λ)) := by
            refine Finset.sum_le_sum fun q hq => ?_
            obtain ⟨hqS, hql⟩ := Finset.mem_filter.mp hq
            push_neg at hql
            have hq1' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqS).1).1
            rw [hΔ q hqS]
            have hT := norm_typeIDisc_le F hF L R (b ^ n) K hR β hβ q (a.natAbs % q) hq1'
            have hl := hlam q hqS
            have hl2 : ‖lam q‖ ≤ (1 / (n : ℝ) ^ B1) * (tauK C0 q : ℝ) ^ 2 := by
              rw [one_div_mul_eq_div, le_div_iff₀ hnB1]
              have h0 : 0 ≤ ‖lam q‖ := norm_nonneg _
              nlinarith
            calc ‖lam q‖ * ‖typeIDisc F (discInterval L R) K β q (a.natAbs % q)‖
                ≤ ((1 / (n : ℝ) ^ B1) * (tauK C0 q : ℝ) ^ 2) *
                  ((N * Λ) / q + (N * Λ + K * Λ) / Nat.totient q + K * Λ) :=
                  mul_le_mul hl2 hT (norm_nonneg _) (by positivity)
              _ = _ := by ring
        _ ≤ ∑ q ∈ Finset.Icc 1 Qn, (1 / (n : ℝ) ^ B1) * ((tauK C0 q : ℝ) ^ 2 *
                ((N * Λ) / q + (N * Λ + K * Λ) / Nat.totient q + K * Λ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => by positivity
            intro q hq
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        _ = (1 / (n : ℝ) ^ B1) * ∑ q ∈ Finset.Icc 1 Qn, (tauK C0 q : ℝ) ^ 2 *
                ((N * Λ) / q + (N * Λ + K * Λ) / Nat.totient q + K * Λ) := by
            rw [Finset.mul_sum]
        _ ≤ (1 / (n : ℝ) ^ B1) * ((N * Λ + (N * Λ + K * Λ) + K * Λ * Qn) *
              Lg Qn ^ (2 * C0 * C0)) := by
            gcongr
            exact qsum_sq_le Qn C0 _ _ _ (by positivity) (by positivity) (by positivity)
        _ ≤ (1 / (n : ℝ) ^ B1) * ((4 * N * ((n : ℝ) * (1 + Real.log b)) ^ 5) *
              ((n : ℝ) * (1 + Real.log b)) ^ (2 * C0 * C0)) := by
            have hKr : (K : ℝ) ≤ N := hK1
            have hKQ : (K : ℝ) * Qn ≤ N := hK3
            have hsum : N * Λ + (N * Λ + K * Λ) + K * Λ * Qn
                ≤ 4 * N * ((n : ℝ) * (1 + Real.log b)) ^ 5 := by
              calc N * Λ + (N * Λ + K * Λ) + K * Λ * Qn
                  = Λ * (2 * N + K + K * Qn) := by ring
                _ ≤ ((n : ℝ) * (1 + Real.log b)) ^ 5 * (4 * N) := by
                    apply mul_le_mul hLK (by linarith) (by positivity) (by positivity)
                _ = _ := by ring
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul hsum hLQ (pow_nonneg (Lg_nonneg _) _) (by positivity)
        _ = (4 * (1 + Real.log b) ^ P) * (N * (n : ℝ) ^ P / (n : ℝ) ^ B1) := by
            have e1 : ((n : ℝ) * (1 + Real.log b)) ^ 5 * ((n : ℝ) * (1 + Real.log b)) ^ (2 * C0 * C0)
                = (n : ℝ) ^ P * (1 + Real.log b) ^ P := by
              rw [← pow_add, mul_pow, hP]
            calc 1 / (n : ℝ) ^ B1 * (4 * N * ((n : ℝ) * (1 + Real.log b)) ^ 5 *
                  ((n : ℝ) * (1 + Real.log b)) ^ (2 * C0 * C0))
                = 1 / (n : ℝ) ^ B1 * (4 * N * (((n : ℝ) * (1 + Real.log b)) ^ 5 *
                  ((n : ℝ) * (1 + Real.log b)) ^ (2 * C0 * C0))) := by ring
              _ = _ := by rw [e1]; ring
        _ ≤ (4 * (1 + Real.log b) ^ P) * (N * (n : ℝ) ^ P / (n : ℝ) ^ B1
              + (n : ℝ) ^ P * N ^ (1 - (1 : ℝ) / 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact le_add_of_nonneg_right (by positivity)
        _ ≤ Cf * N * (n : ℝ) ^ (-A) := habs n hn
    have : 0 ≤ 2 * N0 ^ (8 + C0) * N0 ^ A * (N * (n : ℝ) ^ (-A)) := by positivity
    nlinarith
  · -- small `n`: crude bound
    have hM := typeI_mass_le (α n) (fun k => (hα n k).2) L R (b ^ n) hL hR
    have hcrude : ∑ q ∈ S, ‖lam q‖ * ‖deltaDisc f F (discInterval L R) q (a.natAbs % q)‖
        ≤ 2 * N0 ^ (8 + C0) := by
      calc ∑ q ∈ S, ‖lam q‖ * ‖deltaDisc f F (discInterval L R) q (a.natAbs % q)‖
          ≤ ∑ q ∈ S, N ^ C0 * (2 * N ^ 7) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hq1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
            have hτ : (tauK C0 q : ℝ) ≤ N ^ C0 := by
              have h1 : (tauK C0 q : ℝ) ≤ (q : ℝ) ^ C0 := by exact_mod_cast tauK_le_pow C0 q hq1.1
              have h2 : (q : ℝ) ≤ N := (by exact_mod_cast hq1.2 : (q : ℝ) ≤ Qn).trans hQN
              exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _)
            exact mul_le_mul ((hlam q hq).trans hτ)
              (mass_delta_le_two _ F hF _ q _ hq1.1 _ hM) (norm_nonneg _) (by positivity)
        _ ≤ ∑ q ∈ Finset.Icc 1 Qn, N ^ C0 * (2 * N ^ 7) :=
            sum_filter_le_Icc _ _ _ fun _ _ => by positivity
        _ = Qn * (N ^ C0 * (2 * N ^ 7)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
        _ ≤ N * (N ^ C0 * (2 * N ^ 7)) := mul_le_mul_of_nonneg_right hQN (by positivity)
        _ = 2 * N ^ (8 + C0) := by ring
        _ ≤ 2 * N0 ^ (8 + C0) := by gcongr
    have hb2 := bounded_absorb hb hn A hA N0 hcase _ (2 * N0 ^ (8 + C0)) (by positivity) hcrude
    have h1 : 0 ≤ C3 * N * (n : ℝ) ^ (-A) := by positivity
    have h2 : 0 ≤ Cf * N * (n : ℝ) ^ (-A) := by positivity
    calc _ ≤ 2 * N0 ^ (8 + C0) * N0 ^ A * N * (n : ℝ) ^ (-A) := hb2
      _ ≤ _ := by nlinarith

/-- **Node N_I′ (PROVED from (b3)).** `TypeIConvLevel` follows from Theorem 1.1(b3)
(`SpecB1B5.SpecB3_typeI`, the frozen (b3) row). -/
theorem typeIConvLevel_of_b3 (hB3 : ∀ b r d C0 : ℕ, ∀ ε A : ℝ, SpecB3_typeI b r d C0 ε A) :
    TypeIConvLevel :=
  ⟨fun b r d C0 ε A hb hr hd hC0 hε hε1 hA B α hα =>
      typeIConv_wf hB3 b r d C0 ε A hb hr hd hC0 hε hε1 hA B α hα,
    fun b r d ε A hb hr hd hε hε1 hA B α hα =>
      typeIConv_unf hB3 b r d ε A hb hr hd hε hε1 hA B α hα⟩

end D1220.B2
