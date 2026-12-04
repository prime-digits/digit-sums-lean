import DigitSums.D5FromUstarProof

/-!
# D5 §14: Theorem `thm:e34-A`, via Proposition `prop:e34-typeII` and Lemma `lem:e34-typeI`

Paper (staged): `notes/round4-2026-11-25/papers-staging/D5-prime-plus-integer/
prime_plus_integer_every_n.tex`, Section `sec:e34-short`.

The function is `f(n) = c(T(n)) f₀(v(n))` with `f₀ = e(β s(·))`, `T(n) = ⌊n/2^ℓ⌋`, `v(n) = n mod 2^ℓ`
(`D5FromUstarProof.fc`). It does not have the carry property, so Theorem U* does not apply. We
re-run the proof of MU26's Proposition 2* (`UstarTypeIIa`, `UstarTypeIIb`, `UstarTypeII`):

* Step 2 for `f` (`trunc_fc`): off the exceptional pairs `(m,n)` (those with
  `⌊mn/2^{μ+ρ}⌋ ≡ -1 (mod 2^ρ)`, i.e. `mn mod 2^{μ₂} ≥ 2^{μ₂} - 2^{μ+ρ}`) we have
  `f(mn+mr) conj f(mn) = (f₀)_{μ₂}(mn+mr) conj (f₀)_{μ₂}(mn)` when `μ₂ ≤ ℓ`
  (`lem:e34-facts`(c)); the exceptional pairs are counted directly (`L7_general`), with the bound
  of Lemma 8* at `C = 1`. So `S₁(r)` for `f` is within `2K₈2^{μ+ν-ρ}` of `S₁'(r)` **for `f₀`**.
* From there on (Steps 3–9 of P4a, P4b, P4c) everything is about `f₀`, which has the carry
  property with constant 1 (`carry_f0`) and (7) with `γ_β` (`facts_a`). We copy `step2`, `step4`,
  `propA`, `propA_num`, `rangeA`, `rangeC_fourth`, `prop2` with a generic pair `(f, g)`
  (`SII` of `f`, `S₁'`… of `g`) linked by the truncation hypothesis.
-/

namespace DigitSums.D5E34

open Finset Real DigitSums DigitSums.UstarDefs DigitSums.UstarTools ComplexConjugate
open DigitSums.UstarTypeIIa DigitSums.D5FromUstarProof

/-! ## Part 1. Step 2 for `f = c(T(·)) f₀(v(·))`: the truncation -/

theorem norm_fc {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ = 1) (β : ℝ) (ℓ n : ℕ) : ‖fc c β ℓ n‖ = 1 := by
  unfold fc; rw [norm_mul, hc, norm_f0, one_mul]

/-- The number of `ℓ' < 2^λ` with `ℓ' ≡ -1 (mod 2^ρ)` is at most `2^{λ-ρ}` (`ρ ≤ λ`). -/
theorem card_last_le {lam ρ : ℕ} (hρ : ρ ≤ lam) :
    ((range (2 ^ lam)).filter (fun ℓ => ℓ % 2 ^ ρ = 2 ^ ρ - 1)).card ≤ 2 ^ (lam - ρ) := by
  have hP : 0 < 2 ^ ρ := by positivity
  calc _ ≤ (range (2 ^ (lam - ρ))).card := by
        apply card_le_card_of_injOn (fun ℓ => ℓ / 2 ^ ρ)
        · intro ℓ hℓ
          rw [coe_filter, Set.mem_ofPred_eq, mem_range] at hℓ
          rw [coe_range, Set.mem_Iio, Nat.div_lt_iff_lt_mul hP, ← pow_add,
            Nat.sub_add_cancel hρ]
          exact hℓ.1
        · intro ℓ₁ h₁ ℓ₂ h₂ heq
          rw [coe_filter, Set.mem_ofPred_eq] at h₁ h₂
          have e1 := Nat.div_add_mod ℓ₁ (2 ^ ρ)
          have e2 := Nat.div_add_mod ℓ₂ (2 ^ ρ)
          simp only at heq
          rw [h₁.2] at e1; rw [h₂.2] at e2; rw [heq] at e1; omega
    _ = 2 ^ (lam - ρ) := card_range _

/-- The key identity: if `μ₂ = κ + ρ ≤ ℓ`, `k < 2^κ` and `⌊a/2^κ⌋ ≢ -1 (mod 2^ρ)`, then
`f(a+k) conj f(a) = (f₀)_{μ₂}(a+k) conj (f₀)_{μ₂}(a)` (`lem:e34-facts` (c) with `j = μ₂`). -/
theorem fc_prod_eq {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ = 1) (β : ℝ) {ℓ κ ρ a k : ℕ}
    (hℓ : κ + ρ ≤ ℓ) (hk : k < 2 ^ κ) (hnot : a / 2 ^ κ % 2 ^ ρ ≠ 2 ^ ρ - 1) :
    fc c β ℓ (a + k) * conj (fc c β ℓ a) =
      fper (f0 β) (κ + ρ) ((a + k : ℕ) : ℤ) * conj (fper (f0 β) (κ + ρ) ((a : ℕ) : ℤ)) := by
  have hdec : a / 2 ^ κ * 2 ^ κ + a % 2 ^ κ = a := by rw [mul_comm]; exact Nat.div_add_mod a _
  have hq := quot_eq_of_not_last (Nat.mod_lt a (by positivity)) hk hnot
  rw [hdec] at hq
  have h2 := facts_c2 hc β hℓ hq
  rw [h2, facts_c1 c β hℓ (Nat.mod_lt _ (by positivity)),
    facts_c1 c β hℓ (Nat.mod_lt _ (by positivity)), fper_natCast, fper_natCast]
  have hcc : c 0 * conj (c 0) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc 0]; norm_num
  rw [map_mul]
  calc c 0 * f0 β ((a + k) % 2 ^ (κ + ρ)) * (conj (c 0) * conj (f0 β (a % 2 ^ (κ + ρ))))
      = (c 0 * conj (c 0)) * (f0 β ((a + k) % 2 ^ (κ + ρ)) * conj (f0 β (a % 2 ^ (κ + ρ)))) := by
        ring
    _ = _ := by rw [hcc, one_mul]

/-- **Step 2 of `prop:e34-typeII`, the truncation, for `f`**: with `μ = Mexp M`, `ν = Mexp N`,
`2ρ < ν`, `μ₂ = μ + 2ρ ≤ ℓ`, `1 ≤ r < 2^ρ`:
`|S₁(r) for f - S₁'(r) for f₀| ≤ 2K₈ 2^{μ+ν-ρ}`
(MU26 `step2_trunc` with `C = 1`; the exceptional set is counted directly, as in the paper's
proof, through `L7_general`, which gives `#𝓔 ≤ (1 + log 2 + 2^{-ρ}) 2^{μ+ν-ρ} ≤ K₈ 2^{μ+ν-ρ}`). -/
theorem trunc_fc {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ = 1) (β : ℝ) {ℓ : ℕ} {M N : ℝ} (hM : 1 ≤ M)
    (hN : 1 ≤ N) {ρ : ℕ} (hρν : 2 * ρ < Mexp N) (hℓ : Mexp M + 2 * ρ ≤ ℓ)
    {b : ℕ → ℂ} (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ) {r : ℕ} (hr : r < 2 ^ ρ) :
    ‖S1 (fc c β ℓ) M N b ϑ r - S1' (f0 β) (Mexp M + 2 * ρ) M N b ϑ r‖ ≤
      2 * K8 * 1 * 2 ^ (Mexp M + Mexp N - ρ) := by
  set μ := Mexp M with hμdef
  set ν := Mexp N with hνdef
  set κ := μ + ρ with hκdef
  set B := (range (2 ^ (ν - ρ))).filter (fun ℓ' => ℓ' % 2 ^ ρ = 2 ^ ρ - 1) with hBdef
  set E := (dyad M ×ˢ dyad N).filter (fun p => p.1 * p.2 / 2 ^ κ ∈ B) with hEdef
  have hM2 : M < 2 ^ μ := (Mexp_spec hM).2
  have hlt : ∀ m ∈ dyad M, m < 2 ^ μ := fun m hm => lt_two_pow_of_mem_dyad hM hm
  have hltN : ∀ n ∈ dyad N, n < 2 ^ ν := fun n hn => lt_two_pow_of_mem_dyad hN hn
  have hpos : ∀ m ∈ dyad M, 1 ≤ m := by
    intro m hm
    have := (mem_dyad (by linarith) m).1 hm
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  have hn1 : ∀ (p : ℕ × ℕ) (x y : ℂ), ‖x‖ = 1 → ‖y‖ = 1 →
      ‖om1 N b ϑ r p * (x * conj y)‖ ≤ 1 := by
    intro p x y hx hy
    rw [norm_mul, norm_mul, RCLike.norm_conj, hx, hy, mul_one, mul_one]; exact norm_om1_le hb ϑ r p
  have h := UstarLemma9.sum_sub_le_two_card (dyad M ×ˢ dyad N) E
    (fun p => om1 N b ϑ r p * (fc c β ℓ (p.1 * p.2 + p.1 * r) * conj (fc c β ℓ (p.1 * p.2))))
    (fun p => om1 N b ϑ r p * (fper (f0 β) (μ + 2 * ρ) ((p.1 * p.2 + p.1 * r : ℕ) : ℤ) *
        conj (fper (f0 β) (μ + 2 * ρ) ((p.1 * p.2 : ℕ) : ℤ))))
    (fun p _ => hn1 p _ _ (norm_fc hc _ _ _) (norm_fc hc _ _ _))
    (fun p _ => hn1 p _ _ (norm_fper (norm_f0 β) _ _) (norm_fper (norm_f0 β) _ _)) (by
      intro p hp hpE
      have hm := hlt _ (mem_product.1 hp).1
      have hn := hltN _ (mem_product.1 hp).2
      have hk : p.1 * r < 2 ^ κ := by
        rw [hκdef, pow_add]
        calc p.1 * r ≤ p.1 * (2 ^ ρ - 1) := Nat.mul_le_mul_left _ (by omega)
          _ < 2 ^ μ * 2 ^ ρ := by
            have : 1 ≤ 2 ^ ρ := Nat.one_le_two_pow
            calc p.1 * (2 ^ ρ - 1) ≤ p.1 * 2 ^ ρ := Nat.mul_le_mul_left _ (by omega)
              _ < 2 ^ μ * 2 ^ ρ := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      have hnot : p.1 * p.2 / 2 ^ κ % 2 ^ ρ ≠ 2 ^ ρ - 1 := by
        intro heq
        apply hpE
        refine mem_filter.2 ⟨hp, mem_filter.2 ⟨mem_range.2 ?_, heq⟩⟩
        have hprod : p.1 * p.2 < 2 ^ κ * 2 ^ (ν - ρ) := by
          rw [← pow_add, show κ + (ν - ρ) = μ + ν by omega, pow_add]
          exact Nat.mul_lt_mul'' hm hn
        exact Nat.div_lt_of_lt_mul hprod
      have := fc_prod_eq hc β (ℓ := ℓ) (κ := κ) (ρ := ρ) (by omega) hk hnot
      rw [show κ + ρ = μ + 2 * ρ by omega] at this
      rw [this])
  unfold S1 S1'
  refine h.trans ?_
  -- the count of `E`
  have hL7 := L7_general κ B (dyad M) (dyad N) hpos
  have hcardB : (B.card : ℝ) ≤ 2 ^ (ν - 2 * ρ) := by
    have := card_last_le (lam := ν - ρ) (ρ := ρ) (by omega)
    rw [show ν - ρ - ρ = ν - 2 * ρ by omega] at this
    exact_mod_cast this
  have hcardM : ((dyad M).card : ℝ) ≤ 2 ^ μ := by
    have h2 := (Cnt1_card_dyad hM).2.1
    linarith
  have hharm : ∑ m ∈ dyad M, 1 / (m : ℝ) ≤ 1 + Real.log 2 :=
    E1_harmonic_dyadic (show 0 < M by linarith)
  have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hfac : ((dyad M).card : ℝ) + 2 ^ κ * ∑ m ∈ dyad M, 1 / (m : ℝ) ≤
      2 ^ μ + 2 ^ κ * (1 + Real.log 2) := by
    have : (2 : ℝ) ^ κ * ∑ m ∈ dyad M, 1 / (m : ℝ) ≤ 2 ^ κ * (1 + Real.log 2) :=
      mul_le_mul_of_nonneg_left hharm (by positivity)
    linarith
  have hfac0 : 0 ≤ (2 : ℝ) ^ μ + 2 ^ κ * (1 + Real.log 2) := by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity
  have hE : (E.card : ℝ) ≤ (1 + Real.log 2 + ((2 : ℝ) ^ ρ)⁻¹) * 2 ^ (μ + ν - ρ) := by
    calc (E.card : ℝ) ≤ _ := hL7
      _ ≤ (2 ^ μ + 2 ^ κ * (1 + Real.log 2)) * (2 ^ (ν - 2 * ρ)) :=
          mul_le_mul hfac hcardB hB0 hfac0
      _ = (1 + Real.log 2 + ((2 : ℝ) ^ ρ)⁻¹) * 2 ^ (μ + ν - ρ) := by
          have e1 : (2 : ℝ) ^ (μ + ν - ρ) = 2 ^ μ * 2 ^ (ν - 2 * ρ) * 2 ^ ρ := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          have e2 : (2 : ℝ) ^ κ = 2 ^ μ * 2 ^ ρ := pow_add _ _ _
          rw [e1, e2]
          have : (2 : ℝ) ^ ρ ≠ 0 := by positivity
          field_simp
          ring
  have : ((2 : ℝ) ^ ρ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hP : (0 : ℝ) ≤ 2 ^ (μ + ν - ρ) := by positivity
  unfold K8
  nlinarith

/-! ## Part 2. Steps 2–9 of MU26 Part P4a for a pair `(f, g)`

Copies of `UstarTypeIIa.step2`, `step4`, `propA`, `propA_num` in which the carry property of `f`
(used only in `step2_trunc`) is replaced by the truncation hypothesis `htr` linking `S₁(r)` of `f`
to `S₁'(r)` of `g`; Steps 3–9 are applied to `g` (which has the carry property). The proofs are
those of `UstarTypeIIa`, verbatim except for these substitutions. -/

/-- `UstarTypeIIa.step2` ((52*)) for a pair `(f, g)`: the carry property of `f` is replaced by the
truncation hypothesis `htr` (`|S₁(r) for f - S₁'(r) for g| ≤ 2K₈C2^{μ+ν-ρ}`). -/
theorem step2_gen {C : ℝ} {f g : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (hC1 : 1 ≤ C)
    {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) {a b : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1)
    (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ) {ρ : ℕ} (hρν : 2 * ρ < Mexp N)
    (hRN : ((2 ^ ρ : ℕ) : ℝ) ≤ N / 2)
    (htr : ∀ r, r < 2 ^ ρ → ‖S1 f M N b ϑ r - S1' g (Mexp M + 2 * ρ) M N b ϑ r‖ ≤
      2 * K8 * C * 2 ^ (Mexp M + Mexp N - ρ)) :
    ‖SII f M N a b ϑ‖ ^ 4 ≤ 2 * (1 + 4 * K8 * C) ^ 2 * ((2 : ℝ) ^ (4 * Mexp M + 4 * Mexp N) /
        2 ^ (2 * ρ)) + 8 * M ^ 2 * N ^ 2 / (2 ^ ρ : ℕ) *
        ∑ r ∈ Ico 1 (2 ^ ρ), ‖S1' g (Mexp M + 2 * ρ) M N b ϑ r‖ ^ 2 := by
  set μ := Mexp M
  set ν := Mexp N
  set R : ℕ := 2 ^ ρ with hRdef
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR1
  have hRpow : (R : ℝ) = 2 ^ ρ := by simp [hRdef]
  have hMl : M < 2 ^ μ := (Mexp_spec hM).2
  have hNl : N < 2 ^ ν := (Mexp_spec hN).2
  set Q : ℝ := 2 ^ (μ + ν) with hQdef
  have hMN : M * N ≤ Q := by
    rw [hQdef, pow_add]; exact mul_le_mul hMl.le hNl.le (by linarith) (by positivity)
  have hK8 : 0 ≤ K8 := by unfold K8; have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith
  have h1 := step1 hf hM hN ha hb ϑ hR1 hRN
  set Y := ∑ r ∈ Ico 1 R, ‖S1' g (μ + 2 * ρ) M N b ϑ r‖ with hYdef
  have hpowsub : (2 : ℝ) ^ (μ + ν - ρ) = Q / R := by
    rw [hRpow, hQdef]; rw [pow_sub₀ _ (by norm_num) (by omega), div_eq_mul_inv]
  have hX : ∑ r ∈ Ico 1 R, ‖S1 f M N b ϑ r‖ ≤ Y + R * (2 * K8 * C * (Q / R)) := by
    have : ∀ r ∈ Ico 1 R, ‖S1 f M N b ϑ r‖ ≤ ‖S1' g (μ + 2 * ρ) M N b ϑ r‖ +
        2 * K8 * C * (Q / R) := by
      intro r hr
      have := htr r (by have := (mem_Ico.1 hr).2; omega)
      rw [hpowsub] at this
      have := norm_sub_norm_le (S1 f M N b ϑ r) (S1' g (μ + 2 * ρ) M N b ϑ r)
      linarith
    refine (sum_le_sum this).trans ?_
    rw [sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul]
    have : ((R - 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast Nat.sub_le R 1
    have : 0 ≤ 2 * K8 * C * (Q / R) := by
      have : 0 ≤ Q := by positivity
      have : 0 < C := by linarith
      positivity
    nlinarith
  have hY0 : 0 ≤ Y := sum_nonneg (fun _ _ => norm_nonneg _)
  -- `|S_II|² ≤ x + y`
  set x := (1 + 4 * K8 * C) * (Q ^ 2 / R) with hxdef
  set y := 2 * M * N / R * Y with hydef
  have hsq : ‖SII f M N a b ϑ‖ ^ 2 ≤ x + y := by
    refine h1.trans ?_
    have hMN0 : 0 ≤ M * N := by positivity
    have e : 2 * M * N / R * (Y + R * (2 * K8 * C * (Q / R))) =
        y + 4 * K8 * C * (M * N) * (Q / R) := by
      rw [hydef]; field_simp; ring
    have hstep : 2 * M * N / R * ∑ r ∈ Ico 1 R, ‖S1 f M N b ϑ r‖ ≤
        y + 4 * K8 * C * (M * N) * (Q / R) := by
      rw [← e]; exact mul_le_mul_of_nonneg_left hX (by positivity)
    have hsq2 : M ^ 2 * N ^ 2 / R ≤ Q ^ 2 / R := by
      apply div_le_div_of_nonneg_right _ hRR.le
      have : (M * N) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ hMN0 hMN 2
      nlinarith
    have h3 : 4 * K8 * C * (M * N) * (Q / R) ≤ 4 * K8 * C * (Q ^ 2 / R) := by
      have hC0 : 0 ≤ 4 * K8 * C := by have : 0 < C := by linarith
                                      positivity
      have : (M * N) * (Q / R) ≤ Q * (Q / R) :=
        mul_le_mul_of_nonneg_right hMN (by positivity)
      calc 4 * K8 * C * (M * N) * (Q / R) = 4 * K8 * C * ((M * N) * (Q / R)) := by ring
        _ ≤ 4 * K8 * C * (Q * (Q / R)) := mul_le_mul_of_nonneg_left this hC0
        _ = 4 * K8 * C * (Q ^ 2 / R) := by ring
    rw [hxdef]; nlinarith
  have hx0 : 0 ≤ x := by
    have : 0 < C := by linarith
    positivity
  have hy0 : 0 ≤ y := by positivity
  have hYsq : Y ^ 2 ≤ R * ∑ r ∈ Ico 1 R, ‖S1' g (μ + 2 * ρ) M N b ϑ r‖ ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Ico 1 R)
      (f := fun r => ‖S1' g (μ + 2 * ρ) M N b ϑ r‖)
    rw [Nat.card_Ico] at h
    have : ((R - 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast Nat.sub_le R 1
    have : 0 ≤ ∑ r ∈ Ico 1 R, ‖S1' g (μ + 2 * ρ) M N b ϑ r‖ ^ 2 :=
      sum_nonneg (fun _ _ => by positivity)
    calc Y ^ 2 ≤ ((R - 1 : ℕ) : ℝ) * _ := h
      _ ≤ _ := mul_le_mul_of_nonneg_right (by assumption) this
  have h4 : ‖SII f M N a b ϑ‖ ^ 4 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
    have : ‖SII f M N a b ϑ‖ ^ 4 = (‖SII f M N a b ϑ‖ ^ 2) ^ 2 := by ring
    rw [this]
    have h0 : 0 ≤ ‖SII f M N a b ϑ‖ ^ 2 := by positivity
    have := pow_le_pow_left₀ h0 hsq 2
    nlinarith [sq_nonneg (x - y)]
  have hx2 : 2 * x ^ 2 = 2 * (1 + 4 * K8 * C) ^ 2 * ((2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ)) := by
    rw [hxdef, hQdef, hRpow]
    rw [show 4 * μ + 4 * ν = (μ + ν) * 4 by ring, show 2 * ρ = ρ * 2 by ring, pow_mul, pow_mul]
    field_simp
  have hy2 : 2 * y ^ 2 ≤ 8 * M ^ 2 * N ^ 2 / R *
      ∑ r ∈ Ico 1 R, ‖S1' g (μ + 2 * ρ) M N b ϑ r‖ ^ 2 := by
    have e : 2 * y ^ 2 = 8 * M ^ 2 * N ^ 2 / R ^ 2 * Y ^ 2 := by rw [hydef]; field_simp; ring
    rw [e]
    calc 8 * M ^ 2 * N ^ 2 / R ^ 2 * Y ^ 2 ≤ 8 * M ^ 2 * N ^ 2 / R ^ 2 *
          (R * ∑ r ∈ Ico 1 R, ‖S1' g (μ + 2 * ρ) M N b ϑ r‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hYsq (by positivity)
      _ = _ := by field_simp
  linarith

/-- `UstarTypeIIa.step4` ((55*)) for a pair `(f, g)`: Step 3 is applied to `g`. -/
theorem step4_gen {C : ℝ} {f g : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (hg : ∀ n, ‖g n‖ = 1) (hC1 : 1 ≤ C)
    {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) {a b : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1)
    (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ) {ρ : ℕ} (hρν : 2 * ρ < Mexp N) (hρμ : 2 * ρ ≤ Mexp M)
    (hRN : ((2 ^ ρ : ℕ) : ℝ) ≤ N / 2)
    (htr : ∀ r, r < 2 ^ ρ → ‖S1 f M N b ϑ r - S1' g (Mexp M + 2 * ρ) M N b ϑ r‖ ≤
      2 * K8 * C * 2 ^ (Mexp M + Mexp N - ρ)) :
    ‖SII f M N a b ϑ‖ ^ 4 ≤ (2 * (1 + 4 * K8 * C) ^ 2 + 20) *
        ((2 : ℝ) ^ (4 * Mexp M + 4 * Mexp N) / 2 ^ (2 * ρ)) +
      40 * M ^ 3 * N ^ 3 / ((2 ^ ρ : ℕ) * (2 ^ (2 * ρ) : ℕ)) *
        ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
          ‖S2' g (Mexp M - 2 * ρ) (Mexp M + 2 * ρ) M N r s‖ := by
  have h2 := step2_gen hf hC1 hM hN ha hb ϑ hρν hRN htr
  have h3 := step3 hg hM hN hb ϑ (Mexp M - 2 * ρ) (Mexp M + 2 * ρ) (2 * ρ) (by omega) (2 ^ ρ)
  set Z := ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
    ‖S2' g (Mexp M - 2 * ρ) (Mexp M + 2 * ρ) M N r s‖
  set R : ℝ := ((2 ^ ρ : ℕ) : ℝ) with hR
  set S : ℝ := ((2 ^ (2 * ρ) : ℕ) : ℝ) with hS
  have hRpos : 0 < R := by positivity
  have hSpos : 0 < S := by positivity
  have hSR : S = R ^ 2 := by rw [hS, hR]; push_cast; ring
  have hMl : M < 2 ^ Mexp M := (Mexp_spec hM).2
  have hNl : N < 2 ^ Mexp N := (Mexp_spec hN).2
  have hMN4 : M ^ 4 * N ^ 4 ≤ (2 : ℝ) ^ (4 * Mexp M + 4 * Mexp N) := by
    rw [pow_add, mul_comm 4 (Mexp M), mul_comm 4 (Mexp N), pow_mul, pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) hMl.le 4)
      (pow_le_pow_left₀ (by linarith) hNl.le 4) (by positivity) (by positivity)
  have hpowS : (2 : ℝ) ^ (2 * ρ) = S := by rw [hS]; push_cast; ring
  have hmul : 8 * M ^ 2 * N ^ 2 / R * (5 / 2 * M ^ 2 * N ^ 2 * R / S + 5 * M * N / S * Z) =
      20 * (M ^ 4 * N ^ 4 / S) + 40 * M ^ 3 * N ^ 3 / (R * S) * Z := by
    field_simp; ring
  have h4 : 8 * M ^ 2 * N ^ 2 / R * ∑ r ∈ Ico 1 (2 ^ ρ),
      ‖S1' g (Mexp M + 2 * ρ) M N b ϑ r‖ ^ 2 ≤
      20 * (M ^ 4 * N ^ 4 / S) + 40 * M ^ 3 * N ^ 3 / (R * S) * Z := by
    rw [← hmul]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : M ^ 4 * N ^ 4 / S ≤ (2 : ℝ) ^ (4 * Mexp M + 4 * Mexp N) / 2 ^ (2 * ρ) := by
    rw [hpowS]; exact div_le_div_of_nonneg_right hMN4 hSpos.le
  have : (2 * (1 + 4 * K8 * C) ^ 2 + 20) * ((2 : ℝ) ^ (4 * Mexp M + 4 * Mexp N) / 2 ^ (2 * ρ)) =
      2 * (1 + 4 * K8 * C) ^ 2 * ((2 : ℝ) ^ (4 * Mexp M + 4 * Mexp N) / 2 ^ (2 * ρ)) +
        20 * ((2 : ℝ) ^ (4 * Mexp M + 4 * Mexp N) / 2 ^ (2 * ρ)) := by ring
  linarith

/-- `UstarTypeIIa.propA` (Proposition P4a:propA) for a pair `(f, g)`: `S_II` of `f`; Steps 3–9 for
`g`, which has the carry property with constant `C`; linked by `htr`. -/
theorem propA_gen {C : ℝ} (hC1 : 1 ≤ C) {f g : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (hg : ∀ n, ‖g n‖ = 1)
    (hC : CarryConst C g)
    {M N : ℝ} (hM : 1 ≤ M) (hMN : M ≤ N) (hμν : Mexp M ≤ Mexp N)
    {a b : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ)
    {ρ ρ' : ℕ} (h48 : 1 ≤ ρ ∧ 7 * ρ ≤ Mexp M) (h59 : ρ' ≤ ρ) (hH : 6 * ρ + 2 * ρ' ≤ Mexp M)
    {A B : ℤ → ℂ}
    (hV : VPair ((2 : ℝ) ^ ((Mexp M + 2 * ρ) - (Mexp M - 2 * ρ - 2 * ρ')))⁻¹
      (2 ^ ((Mexp M + 2 * ρ) - (Mexp M - 2 * ρ - 2 * ρ') + 2 * ρ)) A B)
    (htr : ∀ r, r < 2 ^ ρ → ‖S1 f M N b ϑ r - S1' g (Mexp M + 2 * ρ) M N b ϑ r‖ ≤
      2 * K8 * C * 2 ^ (Mexp M + Mexp N - ρ)) :
    ‖SII f M N a b ϑ‖ ^ 4 ≤
      KA * C ^ 2 * ((Mexp M + Mexp N : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * Mexp M + 4 * Mexp N) / 2 ^ (2 * ρ)) +
      KB * C * ((Mexp M + Mexp N : ℕ) : ℝ) *
        ((2 : ℝ) ^ (4 * Mexp M + 4 * Mexp N) / 2 ^ (2 * ρ')) +
      40 * (2 : ℝ) ^ (3 * Mexp M + 3 * Mexp N) / ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ)) *
        ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
          ‖S4 g (Mexp M - 2 * ρ - 2 * ρ') (Mexp M - 2 * ρ) (Mexp M + 2 * ρ) M N A
            (2 ^ ((Mexp M + 2 * ρ) - (Mexp M - 2 * ρ - 2 * ρ') + 2 * ρ)) r s‖ := by
  set μ := Mexp M with hμdef
  set ν := Mexp N with hνdef
  have hN : 1 ≤ N := le_trans hM hMN
  obtain ⟨hρ1, h7⟩ := h48
  have hμ1 : 1 ≤ μ := one_le_Mexp M
  -- (cons): `R ≤ N/2`, `2ρ < ν`
  have hρν : 2 * ρ < ν := by omega
  have hRN : ((2 ^ ρ : ℕ) : ℝ) ≤ N / 2 := by
    have h1 := (Mexp_spec hN).1
    have : (2 : ℝ) ^ ρ * 2 ≤ 2 ^ (ν - 1) := by
      rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    push_cast; linarith
  have h4 := step4_gen hf hg hC1 hM hN ha hb ϑ hρν (by omega) hRN htr
  set S4' := fun r s => S4 g (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ) M N A
    (2 ^ ((μ + 2 * ρ) - (μ - 2 * ρ - 2 * ρ') + 2 * ρ)) r s with hS4'
  set Q2 : ℝ := (2 : ℝ) ^ (μ + ν) with hQ2
  set Rr : ℝ := ((2 ^ ρ : ℕ) : ℝ) with hRr
  set Ss : ℝ := ((2 ^ (2 * ρ) : ℕ) : ℝ) with hSs
  have hRpos : 0 < Rr := by positivity
  have hSpos : 0 < Ss := by positivity
  set X : ℝ := 8 * 38 * C * ((μ + ν : ℕ) : ℝ) * ((2 : ℝ) ^ (μ + ν) / 2 ^ (2 * ρ')) +
    19 * ((μ + ν : ℕ) : ℝ) * (Q2 / Ss) with hXdef
  have hpt : ∀ r s, ‖S2' g (μ - 2 * ρ) (μ + 2 * ρ) M N r s‖ ≤ ‖S4' r s‖ + X := by
    intro r s
    have h5 := step5 hg hC hC1 hM hN hμν hH (ρ := ρ) (ρ' := ρ') r s
    have h70 := step70 hg hM hN hμν hρ1 hH hV r s
    have e5 : (2 : ℝ) ^ (μ + ν - 2 * ρ') = (2 : ℝ) ^ (μ + ν) / 2 ^ (2 * ρ') := by
      rw [pow_sub₀ _ (by norm_num) (by omega), div_eq_mul_inv]
    rw [e5] at h5
    have hK9 := K9_le
    have hK90 : 0 ≤ UstarLemma9.K9 := by unfold UstarLemma9.K9; have := Real.log_nonneg
                                           (show (1 : ℝ) ≤ 2 by norm_num); linarith
    have hP0 : (0 : ℝ) ≤ (2 : ℝ) ^ (μ + ν) / 2 ^ (2 * ρ') := by positivity
    have hm2 : ((μ + 2 * ρ : ℕ) : ℝ) ≤ ((μ + ν : ℕ) : ℝ) := by exact_mod_cast (by omega : μ + 2 * ρ ≤ μ + ν)
    have hm0 : ((μ - 2 * ρ - 2 * ρ' : ℕ) : ℝ) + 1 ≤ ((μ + ν : ℕ) : ℝ) := by
      have : μ - 2 * ρ - 2 * ρ' + 1 ≤ μ + ν := by omega
      exact_mod_cast this
    have hSS : (2 : ℝ) ^ (2 * ρ) = Ss := by rw [hSs]; push_cast; rfl
    rw [hSS] at h70
    have hC0 : 0 ≤ C := by linarith
    have a1 : 8 * UstarLemma9.K9 * C * ((μ + 2 * ρ : ℕ) : ℝ) * ((2 : ℝ) ^ (μ + ν) / 2 ^ (2 * ρ')) ≤
        8 * 38 * C * ((μ + ν : ℕ) : ℝ) * ((2 : ℝ) ^ (μ + ν) / 2 ^ (2 * ρ')) := by
      have : 8 * UstarLemma9.K9 * C * ((μ + 2 * ρ : ℕ) : ℝ) ≤ 8 * 38 * C * ((μ + ν : ℕ) : ℝ) := by
        have : 0 ≤ ((μ + 2 * ρ : ℕ) : ℝ) := Nat.cast_nonneg _
        have : UstarLemma9.K9 * ((μ + 2 * ρ : ℕ) : ℝ) ≤ 38 * ((μ + ν : ℕ) : ℝ) :=
          mul_le_mul hK9 hm2 this (by norm_num)
        nlinarith
      exact mul_le_mul_of_nonneg_right this hP0
    have a2 : 19 * (((μ - 2 * ρ - 2 * ρ' : ℕ) : ℝ) + 1) * (Q2 / Ss) ≤
        19 * ((μ + ν : ℕ) : ℝ) * (Q2 / Ss) := by
      have : (0 : ℝ) ≤ Q2 / Ss := by positivity
      nlinarith
    have tri : ‖S2' g (μ - 2 * ρ) (μ + 2 * ρ) M N r s‖ ≤ ‖S4' r s‖ +
        ‖S2' g (μ - 2 * ρ) (μ + 2 * ρ) M N r s - S3 g (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ) M N r s‖ +
        ‖S3 g (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ) M N r s - S4' r s‖ := by
      have := norm_sub_le (S2' g (μ - 2 * ρ) (μ + 2 * ρ) M N r s -
        S3 g (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ) M N r s)
        (-(S3 g (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ) M N r s - S4' r s))
      have e : S2' g (μ - 2 * ρ) (μ + 2 * ρ) M N r s = S4' r s +
          (S2' g (μ - 2 * ρ) (μ + 2 * ρ) M N r s -
            S3 g (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ) M N r s) +
          (S3 g (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ) M N r s - S4' r s) := by ring
      calc _ = ‖S4' r s + (S2' g (μ - 2 * ρ) (μ + 2 * ρ) M N r s -
            S3 g (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ) M N r s) +
          (S3 g (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ) M N r s - S4' r s)‖ := by rw [← e]
        _ ≤ _ := norm_add₃_le
    simp only [hS4'] at tri ⊢
    rw [hXdef]
    linarith
  -- sum over `(r, s)`
  have hsum : ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
      ‖S2' g (μ - 2 * ρ) (μ + 2 * ρ) M N r s‖ ≤
      ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)), ‖S4' r s‖ + Rr * Ss * X := by
    have hC0' : 0 ≤ C := by linarith
    have hX0 : 0 ≤ X := by rw [hXdef]; positivity
    calc _ ≤ ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)), (‖S4' r s‖ + X) :=
          sum_le_sum (fun r _ => sum_le_sum (fun s _ => hpt r s))
      _ = ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)), ‖S4' r s‖ +
          ((2 ^ ρ - 1 : ℕ) : ℝ) * (((2 ^ (2 * ρ) - 1 : ℕ) : ℝ) * X) := by
          simp only [sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ _ := by
          have e1 : ((2 ^ ρ - 1 : ℕ) : ℝ) ≤ Rr := by rw [hRr]; exact_mod_cast Nat.sub_le _ _
          have e2 : ((2 ^ (2 * ρ) - 1 : ℕ) : ℝ) ≤ Ss := by rw [hSs]; exact_mod_cast Nat.sub_le _ _
          have : ((2 ^ ρ - 1 : ℕ) : ℝ) * (((2 ^ (2 * ρ) - 1 : ℕ) : ℝ) * X) ≤ Rr * (Ss * X) :=
            mul_le_mul e1 (mul_le_mul_of_nonneg_right e2 hX0) (by positivity) hRpos.le
          linarith
  -- the outer factor
  have hMl : M < 2 ^ μ := (Mexp_spec hM).2
  have hNl : N < 2 ^ ν := (Mexp_spec hN).2
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hMN3 : M ^ 3 * N ^ 3 ≤ (2 : ℝ) ^ (3 * μ + 3 * ν) := by
    rw [pow_add, mul_comm 3 μ, mul_comm 3 ν, pow_mul, pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ hM0 hMl.le 3) (pow_le_pow_left₀ hN0 hNl.le 3)
      (by positivity) (by positivity)
  have hRS : ((2 ^ ρ : ℕ) : ℝ) * ((2 ^ (2 * ρ) : ℕ) : ℝ) = (2 : ℝ) ^ ρ * 2 ^ (2 * ρ) := by push_cast; ring
  set T4 := ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)), ‖S4' r s‖ with hT4
  have hT40 : 0 ≤ T4 := sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => norm_nonneg _))
  have hC0'' : 0 ≤ C := by linarith
  have hX0 : 0 ≤ X := by rw [hXdef]; positivity
  have hout : 40 * M ^ 3 * N ^ 3 / (Rr * Ss) * ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
      ‖S2' g (μ - 2 * ρ) (μ + 2 * ρ) M N r s‖ ≤
      40 * (2 : ℝ) ^ (3 * μ + 3 * ν) / ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ)) * T4 +
        40 * (2 : ℝ) ^ (3 * μ + 3 * ν) * X := by
    rw [← hRS]
    have hc : 0 ≤ 40 * M ^ 3 * N ^ 3 / (Rr * Ss) := by positivity
    refine (mul_le_mul_of_nonneg_left hsum hc).trans ?_
    have e : 40 * M ^ 3 * N ^ 3 / (Rr * Ss) * (T4 + Rr * Ss * X) =
        40 * M ^ 3 * N ^ 3 / (Rr * Ss) * T4 + 40 * (M ^ 3 * N ^ 3) * X := by
      field_simp
    rw [e]
    have b1 : 40 * M ^ 3 * N ^ 3 / (Rr * Ss) * T4 ≤
        40 * (2 : ℝ) ^ (3 * μ + 3 * ν) / (Rr * Ss) * T4 := by
      apply mul_le_mul_of_nonneg_right _ hT40
      apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
    have b2 : 40 * (M ^ 3 * N ^ 3) * X ≤ 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) * X := by
      apply mul_le_mul_of_nonneg_right _ hX0; nlinarith
    linarith
  -- the error terms
  have hQ4 : (2 : ℝ) ^ (3 * μ + 3 * ν) * (2 : ℝ) ^ (μ + ν) = 2 ^ (4 * μ + 4 * ν) := by
    rw [← pow_add]; congr 1; ring
  have hSS : Ss = (2 : ℝ) ^ (2 * ρ) := by rw [hSs]; push_cast; rfl
  have hXterm : 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) * X =
      KB * C * ((μ + ν : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ')) +
        760 * ((μ + ν : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ)) := by
    rw [hXdef, hQ2, hSS, ← hQ4, KB]; field_simp; ring
  -- `C`-bookkeeping of the first term
  have hK8 : 0 ≤ K8 := by unfold K8; have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith
  have hmn : (1 : ℝ) ≤ ((μ + ν : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ μ + ν)
  have hP4 : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ) := by positivity
  have hfirst : (2 * (1 + 4 * K8 * C) ^ 2 + 20) * ((2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ)) +
      760 * ((μ + ν : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ)) ≤
      KA * C ^ 2 * ((μ + ν : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ)) := by
    have := first_term_le hC1 hK8 hmn hP4
    unfold KA; linarith
  rw [hRr, hSs] at hout
  linarith


/-- `propA_gen` with `K_A ≤ 1060`, `K_B = 12160` (`UstarTypeIIa.propA_num`). -/
theorem propA_num_gen {C : ℝ} (hC1 : 1 ≤ C) {f g : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (hg : ∀ n, ‖g n‖ = 1)
    (hC : CarryConst C g)
    {M N : ℝ} (hM : 1 ≤ M) (hMN : M ≤ N) (hμν : Mexp M ≤ Mexp N)
    {a b : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ)
    {ρ ρ' : ℕ} (h48 : 1 ≤ ρ ∧ 7 * ρ ≤ Mexp M) (h59 : ρ' ≤ ρ) (hH : 6 * ρ + 2 * ρ' ≤ Mexp M)
    {A B : ℤ → ℂ}
    (hV : VPair ((2 : ℝ) ^ ((Mexp M + 2 * ρ) - (Mexp M - 2 * ρ - 2 * ρ')))⁻¹
      (2 ^ ((Mexp M + 2 * ρ) - (Mexp M - 2 * ρ - 2 * ρ') + 2 * ρ)) A B)
    (htr : ∀ r, r < 2 ^ ρ → ‖S1 f M N b ϑ r - S1' g (Mexp M + 2 * ρ) M N b ϑ r‖ ≤
      2 * K8 * C * 2 ^ (Mexp M + Mexp N - ρ)) :
    ‖SII f M N a b ϑ‖ ^ 4 ≤
      1060 * C ^ 2 * ((Mexp M + Mexp N : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * Mexp M + 4 * Mexp N) / 2 ^ (2 * ρ)) +
      12160 * C * ((Mexp M + Mexp N : ℕ) : ℝ) *
        ((2 : ℝ) ^ (4 * Mexp M + 4 * Mexp N) / 2 ^ (2 * ρ')) +
      40 * (2 : ℝ) ^ (3 * Mexp M + 3 * Mexp N) / ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ)) *
        ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
          ‖S4 g (Mexp M - 2 * ρ - 2 * ρ') (Mexp M - 2 * ρ) (Mexp M + 2 * ρ) M N A
            (2 ^ ((Mexp M + 2 * ρ) - (Mexp M - 2 * ρ - 2 * ρ') + 2 * ρ)) r s‖ := by
  have h := propA_gen hC1 hf hg hC hM hMN hμν ha hb ϑ h48 h59 hH hV htr
  rw [KB_eq] at h
  have hP : 0 ≤ C ^ 2 * ((Mexp M + Mexp N : ℕ) : ℝ) *
      ((2 : ℝ) ^ (4 * Mexp M + 4 * Mexp N) / 2 ^ (2 * ρ)) := by positivity
  have := KA_le
  nlinarith

section P3
open DigitSums.UstarTypeII

/-- `UstarTypeII.rangeA` ((E1)(A), `μ < 690`) with (26) taken from `g`. -/
theorem rangeA_gen {C : ℝ} (hC1 : 1 ≤ C) {γ : ℝ → ℝ} {f g : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1)
    (hg : ∀ n, ‖g n‖ = 1) (hF : InF γ 10 g) {M N : ℝ} (hM : 1 ≤ M) (hMN : M ≤ N) (h690 : Mexp M < 690)
    {a b : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ) :
    ‖SII f M N a b ϑ‖ ≤ (2 : ℝ) ^ ((9 : ℝ) / 4) * Real.sqrt C *
      ((Mexp M + Mexp N : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
      (2 : ℝ) ^ (((Mexp M + Mexp N : ℕ) : ℝ) - γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) / 20) := by
  have hρ : Mexp M / 15 ≤ 45 := by omega
  have h26 := gamma_le_half (by norm_num) hg hF (2 * (Mexp M / 15))
  have hρr : ((Mexp M / 15 : ℕ) : ℝ) ≤ 45 := by exact_mod_cast hρ
  have hg : γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) ≤ 45 := by
    push_cast at h26; linarith
  exact range_trivial hC1 hf hM hMN ha hb ϑ hg (le_of_eq (by norm_num))

/-- `UstarTypeII.rangeC_fourth` ((86*), (90*) in range (C)) for a pair `(f, G)`: P4a via
`propA_num_gen`, P4b (`P4b_main_IIa`) for `G`. -/
theorem rangeC_fourth_gen {C : ℝ} (hC1 : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) {f G : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ = 1) (hg : ∀ n, ‖G n‖ = 1) (hcarry : CarryConst C G) (hF : InF γ 10 G)
    {M N : ℝ} (hM : 1 ≤ M) (hMN : M ≤ N) (hμν : Mexp M ≤ Mexp N) (h690 : 690 ≤ Mexp M)
    (hg10 : 10 ≤ γ (2 * ((Mexp M / 15 : ℕ) : ℝ)))
    {a b : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ)
    (htr : ∀ r, r < 2 ^ (Mexp M / 15) → ‖S1 f M N b ϑ r - S1' G (Mexp M + 2 * (Mexp M / 15)) M N b ϑ r‖ ≤
      2 * K8 * C * 2 ^ (Mexp M + Mexp N - Mexp M / 15)) :
    ‖SII f M N a b ϑ‖ ^ 4 ≤ K86 * C ^ 2 * ((Mexp M + Mexp N : ℕ) : ℝ) ^ 3 *
      (2 : ℝ) ^ (4 * ((Mexp M + Mexp N : ℕ) : ℝ) - γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) / 5) := by
  have hN : 1 ≤ N := le_trans hM hMN
  set μ := Mexp M with hμdef
  set ν := Mexp N with hνdef
  set ρ := μ / 15 with hρdef
  set g := γ (2 * ((ρ : ℕ) : ℝ)) with hgdef
  set ρ' := ⌊g / 10⌋₊ with hρ'def
  -- (E2)
  have hρ2 : 2 ≤ ρ := by omega
  have hF1 : 15 * ρ ≤ μ := by omega
  have hF1' : μ ≤ 15 * ρ + 14 := by omega
  have hrc := rem_choice_gamma (c := 10) (by norm_num) hg hF (μ := μ) (by omega)
  have h48 : 1 ≤ ρ ∧ 7 * ρ ≤ μ := hrc.1
  have h59 : ρ' ≤ ρ := hrc.2.1
  have hH : 6 * ρ + 2 * ρ' ≤ μ := hrc.2.2
  have h10 : 10 * ρ' ≤ ρ := UstarLemma9.rho'_le_of_InF (by norm_num) hg hF ρ
  have hgρ : g ≤ ρ := by
    have h26 := gamma_le_half (by norm_num) hg hF (2 * ρ)
    push_cast at h26; simp only [hgdef]; linarith
  have hfl1 : (ρ' : ℝ) ≤ g / 10 := Nat.floor_le (by linarith)
  have hfl2 : g / 10 < (ρ' : ℝ) + 1 := Nat.lt_floor_add_one _
  -- the Vaaler pair
  set D := (μ + 2 * ρ) - (μ - 2 * ρ - 2 * ρ') with hDdef
  have hD : D = 4 * ρ + 2 * ρ' := by omega
  have hD1 : 1 ≤ D := by omega
  obtain ⟨A, B, hV, hA0, -, hA, -⟩ := exists_VPair (α := ((2 : ℝ) ^ D)⁻¹) (by positivity)
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two (by omega))) (H := 2 ^ (D + 2 * ρ))
    Nat.one_le_two_pow
  -- (I1)
  have hprop := propA_num_gen hC1 hf hg hcarry hM hMN hμν ha hb ϑ h48 h59 hH hV htr
  -- (I2)+(I3)
  have hP4b := UstarTypeIIb.P4b_main_IIa (μ := μ) (ν := ν) (μ₀ := μ - 2 * ρ - 2 * ρ')
    (μ₁ := μ - 2 * ρ) (μ₂ := μ + 2 * ρ) (a := A) hC1 hmono hg hcarry hF hA0 hA hρ2 h59 rfl
    (by omega) (by omega) hF1' hF1 hμν (by linarith) (Mexp_spec hM).2 (by linarith)
    (Mexp_spec hN).2
  rw [← pow_add (2 : ℕ) (μ + 2 * ρ - (μ - 2 * ρ - 2 * ρ')) (2 * ρ)] at hP4b
  set S4s := ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
    ‖S4 G (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ) M N A
      (2 ^ (μ + 2 * ρ - (μ - 2 * ρ - 2 * ρ') + 2 * ρ)) r s‖ with hS4s
  -- real-valued facts
  set L : ℝ := ((μ + ν : ℕ) : ℝ) with hLdef
  have hLc : L = (μ : ℝ) + ν := by simp only [L]; push_cast; ring
  have hL1 : (1 : ℝ) ≤ L := by
    have := one_le_Mexp M; simp only [L]; exact_mod_cast (by omega : 1 ≤ μ + ν)
  have hμr : (15 : ℝ) * ρ ≤ μ := by exact_mod_cast hF1
  have hμνr : (μ : ℝ) ≤ ν := by exact_mod_cast hμν
  have h10r : (10 : ℝ) * ρ' ≤ ρ := by exact_mod_cast h10
  have hρ0 : (0 : ℝ) ≤ ρ := by positivity
  have hC0 : 0 ≤ C := by linarith
  set Q : ℝ := (2 : ℝ) ^ (4 * L - g / 5) with hQdef
  have hQ0 : 0 ≤ Q := by positivity
  -- U₁
  have hU1 : (2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ) ≤ Q := by
    apply tp_div_le; push_cast; rw [hLc]; linarith
  -- U₂ (the floor in M1b costs 2²)
  have hU2 : (2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ') ≤ 4 * Q := by
    have e : 4 * Q = (2 : ℝ) ^ (4 * L - g / 5 + 2) := by
      rw [Real.rpow_add (by norm_num), hQdef]; norm_num; ring
    rw [e]; apply tp_div_le; push_cast; rw [hLc]; linarith
  -- the last term of (I1) through (I2)+(I3)
  have hDinv : 0 < (2 : ℝ) ^ ρ * 2 ^ (2 * ρ) := by positivity
  have hthird : 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) / ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ)) * S4s =
      40 * (2 : ℝ) ^ (3 * μ + 3 * ν) * (((2 : ℝ) ^ ρ * 2 ^ (2 * ρ))⁻¹ * S4s) := by
    rw [div_eq_mul_inv]; ring
  have e1 : ((μ - 2 * ρ : ℕ) : ℝ) = μ - 2 * ρ := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e0 : ((μ - 2 * ρ - 2 * ρ' : ℕ) : ℝ) = μ - 2 * ρ - 2 * ρ' := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  -- U₃
  have hU3 : 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) * ((UstarTypeIIb.K84 : ℝ) * C * (ρ : ℝ) ^ 3 *
      (2 : ℝ) ^ ((μ : ℝ) + ν + 3 / 2 * (((μ - 2 * ρ : ℕ) : ℝ) - ((μ - 2 * ρ - 2 * ρ' : ℕ) : ℝ)) -
        γ (2 * (ρ : ℝ)) / 2)) ≤ 40 * 3480 / 27000 * C * L ^ 3 * Q := by
    rw [e1, e0, UstarTypeIIb.K84_eq]
    have hx : (2 : ℝ) ^ (3 * μ + 3 * ν) * (2 : ℝ) ^ ((μ : ℝ) + ν +
        3 / 2 * (((μ : ℝ) - 2 * ρ) - (μ - 2 * ρ - 2 * ρ')) - γ (2 * (ρ : ℝ)) / 2) ≤ Q := by
      apply tp_mul_le; push_cast; rw [hLc]; simp only [hgdef] at hfl1 ⊢; push_cast at hfl1 ⊢
      linarith
    have hρ3 : (ρ : ℝ) ^ 3 ≤ L ^ 3 / 27000 := by
      have h30 : 30 * (ρ : ℝ) ≤ L := by rw [hLc]; linarith
      have := pow_le_pow_left₀ (by positivity) h30 3
      linarith [show (30 * (ρ : ℝ)) ^ 3 = 27000 * ρ ^ 3 by ring]
    have hpos : 0 ≤ (2 : ℝ) ^ (3 * μ + 3 * ν) * (2 : ℝ) ^ ((μ : ℝ) + ν +
        3 / 2 * (((μ : ℝ) - 2 * ρ) - (μ - 2 * ρ - 2 * ρ')) - γ (2 * (ρ : ℝ)) / 2) := by positivity
    calc 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) * (((3480 : ℕ) : ℝ) * C * (ρ : ℝ) ^ 3 *
          (2 : ℝ) ^ ((μ : ℝ) + ν + 3 / 2 * (((μ : ℝ) - 2 * ρ) - (μ - 2 * ρ - 2 * ρ')) -
            γ (2 * (ρ : ℝ)) / 2))
        = 40 * 3480 * C * (ρ : ℝ) ^ 3 * ((2 : ℝ) ^ (3 * μ + 3 * ν) * (2 : ℝ) ^ ((μ : ℝ) + ν +
            3 / 2 * (((μ : ℝ) - 2 * ρ) - (μ - 2 * ρ - 2 * ρ')) - γ (2 * (ρ : ℝ)) / 2)) := by
          push_cast; ring
      _ ≤ 40 * 3480 * C * (L ^ 3 / 27000) * Q := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hρ3 (by positivity)) hx hpos
            (by positivity)
      _ = 40 * 3480 / 27000 * C * L ^ 3 * Q := by ring
  -- U₄
  have hU4 : 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) * (((μ + ν : ℕ) : ℝ) ^ 3 *
      2 ^ (μ + ν + 3 * (μ + 2 * ρ - (μ - 2 * ρ - 2 * ρ')) + 2 * ρ) *
        (((2 : ℝ) ^ (μ + 2 * ρ))⁻¹ + ((2 : ℝ) ^ ν)⁻¹)) ≤ 80 * L ^ 3 * Q := by
    rw [← hDdef, hD]
    have i1 : ((2 : ℝ) ^ (μ + 2 * ρ))⁻¹ ≤ ((2 : ℝ) ^ μ)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have i2 : ((2 : ℝ) ^ ν)⁻¹ ≤ ((2 : ℝ) ^ μ)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hμν)
    have hx : (2 : ℝ) ^ (3 * μ + 3 * ν + (μ + ν + 3 * (4 * ρ + 2 * ρ') + 2 * ρ)) / 2 ^ μ ≤ Q := by
      apply tp_div_le; push_cast; rw [hLc]; linarith
    have hpos : 0 ≤ (2 : ℝ) ^ (3 * μ + 3 * ν) * 2 ^ (μ + ν + 3 * (4 * ρ + 2 * ρ') + 2 * ρ) := by
      positivity
    calc 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) * (((μ + ν : ℕ) : ℝ) ^ 3 *
          2 ^ (μ + ν + 3 * (4 * ρ + 2 * ρ') + 2 * ρ) *
            (((2 : ℝ) ^ (μ + 2 * ρ))⁻¹ + ((2 : ℝ) ^ ν)⁻¹))
        ≤ 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) * (L ^ 3 *
          2 ^ (μ + ν + 3 * (4 * ρ + 2 * ρ') + 2 * ρ) * (2 * ((2 : ℝ) ^ μ)⁻¹)) := by
          gcongr; linarith
      _ = 80 * L ^ 3 * ((2 : ℝ) ^ (3 * μ + 3 * ν + (μ + ν + 3 * (4 * ρ + 2 * ρ') + 2 * ρ)) /
          2 ^ μ) := by rw [pow_add, div_eq_mul_inv]; ring
      _ ≤ 80 * L ^ 3 * Q := mul_le_mul_of_nonneg_left hx (by positivity)
  -- assembling (86*)
  have h40 : 0 ≤ 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) := by positivity
  have hthird_le : 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) / ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ)) * S4s ≤
      40 * 3480 / 27000 * C * L ^ 3 * Q + 80 * L ^ 3 * Q := by
    rw [hthird]
    refine (mul_le_mul_of_nonneg_left hP4b h40).trans ?_
    rw [mul_add]
    exact add_le_add hU3 hU4
  -- (90*)
  have hL3 : L ≤ L ^ 3 := by
    rw [pow_succ']; exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ hL1)
  have hCL1 : C ^ 2 * L ≤ C ^ 2 * L ^ 3 := mul_le_mul_of_nonneg_left hL3 (by positivity)
  have hC2 : C ≤ C ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hC0 hC1
  have hCL2 : C * L ≤ C ^ 2 * L ^ 3 := by
    calc C * L ≤ C ^ 2 * L := mul_le_mul_of_nonneg_right hC2 (by linarith)
      _ ≤ _ := hCL1
  have hCL3 : C * L ^ 3 ≤ C ^ 2 * L ^ 3 := mul_le_mul_of_nonneg_right hC2 (by positivity)
  have hCL4 : L ^ 3 ≤ C ^ 2 * L ^ 3 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hC1)
  have t1 : 1060 * C ^ 2 * L * ((2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ)) ≤
      1060 * (C ^ 2 * L ^ 3 * Q) := by
    calc 1060 * C ^ 2 * L * ((2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ)) ≤ 1060 * C ^ 2 * L * Q :=
          mul_le_mul_of_nonneg_left hU1 (by positivity)
      _ = 1060 * (C ^ 2 * L * Q) := by ring
      _ ≤ 1060 * (C ^ 2 * L ^ 3 * Q) := by gcongr
  have t2 : 12160 * C * L * ((2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ')) ≤
      4 * 12160 * (C ^ 2 * L ^ 3 * Q) := by
    calc 12160 * C * L * ((2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ')) ≤ 12160 * C * L * (4 * Q) :=
          mul_le_mul_of_nonneg_left hU2 (by positivity)
      _ = 4 * 12160 * (C * L * Q) := by ring
      _ ≤ 4 * 12160 * (C ^ 2 * L ^ 3 * Q) := by gcongr
  have t3 : 40 * 3480 / 27000 * C * L ^ 3 * Q ≤ 40 * 3480 / 27000 * (C ^ 2 * L ^ 3 * Q) := by
    calc 40 * 3480 / 27000 * C * L ^ 3 * Q = 40 * 3480 / 27000 * (C * L ^ 3 * Q) := by ring
      _ ≤ _ := by gcongr
  have t4 : 80 * L ^ 3 * Q ≤ 80 * (C ^ 2 * L ^ 3 * Q) := by
    calc 80 * L ^ 3 * Q = 80 * (L ^ 3 * Q) := by ring
      _ ≤ _ := by gcongr
  have hgoal : K86 * C ^ 2 * L ^ 3 * Q = (1060 + 4 * 12160 + 40 * 3480 / 27000 + 80) *
      (C ^ 2 * L ^ 3 * Q) := by unfold K86; ring
  rw [hgoal]
  linarith

/-- `UstarTypeII.prop2` (Proposition 2*, (47*)) for a pair `(f, g)`: `|S_II(f)| ≤ K_II C^{1/2}
(μ+ν)^{3/4} 2^{μ+ν-γ(2⌊μ/15⌋)/20}` when `g` is in `𝓕` and `htr` holds for `ρ = ⌊μ/15⌋` in range (C). -/
theorem prop2_gen {C : ℝ} (hC1 : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) {f g : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ = 1) (hg : ∀ n, ‖g n‖ = 1) (hcarry : CarryConst C g) (hF : InF γ 10 g)
    {M N : ℝ} (hM : 1 ≤ M) (hMN : M ≤ N) (hμν : Mexp M ≤ Mexp N)
    {a b : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ)
    (htr : 690 ≤ Mexp M → ∀ r, r < 2 ^ (Mexp M / 15) →
      ‖S1 f M N b ϑ r - S1' g (Mexp M + 2 * (Mexp M / 15)) M N b ϑ r‖ ≤
      2 * K8 * C * 2 ^ (Mexp M + Mexp N - Mexp M / 15)) :
    ‖SII f M N a b ϑ‖ ≤ KII * Real.sqrt C * ((Mexp M + Mexp N : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
      (2 : ℝ) ^ (((Mexp M + Mexp N : ℕ) : ℝ) - γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) / 20) := by
  by_cases hA : Mexp M < 690
  · -- range (A)
    have h := rangeA_gen hC1 hf hg hF hM hMN hA ha hb ϑ
    refine h.trans ?_
    have : 0 ≤ Real.sqrt C * ((Mexp M + Mexp N : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
        (2 : ℝ) ^ (((Mexp M + Mexp N : ℕ) : ℝ) - γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) / 20) := by
      positivity
    have := mul_le_mul_of_nonneg_right two94_le_KII this
    simpa only [mul_assoc] using this
  by_cases hB : γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) < 10
  · -- range (B)
    have hK : (2 : ℝ) ^ ((10 : ℝ) / 20) ≤ KII :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) two94_le_KII
    exact range_trivial hC1 hf hM hMN ha hb ϑ hB.le hK
  · -- range (C)
    push Not at hA hB
    have h4 := rangeC_fourth_gen hC1 hmono hf hg hcarry hF hM hMN hμν hA hB ha hb ϑ (htr hA)
    have hL : (0 : ℝ) ≤ ((Mexp M + Mexp N : ℕ) : ℝ) := by positivity
    exact fourth_root (norm_nonneg _) (by linarith) hL h4

end P3

/-! ## Part 4. Proposition `prop:e34-typeII` -/

section P4
open DigitSums.UstarTypeII DigitSums.UstarBlock

/-- Proposition 2* (47*) for `f = c(T(·)) e(βs(v(·)))` with `|c| = 1`, `C = 1`, `γ = γ_β`, under
`μ₂ = μ + 2⌊μ/15⌋ ≤ ℓ` (`μ = Mexp M`): the proof of MU26's Proposition 2* run for `f` (the core of
`prop:e34-typeII`). -/
theorem prop2_fc {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ = 1) (β : ℝ) {ℓ : ℕ} {M N : ℝ} (hM : 1 ≤ M)
    (hMN : M ≤ N) (hμν : Mexp M ≤ Mexp N) (hℓ : Mexp M + 2 * (Mexp M / 15) ≤ ℓ)
    {a b : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ) :
    ‖SII (fc c β ℓ) M N a b ϑ‖ ≤ KII * Real.sqrt 1 * ((Mexp M + Mexp N : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
      (2 : ℝ) ^ (((Mexp M + Mexp N : ℕ) : ℝ) -
        gammaBeta β (2 * ((Mexp M / 15 : ℕ) : ℝ)) / 20) :=
  prop2_gen le_rfl (gammaBeta_mono β) (norm_fc hc β ℓ) (norm_f0 β) (carry_f0 β) (facts_a β 10)
    hM hMN hμν ha hb ϑ (fun h690 r hr => trunc_fc hc β hM (le_trans hM hMN) (by omega) hℓ hb ϑ hr)

theorem SII_two_pow_eq (F : ℕ → ℂ) (μ ν : ℕ) (hμ : 1 ≤ μ) (hν : 1 ≤ ν) (a b : ℕ → ℂ) (ϑ : ℝ) :
    SII F ((2 : ℝ) ^ μ) ((2 : ℝ) ^ ν) a b ϑ = ∑ m ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ),
      a m * ∑ n ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν), b n * (F (m * n) * ee (ϑ * ((m * n : ℕ) : ℝ))) := by
  unfold SII; rw [dyad_two_pow hμ, dyad_two_pow hν]
  refine sum_congr rfl (fun m _ => ?_)
  rw [mul_sum]; refine sum_congr rfl (fun n _ => ?_); ring

/-- The numerical step: `K_II (μ+ν+2)^{3/4} 2^{μ+ν+2-x} ≤ 60 (μ+ν+2)^{3/4} 2^{μ+ν-x}`
(`4K_II < 59.76`). -/
theorem num_60 (μ ν : ℕ) (x : ℝ) :
    KII * Real.sqrt 1 * ((μ + 1 + (ν + 1) : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
        (2 : ℝ) ^ (((μ + 1 + (ν + 1) : ℕ) : ℝ) - x) ≤
      60 * ((μ : ℝ) + ν + 2) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ ((μ : ℝ) + ν - x) := by
  have hs : ((μ + 1 + (ν + 1) : ℕ) : ℝ) = (μ : ℝ) + ν + 2 := by push_cast; ring
  rw [hs, Real.sqrt_one, mul_one]
  have e : (2 : ℝ) ^ ((μ : ℝ) + ν + 2 - x) = 4 * (2 : ℝ) ^ ((μ : ℝ) + ν - x) := by
    rw [show (μ : ℝ) + ν + 2 - x = 2 + ((μ : ℝ) + ν - x) by ring, Real.rpow_add (by norm_num)]
    norm_num
  rw [e]
  have hK := KII_lt
  have hK0 : 0 ≤ KII := le_trans (by norm_num) one_le_KII
  have hp : 0 ≤ ((μ : ℝ) + ν + 2) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ ((μ : ℝ) + ν - x) := by positivity
  nlinarith

/-- **Proposition `prop:e34-typeII`** (D5 §14.2, label `prop:e34-typeII`): for positive integers
`μ, ν`, `μ* = min(μ,ν) + 1` with `μ* + 2⌊μ*/15⌋ ≤ ℓ`, a coefficient function `c` with `|c| = 1`
(the paper's standing reduction in §14.2), all `|b_n| ≤ 1` and real `β, ϑ`:
`Σ_{2^{μ-1}<m≤2^μ} |Σ_{2^{ν-1}<n≤2^ν} b_n f(mn) e(ϑmn)| ≤ 60 (μ+ν+2)^{3/4} 2^{μ+ν-γ_β(2⌊μ*/15⌋)/20}`.
Lean-checked with no hypothesis beyond the statement; the paper's ratio condition
`0.26 ≤ μ/(μ+ν) ≤ 0.74` is not needed and is omitted (so the statement is stronger). The proof
re-runs MU26's Proposition 2* for `f` (`prop2_fc`). -/
theorem prop_e34_typeII {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ = 1) (β : ℝ) {ℓ μ ν : ℕ} (hμ : 1 ≤ μ)
    (hν : 1 ≤ ν) (hℓ : (min μ ν + 1) + 2 * ((min μ ν + 1) / 15) ≤ ℓ)
    (b : ℕ → ℂ) (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ) :
    ∑ m ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ), ‖∑ n ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν),
        b n * fc c β ℓ (m * n) * ee (ϑ * ((m * n : ℕ) : ℝ))‖ ≤
      60 * ((μ : ℝ) + ν + 2) ^ (3 / 4 : ℝ) *
        (2 : ℝ) ^ ((μ : ℝ) + ν - gammaBeta β (2 * (((min μ ν + 1) / 15 : ℕ) : ℝ)) / 20) := by
  obtain ⟨a, ha, he⟩ := phase (Ioc (2 ^ (μ - 1)) (2 ^ μ)) (fun _ => 1) (fun _ => zero_le_one)
    (fun _ => le_rfl) (fun m => ∑ n ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν),
      b n * (fc c β ℓ (m * n) * ee (ϑ * ((m * n : ℕ) : ℝ))))
  simp only [one_mul] at he
  have e0 : ∀ m, ∑ n ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν), b n * fc c β ℓ (m * n) *
      ee (ϑ * ((m * n : ℕ) : ℝ)) = ∑ n ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν),
      b n * (fc c β ℓ (m * n) * ee (ϑ * ((m * n : ℕ) : ℝ))) :=
    fun m => sum_congr rfl (fun n _ => by ring)
  simp only [e0]
  rw [he]
  rcases le_total μ ν with hle | hle
  · rw [min_eq_left hle] at hℓ ⊢
    have h := prop2_fc hc β (ℓ := ℓ) (M := (2 : ℝ) ^ μ) (N := (2 : ℝ) ^ ν)
      (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ (by norm_num) hle)
      (by rw [Mexp_two_pow, Mexp_two_pow]; omega) (by rw [Mexp_two_pow]; exact hℓ) ha hb ϑ
    rw [SII_two_pow_eq _ μ ν hμ hν, Mexp_two_pow, Mexp_two_pow] at h
    exact h.trans (num_60 μ ν _)
  · rw [min_eq_right hle] at hℓ ⊢
    have h := prop2_fc hc β (ℓ := ℓ) (M := (2 : ℝ) ^ ν) (N := (2 : ℝ) ^ μ)
      (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ (by norm_num) hle)
      (by rw [Mexp_two_pow, Mexp_two_pow]; omega) (by rw [Mexp_two_pow]; exact hℓ) hb ha ϑ
    rw [SII_two_pow_eq _ ν μ hν hμ, Mexp_two_pow, Mexp_two_pow] at h
    have h' := h.trans (num_60 ν μ _)
    rw [show (ν : ℝ) + μ = μ + ν by ring] at h'
    refine le_trans (le_of_eq ?_) h'
    simp only [mul_sum]
    rw [sum_comm]
    refine congrArg _ (sum_congr rfl (fun m _ => sum_congr rfl (fun n _ => ?_)))
    rw [mul_comm n m]; ring

/-- Corollary 6.5 of MU26 (`UstarBlock.typeII_L3`) for `f`, in the form of the hypothesis of
Lemma 6.4 (`HypL3`): for `x ≥ 1` with `(17/30) log₂x + 3 ≤ ℓ` and `g(k) = f(k) e(ϑk)`,
`(P5:L3-hyp)` holds with `V = 32 K_II (log₂x + 5)^{3/4} x 2^{-γ_β(2⌊log₂x/60⌋)/20}`.
(The paper's display after `prop:e34-typeII` has `V = 240 (L+4)^{3/4} 2^{L-γ_β(2⌊L/60⌋)/20}`
for pairs with `μ+ν ≤ L+2`; Lean's `PairOK` admits `μ+ν ≤ L+3`, see `UstarBlock.PairOK`, so the
Lean constant is `32 K_II < 478` in place of `240`. The final bound of `thm:e34-A` is unaffected.) -/
theorem typeII_L3_fc {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ = 1) (β : ℝ) {ℓ : ℕ} (ϑ : ℝ) {x : ℝ}
    (hx1 : 1 ≤ x) (hℓ : 17 / 30 * Real.logb 2 x + 3 ≤ ℓ) :
    HypL3 (fun k => fc c β ℓ k * ee (ϑ * k)) x
      (32 * KII * Real.sqrt 1 * (Real.logb 2 x + 5) ^ (3 / 4 : ℝ) * x *
        UstarPrimes.decay0 (gammaBeta β) x) := by
  intro μ ν hpair b hb
  obtain ⟨hμ1, hν1, hr1, hr2, hs1, hs2⟩ := hpair
  have hx0 : 0 < x := by linarith
  have hL2 : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx1
  have hKII : 0 ≤ KII := le_trans (by norm_num) one_le_KII
  have hℓp : ∀ p : ℕ, 2 * (p : ℝ) ≤ μ + ν → p + 1 + 2 * ((p + 1) / 15) ≤ ℓ := by
    intro p hp
    have hq : (((p + 1) / 15 : ℕ) : ℝ) ≤ ((p + 1 : ℕ) : ℝ) / 15 := Nat.cast_div_le
    have : ((p + 1 + 2 * ((p + 1) / 15) : ℕ) : ℝ) ≤ ℓ := by
      push_cast at hq ⊢; linarith
    exact_mod_cast this
  obtain ⟨a, ha, he⟩ := phase (Ioc (2 ^ (μ - 1)) (2 ^ μ)) (fun _ => 1) (fun _ => zero_le_one)
    (fun _ => le_rfl) (fun m => ∑ n ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν),
      b n * (fc c β ℓ (m * n) * ee (ϑ * ((m * n : ℕ) : ℝ))))
  simp only [one_mul] at he
  rw [he]
  have hμR : (1 : ℝ) ≤ μ := by exact_mod_cast hμ1
  have hνR : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
  rcases le_total μ ν with hle | hle
  · have hleR : (μ : ℝ) ≤ ν := by exact_mod_cast hle
    have h := prop2_fc hc β (ℓ := ℓ) (M := (2 : ℝ) ^ μ) (N := (2 : ℝ) ^ ν)
      (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ (by norm_num) hle)
      (by rw [Mexp_two_pow, Mexp_two_pow]; omega)
      (by rw [Mexp_two_pow]; exact hℓp μ (by linarith)) ha hb ϑ
    rw [Mexp_two_pow, Mexp_two_pow, SII_two_pow_eq _ μ ν hμ1 hν1] at h
    refine le_trans (le_of_eq ?_) (h.trans (typeII_num hKII (by norm_num) (gammaBeta_mono β) hx0
      hL2 (p := μ) (by linarith) hs1 hs2))
    congr 1
  · have hleR : (ν : ℝ) ≤ μ := by exact_mod_cast hle
    have h := prop2_fc hc β (ℓ := ℓ) (M := (2 : ℝ) ^ ν) (N := (2 : ℝ) ^ μ)
      (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ (by norm_num) hle)
      (by rw [Mexp_two_pow, Mexp_two_pow]; omega)
      (by rw [Mexp_two_pow]; exact hℓp ν (by linarith)) hb ha ϑ
    rw [Mexp_two_pow, Mexp_two_pow, SII_two_pow_eq _ ν μ hν1 hμ1] at h
    have hnum := typeII_num (C := 1) (μ := ν) (ν := μ) (p := ν) hKII (by norm_num)
      (gammaBeta_mono β) hx0 hL2 (by linarith) (by linarith) (by linarith)
    refine le_trans (le_of_eq ?_) (h.trans hnum)
    simp only [mul_sum]
    rw [sum_comm]
    refine congrArg _ (sum_congr rfl (fun m _ => sum_congr rfl (fun n _ => ?_)))
    rw [mul_comm n m]; ring

end P4

/-! ## Part 5. Lemma `lem:e34-typeI`: the arithmetic of the Farey points -/

section P5

theorem tp_nat_D5 (n : ℕ) : (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm

/-- `P_n(τ) = |Σ_{v<2^n} f₀(v) e(vτ)| = 2^n Φ_n(τ)` (`Φ_n` of the proof of `lem:e34-typeI`). -/
noncomputable def Pn (β : ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  ‖∑ v ∈ range (2 ^ n), f0 β v * ee ((v : ℝ) * τ)‖

theorem Pn_nonneg (β : ℝ) (n : ℕ) (τ : ℝ) : 0 ≤ Pn β n τ := norm_nonneg _

/-- The product formula `P_n(τ) = Π_{k<n} |1 + e(β + 2^k τ)|` (`lem:e34-facts` (a)). -/
theorem Pn_prod (β : ℝ) (n : ℕ) (τ : ℝ) :
    Pn β n τ = ∏ k ∈ range n, ‖1 + ee (β + 2 ^ k * τ)‖ := by
  have h := sum_f0_prod β 0 n (-τ)
  unfold Pn
  have e : ∑ v ∈ range (2 ^ n), f0 β v * ee ((v : ℝ) * τ) =
      ∑ u ∈ range (2 ^ n), f0 β (u * 2 ^ 0) * ee (-(u * -τ)) := by
    refine sum_congr rfl (fun u _ => ?_); rw [pow_zero, mul_one]; congr 2; ring
  rw [e, h, norm_prod]
  refine prod_congr rfl (fun k _ => ?_); congr 3; ring

/-- `P_n(τ) ≤ 2^{n - γ_β(n)}` (`lem:e34-facts` (a)). -/
theorem Pn_le (β : ℝ) (n : ℕ) (τ : ℝ) : Pn β n τ ≤ (2 : ℝ) ^ ((n : ℝ) - gammaBeta β n) := by
  have h := facts_a β 1 0 n (by simp) (-τ)
  unfold Pn
  have e : ∑ v ∈ range (2 ^ n), f0 β v * ee ((v : ℝ) * τ) =
      ∑ u ∈ range (2 ^ n), f0 β (u * 2 ^ 0) * ee (-(u * -τ)) := by
    refine sum_congr rfl (fun u _ => ?_); rw [pow_zero, mul_one]; congr 2; ring
  rw [e]; exact h

/-- `P_ℓ(τ) = P_λ(τ) P_{ℓ-λ}(2^λ τ) ≤ 2^{ℓ-λ-γ_β(ℓ-λ)} P_λ(τ)` for `λ ≤ ℓ`. -/
theorem Pn_split (β : ℝ) {lam ℓ : ℕ} (h : lam ≤ ℓ) (τ : ℝ) :
    Pn β ℓ τ ≤ (2 : ℝ) ^ (((ℓ - lam : ℕ) : ℝ) - gammaBeta β (ℓ - lam : ℕ)) * Pn β lam τ := by
  rw [Pn_prod, Pn_prod, ← prod_range_mul_prod_Ico _ h, prod_Ico_eq_prod_range]
  have e : ∏ k ∈ range (ℓ - lam), ‖1 + ee (β + 2 ^ (lam + k) * τ)‖ =
      Pn β (ℓ - lam) (2 ^ lam * τ) := by
    rw [Pn_prod]; refine prod_congr rfl (fun k _ => ?_); rw [pow_add]; congr 3; ring
  rw [e, mul_comm]
  exact mul_le_mul_of_nonneg_right (Pn_le β _ _) (prod_nonneg (fun _ _ => norm_nonneg _))

/-- Reduction of `j/m` to lowest terms: for `F ≥ 0`, `1 ≤ m ≤ K`,
`Σ_{j<m} F(j/m) ≤ Σ_{r ≤ K, r ∣ m} Σ_{b<r, (b,r)=1} F(b/r)`. -/
theorem farey_reduce (F : ℝ → ℝ) (hF : ∀ x, 0 ≤ F x) {m K : ℕ} (hm : 1 ≤ m) (hmK : m ≤ K) :
    ∑ j ∈ range m, F ((j : ℝ) / m) ≤ ∑ r ∈ (Icc 1 K).filter (· ∣ m),
      ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), F ((b : ℝ) / r) := by
  rw [sum_sigma']
  set φ : ℕ → (Σ _ : ℕ, ℕ) := fun j => ⟨m / Nat.gcd j m, j / Nat.gcd j m⟩ with hφ
  have hg : ∀ j, 0 < Nat.gcd j m := fun j => Nat.gcd_pos_of_pos_right _ hm
  have hm0 : m ≠ 0 := by omega
  have hinj : Set.InjOn φ (range m) := by
    intro j₁ _ j₂ _ heq
    simp only [hφ, Sigma.mk.inj_iff, heq_iff_eq] at heq
    obtain ⟨h1, h2⟩ := heq
    have g1 : Nat.gcd j₁ m = Nat.gcd j₂ m := by
      rw [← Nat.div_div_self (Nat.gcd_dvd_right j₁ m) hm0, h1,
        Nat.div_div_self (Nat.gcd_dvd_right j₂ m) hm0]
    have e1 := Nat.div_mul_cancel (Nat.gcd_dvd_left j₁ m)
    have e2 := Nat.div_mul_cancel (Nat.gcd_dvd_left j₂ m)
    rw [← e1, ← e2, h2, g1]
  have hval : ∀ j ∈ range m, F ((j : ℝ) / m) = F (((φ j).2 : ℝ) / (φ j).1) := by
    intro j _
    simp only [hφ]
    congr 1
    have e1 := Nat.div_mul_cancel (Nat.gcd_dvd_left j m)
    have e2 := Nat.div_mul_cancel (Nat.gcd_dvd_right j m)
    have hg0 : (0 : ℝ) < Nat.gcd j m := by exact_mod_cast hg j
    have hr0 : (0 : ℝ) < ((m / Nat.gcd j m : ℕ) : ℝ) := by
      have : 0 < m / Nat.gcd j m := Nat.div_pos (Nat.gcd_le_right _ (by omega)) (hg j)
      exact_mod_cast this
    rw [div_eq_div_iff (by positivity) hr0.ne']
    have c1 : (j : ℝ) = ((j / Nat.gcd j m : ℕ) : ℝ) * Nat.gcd j m := by exact_mod_cast e1.symm
    have c2 : (m : ℝ) = ((m / Nat.gcd j m : ℕ) : ℝ) * Nat.gcd j m := by exact_mod_cast e2.symm
    rw [c1, c2]; ring
  rw [sum_congr rfl hval, ← sum_image (f := fun p : (Σ _ : ℕ, ℕ) => F ((p.2 : ℝ) / p.1)) hinj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    rw [mem_image] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [mem_range] at hj
    simp only [hφ, mem_sigma, mem_filter, mem_Icc, mem_range]
    refine ⟨⟨⟨Nat.div_pos (Nat.gcd_le_right _ (by omega)) (hg j),
      (Nat.div_le_self _ _).trans hmK⟩, Nat.div_dvd_of_dvd (Nat.gcd_dvd_right j m)⟩,
      Nat.div_lt_div_of_lt_of_dvd (Nat.gcd_dvd_right j m) hj,
      Nat.coprime_div_gcd_div_gcd (hg j)⟩
  · intro p _ _; exact hF _

/-- The multiples of `r` in `(M/2, M]`: `Σ_{M/2<m≤M, r∣m} 1/m ≤ (1 + log 2)/r`. -/
theorem harm_multiples {M : ℝ} (hM : 1 ≤ M) {r : ℕ} (hr : 1 ≤ r) :
    ∑ m ∈ (dyad M).filter (r ∣ ·), 1 / (m : ℝ) ≤ (1 + Real.log 2) / r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hsub : (dyad M).filter (r ∣ ·) ⊆ (dyad (M / r)).image (r * ·) := by
    intro m hm
    rw [mem_filter] at hm
    obtain ⟨hm1, q, rfl⟩ := hm
    refine mem_image.2 ⟨q, ?_, rfl⟩
    rw [mem_dyad (by positivity)]
    rw [mem_dyad (by linarith)] at hm1
    push_cast at hm1
    constructor
    · rw [div_div, div_lt_iff₀ (by positivity)]; nlinarith
    · rw [le_div_iff₀ hr0]; nlinarith
  calc ∑ m ∈ (dyad M).filter (r ∣ ·), 1 / (m : ℝ)
      ≤ ∑ m ∈ (dyad (M / r)).image (r * ·), 1 / (m : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ q ∈ dyad (M / r), 1 / ((r * q : ℕ) : ℝ) := by
        rw [sum_image]; intro a _ b _ h; simpa [Nat.mul_left_cancel_iff (by omega : 0 < r)] using h
    _ = (1 / r) * ∑ q ∈ dyad (M / r), 1 / (q : ℝ) := by
        rw [mul_sum]; refine sum_congr rfl (fun q _ => ?_); push_cast; field_simp
    _ ≤ (1 / r) * (1 + Real.log 2) :=
        mul_le_mul_of_nonneg_left (E1_harmonic_dyadic (by positivity)) (by positivity)
    _ = _ := by ring

/-- The large sieve at the Farey points of order `K ≤ 2^I`, with Cauchy–Schwarz:
`Σ_{r≤K} (1/r) Σ_{b<r, (b,r)=1} P_{2I}(τ + b/r) ≤ √3 · 2^{2I} · (1 + log M)^{1/2}` for `K = ⌊M⌋`.
(This replaces the paper's spacing inequality `Σ_k |G(τ_k)| ≤ δ⁻¹∫|G| + ½∫|G'|`; see the report.) -/
theorem farey_LS (β : ℝ) {I : ℕ} {M : ℝ} (hM : 1 ≤ M) (hMI : M ≤ 2 ^ I) (τ : ℝ) :
    ∑ r ∈ Icc 1 ⌊M⌋₊, (1 / (r : ℝ)) * ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r),
        Pn β (2 * I) (τ + (b : ℝ) / r) ≤
      Real.sqrt 3 * (2 : ℝ) ^ (2 * I) * Real.sqrt (1 + Real.log M) := by
  set K := ⌊M⌋₊
  set S := (Icc 1 K).sigma (fun r => (range r).filter (fun b => Nat.Coprime b r))
  have e1 : ∑ r ∈ Icc 1 K, (1 / (r : ℝ)) * ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r),
      Pn β (2 * I) (τ + (b : ℝ) / r) =
      ∑ p ∈ S, (1 / (p.1 : ℝ)) * Pn β (2 * I) (τ + (p.2 : ℝ) / p.1) := by
    rw [Finset.sum_sigma]; refine sum_congr rfl (fun r _ => ?_); rw [mul_sum]
  rw [e1]
  refine (Real.sum_mul_le_sqrt_mul_sqrt S _ _).trans ?_
  -- the weights
  have hw : ∑ p ∈ S, (1 / (p.1 : ℝ)) ^ 2 ≤ 1 + Real.log M := by
    rw [← sum_sigma' (Icc 1 K) (fun r => (range r).filter (fun b => Nat.Coprime b r))
      (fun r _ => (1 / (r : ℝ)) ^ 2)]
    refine le_trans ?_ (E2_harmonic hM)
    refine sum_le_sum (fun r hr => ?_)
    rw [mem_Icc] at hr
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.1
    rw [sum_const, nsmul_eq_mul]
    have hc : (((range r).filter (fun b => Nat.Coprime b r)).card : ℝ) ≤ r := by
      have := card_filter_le (range r) (fun b => Nat.Coprime b r)
      rw [card_range] at this; exact_mod_cast this
    calc (((range r).filter (fun b => Nat.Coprime b r)).card : ℝ) * (1 / (r : ℝ)) ^ 2
        ≤ r * (1 / (r : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 1 / r := by field_simp
  -- the large sieve
  have hQ : (1 : ℝ) ≤ 2 ^ I := one_le_pow₀ (by norm_num)
  have hMs : ∀ m ∈ Icc 1 K, 1 ≤ m ∧ (m : ℝ) ≤ 2 ^ I := by
    intro m hm; rw [mem_Icc] at hm
    refine ⟨hm.1, ?_⟩
    have : (m : ℝ) ≤ K := by exact_mod_cast hm.2
    linarith [Nat.floor_le (show 0 ≤ M by linarith)]
  have hLS := UstarTools.large_sieve_LS_twisted (2 ^ (2 * I)) (f0 β) (-τ) hQ (Icc 1 K) hMs
  have hP : ∀ r b : ℕ, Pn β (2 * I) (τ + (b : ℝ) / r) =
      ‖∑ u ∈ range (2 ^ (2 * I)), f0 β u * ee (-((u : ℝ) * -τ)) * ee ((b : ℝ) * u / r)‖ := by
    intro r b; unfold Pn; refine congrArg _ (sum_congr rfl (fun u _ => ?_))
    rw [mul_assoc, ← ee_add]; congr 2; ring
  have hsq : ∑ p ∈ S, Pn β (2 * I) (τ + (p.2 : ℝ) / p.1) ^ 2 ≤ 3 * ((2 : ℝ) ^ (2 * I)) ^ 2 := by
    rw [← sum_sigma' (Icc 1 K) (fun r => (range r).filter (fun b => Nat.Coprime b r))
      (fun r b => Pn β (2 * I) (τ + (b : ℝ) / r) ^ 2)]
    simp only [hP]
    refine hLS.trans ?_
    simp only [norm_f0, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    have e : (2 : ℝ) ^ I * 2 ^ I = 2 ^ (2 * I) := by rw [← pow_add]; ring_nf
    push_cast
    rw [show ((2 : ℝ) ^ I) ^ 2 = 2 ^ I * 2 ^ I by ring, e]
    nlinarith [show (0 : ℝ) ≤ 2 ^ (2 * I) by positivity]
  have h3 : Real.sqrt (3 * ((2 : ℝ) ^ (2 * I)) ^ 2) = Real.sqrt 3 * 2 ^ (2 * I) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  calc Real.sqrt (∑ p ∈ S, (1 / (p.1 : ℝ)) ^ 2) *
        Real.sqrt (∑ p ∈ S, Pn β (2 * I) (τ + (p.2 : ℝ) / p.1) ^ 2)
      ≤ Real.sqrt (1 + Real.log M) * Real.sqrt (3 * ((2 : ℝ) ^ (2 * I)) ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt hw) (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = _ := by rw [h3]; ring

/-- **The Farey-point bound in the proof of `lem:e34-typeI`**: for `1 ≤ M ≤ 2^I`, `2I ≤ ℓ` and every
real `τ`,
`Σ_{M/2<m≤M} (1/m) Σ_{j<m} P_ℓ(τ + j/m) ≤ (1 + log 2) √3 (1 + log M)^{1/2} 2^{ℓ - γ_β(ℓ-2I)}`.
In the paper's normalisation (`P_ℓ = 2^ℓ Φ_ℓ`) this is stronger than the paper's
`≤ 14.4 (⌈log₂M⌉ + 1) 2^{-γ_β(ℓ-λ)}` (`W_bound_paper`). -/
theorem W_bound (β : ℝ) {ℓ I : ℕ} (h2I : 2 * I ≤ ℓ) {M : ℝ} (hM : 1 ≤ M) (hMI : M ≤ 2 ^ I)
    (τ : ℝ) :
    ∑ m ∈ dyad M, (1 / (m : ℝ)) * ∑ j ∈ range m, Pn β ℓ (τ + (j : ℝ) / m) ≤
      (1 + Real.log 2) * Real.sqrt 3 * Real.sqrt (1 + Real.log M) *
        (2 : ℝ) ^ ((ℓ : ℝ) - gammaBeta β (ℓ - 2 * I : ℕ)) := by
  set K := ⌊M⌋₊
  set E : ℝ := (2 : ℝ) ^ (((ℓ - 2 * I : ℕ) : ℝ) - gammaBeta β (ℓ - 2 * I : ℕ)) with hE
  have hE0 : 0 ≤ E := by positivity
  set F : ℝ → ℝ := fun y => Pn β (2 * I) (τ + y) with hFdef
  set G : ℕ → ℝ := fun r => ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), F ((b : ℝ) / r)
    with hGdef
  have hG0 : ∀ r, 0 ≤ G r := fun r => sum_nonneg (fun _ _ => Pn_nonneg _ _ _)
  have hmK : ∀ m ∈ dyad M, 1 ≤ m ∧ m ≤ K := by
    intro m hm
    have h := (mem_dyad (by linarith) m).1 hm
    refine ⟨?_, Nat.le_floor h.2⟩
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  -- steps 1–2
  have hstep : ∀ m ∈ dyad M, (1 / (m : ℝ)) * ∑ j ∈ range m, Pn β ℓ (τ + (j : ℝ) / m) ≤
      E * ((1 / (m : ℝ)) * ∑ r ∈ Icc 1 K, if r ∣ m then G r else 0) := by
    intro m hm
    have h1 : ∑ j ∈ range m, Pn β ℓ (τ + (j : ℝ) / m) ≤ E * ∑ j ∈ range m, F ((j : ℝ) / m) := by
      rw [mul_sum]; exact sum_le_sum (fun j _ => Pn_split β h2I _)
    have h2 := farey_reduce F (fun y => Pn_nonneg _ _ _) (hmK m hm).1 (hmK m hm).2
    rw [sum_filter] at h2
    have hm0 : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
    calc (1 / (m : ℝ)) * ∑ j ∈ range m, Pn β ℓ (τ + (j : ℝ) / m)
        ≤ (1 / (m : ℝ)) * (E * ∑ j ∈ range m, F ((j : ℝ) / m)) :=
          mul_le_mul_of_nonneg_left h1 hm0
      _ ≤ (1 / (m : ℝ)) * (E * ∑ r ∈ Icc 1 K, if r ∣ m then G r else 0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hE0) hm0
      _ = _ := by ring
  refine (sum_le_sum hstep).trans ?_
  rw [← mul_sum]
  -- step 3: exchange
  have hswap : ∑ m ∈ dyad M, (1 / (m : ℝ)) * ∑ r ∈ Icc 1 K, (if r ∣ m then G r else 0) =
      ∑ r ∈ Icc 1 K, G r * ∑ m ∈ (dyad M).filter (r ∣ ·), 1 / (m : ℝ) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun r _ => ?_)
    rw [sum_filter]
    refine sum_congr rfl (fun m _ => ?_)
    split_ifs <;> ring
  rw [hswap]
  -- step 4
  have h4 : ∑ r ∈ Icc 1 K, G r * ∑ m ∈ (dyad M).filter (r ∣ ·), 1 / (m : ℝ) ≤
      (1 + Real.log 2) * ∑ r ∈ Icc 1 K, (1 / (r : ℝ)) * G r := by
    rw [mul_sum]
    refine sum_le_sum (fun r hr => ?_)
    rw [mem_Icc] at hr
    have := harm_multiples hM hr.1
    calc G r * ∑ m ∈ (dyad M).filter (r ∣ ·), 1 / (m : ℝ) ≤ G r * ((1 + Real.log 2) / r) :=
          mul_le_mul_of_nonneg_left this (hG0 r)
      _ = _ := by ring
  have h5 := farey_LS β hM hMI τ
  have hl2 : 0 ≤ 1 + Real.log 2 := by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith
  have hEI : E * (2 : ℝ) ^ (2 * I) = (2 : ℝ) ^ ((ℓ : ℝ) - gammaBeta β (ℓ - 2 * I : ℕ)) := by
    rw [hE, tp_nat_D5, ← Real.rpow_add (by norm_num)]
    congr 1; rw [Nat.cast_sub h2I]; push_cast; ring
  calc E * ∑ r ∈ Icc 1 K, G r * ∑ m ∈ (dyad M).filter (r ∣ ·), 1 / (m : ℝ)
      ≤ E * ((1 + Real.log 2) * (Real.sqrt 3 * (2 : ℝ) ^ (2 * I) * Real.sqrt (1 + Real.log M))) :=
        mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h5 hl2)) hE0
    _ = (1 + Real.log 2) * Real.sqrt 3 * Real.sqrt (1 + Real.log M) * (E * (2 : ℝ) ^ (2 * I)) := by
        ring
    _ = _ := by rw [hEI]

end P5

/-! ## Part 6. Lemma `lem:e34-typeI`: detection mod `m` and [MR10, Lemme 2] -/

section P6
open DigitSums.UstarBlock

theorem Pn_cont (β : ℝ) (n : ℕ) (c : ℝ) : Continuous (fun ξ : ℝ => Pn β n (c + ξ)) := by
  unfold Pn
  exact (continuous_multiset_sum _ (fun v _ => continuous_const.mul
    (cont_ee.comp (continuous_const.mul (continuous_const.add continuous_id))))).norm

theorem Kx_Pn_cont (β : ℝ) (n : ℕ) (c : ℝ) {X : ℝ} (hX : 0 < X) :
    Continuous (fun ξ : ℝ => Kx X ξ * Pn β n (c + ξ)) := (Kx_cont hX).mul (Pn_cont β n c)

theorem int_Kx_Pn_nonneg (β : ℝ) (n : ℕ) (c : ℝ) {X : ℝ} (hX : 0 < X) :
    0 ≤ ∫ ξ in (-1/2 : ℝ)..(1/2), Kx X ξ * Pn β n (c + ξ) :=
  intervalIntegral.integral_nonneg (by norm_num)
    (fun ξ _ => mul_nonneg (Kx_nonneg hX ξ) (Pn_nonneg _ _ _))

/-- Detection of a class mod `m`: `1_{m ∣ k} = (1/m) Σ_{j<m} e(kj/m)`. -/
theorem detect_mod {m : ℕ} (hm : 1 ≤ m) (k : ℤ) :
    (if (m : ℤ) ∣ k then (1 : ℂ) else 0) =
      (1 / (m : ℂ)) * ∑ j ∈ range m, ee ((k : ℝ) * j / m) := by
  have h := UstarTypeIIa.sum_ee_orth hm (-k)
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have e : ∑ j ∈ range m, ee ((k : ℝ) * j / m) =
      ∑ u ∈ range m, ee (((-k : ℤ) : ℝ) * (-(u : ℝ) * (m : ℝ)⁻¹)) := by
    refine sum_congr rfl (fun u _ => ?_); congr 1; push_cast; ring
  rw [e, h]
  by_cases hd : (m : ℤ) ∣ k
  · simp only [hd, dvd_neg, ite_true]; field_simp
  · simp [hd]

/-- **The class sum** in the proof of `lem:e34-typeI`: for integers `-1 ≤ V₁`, `V₂ ≤ 2^ℓ - 1`,
`m ≥ 1`, any integer `a` and real `τ`,
`|Σ_{V₁<v≤V₂, v ≡ -a (m)} f₀(v) e(τv)| ≤ (1/m) Σ_{j<m} ∫_{-1/2}^{1/2} min(2^ℓ, |sin πξ|⁻¹) P_ℓ(τ + j/m + ξ) dξ`.
Detection by additive characters and [MR10, Lemme 2] (`UstarBlock.lemma2`). -/
theorem class_bound (β τ : ℝ) {ℓ m : ℕ} (hm : 1 ≤ m) (a : ℤ) {V1 V2 : ℤ} (h1 : -1 ≤ V1)
    (h2 : V2 ≤ 2 ^ ℓ - 1) :
    ‖∑ v ∈ Ioc V1 V2, (if (m : ℤ) ∣ v + a then (1 : ℂ) else 0) * (f0 β v.toNat * ee (τ * v))‖ ≤
      (1 / (m : ℝ)) * ∑ j ∈ range m,
        ∫ ξ in (-1/2 : ℝ)..(1/2), Kx ((2 : ℝ) ^ ℓ) ξ * Pn β ℓ (τ + (j : ℝ) / m + ξ) := by
  have hX : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hR0 : 0 ≤ (1 / (m : ℝ)) * ∑ j ∈ range m,
      ∫ ξ in (-1/2 : ℝ)..(1/2), Kx ((2 : ℝ) ^ ℓ) ξ * Pn β ℓ (τ + (j : ℝ) / m + ξ) :=
    mul_nonneg (by positivity) (sum_nonneg (fun j _ => int_Kx_Pn_nonneg β ℓ _ hX))
  rcases le_or_gt V2 V1 with hle | hlt
  · rw [Ioc_eq_empty (not_lt.2 hle), sum_empty, norm_zero]; exact hR0
  set F : ℤ → ℂ := fun v => f0 β v.toNat * ee (τ * v) with hF
  -- detection
  have hdet : ∑ v ∈ Ioc V1 V2, (if (m : ℤ) ∣ v + a then (1 : ℂ) else 0) * F v =
      (1 / (m : ℂ)) * ∑ j ∈ range m, ee ((a : ℝ) * j / m) *
        ∑ v ∈ Ioc V1 V2, F v * ee ((v : ℝ) * j / m) := by
    simp_rw [detect_mod hm, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl (fun j _ => sum_congr rfl (fun v _ => ?_))
    have : ee (((v + a : ℤ) : ℝ) * j / m) = ee ((a : ℝ) * j / m) * ee ((v : ℝ) * j / m) := by
      rw [← ee_add]; congr 1; push_cast; ring
    rw [this]; ring
  rw [hdet]
  -- each `j`
  have hj : ∀ j ∈ range m, ‖∑ v ∈ Ioc V1 V2, F v * ee ((v : ℝ) * j / m)‖ ≤
      ∫ ξ in (-1/2 : ℝ)..(1/2), Kx ((2 : ℝ) ^ ℓ) ξ * Pn β ℓ (τ + (j : ℝ) / m + ξ) := by
    intro j _
    have hL := lemma2 (fun v => F v * ee ((v : ℝ) * j / m)) h1 hlt h2
    refine hL.trans ?_
    have hfull : ∀ ξ : ℝ, ‖∑ v ∈ Ioc (-1 : ℤ) (2 ^ ℓ - 1), F v * ee ((v : ℝ) * j / m) *
        ee ((v : ℝ) * ξ)‖ = Pn β ℓ (τ + (j : ℝ) / m + ξ) := by
      intro ξ
      have hI : Ioc (-1 : ℤ) (2 ^ ℓ - 1) = Ico (0 : ℤ) (0 + ((2 ^ ℓ : ℕ) : ℤ)) := by
        ext z; simp only [mem_Ioc, mem_Ico]; push_cast; omega
      rw [hI, UstarTypeIIa.sum_Ico_int_eq_range]
      unfold Pn
      refine congrArg _ (sum_congr rfl (fun i _ => ?_))
      simp only [hF, zero_add, Int.toNat_natCast]
      rw [mul_assoc, mul_assoc, ← ee_add, ← ee_add]
      congr 2; push_cast; ring
    simp_rw [hfull]
    have hd : (0 : ℝ) < ((V2 - V1 : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) < V2 - V1 by omega)
    have hd2 : ((V2 - V1 : ℤ) : ℝ) ≤ 2 ^ ℓ := by
      have : V2 - V1 ≤ (2 : ℤ) ^ ℓ := by omega
      exact_mod_cast this
    have hc := Pn_cont β ℓ (τ + (j : ℝ) / m)
    refine intervalIntegral.integral_mono_on (by norm_num)
      (((Kx_cont hd).mul hc).intervalIntegrable _ _)
      (((Kx_cont hX).mul hc).intervalIntegrable _ _) (fun ξ _ => ?_)
    exact mul_le_mul_of_nonneg_right (Kx_mono hd hd2 ξ) (Pn_nonneg _ _ _)
  rw [norm_mul]
  have hmn : ‖(1 / (m : ℂ))‖ = 1 / (m : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [hmn]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans (sum_le_sum (fun j hjm => ?_))
  rw [norm_mul, norm_ee, one_mul]
  exact hj j hjm

theorem div_eq_iff_two_pow {X t ℓ : ℕ} : X / 2 ^ ℓ = t ↔ t * 2 ^ ℓ ≤ X ∧ X < t * 2 ^ ℓ + 2 ^ ℓ := by
  have hP : 0 < 2 ^ ℓ := by positivity
  constructor
  · rintro rfl
    exact ⟨Nat.div_mul_le_self _ _, by
      have := Nat.lt_div_mul_add (a := X) hP; linarith⟩
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hP]; rw [Nat.succ_mul]; exact h2
    · exact (Nat.le_div_iff_mul_le hP).2 h1

/-- **The fibre identity** in the proof of `lem:e34-typeI`: for fixed `m ≥ 1` and `t`, the `n` with
`T(mn) = t` give `Σ g(mn) = c(t) e(ϑt2^ℓ) Σ_{V₁<v≤V₂, v ≡ -t2^ℓ (m)} f₀(v) e(ϑv)` with
`V₁ = max(mN₁ - t2^ℓ, -1)`, `V₂ = min(mN₂ - t2^ℓ, 2^ℓ - 1)`. -/
theorem fibre_eq (c : ℕ → ℂ) (β ϑ : ℝ) (ℓ : ℕ) {m : ℕ} (hm : 1 ≤ m) (N1 N2 t : ℕ) :
    ∑ n ∈ (Ioc N1 N2).filter (fun n => m * n / 2 ^ ℓ = t),
        fc c β ℓ (m * n) * ee (ϑ * ((m * n : ℕ) : ℝ)) =
      c t * ee (ϑ * ((t * 2 ^ ℓ : ℕ) : ℝ)) *
        ∑ v ∈ Ioc (max ((m * N1 : ℕ) - ((t * 2 ^ ℓ : ℕ) : ℤ)) (-1))
            (min ((m * N2 : ℕ) - ((t * 2 ^ ℓ : ℕ) : ℤ)) (2 ^ ℓ - 1)),
          (if (m : ℤ) ∣ v + ((t * 2 ^ ℓ : ℕ) : ℤ) then (1 : ℂ) else 0) *
            (f0 β v.toNat * ee (ϑ * v)) := by
  set T : ℕ := t * 2 ^ ℓ with hT
  have hP : 0 < 2 ^ ℓ := by positivity
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [← sum_filter, mul_sum]
  refine sum_nbij' (fun n => ((m * n : ℕ) : ℤ) - T) (fun v => ((v + T) / m).toNat) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [mem_filter, mem_Ioc, div_eq_iff_two_pow] at hn
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hn
    have e1 : m * N1 < m * n := Nat.mul_lt_mul_of_pos_left h1 hm
    have e2 : m * n ≤ m * N2 := Nat.mul_le_mul_left _ h2
    simp only [mem_filter, mem_Ioc, max_lt_iff, le_min_iff]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · have : ((m * N1 : ℕ) : ℤ) < ((m * n : ℕ) : ℤ) := by exact_mod_cast e1
      omega
    · have : ((T : ℕ) : ℤ) ≤ ((m * n : ℕ) : ℤ) := by exact_mod_cast h3
      omega
    · have : ((m * n : ℕ) : ℤ) ≤ ((m * N2 : ℕ) : ℤ) := by exact_mod_cast e2
      omega
    · have : ((m * n : ℕ) : ℤ) < (T : ℤ) + 2 ^ ℓ := by exact_mod_cast h4
      omega
    · simp only [sub_add_cancel]; push_cast; exact Dvd.intro _ rfl
  · intro v hv
    simp only [mem_filter, mem_Ioc, max_lt_iff, le_min_iff] at hv
    obtain ⟨⟨⟨h1, h1'⟩, h2, h2'⟩, ⟨q, hq⟩⟩ := hv
    have hq0 : 0 ≤ q := by
      by_contra hneg; push Not at hneg
      have : (m : ℤ) * q < 0 := mul_neg_of_pos_of_neg hmz hneg
      have : (0 : ℤ) ≤ (T : ℤ) := by positivity
      omega
    have hdiv : (v + T) / m = q := by rw [hq]; exact Int.mul_ediv_cancel_left _ hmz.ne'
    rw [hdiv]
    have hmn : ((m * q.toNat : ℕ) : ℤ) = v + T := by
      push_cast; rw [Int.toNat_of_nonneg hq0, hq]
    rw [mem_filter, mem_Ioc, div_eq_iff_two_pow]
    have a1 : ((m * N1 : ℕ) : ℤ) < ((m * q.toNat : ℕ) : ℤ) := by rw [hmn]; omega
    have a2 : ((m * q.toNat : ℕ) : ℤ) ≤ ((m * N2 : ℕ) : ℤ) := by rw [hmn]; omega
    have a3 : ((T : ℕ) : ℤ) ≤ ((m * q.toNat : ℕ) : ℤ) := by rw [hmn]; omega
    have a4 : ((m * q.toNat : ℕ) : ℤ) < ((T + 2 ^ ℓ : ℕ) : ℤ) := by rw [hmn]; push_cast; omega
    have b1 : m * N1 < m * q.toNat := by exact_mod_cast a1
    have b2 : m * q.toNat ≤ m * N2 := by exact_mod_cast a2
    refine ⟨⟨lt_of_mul_lt_mul_left' b1, le_of_mul_le_mul_left b2 hm⟩, ?_, ?_⟩
    · exact_mod_cast a3
    · exact_mod_cast a4
  · intro n _
    simp only [sub_add_cancel]
    push_cast
    rw [Int.mul_ediv_cancel_left _ hmz.ne', Int.toNat_natCast]
  · intro v hv
    simp only [mem_filter, mem_Ioc, max_lt_iff, le_min_iff] at hv
    obtain ⟨⟨⟨h1, h1'⟩, h2, h2'⟩, ⟨q, hq⟩⟩ := hv
    have hq0 : 0 ≤ q := by
      by_contra hneg; push Not at hneg
      have : (m : ℤ) * q < 0 := mul_neg_of_pos_of_neg hmz hneg
      have : (0 : ℤ) ≤ (T : ℤ) := by positivity
      omega
    have hdiv : (v + T) / m = q := by rw [hq]; exact Int.mul_ediv_cancel_left _ hmz.ne'
    show ((m * ((v + T) / m).toNat : ℕ) : ℤ) - T = v
    rw [hdiv]; push_cast; rw [Int.toNat_of_nonneg hq0, ← hq]; ring
  · intro n hn
    rw [mem_filter, div_eq_iff_two_pow] at hn
    obtain ⟨-, h3, h4⟩ := hn
    have hdiv : m * n / 2 ^ ℓ = t := div_eq_iff_two_pow.2 ⟨h3, h4⟩
    have hmod : m * n % 2 ^ ℓ = m * n - T := by
      have := Nat.div_add_mod (m * n) (2 ^ ℓ)
      rw [hdiv] at this; simp only [hT]; rw [mul_comm] at this; omega
    have htn : (((m * n : ℕ) : ℤ) - T).toNat = m * n - T := by omega
    unfold fc
    rw [hdiv, hmod, htn]
    have hc : ee (ϑ * ((m * n : ℕ) : ℝ)) = ee (ϑ * ((T : ℕ) : ℝ)) *
        ee (ϑ * ((((m * n : ℕ) : ℤ) - T : ℤ) : ℝ)) := by
      rw [← ee_add]; congr 1; push_cast; ring
    rw [hc]; ring

/-- The sum over one `m` in the proof of `lem:e34-typeI`: split by `t = T(mn) ≤ 2^{L-ℓ}`, then
`fibre_eq` and `class_bound`. -/
theorem m_bound {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ ≤ 1) (β ϑ : ℝ) {ℓ L : ℕ} (hℓL : ℓ ≤ L) {m : ℕ}
    (hm : 1 ≤ m) (N1 N2 : ℕ) (hN2 : m * N2 ≤ 2 ^ L) :
    ‖∑ n ∈ Ioc N1 N2, fc c β ℓ (m * n) * ee (ϑ * ((m * n : ℕ) : ℝ))‖ ≤
      ((2 : ℝ) ^ (L - ℓ) + 1) * ((1 / (m : ℝ)) * ∑ j ∈ range m,
        ∫ ξ in (-1/2 : ℝ)..(1/2), Kx ((2 : ℝ) ^ ℓ) ξ * Pn β ℓ (ϑ + (j : ℝ) / m + ξ)) := by
  set B := (1 / (m : ℝ)) * ∑ j ∈ range m,
    ∫ ξ in (-1/2 : ℝ)..(1/2), Kx ((2 : ℝ) ^ ℓ) ξ * Pn β ℓ (ϑ + (j : ℝ) / m + ξ)
  have hmaps : ∀ n ∈ Ioc N1 N2, m * n / 2 ^ ℓ ∈ range (2 ^ (L - ℓ) + 1) := by
    intro n hn
    rw [mem_Ioc] at hn
    rw [mem_range, Nat.lt_succ_iff]
    calc m * n / 2 ^ ℓ ≤ 2 ^ L / 2 ^ ℓ :=
          Nat.div_le_div_right ((Nat.mul_le_mul_left _ hn.2).trans hN2)
      _ = 2 ^ (L - ℓ) := Nat.pow_div hℓL (by norm_num)
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine (norm_sum_le _ _).trans ?_
  have hfib : ∀ t ∈ range (2 ^ (L - ℓ) + 1),
      ‖∑ n ∈ (Ioc N1 N2).filter (fun n => m * n / 2 ^ ℓ = t),
        fc c β ℓ (m * n) * ee (ϑ * ((m * n : ℕ) : ℝ))‖ ≤ B := by
    intro t _
    rw [fibre_eq c β ϑ ℓ hm N1 N2 t, norm_mul]
    have h1 : ‖c t * ee (ϑ * ((t * 2 ^ ℓ : ℕ) : ℝ))‖ ≤ 1 := by
      rw [norm_mul, norm_ee, mul_one]; exact hc t
    have h2 := class_bound β ϑ (ℓ := ℓ) hm ((t * 2 ^ ℓ : ℕ) : ℤ)
      (le_max_right (((m * N1 : ℕ) : ℤ) - ((t * 2 ^ ℓ : ℕ) : ℤ)) (-1))
      (min_le_right (((m * N2 : ℕ) : ℤ) - ((t * 2 ^ ℓ : ℕ) : ℤ)) (2 ^ ℓ - 1))
    calc _ ≤ 1 * B := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = B := one_mul _
  refine (sum_le_sum hfib).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- **Lemma `lem:e34-typeI`, analytic form**: for `L ≥ ℓ`, `x = 2^L`, real `1 ≤ M ≤ 2^I` with
`2I ≤ ℓ`, `|c| ≤ 1`, and any `t_m ≤ x/m`,
`Σ_{M/2<m≤M} |Σ_{t_m<n≤x/m} g(mn)| ≤ (2^{L-ℓ}+1) (2/π)(1 + log 2^{ℓ+1})
   (1 + log 2) √3 (1 + log M)^{1/2} 2^{ℓ - γ_β(ℓ-2I)}`, `g(n) = f(n) e(ϑn)`. -/
theorem typeI_core {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ ≤ 1) (β ϑ : ℝ) {ℓ L I : ℕ} (hℓL : ℓ ≤ L)
    (h2I : 2 * I ≤ ℓ) {M : ℝ} (hM : 1 ≤ M) (hMI : M ≤ 2 ^ I) (t : ℕ → ℝ) :
    ∑ m ∈ dyad M, ‖∑ n ∈ Ioc ⌊t m⌋₊ ⌊(2 : ℝ) ^ L / m⌋₊,
        fc c β ℓ (m * n) * ee (ϑ * ((m * n : ℕ) : ℝ))‖ ≤
      ((2 : ℝ) ^ (L - ℓ) + 1) * (2 / π * (1 + Real.log (2 * 2 ^ ℓ))) *
        ((1 + Real.log 2) * Real.sqrt 3 * Real.sqrt (1 + Real.log M) *
          (2 : ℝ) ^ ((ℓ : ℝ) - gammaBeta β (ℓ - 2 * I : ℕ))) := by
  set X : ℝ := (2 : ℝ) ^ ℓ with hXdef
  have hX : 0 < X := by positivity
  have hpi := Real.pi_gt_three
  set Wmax := (1 + Real.log 2) * Real.sqrt 3 * Real.sqrt (1 + Real.log M) *
    (2 : ℝ) ^ ((ℓ : ℝ) - gammaBeta β (ℓ - 2 * I : ℕ)) with hWmax
  have hpos : ∀ m ∈ dyad M, 1 ≤ m := by
    intro m hm
    have := (mem_dyad (by linarith) m).1 hm
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  -- each `m`
  have hm_le : ∀ m ∈ dyad M, ‖∑ n ∈ Ioc ⌊t m⌋₊ ⌊(2 : ℝ) ^ L / m⌋₊,
      fc c β ℓ (m * n) * ee (ϑ * ((m * n : ℕ) : ℝ))‖ ≤
      ((2 : ℝ) ^ (L - ℓ) + 1) * ((1 / (m : ℝ)) * ∑ j ∈ range m,
        ∫ ξ in (-1/2 : ℝ)..(1/2), Kx X ξ * Pn β ℓ (ϑ + (j : ℝ) / m + ξ)) := by
    intro m hm
    have hm1 := hpos m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    apply m_bound hc β ϑ hℓL hm1
    have h1 : (m : ℝ) * ⌊(2 : ℝ) ^ L / m⌋₊ ≤ 2 ^ L := by
      have := Nat.floor_le (show (0 : ℝ) ≤ 2 ^ L / m by positivity)
      calc (m : ℝ) * ⌊(2 : ℝ) ^ L / m⌋₊ ≤ m * (2 ^ L / m) := mul_le_mul_of_nonneg_left this hm0.le
        _ = 2 ^ L := by field_simp
    exact_mod_cast h1
  refine (sum_le_sum hm_le).trans ?_
  rw [← mul_sum]
  -- exchange the sums and the integral
  have hint : ∀ m ∈ dyad M, ∀ j ∈ range m, IntervalIntegrable
      (fun ξ => (1 / (m : ℝ)) * (Kx X ξ * Pn β ℓ (ϑ + (j : ℝ) / m + ξ)))
      MeasureTheory.volume (-1/2 : ℝ) (1/2) :=
    fun m _ j _ => (continuous_const.mul (Kx_Pn_cont β ℓ (ϑ + (j : ℝ) / m) hX)).intervalIntegrable _ _
  have hex : ∑ m ∈ dyad M, (1 / (m : ℝ)) * ∑ j ∈ range m,
      ∫ ξ in (-1/2 : ℝ)..(1/2), Kx X ξ * Pn β ℓ (ϑ + (j : ℝ) / m + ξ) =
      ∫ ξ in (-1/2 : ℝ)..(1/2), ∑ m ∈ dyad M, ∑ j ∈ range m,
        (1 / (m : ℝ)) * (Kx X ξ * Pn β ℓ (ϑ + (j : ℝ) / m + ξ)) := by
    rw [intervalIntegral.integral_finsetSum (fun m hm => by
      have := IntervalIntegrable.sum _ (fun j hj => hint m hm j hj)
      simpa only [Finset.sum_fn] using this)]
    refine sum_congr rfl (fun m hm => ?_)
    rw [intervalIntegral.integral_finsetSum (fun j hj => hint m hm j hj), mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [intervalIntegral.integral_const_mul]
  rw [hex]
  have hpt : ∀ ξ : ℝ, ∑ m ∈ dyad M, ∑ j ∈ range m,
      (1 / (m : ℝ)) * (Kx X ξ * Pn β ℓ (ϑ + (j : ℝ) / m + ξ)) ≤ Kx X ξ * Wmax := by
    intro ξ
    have hW := W_bound β h2I hM hMI (ϑ + ξ)
    have e : ∑ m ∈ dyad M, ∑ j ∈ range m,
        (1 / (m : ℝ)) * (Kx X ξ * Pn β ℓ (ϑ + (j : ℝ) / m + ξ)) =
        Kx X ξ * ∑ m ∈ dyad M, (1 / (m : ℝ)) * ∑ j ∈ range m, Pn β ℓ (ϑ + ξ + (j : ℝ) / m) := by
      rw [mul_sum]; refine sum_congr rfl (fun m _ => ?_)
      rw [mul_sum, mul_sum]; refine sum_congr rfl (fun j _ => ?_)
      rw [show ϑ + (j : ℝ) / m + ξ = ϑ + ξ + (j : ℝ) / m by ring]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hW (Kx_nonneg hX ξ)
  have hcontL : Continuous (fun ξ => ∑ m ∈ dyad M, ∑ j ∈ range m,
      (1 / (m : ℝ)) * (Kx X ξ * Pn β ℓ (ϑ + (j : ℝ) / m + ξ))) :=
    continuous_finsetSum _ (fun m _ => continuous_finsetSum _ (fun j _ =>
      continuous_const.mul (Kx_Pn_cont β ℓ _ hX)))
  have hmono : ∫ ξ in (-1/2 : ℝ)..(1/2), ∑ m ∈ dyad M, ∑ j ∈ range m,
      (1 / (m : ℝ)) * (Kx X ξ * Pn β ℓ (ϑ + (j : ℝ) / m + ξ)) ≤
      ∫ ξ in (-1/2 : ℝ)..(1/2), Kx X ξ * Wmax :=
    intervalIntegral.integral_mono_on (by norm_num) (hcontL.intervalIntegrable _ _)
      (((Kx_cont hX).mul continuous_const).intervalIntegrable _ _) (fun ξ _ => hpt ξ)
  have hKint : ∫ ξ in (-1/2 : ℝ)..(1/2), Kx X ξ * Wmax ≤
      2 / π * (1 + Real.log (2 * X)) * Wmax := by
    rw [intervalIntegral.integral_mul_const]
    have hW0 : 0 ≤ Wmax := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      positivity
    have h2pi : 2 / π ≤ X := by
      have : (1 : ℝ) ≤ X := one_le_pow₀ (by norm_num)
      have : 2 / π < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    exact mul_le_mul_of_nonneg_right (integral_Kx_le h2pi) hW0
  have hA : (0 : ℝ) ≤ (2 : ℝ) ^ (L - ℓ) + 1 := by positivity
  calc ((2 : ℝ) ^ (L - ℓ) + 1) * ∫ ξ in (-1/2 : ℝ)..(1/2), ∑ m ∈ dyad M, ∑ j ∈ range m,
        (1 / (m : ℝ)) * (Kx X ξ * Pn β ℓ (ϑ + (j : ℝ) / m + ξ))
      ≤ ((2 : ℝ) ^ (L - ℓ) + 1) * (2 / π * (1 + Real.log (2 * X)) * Wmax) :=
        mul_le_mul_of_nonneg_left (hmono.trans hKint) hA
    _ = _ := by ring

end P6

/-! ## Part 7. Lemma `lem:e34-typeI` as printed -/

section P7

theorem log_two_lt' : Real.log 2 < 0.6932 := by have := Real.log_two_lt_d9; linarith
theorem log_two_gt' : 0.6931 < Real.log 2 := by have := Real.log_two_gt_d9; linarith

theorem sqrt_three_le : Real.sqrt 3 ≤ 1.7321 := by
  rw [Real.sqrt_le_iff]; constructor <;> norm_num

/-- `M ≤ 2^{⌈log₂ M⌉}`. -/
theorem le_two_pow_ceil_logb {M : ℝ} (hM : 0 < M) : M ≤ 2 ^ ⌈Real.logb 2 M⌉₊ := by
  calc M = (2 : ℝ) ^ (Real.logb 2 M) := (Real.rpow_logb (by norm_num) (by norm_num) hM).symm
    _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 M⌉₊ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    _ = 2 ^ ⌈Real.logb 2 M⌉₊ := Real.rpow_natCast _ _

/-- **Lemma `lem:e34-typeI`** (D5 §14.3, label `lem:e34-typeI`): for `L ≥ 100`, `x = 2^L`,
`1 ≤ M ≤ x^{0.3}`, `λ = 2⌈log₂M⌉ ≤ ℓ ≤ L`, a coefficient function `c` (`|c| ≤ 1`; the paper assumes
`|c| = 1` here), real `β, ϑ`, `g(n) = f(n) e(ϑn)` and every choice of `t_m` (the paper's `max_y`
over `y ∈ [x/(2m), x/m]`; any real `t_m` is allowed here):
`Σ_{M/2<m≤M} |Σ_{t_m<n≤x/m} g(mn)| ≤ 5 L² 2^{L - γ_β(ℓ-λ)}`.
Lean-checked. The proof follows the paper (fibres of `T`, detection mod `m`, [MR10, Lemme 2] =
`UstarBlock.lemma2`, `Φ_ℓ = Φ_λ Φ_{ℓ-λ}(2^λ·)`, reduction to Farey fractions) except at the last
step, where the spacing inequality for `G, G'` is replaced by Cauchy–Schwarz and the large sieve
(`UstarTools.large_sieve_LS_twisted`); this gives the paper's intermediate bound with `14.4` replaced
by the smaller `(1 + log 2)√3 (1 + log M)^{1/2}/(⌈log₂M⌉+1)` (`W_bound`). -/
theorem lem_e34_typeI {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ ≤ 1) (β ϑ : ℝ) {L ℓ : ℕ} (hL : 100 ≤ L)
    (hℓL : ℓ ≤ L) {M : ℝ} (hM : 1 ≤ M) (hMx : M ≤ ((2 : ℝ) ^ L) ^ (0.3 : ℝ))
    (hlam : 2 * ⌈Real.logb 2 M⌉₊ ≤ ℓ) (t : ℕ → ℝ) :
    ∑ m ∈ dyad M, ‖∑ n ∈ Ioc ⌊t m⌋₊ ⌊(2 : ℝ) ^ L / m⌋₊,
        fc c β ℓ (m * n) * ee (ϑ * ((m * n : ℕ) : ℝ))‖ ≤
      5 * (L : ℝ) ^ 2 * (2 : ℝ) ^ ((L : ℝ) - gammaBeta β (ℓ - 2 * ⌈Real.logb 2 M⌉₊ : ℕ)) := by
  set I := ⌈Real.logb 2 M⌉₊
  have h := typeI_core hc β ϑ hℓL hlam hM (le_two_pow_ceil_logb (by linarith)) t
  refine h.trans ?_
  set G := gammaBeta β (ℓ - 2 * I : ℕ)
  have hLr : (100 : ℝ) ≤ L := by exact_mod_cast hL
  have hpi := Real.pi_gt_d2
  have hl2 := log_two_lt'
  have hl2' := log_two_gt'
  -- the factors
  have f1 : ((2 : ℝ) ^ (L - ℓ) + 1) * (2 : ℝ) ^ (ℓ : ℝ) ≤ 2 * 2 ^ (L : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast, add_mul, ← pow_add, Nat.sub_add_cancel hℓL, one_mul]
    have : (2 : ℝ) ^ ℓ ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hℓL
    linarith
  have f2 : 2 / π * (1 + Real.log (2 * 2 ^ ℓ)) ≤ L / 2 := by
    rw [show (2 : ℝ) * 2 ^ ℓ = 2 ^ (ℓ + 1) by ring, Real.log_pow]
    have hℓr : (ℓ : ℝ) ≤ L := by exact_mod_cast hℓL
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  have f3 : (1 + Real.log 2) * Real.sqrt 3 ≤ 3 := by
    have := sqrt_three_le
    have : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
    nlinarith
  have f4 : Real.sqrt (1 + Real.log M) ≤ L := by
    have hlogM : Real.log M ≤ 0.3 * L * Real.log 2 := by
      have := Real.log_le_log (by linarith) hMx
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        Real.log_rpow (by norm_num)] at this
      linarith
    have h1 : 1 + Real.log M ≤ (L : ℝ) ^ 2 := by nlinarith
    calc Real.sqrt (1 + Real.log M) ≤ Real.sqrt ((L : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = L := Real.sqrt_sq (by positivity)
  have hsplit : (2 : ℝ) ^ ((ℓ : ℝ) - G) = (2 : ℝ) ^ (ℓ : ℝ) * (2 : ℝ) ^ (-G) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]
  have hsplit' : (2 : ℝ) ^ ((L : ℝ) - G) = (2 : ℝ) ^ (L : ℝ) * (2 : ℝ) ^ (-G) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]
  rw [hsplit, hsplit']
  have hD : 0 < (2 : ℝ) ^ (-G) := by positivity
  have hA : 0 ≤ (2 : ℝ) ^ (L - ℓ) + 1 := by positivity
  have hB : 0 ≤ 2 / π * (1 + Real.log (2 * 2 ^ ℓ)) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * 2 ^ ℓ by
      have : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num); linarith)
    positivity
  have hC : 0 ≤ (1 + Real.log 2) * Real.sqrt 3 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); positivity
  have hE : 0 ≤ Real.sqrt (1 + Real.log M) := Real.sqrt_nonneg _
  calc ((2 : ℝ) ^ (L - ℓ) + 1) * (2 / π * (1 + Real.log (2 * 2 ^ ℓ))) *
        ((1 + Real.log 2) * Real.sqrt 3 * Real.sqrt (1 + Real.log M) *
          ((2 : ℝ) ^ (ℓ : ℝ) * (2 : ℝ) ^ (-G)))
      = (((2 : ℝ) ^ (L - ℓ) + 1) * (2 : ℝ) ^ (ℓ : ℝ)) * (2 / π * (1 + Real.log (2 * 2 ^ ℓ))) *
          ((1 + Real.log 2) * Real.sqrt 3) * Real.sqrt (1 + Real.log M) * (2 : ℝ) ^ (-G) := by ring
    _ ≤ (2 * 2 ^ (L : ℝ)) * (L / 2) * 3 * L * (2 : ℝ) ^ (-G) := by
        gcongr
    _ = 3 * (L : ℝ) ^ 2 * ((2 : ℝ) ^ (L : ℝ) * (2 : ℝ) ^ (-G)) := by ring
    _ ≤ 5 * (L : ℝ) ^ 2 * ((2 : ℝ) ^ (L : ℝ) * (2 : ℝ) ^ (-G)) := by
        gcongr; norm_num

end P7

/-! ## Part 8. Theorem `thm:e34-A` -/

section P8
open DigitSums.UstarTypeII DigitSums.UstarBlock

/-- Every point of the closed unit disc is the mean of two points of the unit circle. -/
theorem unit_avg {z : ℂ} (hz : ‖z‖ ≤ 1) : ∃ u w : ℂ, ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ z = (u + w) / 2 := by
  by_cases h0 : z = 0
  · exact ⟨1, -1, by simp, by simp, by rw [h0]; ring⟩
  set r := ‖z‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 h0
  set e : ℂ := z / (r : ℂ) with he
  have hne : ‖e‖ = 1 := by
    rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, div_self hr0.ne']
  set t := Real.sqrt (1 - r ^ 2) with ht
  have ht2 : t ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg z])
  have hn : ∀ σ : ℝ, σ ^ 2 = t ^ 2 → ‖(r : ℂ) + σ * Complex.I‖ = 1 := by
    intro σ hσ
    have h2 : ‖(r : ℂ) + σ * Complex.I‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_add_mul_I, hσ, ht2]; ring
    have h0' := norm_nonneg ((r : ℂ) + σ * Complex.I)
    nlinarith
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  refine ⟨e * ((r : ℂ) + t * Complex.I), e * ((r : ℂ) + ((-t : ℝ) : ℂ) * Complex.I), ?_, ?_, ?_⟩
  · rw [norm_mul, hne, hn t rfl, one_mul]
  · rw [norm_mul, hne, hn (-t) (by ring), one_mul]
  · rw [he]; push_cast; field_simp; ring

theorem rpow_three_quarters_le {L : ℝ} (hL : 81 ≤ L) :
    (L + 5) ^ (3 / 4 : ℝ) ≤ 2 * (L / 3) := by
  have hL0 : 0 ≤ L := by linarith
  have h1 : (L + 5) ^ (3 / 4 : ℝ) ≤ (2 * L) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have h2 : (2 * L) ^ (3 / 4 : ℝ) = (2 : ℝ) ^ (3 / 4 : ℝ) * L ^ (3 / 4 : ℝ) :=
    Real.mul_rpow (by norm_num) hL0
  have h3 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h4 : 3 ≤ L ^ (1 / 4 : ℝ) := by
    have : (3 : ℝ) = (81 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (81 : ℝ) = 3 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [this]; exact Real.rpow_le_rpow (by norm_num) hL (by norm_num)
  have h5 : L ^ (3 / 4 : ℝ) * L ^ (1 / 4 : ℝ) = L := by
    rw [← Real.rpow_add' hL0 (by norm_num)]; norm_num
  have h6 : L ^ (3 / 4 : ℝ) ≤ L / 3 := by
    have : 0 ≤ L ^ (3 / 4 : ℝ) := by positivity
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  have : 0 ≤ L ^ (3 / 4 : ℝ) := by positivity
  calc (L + 5) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) * L ^ (3 / 4 : ℝ) := h1.trans (le_of_eq h2)
    _ ≤ 2 * (L / 3) := mul_le_mul h3 h6 this (by norm_num)

/-- `thm:e34-A` for `|c| = 1`, with the sum written through `f = c(T(·)) f₀(v(·))`. -/
theorem e34A_unit {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ = 1) (β ϑ : ℝ) {L ℓ : ℕ} (hL : 100 ≤ L)
    (hℓ1 : 19 / 30 * (L : ℝ) + 5 ≤ ℓ) (hℓ2 : ℓ ≤ L) :
    ‖∑ n ∈ dyad ((2 : ℝ) ^ L), (ArithmeticFunction.vonMangoldt n : ℂ) *
        (fc c β ℓ n * ee (ϑ * n))‖ ≤
      1000 * (L : ℝ) ^ 4 *
        (2 : ℝ) ^ ((L : ℝ) - gammaBeta β (2 * ((L / 60 : ℕ) : ℝ)) / 20) := by
  set x : ℝ := (2 : ℝ) ^ L with hx
  set g : ℕ → ℂ := fun k => fc c β ℓ k * ee (ϑ * k) with hg
  set G0 := gammaBeta β (2 * ((L / 60 : ℕ) : ℝ)) with hG0
  have hLr : (100 : ℝ) ≤ L := by exact_mod_cast hL
  have hℓr : (ℓ : ℝ) ≤ L := by exact_mod_cast hℓ2
  have hG0nn : 0 ≤ G0 := by
    rw [hG0]; unfold gammaBeta
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity
  have hlogb : Real.logb 2 x = L := by
    rw [hx, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hlogx : Real.log x = L * Real.log 2 := by rw [hx, Real.log_pow]
  have hlog2x : Real.log (2 * x) = (L + 1) * Real.log 2 := by
    rw [hx, show (2 : ℝ) * 2 ^ L = 2 ^ (L + 1) by ring, Real.log_pow]; push_cast; ring
  have hx1 : (1 : ℝ) ≤ x := one_le_pow₀ (by norm_num)
  -- type I
  set UI : ℝ := 5 * (L : ℝ) ^ 2 * (2 : ℝ) ^ ((L : ℝ) - G0) with hUI
  have hUI0 : 0 ≤ UI := by positivity
  have hT1 : HypT1 g x UI := by
    intro M hM1 hM2 t _
    have hlM : Real.logb 2 M ≤ 0.3 * L := by
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hM2
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        Real.logb_rpow (by norm_num) (by norm_num)] at h
      linarith
    have hl0 : 0 ≤ Real.logb 2 M := Real.logb_nonneg (by norm_num) hM1
    have hceil := Nat.ceil_lt_add_one hl0
    have hlam : 2 * ⌈Real.logb 2 M⌉₊ ≤ ℓ := by
      have : ((2 * ⌈Real.logb 2 M⌉₊ : ℕ) : ℝ) ≤ ℓ := by push_cast; linarith
      exact_mod_cast this
    have h := lem_e34_typeI (fun t => (hc t).le) β ϑ hL hℓ2 hM1 hM2 hlam t
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hmono : G0 ≤ gammaBeta β (ℓ - 2 * ⌈Real.logb 2 M⌉₊ : ℕ) := by
      apply gammaBeta_mono
      have hq : ((L / 60 : ℕ) : ℝ) ≤ (L : ℝ) / 60 := Nat.cast_div_le
      rw [Nat.cast_sub hlam]; push_cast; linarith
    linarith
  -- type II
  set V : ℝ := 32 * KII * Real.sqrt 1 * (Real.logb 2 x + 5) ^ (3 / 4 : ℝ) * x *
    UstarPrimes.decay0 (gammaBeta β) x with hV
  have hV0 : 0 ≤ V := by
    have := one_le_KII
    have : 0 ≤ Real.logb 2 x + 5 := by rw [hlogb]; positivity
    rw [hV]; unfold UstarPrimes.decay0; positivity
  have hL3 : HypL3 g x V := typeII_L3_fc hc β ϑ hx1 (by rw [hlogb]; linarith)
  have hframe := e34A_frame g (pow_le_pow_right₀ (by norm_num) (by omega)) hUI0 hV0 hT1 hL3
  -- numerics
  have hdec : UstarPrimes.decay0 (gammaBeta β) x = (2 : ℝ) ^ (-(G0 / 20)) := by
    unfold UstarPrimes.decay0
    rw [hlogb]
    have hfl : ⌊(L : ℝ) / 60⌋₊ = L / 60 := by
      have := Nat.floor_div_eq_div (K := ℝ) L 60; simpa using this
    rw [hfl]
  set D : ℝ := (2 : ℝ) ^ (-(G0 / 20)) with hD
  have hD0 : 0 < D := by positivity
  have hxD : (2 : ℝ) ^ ((L : ℝ) - G0 / 20) = x * D := by
    rw [hD, hx, sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_natCast]
  have hUIle : UI ≤ 1000 * (L : ℝ) ^ 2 * (x * D) := by
    rw [hUI, ← hxD]
    have : (2 : ℝ) ^ ((L : ℝ) - G0) ≤ (2 : ℝ) ^ ((L : ℝ) - G0 / 20) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h0 : 0 ≤ (2 : ℝ) ^ ((L : ℝ) - G0) := by positivity
    have hL2 : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
    calc 5 * (L : ℝ) ^ 2 * (2 : ℝ) ^ ((L : ℝ) - G0) ≤ 1000 * (L : ℝ) ^ 2 * (2 : ℝ) ^ ((L : ℝ) - G0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hL2) h0
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have hpi := Real.pi_gt_d2
  have hl2 := log_two_lt'
  have hl2' := log_two_gt'
  have hK := KII_lt
  have hK1 := one_le_KII
  have hII : 12 / π * (1 + Real.log (2 * x)) * V ≤ 1000 * (L : ℝ) ^ 2 * (x * D) := by
    rw [hlog2x, hV, hdec, hlogb, Real.sqrt_one, mul_one]
    have e1 : 12 / π * (1 + ((L : ℝ) + 1) * Real.log 2) ≤ 2.72 * L := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    have e2 := rpow_three_quarters_le (L := (L : ℝ)) (by linarith)
    have hp0 : 0 ≤ ((L : ℝ) + 5) ^ (3 / 4 : ℝ) := by positivity
    have hxD0 : 0 ≤ x * D := by positivity
    calc 12 / π * (1 + ((L : ℝ) + 1) * Real.log 2) *
          (32 * KII * ((L : ℝ) + 5) ^ (3 / 4 : ℝ) * x * D)
        = (12 / π * (1 + ((L : ℝ) + 1) * Real.log 2)) * (32 * KII) *
            ((L : ℝ) + 5) ^ (3 / 4 : ℝ) * (x * D) := by ring
      _ ≤ (2.72 * L) * (32 * 14.938) * (2 * ((L : ℝ) / 3)) * (x * D) := by
          gcongr
      _ ≤ 1000 * (L : ℝ) ^ 2 * (x * D) := by
          apply mul_le_mul_of_nonneg_right _ hxD0; nlinarith
  have hmax : max UI (12 / π * (1 + Real.log (2 * x)) * V) ≤ 1000 * (L : ℝ) ^ 2 * (x * D) :=
    max_le hUIle hII
  have hfac : (1.32 * Real.logb 2 x + 5.8) * Real.log x ≤ (L : ℝ) ^ 2 := by
    rw [hlogb, hlogx]; nlinarith
  have hfac0 : 0 ≤ (1.32 * Real.logb 2 x + 5.8) * Real.log x := by
    rw [hlogb, hlogx]; have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); positivity
  have hmax0 : 0 ≤ max UI (12 / π * (1 + Real.log (2 * x)) * V) := le_max_of_le_left hUI0
  have e : ∑ n ∈ dyad x, (ArithmeticFunction.vonMangoldt n : ℂ) * (fc c β ℓ n * ee (ϑ * n)) =
      ∑ n ∈ UstarTools.dyad x, (ArithmeticFunction.vonMangoldt n : ℂ) * g n := rfl
  rw [e, hxD]
  calc _ ≤ _ := hframe
    _ ≤ (L : ℝ) ^ 2 * (1000 * (L : ℝ) ^ 2 * (x * D)) := mul_le_mul hfac hmax hmax0 (by positivity)
    _ = 1000 * (L : ℝ) ^ 4 * (x * D) := by ring

/-- **Theorem `thm:e34-A`** (D5 §14, label `thm:e34-A`), as printed: for all integers `L ≥ 100`
and `ℓ` with `(19/30)L + 5 ≤ ℓ ≤ L`, every coefficient function `c` (`|c(t)| ≤ 1`) and all real
`β, ϑ`,
`|Σ_{n ∈ 𝔅_L} Λ(n) c(T(n)) e(β s(v(n)) + ϑn)| ≤ 1000 L⁴ 2^{L - γ_β(2⌊L/60⌋)/20}`,
with `𝔅_L = (2^{L-1}, 2^L]`, `T(n) = ⌊n/2^ℓ⌋`, `v(n) = n mod 2^ℓ`,
`γ_β(λ) = π²/(10 ln 2) ‖β‖² ⌊λ/2⌋`.
Lean-checked with no hypothesis beyond the statement (no published input is assumed: MU26's
Lemmas 6.1, 6.3, 6.4 and the proof of Proposition 2* are the project's Lean files). The reduction
from `|c| ≤ 1` to `|c| = 1` is the paper's (`unit_avg`). -/
theorem thm_e34_A {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ ≤ 1) (β ϑ : ℝ) {L ℓ : ℕ} (hL : 100 ≤ L)
    (hℓ1 : 19 / 30 * (L : ℝ) + 5 ≤ ℓ) (hℓ2 : ℓ ≤ L) :
    ‖∑ n ∈ Ioc (2 ^ (L - 1)) (2 ^ L), (ArithmeticFunction.vonMangoldt n : ℂ) *
        c (n / 2 ^ ℓ) * ee (β * (s (n % 2 ^ ℓ) : ℝ) + ϑ * n)‖ ≤
      1000 * (L : ℝ) ^ 4 *
        (2 : ℝ) ^ ((L : ℝ) - gammaBeta β (2 * ((L / 60 : ℕ) : ℝ)) / 20) := by
  choose u w hu hw huw using fun t => unit_avg (hc t)
  set S : (ℕ → ℂ) → ℂ := fun d => ∑ n ∈ dyad ((2 : ℝ) ^ L),
    (ArithmeticFunction.vonMangoldt n : ℂ) * (fc d β ℓ n * ee (ϑ * n)) with hS
  have hterm : ∀ (d : ℕ → ℂ) (n : ℕ), (ArithmeticFunction.vonMangoldt n : ℂ) *
      d (n / 2 ^ ℓ) * ee (β * (s (n % 2 ^ ℓ) : ℝ) + ϑ * n) =
      (ArithmeticFunction.vonMangoldt n : ℂ) * (fc d β ℓ n * ee (ϑ * n)) := by
    intro d n; unfold fc f0; rw [ee_add]; ring
  have hL1 : 1 ≤ L := by omega
  rw [← dyad_two_pow hL1]
  simp_rw [hterm]
  have hsplit : S c = (S u + S w) / 2 := by
    simp only [hS]
    rw [← sum_add_distrib, sum_div]
    refine sum_congr rfl (fun n _ => ?_)
    unfold fc; rw [huw (n / 2 ^ ℓ)]; ring
  change ‖S c‖ ≤ _
  rw [hsplit, norm_div, Complex.norm_ofNat]
  have h1 := e34A_unit hu β ϑ hL hℓ1 hℓ2
  have h2 := e34A_unit hw β ϑ hL hℓ1 hℓ2
  have := norm_add_le (S u) (S w)
  linarith

/-- The second statement of `thm:e34-A`: the sum over the intervals `I_t`
(`Σ_t |Σ_{n ∈ I_t ∩ 𝔅_L} Λ(n) e(βs(n) + ϑn)|`, over `2^{A-1} ≤ t ≤ 2^A`, any finite set of `t`)
is at most the same bound. Follows from the first with `c(t) = e(βs(t))` times the conjugate phase
of the inner sum, since `s(n) = s(t) + s(v(n))` on `I_t`. -/
theorem thm_e34_A_intervals (β ϑ : ℝ) {L ℓ : ℕ} (hL : 100 ≤ L)
    (hℓ1 : 19 / 30 * (L : ℝ) + 5 ≤ ℓ) (hℓ2 : ℓ ≤ L) (Ts : Finset ℕ) :
    ∑ t ∈ Ts, ‖∑ n ∈ (Ioc (2 ^ (L - 1)) (2 ^ L)).filter (fun n => n / 2 ^ ℓ = t),
        (ArithmeticFunction.vonMangoldt n : ℂ) * ee (β * (s n : ℝ) + ϑ * n)‖ ≤
      1000 * (L : ℝ) ^ 4 *
        (2 : ℝ) ^ ((L : ℝ) - gammaBeta β (2 * ((L / 60 : ℕ) : ℝ)) / 20) := by
  set B := Ioc (2 ^ (L - 1)) (2 ^ L)
  set F : ℕ → ℂ := fun t => ∑ n ∈ B.filter (fun n => n / 2 ^ ℓ = t),
    (ArithmeticFunction.vonMangoldt n : ℂ) * ee (β * (s n : ℝ) + ϑ * n) with hF
  obtain ⟨a, ha, he⟩ := phase Ts (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl) F
  simp only [one_mul] at he
  rw [he]
  -- `c(t) = a(t) e(βs(t))` for `t ∈ Ts`, `0` otherwise
  set c : ℕ → ℂ := fun t => if t ∈ Ts then a t * ee (β * (s t : ℝ)) else 0 with hc
  have hc1 : ∀ t, ‖c t‖ ≤ 1 := by
    intro t; simp only [hc]; split_ifs
    · rw [norm_mul, norm_ee, mul_one]; exact ha t
    · simp
  have h := thm_e34_A hc1 β ϑ hL hℓ1 hℓ2
  refine le_trans (le_of_eq ?_) h
  congr 1
  simp only [hF, mul_sum]
  rw [sum_comm' (t' := B) (s' := fun n => (Ts.filter (fun t => n / 2 ^ ℓ = t)))]
  · refine sum_congr rfl (fun n _ => ?_)
    by_cases hn : n / 2 ^ ℓ ∈ Ts
    · have hfil : Ts.filter (fun t => n / 2 ^ ℓ = t) = {n / 2 ^ ℓ} := by
        ext t; simp only [mem_filter, mem_singleton]; constructor
        · rintro ⟨_, h⟩; exact h.symm
        · rintro rfl; exact ⟨hn, rfl⟩
      rw [hfil, sum_singleton]
      simp only [hc, if_pos hn]
      have hs : s n = s (n % 2 ^ ℓ) + s (n / 2 ^ ℓ) := s_mod_div n ℓ
      rw [hs]
      have : ee (β * (((s (n % 2 ^ ℓ) + s (n / 2 ^ ℓ) : ℕ)) : ℝ) + ϑ * n) =
          ee (β * (s (n / 2 ^ ℓ) : ℝ)) * ee (β * (s (n % 2 ^ ℓ) : ℝ) + ϑ * n) := by
        rw [← ee_add]; congr 1; push_cast; ring
      rw [this]; ring
    · have hfil : Ts.filter (fun t => n / 2 ^ ℓ = t) = ∅ := by
        ext t; simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro ht rfl; exact hn ht
      rw [hfil, sum_empty]
      simp only [hc, if_neg hn]; ring
  · intro t n; simp only [mem_filter]; constructor
    · rintro ⟨ht, hn, rfl⟩; exact ⟨⟨ht, rfl⟩, hn⟩
    · rintro ⟨⟨ht, rfl⟩, hn⟩; exact ⟨ht, hn, rfl⟩

end P8

end DigitSums.D5E34

#print axioms DigitSums.D5E34.trunc_fc
#print axioms DigitSums.D5E34.propA_gen
#print axioms DigitSums.D5E34.prop2_gen
#print axioms DigitSums.D5E34.prop2_fc
#print axioms DigitSums.D5E34.prop_e34_typeII
#print axioms DigitSums.D5E34.typeII_L3_fc
#print axioms DigitSums.D5E34.W_bound
#print axioms DigitSums.D5E34.class_bound
#print axioms DigitSums.D5E34.typeI_core
#print axioms DigitSums.D5E34.lem_e34_typeI
#print axioms DigitSums.D5E34.e34A_unit
#print axioms DigitSums.D5E34.thm_e34_A
#print axioms DigitSums.D5E34.thm_e34_A_intervals
