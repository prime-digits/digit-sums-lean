import DigitSums.D5TheoremS2

/-!
# D5, Theorem S from the faithful form of Siegel–Walfisz (work package B12)

`PublishedInputs.SiegelWalfisz` reads `∃ C > 0, ∀ N > 0, ∃ K, …`: the constant `C` in the exponent
is uniform in `N`. The theorem as usually quoted (Walfisz 1936; Davenport, *Multiplicative Number
Theory*, Ch. 22) gives a constant depending on `N`, through Siegel's ineffective bound. This file
states that form, `SiegelWalfiszN` (`∀ N > 0, ∃ C > 0, ∃ K, …`), shows the old form implies it
(`siegelWalfiszN_of_SW`), and re-derives from it the Siegel–Walfisz clause of Proposition F_q, the
clause for every modulus `q ≤ 4L⁴`, Proposition F_q end to end and Theorem S end to end.

Every use of Siegel–Walfisz in `D5TheoremS` / `D5TheoremS2` is at the single level `N = 5`, so
the constant `C_5` suffices; the conclusions already say `∃ c > 0`, so no statement changes.
The proofs of `sw_general` and `theoremS_of` are copied from `D5TheoremS2` with only the
Siegel–Walfisz step changed (the existing files are not edited).

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.D5SWFix

open Finset Real ArithmeticFunction DigitSums Chebyshev DigitSums.D5TheoremS2

/-- **Siegel–Walfisz**, faithful quantifier order. A. Walfisz, *Zur additiven Zahlentheorie II*,
Math. Z. 40 (1936), 592–607; Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 22:
for every fixed `N > 0` there is a constant `C_N > 0` (and an implied constant `K_N`, both
ineffective, coming from Siegel's bound `L(1, χ) ≫_ε q^{-ε}` with `ε` of order `1/N`) such that
`|ψ(x; q, a) − x/φ(q)| ≤ K_N x exp(−C_N √(log x))` for all `x ≥ 2`, `1 ≤ q ≤ (log x)^N`,
`(a, q) = 1`. Both `C` and `K` may depend on `N`; this is weaker than (implied by)
`PublishedInputs.SiegelWalfisz`, where `C` is uniform in `N`. -/
def SiegelWalfiszN : Prop :=
  ∀ N : ℝ, 0 < N → ∃ C : ℝ, 0 < C ∧ ∃ K : ℝ,
    ∀ x : ℝ, 2 ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ N → ∀ a : ℕ, Nat.Coprime a q →
      |PublishedInputs.psiQA x q a - x / (Nat.totient q : ℝ)| ≤
        K * x * Real.exp (-(C * Real.sqrt (Real.log x)))

/-- The old (uniform-`C`) form implies the faithful one. -/
theorem siegelWalfiszN_of_SW (h : PublishedInputs.SiegelWalfisz) : SiegelWalfiszN := by
  obtain ⟨C, hC, hN⟩ := h
  intro N hN0
  obtain ⟨K, hK⟩ := hN N hN0
  exact ⟨C, hC, K, hK⟩

open Filter

/-- Siegel–Walfisz for every modulus `1 ≤ q ≤ 4L⁴` (same statement as
`D5TheoremS2.sw_general`), from `SiegelWalfiszN` at `N = 5` only. Paper: D5 §9
(`sec:sqfreesummand`), the last clause of Proposition F_q (`propFq`) applied to each `q_d`. -/
theorem sw_generalN (hSW : SiegelWalfiszN) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∃ L₁ : ℕ, ∀ n : ℕ, L₁ ≤ n.size → ∀ q r : ℕ, 1 ≤ q →
      (q : ℝ) ≤ 4 * (n.size : ℝ) ^ 4 → Nat.Coprime r q →
        |D5TheoremS.psiq q r n - ψ ((n : ℝ) - 1) / (Nat.totient q : ℝ)| ≤
          K * n * Real.exp (-(c * Real.sqrt n.size)) := by
  obtain ⟨C, hC, K, hK⟩ := hSW 5 (by norm_num)
  refine ⟨C / 2, by positivity, 2 * max K 0, 4096, fun n hL q r hq1 hqL hcop => ?_⟩
  set L := n.size with hLdef
  have hLr : (4096 : ℝ) ≤ L := by exact_mod_cast hL
  have hpow : 2 ^ (L - 1) ≤ n := D5TheoremG.two_pow_pred_le_size (by omega)
  have hpowr : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hpow
  set x : ℝ := (n : ℝ) - 1 with hx
  have h22 : (2 : ℝ) ^ (L - 1) = 2 * 2 ^ (L - 2) := by rw [← pow_succ']; congr 1; omega
  have h4 : (4 : ℝ) ≤ 2 ^ (L - 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (L - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hxlow : (2 : ℝ) ^ (L - 2) ≤ x := by rw [hx]; linarith
  have hx2 : 2 ≤ x := by linarith
  have hxn : x ≤ n := by rw [hx]; linarith
  have hlogx : (L : ℝ) / 4 ≤ Real.log x := by
    have := Real.log_le_log (by positivity) hxlow
    rw [Real.log_pow] at this
    have hc : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hc] at this
    have := Real.log_two_gt_d9
    nlinarith
  have hqlog : (q : ℝ) ≤ Real.log x ^ (5 : ℝ) := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h1 : ((L : ℝ) / 4) ^ 5 ≤ Real.log x ^ 5 := pow_le_pow_left₀ (by positivity) hlogx 5
    have h2 : 4 * (L : ℝ) ^ 4 ≤ ((L : ℝ) / 4) ^ 5 := by
      have : ((L : ℝ) / 4) ^ 5 = (L : ℝ) ^ 4 * (L / 1024) := by ring
      rw [this]
      have : (4 : ℝ) ≤ L / 1024 := by rw [le_div_iff₀ (by norm_num)]; linarith
      nlinarith [pow_pos (by linarith : (0 : ℝ) < L) 4]
    linarith
  have hlog1 : (1 : ℝ) ≤ Real.log x ^ (5 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hA := hK x hx2 q hq1 hqlog r (Nat.Coprime.symm hcop |>.symm)
  have hB := hK x hx2 1 le_rfl (by exact_mod_cast hlog1) 0 (Nat.coprime_zero_left 1 |>.mpr rfl)
  rw [← D5TheoremS.psiq_eq_psiQA] at hA
  rw [← D5TheoremS.psi_eq_psiQA_one, Nat.totient_one, Nat.cast_one, div_one] at hB
  have hexp : Real.exp (-(C * Real.sqrt (Real.log x))) ≤ Real.exp (-(C / 2 * Real.sqrt L)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    have : Real.sqrt L / 2 ≤ Real.sqrt (Real.log x) := by
      rw [show Real.sqrt L / 2 = Real.sqrt (L / 4) by
        rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
      exact Real.sqrt_le_sqrt hlogx
    nlinarith
  have hφ : (1 : ℝ) ≤ Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
  set E := Real.exp (-(C / 2 * Real.sqrt L))
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hK' : K ≤ max K 0 := le_max_left _ _
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  have hx0 : 0 ≤ x := by linarith
  have bA : K * x * Real.exp (-(C * Real.sqrt (Real.log x))) ≤ max K 0 * n * E := by
    calc K * x * Real.exp (-(C * Real.sqrt (Real.log x)))
        ≤ max K 0 * x * Real.exp (-(C * Real.sqrt (Real.log x))) := by gcongr
      _ ≤ max K 0 * n * E := by gcongr
  have key : D5TheoremS.psiq q r n - ψ x / Nat.totient q =
      (D5TheoremS.psiq q r n - x / Nat.totient q) + (x - ψ x) / Nat.totient q := by ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < Nat.totient q), abs_sub_comm x]
  have hdiv : |ψ x - x| / (Nat.totient q : ℝ) ≤ |ψ x - x| :=
    div_le_self (abs_nonneg _) hφ
  linarith

/-- **Proposition F_q, last clause** (D5 §9, environment `propFq`; `D5TheoremS.PropFqSW`), from
`SiegelWalfiszN` (only `N = 5` is used). Same statement as `D5TheoremS.propFqSW_of_SW`. -/
theorem propFqSW_of_SWN (hSW : SiegelWalfiszN) : D5TheoremS.PropFqSW := by
  obtain ⟨c, hc, K, L₁, h⟩ := sw_generalN hSW
  exact ⟨c, hc, K, L₁, fun n hL q r hqL hq hcop =>
    h n hL q r (D5TheoremS.hq2_of hq).1 hqL hcop⟩

/-- **Proposition F_q, end to end** (D5 §9, environment `propFq`), from Vinogradov's estimate
(`PublishedInputs.VinogradovDavenport`, Davenport Ch. 25) and the faithful Siegel–Walfisz
(`SiegelWalfiszN`). Same conclusion as `D5TheoremS.propFq_of_published`. -/
theorem propFq_of_publishedN (hV : PublishedInputs.VinogradovDavenport)
    (hSW : SiegelWalfiszN) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ (∀ K₂ : ℝ, 0 < K₂ → D5TheoremS.PropFqMain C₂ K₂) ∧ D5TheoremS.PropFqSW := by
  obtain ⟨C₂, hC, hP, -⟩ := D5SmallFreq.propF_of_Vinogradov hV
  exact ⟨C₂, hC, fun K₂ hK2 => D5TheoremS.propFqMain_of_P2 hP hC hK2, propFqSW_of_SWN hSW⟩

open DigitSums.D5TheoremG (mu lam0 eta Kpar Zpar ell astar B1 Phi KB)

set_option maxHeartbeats 2000000 in
/-- **Theorem S** (D5 §9, environment `thmE`), from P2 (`P2C C₂`) and the faithful
Siegel–Walfisz `SiegelWalfiszN`. The proof of `D5TheoremS2.theoremS_of`, copied, with
`sw_generalN` in place of `sw_general`. -/
theorem theoremS_ofN {C₂ : ℝ} (hP2 : D5SmallFreq.P2C C₂) (hC : 0 ≤ C₂)
    (hSW : SiegelWalfiszN) : D5TheoremS.TheoremS := by
  obtain ⟨c, hc0, Ksw, L₁sw, hsw⟩ := sw_generalN hSW
  obtain ⟨X₀, hX₀⟩ := D5SmallFreq.psi_ge_09
  have hpow : Tendsto (fun L : ℕ => (2 : ℝ) ^ L / 2 - 1) atTop atTop := by
    have := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    exact tendsto_atTop_add_const_right _ (-1)
      (this.atTop_div_const (by norm_num : (0 : ℝ) < 2)) |>.congr fun L => by ring
  set M := 36 * C₂ + KB with hMdef
  have hM0 : 0 ≤ M := by have := D5TheoremG.KB_pos; positivity
  set cB : ℝ := 0.0002 / (19 * (7.2e6 * π + 8)) with hcB
  have hcB0 : 0 < cB := by positivity
  have hK2' : (0 : ℝ) < 300 ^ 2 := by norm_num
  have ev := (D5SmallFreq.ev_log_ge 2).and ((D5SmallFreq.ev_log_ge (1 / (2 * π ^ 2 * 300 ^ 2))).and
    ((D5SmallFreq.ev_log_ge (max 1 (4 * (D5SmallFreq.cK 300 + 1) / 0.34))).and
    ((D5SmallFreq.ev_log_ge ((D5SmallFreq.Cq 300 + 1) / 0.08)).and
    ((D5SmallFreq.ev_log_le 3 (s := 1) one_pos (by norm_num : (0 : ℝ) < 1 / 20)).and
    ((D5SmallFreq.ev_log_le 1 (s := 1) one_pos (by positivity : (0 : ℝ) < 1 / (16 * 300 ^ 2))).and
    ((D5SmallFreq.ev_log_le 3 (s := 1) one_pos (by positivity : (0 : ℝ) < 1 / (6 * π))).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (3600 * C₂ + 1800)).and
    ((D5SmallFreq.ev_log_ge ((Cq10 300 + 1) / 0.08)).and
    ((eventually_ge_atTop L₁sw).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (4e8 + 10000 * M + 1)).and
    ((D5SmallFreq.ev_log_le 5 (s := 1 / 2) (by norm_num) hcB0).and
    (((tendsto_order.1 (tendsto_pow_const_div_const_pow_of_one_lt 5
        (by norm_num : (1 : ℝ) < 2))).2 1e-8 (by norm_num)).and
    ((hpow.eventually_ge_atTop X₀).and
    ((D5SmallFreq.ev_log_le 1 (s := 1) one_pos (by norm_num : (0 : ℝ) < 1e-8)).and
    (ev_condA (K := Ksw) hc0)))))))))))))))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 ev
  refine ⟨L₀, fun n hn hruns => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ := hL₀ _ hn
  set L := n.size with hLdef
  set t := Real.log L with htdef
  rw [Real.rpow_one] at e5 e6 e7 e15
  rw [pow_one] at e6 e15
  have hM10 : (0 : ℝ) ≤ 10000 * M := by positivity
  have hLr : (4e8 : ℝ) ≤ L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) < L := by linarith
  have hL1200 : 1200 ≤ L := by
    have : (1200 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have ht1 : 1 ≤ t := by linarith
  -- `CondsS`
  have hc : CondsS C₂ 300 L := by
    refine condsS_at_L hC (by norm_num) e1 e2 ?_ e4 ?_ ?_ ?_ e8 e9
    · have h1 := le_max_left 1 (4 * (D5SmallFreq.cK 300 + 1) / 0.34)
      have h2 := le_max_right 1 (4 * (D5SmallFreq.cK 300 + 1) / 0.34)
      nlinarith
    · rw [mul_comm, ← le_div_iff₀ (by norm_num), div_eq_mul_inv]; linarith [e5]
    · have h := mul_le_mul_of_nonneg_left e6 (by positivity : (0 : ℝ) ≤ 16 * 300 ^ 2)
      rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h
      exact h
    · have h := mul_le_mul_of_nonneg_left e7 (by positivity : (0 : ℝ) ≤ 6 * π)
      rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h
      exact h
  -- `η ≤ 0.04`
  have hη : eta 300 L ≤ 0.04 := by
    have h2 := hc.hη2
    have hη0 : 0 ≤ eta 300 L := by unfold D5TheoremG.eta; positivity
    have : t / L ≤ 1e-8 := by rw [div_le_iff₀ hL0]; linarith
    have : eta 300 L ^ 2 ≤ 0.04 ^ 2 := by rw [h2]; nlinarith
    nlinarith
  -- the run hypothesis
  set T : ℝ := (L : ℝ) / (1.3e6 * Real.log L) - 5 with hT
  set R := ⌊T⌋₊ with hRdef
  have hrun : NoRun n L R := D5TheoremJ.noRun_of_runsAtMost hruns
  have hT1 : 1 ≤ T := D5TheoremJ.one_le_of_runsAtMost hruns (by omega)
  have hR : 1 ≤ R := Nat.one_le_floor_iff _ |>.mpr hT1
  have hlogL : 0 < Real.log L := by linarith
  have hRL : ((R : ℝ) + 5) * (1.3e6 * Real.log L) ≤ L := by
    have hRT : (R : ℝ) ≤ T := Nat.floor_le (by linarith)
    have : (R : ℝ) + 5 ≤ (L : ℝ) / (1.3e6 * Real.log L) := by linarith
    rwa [le_div_iff₀ (by positivity)] at this
  -- sizes of `n`
  have hpow2 : 2 ^ (L - 1) ≤ n := D5TheoremG.two_pow_pred_le_size (by omega)
  have hpowr : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hpow2
  have h2L : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
  have h2Ln : (2 : ℝ) ^ L ≤ 2 * n := by linarith
  have hL5 : (L : ℝ) ^ 5 ≤ 1e-8 * 2 ^ L := by
    have := e13.le; rwa [div_le_iff₀ (by positivity)] at this
  have hL2L5 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL3L5 : (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
  have hnr : (0 : ℝ) < n := by
    have : (1 : ℝ) ≤ 2 ^ (L - 1) := one_le_pow₀ (by norm_num)
    linarith
  have hnbig : (L : ℝ) ^ 5 ≤ 2e-8 * n := by linarith
  have hD0n : L ^ 2 ≤ n := by
    have : ((L ^ 2 : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
    exact_mod_cast this
  have h900 : 900 ≤ n := by
    have : (900 : ℝ) ≤ n := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4e8) hLr 5]
    exact_mod_cast this
  have hn900 : (900 : ℝ) ≤ n := by exact_mod_cast h900
  -- `√L`
  set r := Real.sqrt (L : ℝ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hL0
  have hrr : r * r = L := Real.mul_self_sqrt hL0.le
  have hr20000 : 20000 ≤ r := by
    rw [hr, show (20000 : ℝ) = Real.sqrt (20000 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrL : r ≤ L := by nlinarith
  -- Siegel–Walfisz for every `q_d`
  set E := Ksw * n * Real.exp (-(c * Real.sqrt L)) with hEdef
  have hSWd : ∀ d ∈ Dset n (L ^ 2), |D5TheoremS.psiq (qd n d) (rd n d) n -
      ψ ((n : ℝ) - 1) / (Nat.totient (qd n d) : ℝ)| ≤ E := by
    intro d hd
    simp only [Dset, mem_filter, mem_range] at hd
    exact hsw n e10 (qd n d) (rd n d) (qd_pos hd.2.1) (qd_le (Nat.lt_succ_iff.mp hd.1))
      (rd_coprime hd.2.1 hd.2.2.1)
  -- `ψ(n-1) ≥ 0.899 n`
  have hψlow : 0.899 * (n : ℝ) ≤ ψ ((n : ℝ) - 1) := by
    have h1 : X₀ ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ^ L / 2 - 1 ≤ (n : ℝ) - 1 := by linarith
      linarith
    have := hX₀ _ h1
    linarith
  -- s1
  have s1 : ((L : ℝ) ^ 2 + 1) * E ≤ 0.0001 * n / Real.sqrt L := by
    rw [hEdef, ← hr]
    have e : ((L : ℝ) ^ 2 + 1) * (Ksw * n * Real.exp (-(c * r))) =
        (((L : ℝ) ^ 2 + 1) * r * Ksw * Real.exp (-(c * r))) * n / r := by
      field_simp
    rw [e]
    gcongr
  have hE1 : ((L : ℝ) ^ 2 + 1) * E ≤ n := by
    refine s1.trans ?_
    rw [← hr, div_le_iff₀ hr0]; nlinarith
  -- s2
  have hcoefA := coefA_le hc (by omega)
  have hA0 := coefA_nonneg (L := L) (by norm_num) hc.hM2.1
  have hlogL2 : Real.log ((L ^ 2 : ℕ) : ℝ) = 2 * t := by
    push_cast; rw [Real.log_pow]; push_cast; ring
  have s2 : coefA 300 L * (6 * n * (1 + Real.log ((L ^ 2 : ℕ) : ℝ)) +
      ((L : ℝ) ^ 2 + 1) * E) ≤ 0.0002 * n / Real.sqrt L := by
    rw [hlogL2, ← hr]
    have hb : 6 * n * (1 + 2 * t) + ((L : ℝ) ^ 2 + 1) * E ≤ n * (7 + 12 * t) := by nlinarith
    have hb0 : 0 ≤ 6 * n * (1 + 2 * t) + ((L : ℝ) ^ 2 + 1) * E := by
      have : 0 ≤ ((L : ℝ) ^ 2 + 1) * E := by
        have := (abs_nonneg _).trans (hSWd 1 (by
          simp only [Dset, mem_filter, mem_range]
          exact ⟨by have := Nat.one_le_pow 2 L (by omega); omega, by norm_num,
            Nat.coprime_one_left n, squarefree_one⟩))
        positivity
      positivity
    have ht4 : t ^ 4 ≤ t ^ 5 := pow_le_pow_right₀ ht1 (by norm_num)
    have ht5 : 1 ≤ t ^ 5 := one_le_pow₀ ht1
    have htt : t ≤ t ^ 5 := by
      calc t = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ 5 := pow_le_pow_right₀ ht1 (by norm_num)
    have hpi := Real.pi_gt_three
    have key : (7.2e6 * π * t ^ 4 + 8) * (7 + 12 * t) ≤ 19 * (7.2e6 * π + 8) * t ^ 5 := by
      nlinarith [mul_le_mul_of_nonneg_left ht4 (by positivity : (0 : ℝ) ≤ 7.2e6 * π)]
    have key2 : 19 * (7.2e6 * π + 8) * t ^ 5 ≤ 0.0002 * r := by
      have : t ^ 5 ≤ cB * r := by rw [hr, Real.sqrt_eq_rpow]; exact e12
      rw [hcB] at this
      have h19 : (0 : ℝ) < 19 * (7.2e6 * π + 8) := by positivity
      calc 19 * (7.2e6 * π + 8) * t ^ 5 ≤ 19 * (7.2e6 * π + 8) * (0.0002 / (19 * (7.2e6 * π + 8)) * r) :=
            by gcongr
        _ = 0.0002 * r := by field_simp
    calc coefA 300 L * (6 * n * (1 + 2 * t) + ((L : ℝ) ^ 2 + 1) * E)
        ≤ (7.2e6 * π * t ^ 4 + 8) / L * (n * (7 + 12 * t)) := mul_le_mul hcoefA hb hb0 (by positivity)
      _ = (7.2e6 * π * t ^ 4 + 8) * (7 + 12 * t) * n / L := by ring
      _ ≤ 0.0002 * r * n / L :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (key.trans key2) hnr.le) hL0.le
      _ = 0.0002 * n / r := by rw [← hrr]; field_simp
  -- s3
  have hcoefB := coefB_le hC hc (by omega)
  have s3 : ((L : ℝ) ^ 2 + 1) * (coefB C₂ 300 L + KB * n / (L : ℝ) ^ 6) ≤
      0.0002 * n / Real.sqrt L := by
    rw [← hr]
    have hKB := D5TheoremG.KB_pos
    have hL56 : (L : ℝ) ^ 5 ≤ (L : ℝ) ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
    have h1 : coefB C₂ 300 L + KB * n / (L : ℝ) ^ 6 ≤ M * n / (L : ℝ) ^ 5 := by
      have a : coefB C₂ 300 L ≤ 36 * C₂ * n / (L : ℝ) ^ 5 := by
        refine hcoefB.trans (div_le_div_of_nonneg_right ?_ (by positivity))
        nlinarith [mul_le_mul_of_nonneg_left h2Ln hC]
      have b : KB * n / (L : ℝ) ^ 6 ≤ KB * n / (L : ℝ) ^ 5 := by gcongr
      have e : M * n / (L : ℝ) ^ 5 = 36 * C₂ * n / (L : ℝ) ^ 5 + KB * n / (L : ℝ) ^ 5 := by
        rw [hMdef]; ring
      linarith
    have h0 : 0 ≤ coefB C₂ 300 L + KB * n / (L : ℝ) ^ 6 := by
      have := coefB_nonneg (C₂ := C₂) (L := L) hC (by norm_num) hc.hM2.1
      positivity
    have h2 : ((L : ℝ) ^ 2 + 1) ≤ 2 * (L : ℝ) ^ 2 := by nlinarith
    calc ((L : ℝ) ^ 2 + 1) * (coefB C₂ 300 L + KB * n / (L : ℝ) ^ 6)
        ≤ 2 * (L : ℝ) ^ 2 * (M * n / (L : ℝ) ^ 5) := mul_le_mul h2 h1 h0 (by positivity)
      _ = 2 * M * n / (L : ℝ) ^ 3 := by field_simp
      _ ≤ 0.0002 * n / r := by
          rw [div_le_div_iff₀ (by positivity) hr0]
          have hLM : 10000 * M ≤ L := by linarith
          have : 2 * M * r ≤ 0.0002 * (L : ℝ) ^ 3 := by
            have : 2 * M * r ≤ 2 * M * L := by gcongr
            nlinarith
          nlinarith
  -- s4
  have s4 : (L : ℝ) * (2 * n / ((L ^ 2 : ℕ) : ℝ)) +
      (((L ^ 2 : ℕ) : ℝ) + 1) * ((L : ℝ) * L) ≤ 0.0002 * n / Real.sqrt L := by
    rw [← hr]; push_cast
    have a : (L : ℝ) * (2 * n / (L : ℝ) ^ 2) ≤ 0.0001 * n / r := by
      rw [show (L : ℝ) * (2 * n / (L : ℝ) ^ 2) = 2 * n / L by field_simp,
        div_le_div_iff₀ hL0 hr0]
      rw [← hrr]
      have h1 : 0 ≤ 0.0001 * r - 2 := by linarith
      nlinarith [mul_nonneg (mul_nonneg hnr.le hr0.le) h1]
    have b : ((L : ℝ) ^ 2 + 1) * ((L : ℝ) * L) ≤ 0.0001 * n / r := by
      rw [le_div_iff₀ hr0]
      have h2 : ((L : ℝ) ^ 2 + 1) ≤ 2 * (L : ℝ) ^ 2 := by nlinarith
      calc ((L : ℝ) ^ 2 + 1) * ((L : ℝ) * L) * r ≤ 2 * (L : ℝ) ^ 2 * ((L : ℝ) * L) * L := by
            gcongr
        _ = 2 * (L : ℝ) ^ 5 := by ring
        _ ≤ 0.0001 * n := by linarith
    refine (add_le_add a b).trans (le_of_eq ?_); ring
  -- s5
  have s5 := D5TheoremG.pp_bound h900 (by nlinarith)
  -- the bound
  have hmain := core_S hP2 hC hc hL1200 hR hrun hRL hη hSWd hψlow hD0n s1 s2 s3 s4 s5
  unfold Tsum at hmain
  refine ⟨hmain, ?_, ?_⟩
  · have hpos : 0 < ∑ p ∈ (range (n + 1)).filter
        (fun p => p.Prime ∧ Squarefree (n - p) ∧ s p = s (n - p)), Real.log p :=
      lt_of_lt_of_le (by positivity) hmain
    obtain ⟨p, hp⟩ := Finset.nonempty_of_sum_ne_zero hpos.ne'
    simp only [mem_filter, mem_range] at hp
    have hb1 : 1 ≤ n - p := by
      by_contra h
      have : n - p = 0 := by omega
      exact not_squarefree_zero (this ▸ hp.2.2.1)
    exact ⟨p, n - p, hp.2.1, hb1, hp.2.2.1, by omega, hp.2.2.2⟩
  · set S := (range (n + 1)).filter (fun p => p.Prime ∧ Squarefree (n - p) ∧ s p = s (n - p))
    have hle : ∑ p ∈ S, Real.log p ≤ S.card • Real.log n := by
      apply sum_le_card_nsmul
      intro p hp
      simp only [S, mem_filter, mem_range] at hp
      exact Real.log_le_log (by exact_mod_cast hp.2.1.pos) (by exact_mod_cast (by omega : p ≤ n))
    rw [nsmul_eq_mul] at hle
    have hlogn : Real.log n ≤ 0.7 * L := by
      have hnlt : (n : ℝ) < 2 ^ L := by exact_mod_cast Nat.lt_size_self n
      have := Real.log_le_log hnr hnlt.le
      rw [Real.log_pow] at this
      have := Real.log_two_lt_d9
      nlinarith
    have h32 : (L : ℝ) ^ ((3 : ℝ) / 2) = L * Real.sqrt L := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by linarith), Real.rpow_one]
    rw [h32, div_le_iff₀ (by positivity)]
    have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have key : (n : ℝ) / (20 * Real.sqrt L) ≤ S.card * (0.7 * L) :=
      hmain.trans (hle.trans (mul_le_mul_of_nonneg_left hlogn hc0))
    rw [div_le_iff₀ (by positivity)] at key
    nlinarith


/-- **Theorem S, end to end** (D5 §9, environment `thmE`): from Vinogradov's estimate
(`PublishedInputs.VinogradovDavenport`, Davenport Ch. 25) and the faithful Siegel–Walfisz
(`SiegelWalfiszN`, constant depending on `N`; only `N = 5` is used). Same conclusion as
`D5TheoremS2.theoremS_of_published`. -/
theorem theoremS_of_publishedN (hV : PublishedInputs.VinogradovDavenport)
    (hSW : SiegelWalfiszN) : D5TheoremS.TheoremS := by
  obtain ⟨C₂, hC, hP, -⟩ := D5SmallFreq.propF_of_Vinogradov hV
  exact theoremS_ofN hP hC hSW

end DigitSums.D5SWFix

#print axioms DigitSums.D5SWFix.siegelWalfiszN_of_SW
#print axioms DigitSums.D5SWFix.sw_generalN
#print axioms DigitSums.D5SWFix.propFqSW_of_SWN
#print axioms DigitSums.D5SWFix.propFq_of_publishedN
#print axioms DigitSums.D5SWFix.theoremS_ofN
#print axioms DigitSums.D5SWFix.theoremS_of_publishedN
