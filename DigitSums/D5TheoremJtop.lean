import DigitSums.D5EndToEnd

/-!
# D5, Theorem J^top (long runs in the highest digits) (package B4, part 1)

Paper: `papers/D5-prime-plus-integer/prime_plus_integer_every_n.tex` (staged copy in
`notes/round4-2026-11-25/papers-staging/D5-prime-plus-integer/`), Section `sec:top`
("Long runs in the highest digits"): Lemma A″, Proposition B″, Theorem J^top.

* Lemma A″ and Proposition B″ are already Lean-checked: `DigitSums.lemmaApp` and
  `DigitSums.UstarFinal.propBpp` (Theorem U* is a theorem, `UstarFinal.thmUstar`).
* `coreGen`, `mainGen`: the proof of Theorem J (`D5TheoremJ.coreJ`, `theoremJ_of_PropFAt`) with the
  bound near `α = ±1/2` abstracted into a hypothesis `HalfBound n`
  (`|S_n(α)| ≤ K_B n L^{-2}` for `0.46 ≤ |α| ≤ 1/2`). This is the paper's "the proof of Theorem J
  applies with one change: near `1/2` we use ...". The ranges `|α| ≤ η` and `η ≤ |α| ≤ 0.46` are
  treated for every `n` exactly as in `D5TheoremJ`.
* `norm_Sn_half_top`: Proposition B″ with `Q = L`, `x = n - 1`, `ϑ = 0` gives `HalfBound n` under
  the run hypothesis of Theorem J^top (saving `L^{-6}` from `2.4·10^6 ln 2/266400 > 6.24`).
* `TheoremJtop`: the printed statement; `theoremJtop_of_PropFAt`, `theoremJtop` (from Proposition
  F), `theoremJtop_of_Vinogradov` (from `PublishedInputs.VinogradovDavenport` alone, via
  `D5SmallFreq.propF_of_Vinogradov`).

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.D5TheoremJtop

open Finset Real ArithmeticFunction DigitSums Chebyshev DigitSums.D5TheoremG DigitSums.D5TheoremJ

/-! ### The proof of Theorem J with the range near `±1/2` as a hypothesis -/

/-- The bound near `±1/2` used in the proof of Theorem J: `|S_n(α)| ≤ K_B n L^{-2}` for
`0.46 ≤ |α| ≤ 1/2`, `L = L(n)`. -/
def HalfBound (n : ℕ) : Prop :=
  ∀ α : ℝ, 0.46 ≤ |α| → |α| ≤ 1 / 2 → ‖Sn n α‖ ≤ KB * n / (n.size : ℝ) ^ 2

/-- The three conclusions of Theorem J for `n` (with `L = L(n)`): the sum bound
`Σ_{p ≤ n prime, s(p) = s(n-p)} log p ≥ n/(10√L)`; `n = p + m` with `p` prime, `m ≥ 1`,
`s(p) = s(m)`; at least `n/(7 L^{3/2})` such primes. -/
def Conclusions (n : ℕ) : Prop :=
  (n : ℝ) / (10 * Real.sqrt n.size) ≤
      ∑ p ∈ (range (n + 1)).filter (fun p => p.Prime ∧ s p = s (n - p)), Real.log p ∧
    (∃ p m : ℕ, p.Prime ∧ 1 ≤ m ∧ p + m = n ∧ s p = s m) ∧
    (n : ℝ) / (7 * (n.size : ℝ) ^ ((3 : ℝ) / 2)) ≤
      (((range (n + 1)).filter (fun p => p.Prime ∧ s p = s (n - p))).card : ℝ)

/-- `|Re S_n(α)| ≤ K_B n L^{-2}` for `η ≤ |α| ≤ 1/2`, given `HalfBound n`. -/
theorem abs_re_outer {n : ℕ} (hL : 1200 ≤ n.size) (hhalf : HalfBound n)
    (hη : eta 210 n.size ≤ 0.04) {α : ℝ} (h1 : eta 210 n.size ≤ |α|) (h2 : |α| ≤ 1 / 2) :
    |(Sn n α).re| ≤ KB * n / (n.size : ℝ) ^ 2 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rcases le_total |α| 0.46 with h | h
  · exact norm_Sn_middle (by omega) h1 (by linarith)
  · exact hhalf α h h2

/-- **The assembly for one `n`** (`D5TheoremJ.coreJ` with `HalfBound n` in place of the run
hypothesis and Proposition B′). -/
theorem coreGen {C₂ : ℝ} {n : ℕ}
    (hF1 : F1 210 n.size) (hF2 : F2 210 n.size) (hF3 : F3 C₂ 210 n.size) (hF4 : F4 C₂ 210 n.size)
    (hL : 1200 ≤ n.size) (hhalf : HalfBound n)
    (hη : eta 210 n.size ≤ 0.04) (hell : 1 ≤ ell n.size)
    (hM : 2 * KB / (n.size : ℝ) ^ 2 ≤ 0.001 / Real.sqrt n.size)
    (hpp : 2 * Real.sqrt ((n : ℝ) - 1) * Real.log ((n : ℝ) - 1) ≤ 0.001 * n / Real.sqrt n.size) :
    (n : ℝ) / (10 * Real.sqrt n.size) ≤
      ∑ u ∈ range n with u.Prime ∧ Dz n u = 0, Real.log u := by
  set L := n.size with hLdef
  set η := eta 210 L with hηdef
  set ψ₀ := ψ ((n : ℝ) - 1) with hψ₀
  have hη0 : 0 ≤ η := eta_nonneg L
  have hψ0 : 0 ≤ ψ₀ := Chebyshev.psi_nonneg _
  have hpow : 2 ^ (L - 1) ≤ n := two_pow_pred_le_size (by omega)
  have hnlt : n < 2 ^ L := Nat.lt_size_self n
  have hpowr : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hpow
  have h2L : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
  have hn900 : (900 : ℝ) ≤ n := by
    have : (900 : ℝ) ≤ 2 ^ (L - 1) :=
      calc (900 : ℝ) ≤ 2 ^ 10 := by norm_num
        _ ≤ 2 ^ (L - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hψlow : 0.899 * (n : ℝ) ≤ ψ₀ := by
    have := hF4.2.2 ((n : ℝ) - 1) (by linarith)
    linarith
  have hJ : ∫ α in (-1 / 2 : ℝ)..(1 / 2), (Sn n α).re = Jsum n := Jsum_eq_integral n
  have hcS : Continuous fun α => (Sn n α).re := Complex.continuous_re.comp (continuous_Sn n)
  have i := fun a b => hcS.intervalIntegrable (μ := MeasureTheory.volume) a b
  have s1 := intervalIntegral.integral_add_adjacent_intervals (i (-1 / 2) (-η)) (i (-η) η)
  have s2 := intervalIntegral.integral_add_adjacent_intervals (i (-1 / 2) η) (i η (1 / 2))
  set C := KB * n / (L : ℝ) ^ 2 with hC
  have hC0 : 0 ≤ C := by have := KB_pos; positivity
  have o1 := neg_le_integral (f := fun α => (Sn n α).re) (C := C)
    (by linarith : (-1 / 2 : ℝ) ≤ -η) (fun α hα => by
      obtain ⟨ha, hb⟩ := hα
      exact abs_re_outer hL hhalf hη
        (by rw [abs_of_nonpos (by linarith : α ≤ 0)]; linarith)
        (by rw [abs_of_nonpos (by linarith : α ≤ 0)]; linarith))
  have o2 := neg_le_integral (f := fun α => (Sn n α).re) (C := C)
    (by linarith : (η : ℝ) ≤ 1 / 2) (fun α hα => by
      obtain ⟨ha, hb⟩ := hα
      exact abs_re_outer hL hhalf hη
        (by rw [abs_of_nonneg (by linarith : 0 ≤ α)]; linarith)
        (by rw [abs_of_nonneg (by linarith : 0 ≤ α)]; linarith))
  have z := near_zero_J hF1 hF2 hF3 hF4 hnlt.le hell
  have hJle := Jsum_le n
  have hpt := Chebyshev.psi_sub_theta_le (x := (n : ℝ) - 1) (by linarith)
  have hLr : (1200 : ℝ) ≤ L := by exact_mod_cast hL
  set r := Real.sqrt L with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
  set q := 1 / r with hq
  have hq0 : 0 < q := by positivity
  have t1 : ψ₀ / (2 * π * r) ≥ ψ₀ * q / (63 / 10) := by
    rw [hq, ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]
    have := Real.pi_lt_d2
    have : ψ₀ * (1 / r) * (2 * π * r) = ψ₀ * (2 * π) := by field_simp
    rw [this]; nlinarith
  have t2 : ψ₀ / (100 * r) = ψ₀ * q / 100 := by rw [hq]; field_simp
  have t3 : (2 : ℝ) ^ L / (200 * r) = 2 ^ L * q / 200 := by rw [hq]; field_simp
  have t5 : C * (-η - -1 / 2) + C * (1 / 2 - η) ≤ 0.0005 * (n * q) := by
    have : C * (-η - -1 / 2) + C * (1 / 2 - η) = C * (1 - 2 * η) := by ring
    rw [this]
    have h' : C ≤ 0.0005 * (n * q) := by
      have : C = KB / (L : ℝ) ^ 2 * n := by rw [hC]; ring
      rw [this]
      have h'' : KB / (L : ℝ) ^ 2 ≤ 0.0005 * q := by
        rw [hq]
        have : KB / (L : ℝ) ^ 2 = (2 * KB / (L : ℝ) ^ 2) / 2 := by ring
        have e : (0.001 : ℝ) / r = 2 * (0.0005 * (1 / r)) := by ring
        rw [this]; linarith [hM, e]
      calc KB / (L : ℝ) ^ 2 * n ≤ 0.0005 * q * n := mul_le_mul_of_nonneg_right h'' (by positivity)
        _ = 0.0005 * (n * q) := by ring
    calc C * (1 - 2 * η) ≤ C * 1 := mul_le_mul_of_nonneg_left (by linarith) hC0
      _ ≤ _ := by rw [mul_one]; exact h'
  have t6 : 2 * Real.sqrt ((n : ℝ) - 1) * Real.log ((n : ℝ) - 1) ≤ 0.001 * (n * q) := by
    rw [hq]; convert hpp using 1; ring
  have t7 : (n : ℝ) / (10 * r) = n * q / 10 := by rw [hq]; field_simp
  rw [t7]
  have hψq : 0.899 * ((n : ℝ) * q) ≤ ψ₀ * q := by nlinarith
  have h2q : (2 : ℝ) ^ L * q ≤ 2 * ((n : ℝ) * q) := by
    have : (2 : ℝ) ^ L ≤ 2 * n := by rw [h2L]; linarith
    nlinarith
  rw [t2, t3] at z
  rw [← hηdef] at z
  rw [← hψ₀] at hpt hJle
  have hA : Jsum n ≥ ψ₀ / (2 * π * r) - ψ₀ * q / 100 - 2 ^ L * q / 200 - 0.0005 * (n * q) := by
    linarith
  have hnq : 0 ≤ (n : ℝ) * q := by positivity
  linarith


/-- **The proof of Theorem J, generic in the range near `±1/2`** (Section `sec:J`): from
Proposition F at `K₂ = 210` there is `L₀` such that every `n` with `L(n) ≥ L₀` and `HalfBound n`
satisfies the three conclusions of Theorem J. -/
theorem mainGen {C₂ : ℝ} (hF : PropFAt C₂ 210) :
    ∃ L₀ : ℕ, ∀ n : ℕ, L₀ ≤ n.size → HalfBound n → Conclusions n := by
  obtain ⟨L₁, hL₁⟩ := hF
  have ev : ∀ᶠ L : ℕ in Filter.atTop, L₁ ≤ L ∧ 14136000 ≤ L ∧
      Real.log L ^ 2 / L < 1e-13 ∧ Real.log L ^ 3 / L < 1 / 16 ∧
      (L : ℝ) ^ 3 / 2 ^ L < 1 / 8000000 :=
    (Filter.eventually_ge_atTop L₁).and ((Filter.eventually_ge_atTop 14136000).and
      ((eventually_log_pow_div 2 (by norm_num)).and ((eventually_log_pow_div 3 (by norm_num)).and
        (eventually_pow_div_two_pow (by norm_num)))))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨L₀, fun n hn hhalf => ?_⟩
  obtain ⟨h1, hbig, hA, hB, hC⟩ := hL₀ _ hn
  set L := n.size with hLdef
  obtain ⟨hF1, hF2, hF3, hF4⟩ := hL₁ L h1
  obtain ⟨-, hell, -, hM⟩ := large_L (by omega) hA hB hbig
  have hη := eta_le (by omega) hA
  have hLr : (14136000 : ℝ) ≤ L := by exact_mod_cast hbig
  have hpow : 2 ^ (L - 1) ≤ n := two_pow_pred_le_size (by omega)
  have hpowr : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hpow
  have h2L : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
  have hcube : 4000000 * (L : ℝ) ^ 3 ≤ n := by
    rw [div_lt_iff₀ (by positivity)] at hC
    linarith
  have h900 : 900 ≤ n := by
    have : 2 ^ 10 ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hmain := coreGen hF1 hF2 hF3 hF4 (by omega) hhalf hη hell hM (pp_bound h900 hcube)
  have hLr1 : (1 : ℝ) ≤ L := by linarith
  have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
  have hnpos : (0 : ℝ) < n := by have : (900 : ℝ) ≤ n := by exact_mod_cast h900
                                 linarith
  have hsub : (range n).filter (fun u => u.Prime ∧ Dz n u = 0) ⊆
      (range (n + 1)).filter (fun p => p.Prime ∧ s p = s (n - p)) := by
    intro u hu
    simp only [mem_filter, mem_range] at hu ⊢
    refine ⟨by omega, hu.2.1, ?_⟩
    have := hu.2.2; unfold Dz at this; omega
  have hsum := hmain.trans (sum_le_sum_of_subset_of_nonneg hsub
    (fun u _ _ => Real.log_natCast_nonneg u))
  refine ⟨hsum, ?_, ?_⟩
  · -- a prime `p < n`
    have hpos : 0 < ∑ u ∈ range n with u.Prime ∧ Dz n u = 0, Real.log u :=
      lt_of_lt_of_le (by positivity) hmain
    obtain ⟨p, hp⟩ := Finset.nonempty_of_sum_ne_zero hpos.ne'
    simp only [mem_filter, mem_range] at hp
    refine ⟨p, n - p, hp.2.1, by omega, by omega, ?_⟩
    have := hp.2.2; unfold Dz at this; omega
  · -- the number of primes
    set S := (range (n + 1)).filter (fun p => p.Prime ∧ s p = s (n - p))
    have hle : ∑ p ∈ S, Real.log p ≤ S.card • Real.log n := by
      apply sum_le_card_nsmul
      intro p hp
      simp only [S, mem_filter, mem_range] at hp
      exact Real.log_le_log (by exact_mod_cast hp.2.1.pos) (by exact_mod_cast (by omega : p ≤ n))
    rw [nsmul_eq_mul] at hle
    have hlogn : Real.log n ≤ 0.7 * L := by
      have hnlt : (n : ℝ) < 2 ^ L := by exact_mod_cast Nat.lt_size_self n
      have := Real.log_le_log hnpos hnlt.le
      rw [Real.log_pow] at this
      have := Real.log_two_lt_d9
      nlinarith
    have h32 : (L : ℝ) ^ ((3 : ℝ) / 2) = L * Real.sqrt L := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by linarith), Real.rpow_one]
    rw [h32, div_le_iff₀ (by positivity)]
    have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have key : (n : ℝ) / (10 * Real.sqrt L) ≤ S.card * (0.7 * L) :=
      hsum.trans (hle.trans (mul_le_mul_of_nonneg_left hlogn hc0))
    rw [div_le_iff₀ (by positivity)] at key
    nlinarith


/-! ### Theorem J^top -/

/-- No more than `T` consecutive binary digits of `n` at positions below `T₀` are equal: every
block of `k` equal consecutive digits at positions `p, …, p + k - 1` with `p + k ≤ T₀` has
`k ≤ T`. The digits at positions `T₀` and above are unconstrained. -/
def RunsBelowAtMost (n T₀ : ℕ) (T : ℝ) : Prop :=
  ∀ p k : ℕ, p + k ≤ T₀ → (∀ i < k, bit n (p + i) = bit n p) → (k : ℝ) ≤ T

/-- From `RunsBelowAtMost n T₀ T`: no `⌊T⌋ + 1` consecutive equal digits below `T₀`. -/
theorem noRun_of_runsBelow {n T₀ : ℕ} {T : ℝ} (h : RunsBelowAtMost n T₀ T) :
    NoRun n T₀ ⌊T⌋₊ := by
  intro p hp
  by_contra hcon
  push Not at hcon
  have hall : ∀ i ≤ ⌊T⌋₊, bit n (p + i) = bit n p := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← ih (by omega), show p + (i + 1) = p + i + 1 by ring]
      exact (hcon (p + i) (by omega) (by omega)).symm
  have := h p (⌊T⌋₊ + 1) (by omega) (fun i hi => hall i (by omega))
  push_cast at this
  linarith [Nat.lt_floor_add_one T]

/-- **Near `±1/2` for Theorem J^top** (proof of Theorem J^top): Proposition B″ with `Q = L`,
`x = n - 1`, `ϑ = 0`, for `n` with no `R + 1` equal consecutive digits below `⌊16L/17⌋`, `R ≥ 14`,
`R + 5 ≤ L/(2.4·10^6 ln L)` and `L ≥ 10^7`, gives `|S_n(α)| ≤ K_B n L^{-2}`. -/
theorem norm_Sn_half_top {n R : ℕ} (hL : 10 ^ 7 ≤ n.size) (hR : 14 ≤ R)
    (hrun : NoRun n (16 * n.size / 17) R)
    (hRL : ((R : ℝ) + 5) * (2400000 * Real.log n.size) ≤ n.size) : HalfBound n := by
  intro α h1 h2
  set L := n.size with hLdef
  have hpow : 2 ^ (L - 1) ≤ n := two_pow_pred_le_size (by omega)
  have hnlt : n < 2 ^ L := Nat.lt_size_self n
  have hLr : (10 ^ 7 : ℝ) ≤ L := by exact_mod_cast hL
  have hpowr : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hpow
  have hnltr : (n : ℝ) < 2 ^ L := by exact_mod_cast hnlt
  have h22 : (2 : ℝ) ^ (L - 1) = 2 * 2 ^ (L - 2) := by
    rw [← pow_succ']; congr 1; omega
  have h2ge' : (4 : ℝ) ≤ 2 ^ (L - 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (L - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  set x : ℝ := (n : ℝ) - 1 with hxdef
  have hxlow : (2 : ℝ) ^ (L - 2) ≤ x := by rw [hxdef]; linarith
  have hx2 : 2 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hxn : x ≤ n := by rw [hxdef]; linarith
  -- Proposition B″
  have hB := UstarFinal.propBpp hL hnlt hR hrun hx2 0 (dnorm_near_half h1 h2)
  rw [← Sn_eq_sum (le_trans Nat.one_le_two_pow hpow) α] at hB
  have hlog2 := Real.log_two_gt_d9
  have hlog2' := Real.log_two_lt_d9
  have hlogx_up : Real.log x ≤ L := by
    have : Real.log x ≤ Real.log ((2 : ℝ) ^ L) := Real.log_le_log hxpos (by linarith)
    rw [Real.log_pow] at this
    nlinarith
  have hlogx_low : ((L : ℝ) - 2) * Real.log 2 ≤ Real.log x := by
    have := Real.log_le_log (by positivity) hxlow
    rw [Real.log_pow] at this
    have hc : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hc] at this; exact this
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  set c : ℝ := 1 / (266400 * ((R : ℝ) + 5)) with hc
  have hR5 : (0 : ℝ) < (R : ℝ) + 5 := by positivity
  have hkey : 6 * Real.log L ≤ c * Real.log x := by
    have hc' : 2400000 * Real.log L / (266400 * L) ≤ c := by
      rw [hc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hq : 6 * (266400 * (L : ℝ)) ≤ 2400000 * (((L : ℝ) - 2) * Real.log 2) := by nlinarith
    have hLpos : (0 : ℝ) < L := by linarith
    calc 6 * Real.log L = Real.log L * (6 * (266400 * L)) / (266400 * L) := by field_simp
      _ ≤ Real.log L * (2400000 * (((L : ℝ) - 2) * Real.log 2)) / (266400 * L) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hq hlogL0
      _ = 2400000 * Real.log L / (266400 * L) * (((L : ℝ) - 2) * Real.log 2) := by ring
      _ ≤ c * Real.log x := by
          apply mul_le_mul hc' hlogx_low (by nlinarith) (by positivity)
  have hrp : x ^ (1 - c) = x * x ^ (-c) := by
    rw [sub_eq_add_neg, Real.rpow_add hxpos, Real.rpow_one]
  have hsave : x ^ (-c) ≤ ((L : ℝ) ^ 6)⁻¹ := by
    rw [Real.rpow_def_of_pos hxpos]
    have hL6 : ((L : ℝ) ^ 6)⁻¹ = Real.exp (-(6 * Real.log L)) := by
      rw [Real.exp_neg, show 6 * Real.log L = Real.log ((L : ℝ) ^ 6) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
    rw [hL6, Real.exp_le_exp]
    linarith
  have hL6pos : (0 : ℝ) < (L : ℝ) ^ 6 := by positivity
  have hKB0 := KB_pos
  calc ‖Sn n α‖ ≤ 1.002 * (4000 * Real.sqrt 3) * Real.log x ^ 4 * x ^ (1 - c) := hB
    _ ≤ KB * (L : ℝ) ^ 4 * (n * ((L : ℝ) ^ 6)⁻¹) := by
        apply mul_le_mul (mul_le_mul KBp_le_KB
          (pow_le_pow_left₀ hlogx0 hlogx_up 4) (by positivity) hKB0.le) _
          (Real.rpow_nonneg hxpos.le _) (by positivity)
        rw [hrp]
        exact mul_le_mul hxn hsave (Real.rpow_nonneg hxpos.le _) (Nat.cast_nonneg n)
    _ = KB * n / (L : ℝ) ^ 2 := by field_simp

/-- **Theorem J^top** (D5, Section `sec:top`), with `L = L(n) = Nat.size n`: there is `L₀` such
that for every `n` with `L ≥ L₀` in which no more than `L/(2.4·10^6 ln L) - 5` consecutive digits
at positions below `⌊16L/17⌋` are equal, `Σ_{p ≤ n prime, s(p) = s(n-p)} log p ≥ n/(10√L)`.
The digits at positions `⌊16L/17⌋` and above are arbitrary. (`16 * L / 17` is natural division,
i.e. `⌊16L/17⌋`.) -/
def TheoremJtop : Prop :=
  ∃ L₀ : ℕ, ∀ n : ℕ, L₀ ≤ n.size →
    RunsBelowAtMost n (16 * n.size / 17) ((n.size : ℝ) / (2400000 * Real.log n.size) - 5) →
    (n : ℝ) / (10 * Real.sqrt n.size) ≤
      ∑ p ∈ (range (n + 1)).filter (fun p => p.Prime ∧ s p = s (n - p)), Real.log p

/-- Theorem J^top with the two "in particular" clauses of Theorem J added (they follow from the
sum bound exactly as in Theorem J; the paper states only the sum bound for J^top). -/
def TheoremJtopFull : Prop :=
  ∃ L₀ : ℕ, ∀ n : ℕ, L₀ ≤ n.size →
    RunsBelowAtMost n (16 * n.size / 17) ((n.size : ℝ) / (2400000 * Real.log n.size) - 5) →
    Conclusions n

theorem TheoremJtop_of_full (h : TheoremJtopFull) : TheoremJtop := by
  obtain ⟨L₀, hL₀⟩ := h
  exact ⟨L₀, fun n hn hr => (hL₀ n hn hr).1⟩

/-- **Theorem J^top from Proposition F at `K₂ = 210`** (with both "in particular" clauses).
Paper: D5 §`sec:top`, Theorem J^top and its proof. Propositions B and B″ are theorems
(`UstarFinal.propB`, `UstarFinal.propBpp`). -/
theorem theoremJtopFull_of_PropFAt {C₂ : ℝ} (hF : PropFAt C₂ 210) : TheoremJtopFull := by
  obtain ⟨L₁, hL₁⟩ := mainGen hF
  have ev : ∀ᶠ L : ℕ in Filter.atTop, L₁ ≤ L ∧ 10 ^ 7 ≤ L ∧ Real.log L ^ 2 / L < 1e-13 :=
    (Filter.eventually_ge_atTop L₁).and ((Filter.eventually_ge_atTop _).and
      (eventually_log_pow_div 2 (by norm_num)))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨L₀, fun n hn hruns => ?_⟩
  obtain ⟨h1, hbig, hA⟩ := hL₀ _ hn
  refine hL₁ n h1 ?_
  set L := n.size with hLdef
  set T : ℝ := (L : ℝ) / (2400000 * Real.log L) - 5 with hT
  set R := ⌊T⌋₊ with hRdef
  have hrun : NoRun n (16 * L / 17) R := noRun_of_runsBelow hruns
  have hLr : (10 ^ 7 : ℝ) ≤ L := by exact_mod_cast hbig
  have hLpos : (0 : ℝ) < L := by linarith
  have hlog1 : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]
    have := Real.exp_one_lt_d9; linarith
  have hlogL : 0 < Real.log L := by linarith
  -- `R ≥ 14`: `ln L / L < 10^{-13}`
  have hT19 : (19 : ℝ) ≤ T := by
    have h1' : Real.log L / L ≤ Real.log L ^ 2 / L :=
      div_le_div_of_nonneg_right (by nlinarith) hLpos.le
    have h2' : Real.log L * 1e13 < L := by
      have := lt_of_le_of_lt h1' hA
      rw [div_lt_iff₀ hLpos] at this; linarith
    rw [hT, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    nlinarith
  have hR : 14 ≤ R := by
    rw [hRdef]; exact Nat.le_floor (by push_cast; linarith)
  have hRL : ((R : ℝ) + 5) * (2400000 * Real.log L) ≤ L := by
    have hRT : (R : ℝ) ≤ T := Nat.floor_le (by linarith)
    have : (R : ℝ) + 5 ≤ (L : ℝ) / (2400000 * Real.log L) := by linarith
    rwa [le_div_iff₀ (by positivity)] at this
  exact norm_Sn_half_top hbig hR hrun hRL

/-- **Theorem J^top** (D5, §`sec:top`) from Proposition F at `K₂ = 210`. -/
theorem theoremJtop_of_PropFAt {C₂ : ℝ} (hF : PropFAt C₂ 210) : TheoremJtop :=
  TheoremJtop_of_full (theoremJtopFull_of_PropFAt hF)

/-- **Theorem J^top** from Proposition F as printed (`PropF C₂`). -/
theorem theoremJtop {C₂ : ℝ} (hF : PropF C₂) : TheoremJtop :=
  theoremJtop_of_PropFAt (hF 210 (by norm_num))

/-- **Theorem J^top from Vinogradov's estimate alone** (`PublishedInputs.VinogradovDavenport`,
Davenport Ch. 25); Proposition F is `D5SmallFreq.propF_of_Vinogradov`. -/
theorem theoremJtopFull_of_Vinogradov (h : PublishedInputs.VinogradovDavenport) :
    TheoremJtopFull := by
  obtain ⟨C₂, -, -, hF⟩ := D5SmallFreq.propF_of_Vinogradov h
  exact theoremJtopFull_of_PropFAt (hF 210 (by norm_num))

theorem theoremJtop_of_Vinogradov (h : PublishedInputs.VinogradovDavenport) : TheoremJtop :=
  TheoremJtop_of_full (theoremJtopFull_of_Vinogradov h)

end DigitSums.D5TheoremJtop

#print axioms DigitSums.D5TheoremJtop.coreGen
#print axioms DigitSums.D5TheoremJtop.mainGen
#print axioms DigitSums.D5TheoremJtop.norm_Sn_half_top
#print axioms DigitSums.D5TheoremJtop.theoremJtop_of_PropFAt
#print axioms DigitSums.D5TheoremJtop.theoremJtop
#print axioms DigitSums.D5TheoremJtop.theoremJtopFull_of_Vinogradov
#print axioms DigitSums.D5TheoremJtop.theoremJtop_of_Vinogradov
