import DigitSums.D8TheoremRpoly3

/-!
# D8 §4: Theorem R^poly, the small frequencies — the `D*` moments (work package D8-R4)

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`
(md5 9f926721…), Section `sec:few`, proof of Theorem `thm:wg14-poly`, paragraph "Small
frequencies, from `Λ` to `Λ̃_W`", the sentence "Given the carries of `u < 2^L`, `D*(u)` is a sum of
at most `L` independent signs, so `E D*^{2p} ≤ (2p-1)!! L^p` … `E|ρ_K(δD*)|² ≤ 4^{-K}` and
`E|ρ_K(δD*)| ≤ 4^{-K}`", and the Cauchy–Schwarz step with P5 that follows it.

* Part 1 (the signs): for every `F : ℤ → ℝ`, `Σ_{u+v=n} F(s(u) - s(v)) = Σ_{k ∈ M} R_k(F)`, where
  `R_k(F) = Σ_{ε ∈ {±1}^k} F(ε₁ + … + ε_k)` and `M` is a multiset of exponents `≤ B` when
  `n < 2^B` (`Tsum_repr`). This is the binary recursion of `D8TheoremZ.Hs_repr`, for an arbitrary
  test function in place of `e(α ·)`; it replaces the chain of carries ("given the carries,
  `D*` is a sum of independent signs"), and it holds for every `u ∈ [0, n]`, with
  `D(u) = s(u) - s(n-u)` (no `D*` is needed).
* Part 2 (the moments, by an exponential moment instead of `(2p-1)!!`):
  `Σ_{u ≤ n} e^{tD(u)} ≤ (n+1) e^{Bt²/2}` (`Tsum_exp_le`), hence for every `q` and `t > 0`,
  `Σ_{u ≤ n} |D(u)|^q ≤ 2 (n+1) q! e^{Bt²/2} / t^q` (`sum_abs_pow_le`).
* Part 3 (the Taylor remainders): with `X = 4π² e δ² B / K`,
  `Σ_{u ≤ n} |ρ_K(δ D(u))| ≤ 2 (n+1) X^K` and `Σ_{u ≤ n} |ρ_K(δ D(u))|² ≤ 2 (n+1) X^{2K}`
  (`sum_rho_le`, `sum_rho_sq_le`), where `ρ_K = e - P_K`, `P_K(x) = Σ_{k<2K} (2πix)^k/k!`.
  The paper's `E|ρ_K| ≤ (2π²η²L)^K/K!` and `E|ρ_K|² ≤ X₀^{2K}/(2K)!` are replaced by these
  (same shape; the paper's `K ≥ 8π²e η² L` gives `X ≤ 1/2`-type bounds once `K` is a large enough
  multiple of `δ² B`).
* Part 4 (P5): `Σ_{m<n} Λ(m)² ≤ 1.04 n log n` from P5 (`sum_vonMangoldt_sq_le`), and the
  Cauchy–Schwarz bound `Σ_{m<n} Λ(m) |ρ_K(δ D(m))| ≤ (1.04 n log n)^{1/2} (2 (n+1))^{1/2} X^K`
  (`sum_Lam_rho_le`). (The bound used is `D1Main.P5_sq`: `Σ_{m<n} Λ(m)² ≤ 0.73 n B`.)
* Part 5 (the Taylor split): `|S - S̃| ≤ |Σ_{m<n} (Λ - f) H| + Σ (Λ + f)|ρ_K(δD)|`
  (`Sn_sub_Sw_le`), and with Parts 3–4 the second sum (`lam_to_tilde`).
* Part 6 (Wiener norms, Lemma `lem:wg14-W` second bound and the bound for `‖H‖_A`):
  `‖Ỹ‖_A ≤ 3L² + 3L` (`W_Yt_le`), `‖P_K(δY)‖_A ≤ 2K(1 + 2π|δ|‖Y‖_A)^{2K}` (`W_PK_le`),
  `‖H‖_A ≤ (L²)^{T+1} 2K (1 + 2π|δ|(3L²+3L))^{2K}` for `H = e((ν/2)Ỹ) P_K(δỸ)`, `ν ∈ ℤ`
  (`W_Ht_le`, through `D8TheoremRpoly2.W_PhiA_le`).
* Part 7: the step "from `Λ` to `Λ̃_W`" with everything except the input P6 itself
  (`lam_to_tilde_U2`), through `D8TheoremRpoly3.sum_mul_le_U2`.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D8TheoremRpoly4

open Finset Real DigitSums

/-! ## Part 1: `D(u)`, `u ∈ [0, n]`, is a mixture of sums of independent signs -/

/-- `T_n(F) = Σ_{u+v=n} F(s(u) - s(v))`. -/
def Tsum (n : ℕ) (F : ℤ → ℝ) : ℝ := ∑ u ∈ range (n + 1), F ((s u : ℤ) - s (n - u))

/-- `R_k(F) = Σ_{ε ∈ {±1}^k} F(ε₁ + … + ε_k)`, by recursion on `k`. -/
def Rk : ℕ → (ℤ → ℝ) → ℝ
  | 0, F => F 0
  | k + 1, F => Rk k (fun x => F (x + 1)) + Rk k (fun x => F (x - 1))

lemma sum_range_two_mul' {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ u ∈ range (2 * m), f u = ∑ i ∈ range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

lemma Tsum_zero (F : ℤ → ℝ) : Tsum 0 F = F 0 := by simp [Tsum]

lemma Tsum_odd (k : ℕ) (F : ℤ → ℝ) :
    Tsum (2 * k + 1) F = Tsum k (fun x => F (x + 1)) + Tsum k (fun x => F (x - 1)) := by
  unfold Tsum
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, sum_range_two_mul', sum_add_distrib, add_comm]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have hi : i ≤ k := by simp at hi; omega
    rw [show 2 * k + 1 - (2 * i + 1) = 2 * (k - i) by omega, s_two_mul_add_one, s_two_mul]
    congr 1; push_cast; ring
  · refine sum_congr rfl fun i hi => ?_
    have hi : i ≤ k := by simp at hi; omega
    rw [show 2 * k + 1 - 2 * i = 2 * (k - i) + 1 by omega, s_two_mul_add_one, s_two_mul]
    congr 1; push_cast; ring

lemma Tsum_even (k : ℕ) (F : ℤ → ℝ) : Tsum (2 * k + 2) F = Tsum (k + 1) F + Tsum k F := by
  unfold Tsum
  rw [show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by ring, sum_range_succ, sum_range_two_mul',
    sum_add_distrib, sum_range_succ (n := k + 1)]
  have h1 : ∑ i ∈ range (k + 1), F ((s (2 * i) : ℤ) - s (2 * k + 2 - 2 * i)) =
      ∑ i ∈ range (k + 1), F ((s i : ℤ) - s (k + 1 - i)) := by
    refine sum_congr rfl fun i hi => ?_
    have hi : i ≤ k := by simp at hi; omega
    rw [show 2 * k + 2 - 2 * i = 2 * (k + 1 - i) by omega, s_two_mul, s_two_mul]
  have h2 : ∑ i ∈ range (k + 1), F ((s (2 * i + 1) : ℤ) - s (2 * k + 2 - (2 * i + 1))) =
      ∑ i ∈ range (k + 1), F ((s i : ℤ) - s (k - i)) := by
    refine sum_congr rfl fun i hi => ?_
    have hi : i ≤ k := by simp at hi; omega
    rw [show 2 * k + 2 - (2 * i + 1) = 2 * (k - i) + 1 by omega, s_two_mul_add_one,
      s_two_mul_add_one]
    congr 1; push_cast; ring
  rw [h1, h2, show 2 * (k + 1) = 2 * k + 2 by ring, show 2 * k + 2 - (2 * k + 2) = 0 by omega,
    show k + 1 - (k + 1) = 0 by omega, show 2 * k + 2 = 2 * (k + 1) by ring, s_two_mul]
  ring

/-- **`D(u)` as a mixture of sums of independent signs.** For `n < 2^B` there is a multiset `M`
of exponents `≤ B` with `Σ_{u+v=n} F(s(u) - s(v)) = Σ_{k ∈ M} R_k(F)` for every `F`. -/
theorem Tsum_repr (n : ℕ) : ∀ B : ℕ, n < 2 ^ B → ∃ M : Multiset ℕ, (∀ k ∈ M, k ≤ B) ∧
    ∀ F : ℤ → ℝ, Tsum n F = (M.map fun k => Rk k F).sum := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B hB
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases k with _ | k
      · exact ⟨{0}, by simp, fun F => by simp [Tsum_zero, Rk]⟩
      · obtain ⟨M1, hM1, h1⟩ := ih (k + 1) (by omega) B (by omega)
        obtain ⟨M2, hM2, h2⟩ := ih k (by omega) B (by omega)
        refine ⟨M1 + M2, fun j hj => ?_, fun F => ?_⟩
        · rcases Multiset.mem_add.1 hj with h | h
          · exact hM1 j h
          · exact hM2 j h
        · rw [show 2 * (k + 1) = 2 * k + 2 by ring, Tsum_even, h1, h2, Multiset.map_add,
            Multiset.sum_add]
    · have hB1 : 1 ≤ B := by
        rcases B with _ | B
        · simp at hB
        · omega
      have hk : k < 2 ^ (B - 1) := by
        have : 2 ^ B = 2 * 2 ^ (B - 1) := by
          rw [← pow_succ']; congr 1; omega
        omega
      obtain ⟨M, hM, h⟩ := ih k (by omega) (B - 1) hk
      refine ⟨M.map (· + 1), fun j hj => ?_, fun F => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hj
        have := hM i hi; omega
      · rw [Tsum_odd, h, h, ← Multiset.sum_map_add, Multiset.map_map]
        rfl

/-! ## Part 2: the exponential moment and the absolute moments -/

lemma Rk_exp (t : ℝ) : ∀ (k : ℕ) (c : ℝ),
    Rk k (fun x => c * Real.exp (t * x)) = c * (Real.exp t + Real.exp (-t)) ^ k := by
  intro k
  induction k with
  | zero => intro c; simp [Rk]
  | succ k ih =>
    intro c
    have e1 : (fun x : ℤ => c * Real.exp (t * ((x + 1 : ℤ) : ℝ))) =
        fun x : ℤ => (c * Real.exp t) * Real.exp (t * x) := by
      funext x; push_cast; rw [mul_add, mul_one, Real.exp_add]; ring
    have e2 : (fun x : ℤ => c * Real.exp (t * ((x - 1 : ℤ) : ℝ))) =
        fun x : ℤ => (c * Real.exp (-t)) * Real.exp (t * x) := by
      funext x; push_cast; rw [mul_sub, mul_one, sub_eq_add_neg, Real.exp_add]; ring
    show Rk k (fun x => c * Real.exp (t * ((x + 1 : ℤ) : ℝ))) +
      Rk k (fun x => c * Real.exp (t * ((x - 1 : ℤ) : ℝ))) = _
    rw [e1, e2, ih, ih, pow_succ]; ring

lemma Rk_exp_le (t : ℝ) (k : ℕ) :
    Rk k (fun x => Real.exp (t * x)) ≤ 2 ^ k * Real.exp (k * t ^ 2 / 2) := by
  have h := Rk_exp t k 1
  simp only [one_mul] at h
  rw [h]
  have hc : Real.exp t + Real.exp (-t) = 2 * Real.cosh t := by rw [Real.cosh_eq]; ring
  rw [hc, mul_pow]
  have h2 : Real.cosh t ^ k ≤ Real.exp (k * t ^ 2 / 2) := by
    calc Real.cosh t ^ k ≤ Real.exp (t ^ 2 / 2) ^ k :=
          pow_le_pow_left₀ (Real.cosh_pos t).le (Real.cosh_le_exp_half_sq t) k
      _ = Real.exp (k * t ^ 2 / 2) := by rw [← Real.exp_natCast_mul]; ring_nf
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

lemma Rk_one (k : ℕ) : Rk k (fun _ => 1) = 2 ^ k := by
  have h := Rk_exp 0 k 1
  simp only [zero_mul, Real.exp_zero, mul_one, one_mul, neg_zero] at h
  rw [h]; norm_num

lemma Tsum_one (n : ℕ) : Tsum n (fun _ => 1) = n + 1 := by simp [Tsum]

/-- `Σ_{u ≤ n} e^{t D(u)} ≤ (n+1) e^{B t²/2}` for `n < 2^B`. -/
theorem Tsum_exp_le {n B : ℕ} (hn : n < 2 ^ B) (t : ℝ) :
    Tsum n (fun x => Real.exp (t * x)) ≤ (n + 1) * Real.exp (B * t ^ 2 / 2) := by
  obtain ⟨M, hM, hrep⟩ := Tsum_repr n B hn
  rw [hrep, ← Tsum_one n, hrep, ← Multiset.sum_map_mul_right]
  refine Multiset.sum_map_le_sum_map _ _ fun k hk => ?_
  rw [Rk_one]
  refine (Rk_exp_le t k).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply Real.exp_le_exp.2
  have : (k : ℝ) ≤ B := by exact_mod_cast hM k hk
  have : 0 ≤ t ^ 2 := sq_nonneg t
  nlinarith

/-- `D(u) = s(u) - s(n-u)` as a real number. -/
noncomputable def Dr (n u : ℕ) : ℝ := (s u : ℝ) - s (n - u)

lemma Dr_eq (n u : ℕ) : Dr n u = (((s u : ℤ) - s (n - u) : ℤ) : ℝ) := by
  unfold Dr; push_cast; ring

/-- **The absolute moments of `D`.** For `n < 2^B`, every `q` and every `t > 0`,
`Σ_{u ≤ n} |D(u)|^q ≤ 2 (n+1) q! e^{Bt²/2} / t^q`. -/
theorem sum_abs_pow_le {n B : ℕ} (hn : n < 2 ^ B) (q : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ u ∈ range (n + 1), |Dr n u| ^ q ≤
      2 * (n + 1) * q.factorial * Real.exp (B * t ^ 2 / 2) / t ^ q := by
  have htq : 0 < t ^ q := pow_pos ht q
  have hq : (0 : ℝ) < q.factorial := by exact_mod_cast Nat.factorial_pos q
  have hpt : ∀ u, |Dr n u| ^ q ≤ q.factorial / t ^ q *
      (Real.exp (t * Dr n u) + Real.exp ((-t) * Dr n u)) := by
    intro u
    have h1 := Real.pow_div_factorial_le_exp _ (mul_nonneg ht.le (abs_nonneg (Dr n u))) q
    have h2 : Real.exp (t * |Dr n u|) ≤ Real.exp (t * Dr n u) + Real.exp ((-t) * Dr n u) := by
      rcases abs_cases (Dr n u) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h]; linarith [Real.exp_pos ((-t) * Dr n u)]
      · rw [h, show t * -Dr n u = (-t) * Dr n u by ring]; linarith [Real.exp_pos (t * Dr n u)]
    rw [mul_pow, div_le_iff₀ hq] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ htq]
    nlinarith
  calc ∑ u ∈ range (n + 1), |Dr n u| ^ q
      ≤ ∑ u ∈ range (n + 1), q.factorial / t ^ q *
          (Real.exp (t * Dr n u) + Real.exp ((-t) * Dr n u)) := sum_le_sum fun u _ => hpt u
    _ = q.factorial / t ^ q * (Tsum n (fun x => Real.exp (t * x)) +
          Tsum n (fun x => Real.exp ((-t) * x))) := by
        rw [← mul_sum, sum_add_distrib]; unfold Tsum; simp only [Dr_eq]
    _ ≤ q.factorial / t ^ q * ((n + 1) * Real.exp (B * t ^ 2 / 2) +
          (n + 1) * Real.exp (B * (-t) ^ 2 / 2)) := by
        gcongr
        · exact Tsum_exp_le hn t
        · exact Tsum_exp_le hn (-t)
    _ = 2 * (n + 1) * q.factorial * Real.exp (B * t ^ 2 / 2) / t ^ q := by
        rw [neg_sq]; field_simp; ring

/-- The even moments with `t² = τ`: `Σ_{u ≤ n} |D(u)|^{2j} ≤ 2 (n+1) (2j)! e^{Bτ/2} / τ^j`. -/
theorem sum_abs_pow_even_le {n B : ℕ} (hn : n < 2 ^ B) (j : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∑ u ∈ range (n + 1), |Dr n u| ^ (2 * j) ≤
      2 * (n + 1) * (2 * j).factorial * Real.exp (B * τ / 2) / τ ^ j := by
  have h := sum_abs_pow_le hn (2 * j) (Real.sqrt_pos.2 hτ)
  rwa [pow_mul, Real.sq_sqrt hτ.le] at h

/-! ## Part 3: the Taylor remainders `ρ_K(δ D(u))` -/

/-- `P_K(x) = Σ_{k < 2K} (2πix)^k/k!`. -/
noncomputable def PK (K : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ range (2 * K), (2 * Real.pi * Complex.I * x) ^ k / k.factorial

/-- `ρ_K = e - P_K`. -/
noncomputable def rhoK (K : ℕ) (x : ℝ) : ℂ := ee x - PK K x

lemma norm_rhoK_le (K : ℕ) (x : ℝ) :
    ‖rhoK K x‖ ≤ (2 * Real.pi * |x|) ^ (2 * K) / (2 * K).factorial :=
  D8TheoremRpoly3.norm_ee_sub_taylor (2 * K) x

lemma two_pi_pow (δ y : ℝ) (j : ℕ) :
    (2 * Real.pi * |δ * y|) ^ (2 * j) = (4 * Real.pi ^ 2 * δ ^ 2) ^ j * |y| ^ (2 * j) := by
  rw [abs_mul, show 2 * Real.pi * (|δ| * |y|) = (2 * Real.pi * |δ|) * |y| by ring, mul_pow,
    pow_mul (2 * Real.pi * |δ|)]
  congr 2
  rw [mul_pow, sq_abs]; ring

/-- **`Σ_{u ≤ n} |ρ_K(δ D(u))| ≤ 2 (n+1) (2π² e δ² B / K)^K`** for `n < 2^B`, `B, K ≥ 1`. -/
theorem sum_rho_le {n B : ℕ} (hn : n < 2 ^ B) (hB : 1 ≤ B) {K : ℕ} (hK : 1 ≤ K) (δ : ℝ) :
    ∑ u ∈ range (n + 1), ‖rhoK K (δ * Dr n u)‖ ≤
      2 * (n + 1) * (2 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * B / K) ^ K := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hτ : (0 : ℝ) < 2 * K / B := by positivity
  have hf : (0 : ℝ) < (2 * K).factorial := by exact_mod_cast Nat.factorial_pos _
  have hmom := sum_abs_pow_even_le hn K hτ
  calc ∑ u ∈ range (n + 1), ‖rhoK K (δ * Dr n u)‖
      ≤ ∑ u ∈ range (n + 1), (4 * Real.pi ^ 2 * δ ^ 2) ^ K / (2 * K).factorial *
          |Dr n u| ^ (2 * K) := by
        refine sum_le_sum fun u _ => (norm_rhoK_le K _).trans (le_of_eq ?_)
        rw [two_pi_pow]; ring
    _ = (4 * Real.pi ^ 2 * δ ^ 2) ^ K / (2 * K).factorial *
          ∑ u ∈ range (n + 1), |Dr n u| ^ (2 * K) := by rw [mul_sum]
    _ ≤ (4 * Real.pi ^ 2 * δ ^ 2) ^ K / (2 * K).factorial *
          (2 * (n + 1) * (2 * K).factorial * Real.exp (B * (2 * K / B) / 2) / (2 * K / B) ^ K) :=
        mul_le_mul_of_nonneg_left hmom (by positivity)
    _ = 2 * (n + 1) * (2 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * B / K) ^ K := by
        have e1 : (B : ℝ) * (2 * K / B) / 2 = K * 1 := by field_simp
        rw [e1, Real.exp_natCast_mul]
        have hY : (2 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * B / K) ^ K =
            (4 * Real.pi ^ 2 * δ ^ 2) ^ K * Real.exp 1 ^ K / (2 * K / B) ^ K := by
          rw [← mul_pow, ← div_pow]; congr 1; field_simp; ring
        rw [hY]; field_simp

/-- **`Σ_{u ≤ n} |ρ_K(δ D(u))|² ≤ 2 (n+1) (4π² e δ² B / K)^{2K}`** for `n < 2^B`, `B, K ≥ 1`. -/
theorem sum_rho_sq_le {n B : ℕ} (hn : n < 2 ^ B) (hB : 1 ≤ B) {K : ℕ} (hK : 1 ≤ K) (δ : ℝ) :
    ∑ u ∈ range (n + 1), ‖rhoK K (δ * Dr n u)‖ ^ 2 ≤
      2 * (n + 1) * (4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * B / K) ^ (2 * K) := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hτ : (0 : ℝ) < 4 * K / B := by positivity
  have hf : (0 : ℝ) < (2 * K).factorial := by exact_mod_cast Nat.factorial_pos _
  have hmom := sum_abs_pow_even_le hn (2 * K) hτ
  -- `(4K)! ≤ 16^K ((2K)!)²`
  have hfac : ((2 * (2 * K)).factorial : ℝ) ≤ 16 ^ K * ((2 * K).factorial) ^ 2 := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (n := 2 * (2 * K)) (k := 2 * K) (by omega)
    have h2 := Nat.choose_le_two_pow (2 * (2 * K)) (2 * K)
    rw [show 2 * (2 * K) - 2 * K = 2 * K by omega] at h1
    have h3 : (2 : ℕ) ^ (2 * (2 * K)) = 16 ^ K := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]; congr 1; ring
    rw [h3] at h2
    have : (2 * (2 * K)).factorial ≤ 16 ^ K * (2 * K).factorial ^ 2 := by
      calc (2 * (2 * K)).factorial
          = (2 * (2 * K)).choose (2 * K) * ((2 * K).factorial * (2 * K).factorial) := by
            rw [← h1]; ring
        _ ≤ 16 ^ K * ((2 * K).factorial * (2 * K).factorial) := Nat.mul_le_mul_right _ h2
        _ = 16 ^ K * (2 * K).factorial ^ 2 := by ring
    exact_mod_cast this
  calc ∑ u ∈ range (n + 1), ‖rhoK K (δ * Dr n u)‖ ^ 2
      ≤ ∑ u ∈ range (n + 1), (4 * Real.pi ^ 2 * δ ^ 2) ^ (2 * K) / ((2 * K).factorial) ^ 2 *
          |Dr n u| ^ (2 * (2 * K)) := by
        refine sum_le_sum fun u _ => ?_
        have h := norm_rhoK_le K (δ * Dr n u)
        rw [two_pi_pow] at h
        calc ‖rhoK K (δ * Dr n u)‖ ^ 2
            ≤ ((4 * Real.pi ^ 2 * δ ^ 2) ^ K * |Dr n u| ^ (2 * K) / (2 * K).factorial) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h 2
          _ = _ := by rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]; ring_nf
    _ = (4 * Real.pi ^ 2 * δ ^ 2) ^ (2 * K) / ((2 * K).factorial) ^ 2 *
          ∑ u ∈ range (n + 1), |Dr n u| ^ (2 * (2 * K)) := by rw [mul_sum]
    _ ≤ (4 * Real.pi ^ 2 * δ ^ 2) ^ (2 * K) / ((2 * K).factorial) ^ 2 *
          (2 * (n + 1) * (2 * (2 * K)).factorial * Real.exp (B * (4 * K / B) / 2) /
            (4 * K / B) ^ (2 * K)) :=
        mul_le_mul_of_nonneg_left hmom (by positivity)
    _ ≤ (4 * Real.pi ^ 2 * δ ^ 2) ^ (2 * K) / ((2 * K).factorial) ^ 2 *
          (2 * (n + 1) * (16 ^ K * ((2 * K).factorial) ^ 2) * Real.exp (B * (4 * K / B) / 2) /
            (4 * K / B) ^ (2 * K)) := by gcongr
    _ = 2 * (n + 1) * (4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * B / K) ^ (2 * K) := by
        have e1 : (B : ℝ) * (4 * K / B) / 2 = (2 * K : ℕ) * 1 := by push_cast; field_simp; norm_num
        have e2 : (16 : ℝ) ^ K = 4 ^ (2 * K) := by rw [pow_mul]; norm_num
        rw [e1, Real.exp_natCast_mul, e2]
        have hY : (4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * B / K) ^ (2 * K) =
            4 ^ (2 * K) * (4 * Real.pi ^ 2 * δ ^ 2) ^ (2 * K) * Real.exp 1 ^ (2 * K) /
              (4 * K / B) ^ (2 * K) := by
          rw [← mul_pow, ← mul_pow, ← div_pow]; congr 1; field_simp
        rw [hY]; field_simp

/-! ## Part 4: the weighted sums `Σ (Λ + Λ̃_W) |ρ_K(δ D)|` (Cauchy–Schwarz with P5) -/

open ArithmeticFunction in
/-- From P5: `Σ_{m < n} Λ(m)² ≤ 0.73 n B` for `1 ≤ n < 2^B` (through `D1Main.P5_sq`). The paper
uses `Σ_{m ≤ N} Λ(m)² ≤ 1.04 n ln n ≤ L 2^L`. -/
theorem sum_vonMangoldt_sq_le (h5 : D1Main.P5) {n B : ℕ} (hn1 : 1 ≤ n) (hn : n < 2 ^ B) :
    ∑ m ∈ range n, (Λ m) ^ 2 ≤ 0.73 * n * B := by
  have hsub : ∑ m ∈ range n, (Λ m) ^ 2 ≤ ∑ m ∈ Icc 1 n, (Λ m) ^ 2 := by
    rw [← sum_erase (range n) (f := fun m => (Λ m) ^ 2) (a := 0) (by simp)]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun _ _ _ => sq_nonneg _)
    simp only [mem_erase, mem_range] at hx; simp only [mem_Icc]; omega
  have hL : D1Main.Lof n ≤ B := by
    unfold D1Main.Lof
    have := Nat.log_lt_of_lt_pow (b := 2) (by omega) hn
    omega
  refine hsub.trans ((D1Main.P5_sq h5 hn1).trans ?_)
  have : (D1Main.Lof n : ℝ) ≤ B := by exact_mod_cast hL
  have : (0 : ℝ) ≤ n := by positivity
  nlinarith

/-- A bounded weight: `Σ_{m < n} w(m) |ρ_K(δ D(m))| ≤ c · 2(n+1) (2π² e δ² B/K)^K` when
`0 ≤ w ≤ c` (used with `w = Λ̃_W ≤ W/φ(W)·2`). -/
theorem sum_weight_rho_le {n B : ℕ} (hn : n < 2 ^ B) (hB : 1 ≤ B) {K : ℕ} (hK : 1 ≤ K)
    (δ : ℝ) (w : ℕ → ℝ) {c : ℝ} (hw0 : ∀ m, 0 ≤ w m) (hwc : ∀ m, w m ≤ c) :
    ∑ m ∈ range n, w m * ‖rhoK K (δ * Dr n m)‖ ≤
      c * (2 * (n + 1) * (2 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * B / K) ^ K) := by
  have hc : 0 ≤ c := (hw0 0).trans (hwc 0)
  calc ∑ m ∈ range n, w m * ‖rhoK K (δ * Dr n m)‖
      ≤ ∑ m ∈ range (n + 1), c * ‖rhoK K (δ * Dr n m)‖ := by
        refine (sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hwc m) (norm_nonneg _)).trans ?_
        exact sum_le_sum_of_subset_of_nonneg (fun x hx => by simp only [mem_range] at hx ⊢; omega)
          (fun _ _ _ => mul_nonneg hc (norm_nonneg _))
    _ = c * ∑ m ∈ range (n + 1), ‖rhoK K (δ * Dr n m)‖ := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_rho_le hn hB hK δ) hc

open ArithmeticFunction in
/-- **The `Λ` part of the second sum** (Cauchy–Schwarz with P5): for `1 ≤ n < 2^B`, `K ≥ 1`,
`Σ_{m < n} Λ(m) |ρ_K(δ D(m))| ≤ √(0.73 n B) · √(2(n+1)) · (4π² e δ² B/K)^K`. -/
theorem sum_Lam_rho_le (h5 : D1Main.P5) {n B : ℕ} (hn1 : 1 ≤ n) (hn : n < 2 ^ B) (hB : 1 ≤ B)
    {K : ℕ} (hK : 1 ≤ K) (δ : ℝ) :
    ∑ m ∈ range n, Λ m * ‖rhoK K (δ * Dr n m)‖ ≤
      Real.sqrt (0.73 * n * B) * Real.sqrt (2 * (n + 1)) *
        (4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * B / K) ^ K := by
  set X := 4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * B / K with hX
  have hX0 : 0 ≤ X := by positivity
  have hρ2 : ∑ m ∈ range n, ‖rhoK K (δ * Dr n m)‖ ^ 2 ≤ 2 * (n + 1) * X ^ (2 * K) :=
    (sum_le_sum_of_subset_of_nonneg (fun x hx => by simp only [mem_range] at hx ⊢; omega) (fun _ _ _ => sq_nonneg _)).trans
      (sum_rho_sq_le hn hB hK δ)
  calc ∑ m ∈ range n, Λ m * ‖rhoK K (δ * Dr n m)‖
      ≤ Real.sqrt (∑ m ∈ range n, (Λ m) ^ 2) *
          Real.sqrt (∑ m ∈ range n, ‖rhoK K (δ * Dr n m)‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (0.73 * n * B) * Real.sqrt (2 * (n + 1) * X ^ (2 * K)) := by
        gcongr
        exact sum_vonMangoldt_sq_le h5 hn1 hn
    _ = Real.sqrt (0.73 * n * B) * Real.sqrt (2 * (n + 1)) * X ^ K := by
        rw [Real.sqrt_mul (x := 2 * ((n : ℝ) + 1)) (by positivity), pow_mul',
          Real.sqrt_sq (by positivity)]; ring

/-! ## Part 5: the step "from `Λ` to `Λ̃_W`", Taylor split -/

/-- `S̃(α) = Σ_{m<n} f(m) e(α D(m))` for a real weight `f` (the paper's `S̃` at `f = Λ̃_W`). -/
noncomputable def Sw (n : ℕ) (f : ℕ → ℝ) (α : ℝ) : ℂ :=
  ∑ m ∈ range n, (f m : ℂ) * ee (α * Dr n m)

/-- `H(m) = e(μ D(m)) P_K(δ D(m))` for `m < n` (the paper's `H = G · P_K(δỸ)` with `μ = ν/2`,
which agrees with it on `[1, n-1]` by `eq:wg14-D`). -/
noncomputable def Hk (n K : ℕ) (μ δ : ℝ) (m : ℕ) : ℂ := ee (μ * Dr n m) * PK K (δ * Dr n m)

open ArithmeticFunction in
/-- **The Taylor split** (paper: `|S - S̃| ≤ |Σ_{m≤N} (Λ - Λ̃_W) H| + Σ_{m≤N} (Λ + Λ̃_W)|ρ_K(δD)|`),
for every weight `f ≥ 0` and every `α = μ + δ`. -/
theorem Sn_sub_Sw_le (n K : ℕ) (μ δ : ℝ) (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) :
    ‖DigitSums.Sn n (μ + δ) - Sw n f (μ + δ)‖ ≤
      ‖∑ m ∈ range n, ((Λ m : ℂ) - f m) * Hk n K μ δ m‖ +
        (∑ m ∈ range n, Λ m * ‖rhoK K (δ * Dr n m)‖ +
          ∑ m ∈ range n, f m * ‖rhoK K (δ * Dr n m)‖) := by
  have hsplit : DigitSums.Sn n (μ + δ) - Sw n f (μ + δ) =
      ∑ m ∈ range n, ((Λ m : ℂ) - f m) * Hk n K μ δ m +
        ∑ m ∈ range n, ((Λ m : ℂ) - f m) * (ee (μ * Dr n m) * rhoK K (δ * Dr n m)) := by
    unfold DigitSums.Sn Sw
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    have h1 : ee ((μ + δ) * ((s m : ℝ) - s (n - m))) =
        ee (μ * Dr n m) * (PK K (δ * Dr n m) + rhoK K (δ * Dr n m)) := by
      rw [rhoK, add_sub_cancel, ← ee_add]; unfold Dr; ring_nf
    have h2 : ee ((μ + δ) * Dr n m) = ee ((μ + δ) * ((s m : ℝ) - s (n - m))) := rfl
    rw [h2, h1, Hk]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  refine (norm_sum_le _ _).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  rw [norm_mul, norm_mul, norm_ee, one_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h1 : ((Λ m : ℂ) - f m) = ((Λ m - f m : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Complex.norm_real, Real.norm_eq_abs]
  have := hf m
  have := (vonMangoldt_nonneg : 0 ≤ Λ m)
  rw [abs_le]; constructor <;> linarith

open ArithmeticFunction in
/-- **The step "from `Λ` to `Λ̃_W`", second sum done** (D8 §4, proof of `thm:wg14-poly`): for
`1 ≤ n < 2^B`, `K ≥ 1`, `α = μ + δ` and a weight `0 ≤ f ≤ c` (the paper's `Λ̃_W ≤ 2W/φ(W)`),
`|S(α) - S̃(α)| ≤ |Σ_{m<n} (Λ - f) H| + √(0.73 n B) √(2(n+1)) X^K + c · 2(n+1) X^K` with
`X = 4π² e δ² B / K`. With P6, `sum_mul_le_U2` and a Wiener-norm bound for (an extension of) `H`,
the first term is the paper's `2^{3/2} C₆ L^{3r+5K} 2^L exp(-(log N)^{c₂/10})`. -/
theorem lam_to_tilde (h5 : D1Main.P5) {n B : ℕ} (hn1 : 1 ≤ n) (hn : n < 2 ^ B) (hB : 1 ≤ B)
    {K : ℕ} (hK : 1 ≤ K) (μ δ : ℝ) (f : ℕ → ℝ) {c : ℝ} (hf0 : ∀ m, 0 ≤ f m) (hfc : ∀ m, f m ≤ c) :
    ‖DigitSums.Sn n (μ + δ) - Sw n f (μ + δ)‖ ≤
      ‖∑ m ∈ range n, ((Λ m : ℂ) - f m) * Hk n K μ δ m‖ +
        (Real.sqrt (0.73 * n * B) * Real.sqrt (2 * (n + 1)) + c * (2 * (n + 1))) *
          (4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * B / K) ^ K := by
  refine (Sn_sub_Sw_le n K μ δ f hf0).trans (add_le_add_right ?_ _)
  have hc : 0 ≤ c := (hf0 0).trans (hfc 0)
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hY : (2 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * B / K) ^ K ≤
      (4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * B / K) ^ K := by
    refine pow_le_pow_left₀ (by positivity) ?_ K
    have : 0 ≤ Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * B / K := by positivity
    rw [div_le_div_iff_of_pos_right hKr]
    have : 0 ≤ Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * B := by positivity
    nlinarith
  have h1 := sum_Lam_rho_le h5 hn1 hn hB hK δ
  have h2 := sum_weight_rho_le hn hB hK δ f hf0 hfc
  have h3 : c * (2 * (n + 1) * (2 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * B / K) ^ K) ≤
      c * (2 * (n + 1)) * (4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * B / K) ^ K := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hY (by positivity)
  nlinarith

/-! ## Part 6: the Wiener norm of `H` (Lemma `lem:wg14-W`, second bound, and the bound for `‖H‖_A`) -/

open DigitSums.D8Analytic5 (W_nonneg W_congr W_sum W_add W_smul W_mul_le W_one W_interval
  W_block Tr)

/-- `Ỹ(m) = 2 s(m) - s(n) - C(m)` for every `m` (the paper's `Ỹ`). -/
noncomputable def Yt (n L m : ℕ) : ℝ := 2 * s m - s n - D8TheoremRpoly.carryC n L m

lemma Dr_eq_Yt {n L m : ℕ} (hL : 1 ≤ L) (hn : n < 2 ^ L) (hm : m ≤ n) : Dr n m = Yt n L m := by
  have h := D8TheoremRpoly.eqD hL hn hm
  unfold Dr Yt; exact_mod_cast h

lemma ee_intCast' (k : ℤ) : ee (k : ℝ) = 1 := by
  unfold ee
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma W_pow (L : ℕ) (f : ℕ → ℂ) : ∀ k : ℕ, D8Analytic5.W (2 ^ L) (fun x => f x ^ k) ≤ D8Analytic5.W (2 ^ L) f ^ k
  | 0 => by simpa using W_one L
  | k + 1 => by
    have h := W_mul_le (2 ^ L) Nat.one_le_two_pow (fun x => f x ^ k) f
    simp only [← pow_succ] at h
    refine h.trans ?_
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (W_pow L f k) (W_nonneg _ _)

lemma s_le_L {x L : ℕ} (hx : x < 2 ^ L) : (s x : ℝ) ≤ L := by
  have h := s_eq_sum_bit hx
  have : s x ≤ L := by
    rw [h]
    calc ∑ j ∈ range L, bit x j ≤ ∑ _j ∈ range L, 1 :=
          sum_le_sum fun j _ => by unfold bit; omega
      _ = L := by simp
  exact_mod_cast this

/-- `‖s‖_A ≤ L(L+1)` on `ℤ/2^L`. -/
lemma W_s_le (L : ℕ) : D8Analytic5.W (2 ^ L) (fun m => ((s m : ℝ) : ℂ)) ≤ L * (L + 1) := by
  rw [W_congr (2 ^ L) (g := fun m => ∑ j ∈ range L,
    (if (m / 2 ^ j) % 2 ^ 1 = 1 then (1 : ℂ) else 0)) (fun x hx => ?_)]
  · refine (W_sum _ _ _).trans ?_
    calc ∑ j ∈ range L, D8Analytic5.W (2 ^ L) (fun m => if (m / 2 ^ j) % 2 ^ 1 = 1 then (1 : ℂ) else 0)
        ≤ ∑ _j ∈ range L, ((L : ℝ) + 1) := by
          refine sum_le_sum fun j hj => ?_
          have hj : j + 1 ≤ L := by simp at hj; omega
          refine (W_block L j 1 1 (by norm_num) hj).trans ?_
          have : ((j + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast hj
          linarith
      _ = L * (L + 1) := by simp; ring
  · rw [s_eq_sum_bit hx]; push_cast
    refine sum_congr rfl fun j _ => ?_
    unfold bit
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with h | h <;> simp [h]

/-- `‖C‖_A ≤ L²` on `ℤ/2^L`. -/
lemma W_C_le (n L : ℕ) :
    D8Analytic5.W (2 ^ L) (fun m => ((D8TheoremRpoly.carryC n L m : ℝ) : ℂ)) ≤ L * L := by
  rw [W_congr (2 ^ L) (g := fun m => ∑ j ∈ Ico 1 L,
    (if n % 2 ^ j + 1 ≤ m % 2 ^ j ∧ m % 2 ^ j < n % 2 ^ j + 1 + (2 ^ j - n % 2 ^ j - 1)
      then (1 : ℂ) else 0)) (fun x _ => ?_)]
  · refine (W_sum _ _ _).trans ?_
    calc ∑ j ∈ Ico 1 L, D8Analytic5.W (2 ^ L) (fun m => if n % 2 ^ j + 1 ≤ m % 2 ^ j ∧
          m % 2 ^ j < n % 2 ^ j + 1 + (2 ^ j - n % 2 ^ j - 1) then (1 : ℂ) else 0)
        ≤ ∑ _j ∈ Ico 1 L, (L : ℝ) := by
          refine sum_le_sum fun j hj => ?_
          have hj : j < L := (mem_Ico.1 hj).2
          have hlt : n % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
          refine (W_interval L j _ _ hj.le (by omega)).trans ?_
          have : ((j : ℕ) : ℝ) + 1 ≤ L := by exact_mod_cast hj
          linarith
      _ ≤ L * L := by
          simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]
          have : ((L - 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
          exact mul_le_mul_of_nonneg_right this (by positivity)
  · unfold D8TheoremRpoly.carryC
    rw [card_eq_sum_ones, sum_filter]; push_cast
    refine sum_congr rfl fun j _ => ?_
    have hlt : x % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
    by_cases h : n % 2 ^ j < x % 2 ^ j
    · rw [if_pos h, if_pos ⟨by omega, by omega⟩]; norm_num
    · rw [if_neg h, if_neg (by omega)]; norm_num

/-- **`‖Ỹ‖_A ≤ 3L² + 3L`** on `ℤ/2^L` for `n < 2^L` (the paper: `≤ 3(L+2)²`). -/
theorem W_Yt_le {n L : ℕ} (hn : n < 2 ^ L) :
    D8Analytic5.W (2 ^ L) (fun m => ((Yt n L m : ℝ) : ℂ)) ≤ 3 * L ^ 2 + 3 * L := by
  have e : (fun m => ((Yt n L m : ℝ) : ℂ)) = fun m =>
      ((2 : ℂ) * ((s m : ℝ) : ℂ) + (-(s n : ℂ)) * 1) +
        (-1 : ℂ) * ((D8TheoremRpoly.carryC n L m : ℝ) : ℂ) := by
    funext m; unfold Yt; push_cast; ring
  rw [e]
  refine (W_add _ _ _).trans ?_
  have h1 := W_add (2 ^ L) (fun m => (2 : ℂ) * ((s m : ℝ) : ℂ)) (fun _ => (-(s n : ℂ)) * 1)
  rw [W_smul, W_smul] at h1
  rw [W_smul]
  have hs := W_s_le L
  have hC := W_C_le n L
  have h1' := W_one L
  have hsn := s_le_L hn
  have hn1 : ‖(-(s n : ℂ))‖ = s n := by
    rw [norm_neg]; exact_mod_cast Complex.norm_natCast (s n)
  rw [hn1] at h1
  simp only [norm_neg, norm_one, one_mul] at h1 ⊢
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2] at h1
  have : (s n : ℝ) * D8Analytic5.W (2 ^ L) (fun _ => (1 : ℂ)) ≤ L := by
    calc (s n : ℝ) * D8Analytic5.W (2 ^ L) (fun _ => (1 : ℂ)) ≤ (s n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h1' (by positivity)
      _ ≤ L := by linarith
  nlinarith

/-- `‖P_K(δ Y)‖_A ≤ 2K (1 + 2π|δ| ‖Y‖_A)^{2K}` (the paper: `2K (1 + 6π(L+2)²)^{2K}`). -/
theorem W_PK_le (L K : ℕ) (δ : ℝ) (Y : ℕ → ℝ) :
    D8Analytic5.W (2 ^ L) (fun m => PK K (δ * Y m)) ≤
      2 * K * (1 + 2 * Real.pi * |δ| * D8Analytic5.W (2 ^ L) (fun m => ((Y m : ℝ) : ℂ))) ^ (2 * K) := by
  set A := D8Analytic5.W (2 ^ L) (fun m => ((Y m : ℝ) : ℂ))
  have hA : 0 ≤ A := W_nonneg _ _
  have e : (fun m => PK K (δ * Y m)) = fun m => ∑ k ∈ range (2 * K),
      ((2 * Real.pi * Complex.I * δ) ^ k / k.factorial) * (((Y m : ℝ) : ℂ)) ^ k := by
    funext m; unfold PK; refine sum_congr rfl fun k _ => ?_; push_cast; ring
  rw [e]
  refine (W_sum _ _ _).trans ?_
  have hx : 0 ≤ 2 * Real.pi * |δ| * A := by positivity
  calc ∑ k ∈ range (2 * K), D8Analytic5.W (2 ^ L) (fun m =>
        ((2 * Real.pi * Complex.I * δ) ^ k / k.factorial) * (((Y m : ℝ) : ℂ)) ^ k)
      ≤ ∑ _k ∈ range (2 * K), (1 + 2 * Real.pi * |δ| * A) ^ (2 * K) := by
        refine sum_le_sum fun k hk => ?_
        have hk : k < 2 * K := mem_range.1 hk
        rw [W_smul]
        have h2pi : ‖(2 * (Real.pi : ℂ) * Complex.I * (δ : ℂ))‖ = 2 * Real.pi * |δ| := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
          norm_num
        have hn : ‖(2 * (Real.pi : ℂ) * Complex.I * (δ : ℂ)) ^ k / (k.factorial : ℂ)‖ =
            (2 * Real.pi * |δ|) ^ k / k.factorial := by
          rw [norm_div, norm_pow, Complex.norm_natCast, h2pi]
        rw [hn]
        have hf : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
        calc (2 * Real.pi * |δ|) ^ k / k.factorial * D8Analytic5.W (2 ^ L) (fun m => (((Y m : ℝ) : ℂ)) ^ k)
            ≤ (2 * Real.pi * |δ|) ^ k * A ^ k := by
              rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
              have h1 := W_pow L (fun m => ((Y m : ℝ) : ℂ)) k
              have h2 : 0 ≤ (2 * Real.pi * |δ|) ^ k * A ^ k := by positivity
              calc (2 * Real.pi * |δ|) ^ k * D8Analytic5.W (2 ^ L) (fun m => (((Y m : ℝ) : ℂ)) ^ k)
                  ≤ (2 * Real.pi * |δ|) ^ k * A ^ k := mul_le_mul_of_nonneg_left h1 (by positivity)
                _ ≤ (2 * Real.pi * |δ|) ^ k * A ^ k * k.factorial := le_mul_of_one_le_right h2 hf
          _ = (2 * Real.pi * |δ| * A) ^ k := by rw [mul_pow (2 * Real.pi * |δ|) A]
          _ ≤ (1 + 2 * Real.pi * |δ| * A) ^ k := pow_le_pow_left₀ hx (by linarith) k
          _ ≤ (1 + 2 * Real.pi * |δ| * A) ^ (2 * K) :=
              pow_le_pow_right₀ (by linarith) hk.le
    _ = 2 * K * (1 + 2 * Real.pi * |δ| * A) ^ (2 * K) := by simp

/-- `H̃(m) = e((ν/2) Ỹ(m)) P_K(δ Ỹ(m))` on `ℤ/2^L` (the paper's `H = G · P_K(δỸ)` up to the
unimodular constant `(-1)^{ν s(n)}`). -/
noncomputable def Ht (n L K : ℕ) (ν : ℤ) (δ : ℝ) (m : ℕ) : ℂ :=
  ee ((ν : ℝ) / 2 * Yt n L m) * PK K (δ * Yt n L m)

lemma Ht_eq {n L K : ℕ} (hL : 1 ≤ L) (hn : n < 2 ^ L) (ν : ℤ) (δ : ℝ) {m : ℕ} (hm : m ≤ n) :
    Ht n L K ν δ m = Hk n K ((ν : ℝ) / 2) δ m := by
  unfold Ht Hk; rw [Dr_eq_Yt hL hn hm]

/-- **`‖H‖_A ≤ (L²)^{T+1} · 2K (1 + 2π|δ|(3L² + 3L))^{2K}`** (proof of `thm:wg14-poly`: "By Lemma
`lem:wg14-W`, `‖H‖_A ≤ (2(L+2)²)^r · 2K(1+6π(L+2)²)^{2K}`"), for `ν ∈ ℤ`, `1 ≤ L`, `n < 2^L`. -/
theorem W_Ht_le {n L : ℕ} (hL : 1 ≤ L) (hn : n < 2 ^ L) (K : ℕ) (ν : ℤ) (δ : ℝ) :
    D8Analytic5.W (2 ^ L) (Ht n L K ν δ) ≤ ((L : ℝ) ^ 2) ^ (Tr n 0 L + 1) *
      (2 * K * (1 + 2 * Real.pi * |δ| * (3 * L ^ 2 + 3 * L)) ^ (2 * K)) := by
  have hG : (fun m => ee ((ν : ℝ) / 2 * Yt n L m)) = fun m =>
      ee (-((ν : ℝ) / 2 * s n)) * D8TheoremRpoly2.PhiA ((ν : ℝ) / 2) n 0 0 L m := by
    funext m
    unfold D8TheoremRpoly2.PhiA Yt
    rw [← D8TheoremRpoly2.carryC_eq, ← ee_add]
    have : (ν : ℝ) / 2 * (2 * s m - s n - D8TheoremRpoly.carryC n L m) =
        (-((ν : ℝ) / 2 * s n) + -((ν : ℝ) / 2 * (D8TheoremRpoly.carryC n L m : ℝ))) +
          ((ν * s m : ℤ) : ℝ) := by push_cast; ring
    rw [this, ee_add (_ + _), ee_intCast', mul_one]
  have h1 : D8Analytic5.W (2 ^ L) (fun m => ee ((ν : ℝ) / 2 * Yt n L m)) ≤ ((L : ℝ) ^ 2) ^ (Tr n 0 L + 1) := by
    rw [hG, W_smul, norm_ee, one_mul]
    exact D8TheoremRpoly2.W_PhiA_le _ n L hL L 0 0 (by norm_num) (by omega)
  have h2 := W_PK_le L K δ (Yt n L)
  have h3 := W_Yt_le hn
  have h2' : D8Analytic5.W (2 ^ L) (fun m => PK K (δ * Yt n L m)) ≤
      2 * K * (1 + 2 * Real.pi * |δ| * (3 * L ^ 2 + 3 * L)) ^ (2 * K) := by
    refine h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
      have := W_nonneg (2 ^ L) (fun m => ((Yt n L m : ℝ) : ℂ)); positivity) ?_ _) (by positivity))
    have : 0 ≤ 2 * Real.pi * |δ| := by positivity
    nlinarith
  calc D8Analytic5.W (2 ^ L) (Ht n L K ν δ)
      ≤ D8Analytic5.W (2 ^ L) (fun m => ee ((ν : ℝ) / 2 * Yt n L m)) *
          D8Analytic5.W (2 ^ L) (fun m => PK K (δ * Yt n L m)) := W_mul_le _ Nat.one_le_two_pow _ _
    _ ≤ _ := mul_le_mul h1 h2' (W_nonneg _ _) (by positivity)

/-! ## Part 7: the step "from `Λ` to `Λ̃_W`" up to P6 -/

lemma U2norm_nonneg (N : ℕ) (f : ℤ → ℂ) : 0 ≤ D8TheoremRpoly.U2norm N f := by
  unfold D8TheoremRpoly.U2norm
  refine div_nonneg (Real.rpow_nonneg ?_ _) (Real.rpow_nonneg ?_ _)
  · rw [D8TheoremRpoly3.re_U2pow4]; positivity
  · rw [D8TheoremRpoly3.re_U2pow4]; positivity

open ArithmeticFunction in
/-- **The step "from `Λ` to `Λ̃_W`"** (D8 §4, proof of `thm:wg14-poly`), with everything but the
input P6 itself: for `2 ≤ n < 2^L`, `N = n - 1`, `K ≥ 1`, `α = ν/2 + δ` with `ν ∈ ℤ`, and a weight
`0 ≤ f ≤ c` with `f(0) = 0` (the paper's `Λ̃_W`),
`|S(α) - S̃(α)| ≤ 2^{1/4} N ‖H‖_A ‖Λ - f‖_{U²[N]} + (√(0.73 n L) √(2(n+1)) + 2c(n+1)) X^K`
with `‖H‖_A ≤ (L²)^{T+1} 2K (1 + 2π|δ|(3L²+3L))^{2K}` and `X = 4π² e δ² L / K`. The paper's
version: `|S - S̃| ≤ 2^{3/2} C₆ L^{3r+5K} 2^L exp(-(log N)^{c₂/10}) + 2·2^L L^{-A-1}`, once P6
bounds `‖Λ - Λ̃_W‖_{U²[N]}` and `K` is chosen. -/
theorem lam_to_tilde_U2 (h5 : D1Main.P5) {n L : ℕ} (hL : 1 ≤ L) (hn2 : 2 ≤ n) (hn : n < 2 ^ L)
    {K : ℕ} (hK : 1 ≤ K) (ν : ℤ) (δ : ℝ) (f : ℕ → ℝ) {c : ℝ} (hf0 : ∀ m, 0 ≤ f m)
    (hfc : ∀ m, f m ≤ c) (hfz : f 0 = 0) :
    ‖DigitSums.Sn n ((ν : ℝ) / 2 + δ) - Sw n f ((ν : ℝ) / 2 + δ)‖ ≤
      2 ^ ((1 : ℝ) / 4) * ((n - 1 : ℕ) : ℝ) *
          (((L : ℝ) ^ 2) ^ (Tr n 0 L + 1) *
            (2 * K * (1 + 2 * Real.pi * |δ| * (3 * L ^ 2 + 3 * L)) ^ (2 * K))) *
          D8TheoremRpoly.U2norm (n - 1) (fun x : ℤ => ((Λ x.toNat : ℝ) : ℂ) - (f x.toNat : ℂ)) +
        (Real.sqrt (0.73 * n * L) * Real.sqrt (2 * (n + 1)) + c * (2 * (n + 1))) *
          (4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * L / K) ^ K := by
  refine (lam_to_tilde h5 (by omega) hn hL hK _ δ f hf0 hfc).trans (add_le_add_left ?_ _)
  set g : ℤ → ℂ := fun x : ℤ => ((Λ x.toNat : ℝ) : ℂ) - (f x.toNat : ℂ) with hg
  have hsum : ∑ m ∈ range n, ((Λ m : ℂ) - f m) * Hk n K ((ν : ℝ) / 2) δ m =
      ∑ m ∈ Icc 1 (n - 1), g m * Ht n L K ν δ m := by
    rw [← sum_subset (s₁ := Icc 1 (n - 1)) (s₂ := range n)
      (fun x hx => by simp only [mem_Icc] at hx; simp only [mem_range]; omega)
      (fun x hx hx' => ?_)]
    · refine sum_congr rfl fun m hm => ?_
      have hm' : m ≤ n := by simp only [mem_Icc] at hm; omega
      rw [Ht_eq hL hn ν δ hm', hg]
      simp only [Int.toNat_natCast]
    · have : x = 0 := by simp only [mem_Icc, mem_range] at hx hx'; omega
      subst this
      simp [hfz]
  rw [hsum]
  refine (D8TheoremRpoly3.sum_mul_le_U2 (n - 1) L (by omega) (by omega) g _).trans ?_
  have hW := W_Ht_le hL hn K ν δ
  have hU := U2norm_nonneg (n - 1) g
  have hc : (0 : ℝ) ≤ 2 ^ ((1 : ℝ) / 4) * ((n - 1 : ℕ) : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hc) hU

end DigitSums.D8TheoremRpoly4

#print axioms DigitSums.D8TheoremRpoly4.Tsum_repr
#print axioms DigitSums.D8TheoremRpoly4.Tsum_exp_le
#print axioms DigitSums.D8TheoremRpoly4.sum_abs_pow_le
#print axioms DigitSums.D8TheoremRpoly4.sum_rho_le
#print axioms DigitSums.D8TheoremRpoly4.sum_rho_sq_le
#print axioms DigitSums.D8TheoremRpoly4.sum_vonMangoldt_sq_le
#print axioms DigitSums.D8TheoremRpoly4.sum_weight_rho_le
#print axioms DigitSums.D8TheoremRpoly4.sum_Lam_rho_le
#print axioms DigitSums.D8TheoremRpoly4.Sn_sub_Sw_le
#print axioms DigitSums.D8TheoremRpoly4.lam_to_tilde
#print axioms DigitSums.D8TheoremRpoly4.W_Yt_le
#print axioms DigitSums.D8TheoremRpoly4.W_PK_le
#print axioms DigitSums.D8TheoremRpoly4.W_Ht_le
#print axioms DigitSums.D8TheoremRpoly4.lam_to_tilde_U2
