import DigitSums.TheoremR

/-!
# Paper III, Theorem R: asymptotic helpers

Limits along `L → ∞` (`L ∈ ℕ`) used to show that the errors of `bound_fixed_n` are
`o(2^L/√L)`. Also here: `theoremR_core` (Theorem R for one `n` from explicit inequalities), the
explicit bounds `LBR` and `LBS`, the cosh moment bound `E3q_le`, `ELq_le` and `main_term_lower`.
-/

namespace DigitSums

open Filter Topology Real Finset ArithmeticFunction

/-- `(log L)^r / L^s → 0` for `s > 0`. -/
theorem tendsto_logrpow_div_rpow (r : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun L : ℕ => Real.log L ^ r / (L : ℝ) ^ s) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

/-- `L^k e^{-c√L} → 0` for `c > 0`. -/
theorem tendsto_pow_mul_exp_neg_sqrt (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℕ => (L : ℝ) ^ k * Real.exp (-(c * Real.sqrt L))) atTop (𝓝 0) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop (2 * k) hc).tendsto_div_nhds_zero
  have hs : Tendsto (fun L : ℕ => Real.sqrt L) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop |>.congr
      fun L => by simp [Real.sqrt_eq_rpow]
  refine (h.comp hs).congr' (Eventually.of_forall fun L => ?_)
  simp only [Function.comp]
  rw [Real.exp_neg, div_eq_mul_inv]
  rw [show Real.sqrt L ^ (2 * k) = (Real.sqrt L ^ 2) ^ k by rw [pow_mul], Real.sq_sqrt (Nat.cast_nonneg L)]

/-- Eventually `x ≤ ε` along a sequence tending to `0`. -/
theorem eventually_le_of_tendsto_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ L in atTop, f L ≤ ε :=
  (hf.eventually (gt_mem_nhds hε)).mono fun _ h => h.le

/-- The explicit lower bound of Theorem R for one `n` (with `|G| ≥ 2^L/16 - r 2^{L-T}` and
`|V| ≤ 2^{|W|}` inserted). -/
noncomputable def LBR (L T μ q₀ K wc wl ℓ r n : ℕ) (η t B c₁ K₁ C c₄ : ℝ) : ℝ :=
  (1 - 2 * ((wc + 2 * μ : ℕ) : ℝ) * (((wc + 2 * μ : ℕ) : ℝ) + 1) / ℓ) / Real.sqrt (2 * ℓ + 2) *
      (2 * ((2 : ℝ) ^ L / 16 - r * 2 ^ (L - T)) - 2 ^ wc * (1 + 2 ^ q₀ * EJq L C c₄)) -
    (4 * η + 2 / ((2 ^ L : ℕ) : ℝ)) * (4 * Real.pi * η * (2 * μ) * (6 * 2 ^ L) +
      2 ^ wc * (L + E12q (L - μ) wl ℓ q₀ K η B + L * Real.log 2) +
      4 * E3q ℓ K η t * (2 ^ wc * (6 * 2 ^ L))) -
    2 ^ wc * ELq L wc n c₁ K₁ η -
    Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓ)) * (2 ^ wc * (6 * 2 ^ L))

open Classical in
/-- **Theorem R for one `n`, from explicit inequalities**: with the parameters chosen and the
explicit bound `LBR` exceeding `2^L/(12√L)` plus the prime powers, the conclusion of Theorem R
holds for `n`. -/
theorem theoremR_core {c₁ K₁ C₂ c₃ c₄ C : ℝ} (hP1 : P1K c₁ K₁) (hK₁ : 0 ≤ K₁) (hc₁ : 0 ≤ c₁)
    (hP2 : P2K C₂) (hC₂ : 0 ≤ C₂) (hPNT : PNT2K c₃ c₄ C) (hC : 0 ≤ C) (hc₃ : 0 < c₃)
    (hc₄ : 0 ≤ c₄) {n T μ q₀ K : ℕ} {η t : ℝ}
    (hn3 : 3 ≤ n) (hmer : ¬ ∃ k, Odd k ∧ n = 2 ^ k - 1) (hpow : ¬ ∃ j, n = 4 ^ j)
    (hT : 1 ≤ T) (hμ1 : 1 ≤ μ) (hq0 : q₀ ≤ μ) (hμq : μ ≤ 4 * q₀) (hμT : μ + T ≤ n.size)
    (hfree : ∀ k, IsRunStart n k → 1 ≤ k → ¬ (n.size - μ < k + T ∧ 4 * k < 4 * n.size - μ))
    (hμexp : (2 : ℝ) ^ μ ≤ Real.exp (c₃ * Real.sqrt (n.size * Real.log 2 / 2)))
    (hη : 0 ≤ η) (hη1 : 2 * Real.pi * η ≤ 1) (ht : 0 < t)
    (hbig : (Wset n n.size T).card + 2 * μ ≤ (Iset n T μ (n.size - μ)).card)
    (hcm : 0 ≤ (1 - 2 * (((Wset n n.size T).card + 2 * μ : ℕ) : ℝ) *
        (((Wset n n.size T).card + 2 * μ : ℕ) + 1) / (Iset n T μ (n.size - μ)).card) /
        Real.sqrt (2 * (Iset n T μ (n.size - μ)).card + 2))
    (hfinal : (2 : ℝ) ^ n.size / (12 * Real.sqrt n.size) +
        Real.sqrt (n - 1 : ℕ) * Nat.log 2 (n - 1) * Real.log (n - 1 : ℕ) ≤
      LBR n.size T μ q₀ K (Wset n n.size T).card (Wlow n n.size T (n.size - μ)).card
        (Iset n T μ (n.size - μ)).card ((range n.size).filter (fun k => IsRunStart n k)).card n
        η t (max (max (2 * n.size * Real.log 2) (2 ^ μ * (C * 2 ^ n.size *
          Real.exp (-(c₄ * Real.sqrt (n.size * Real.log 2 / 2))) + 7 * Real.sqrt (2 ^ n.size)) +
          n.size * Real.log 2)) (2 * (C₂ * (n.size : ℝ) ^ 4 * (2 ^ n.size / Real.sqrt (2 ^ μ) +
          ((2 : ℝ) ^ n.size) ^ (4 / 5 : ℝ) + Real.sqrt (2 ^ n.size) *
          Real.sqrt (2 ^ (n.size - μ)))))) c₁ K₁ C c₄) :
    (2 : ℝ) ^ n.size / (12 * Real.sqrt n.size) ≤
      ∑ p ∈ (range n).filter (fun p => p.Prime ∧ s p = s (n - p)), Real.log p := by
  set L := n.size with hLdef
  set B : ℝ := max (max (2 * L * Real.log 2) (2 ^ μ * (C * 2 ^ L *
          Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) + 7 * Real.sqrt (2 ^ L)) +
          L * Real.log 2)) (2 * (C₂ * (L : ℝ) ^ 4 * (2 ^ L / Real.sqrt (2 ^ μ) +
          ((2 : ℝ) ^ L) ^ (4 / 5 : ℝ) + Real.sqrt (2 ^ L) * Real.sqrt (2 ^ (L - μ))))) with hBdef
  have hlam1 : 1 ≤ L - μ := by omega
  have hsplit := W_low_or_top (n := n) (L := L) (T := T) (μ := μ) (q₀ := q₀) (by omega) hμq hfree
  have hkq : (2 : ℝ) ^ 1 ≤ Real.exp (c₃ * Real.sqrt (L * Real.log 2 / 2)) :=
    le_trans (pow_le_pow_right₀ (by norm_num) hμ1) hμexp
  have hTr : ∀ y x : ℕ, y ≤ x → x ≤ 2 ^ L → ∀ (F : ℕ → ℂ) (M : ℝ), HasExp (2 ^ (L - μ)) F M →
      ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * F u - (psiJ y x : ℂ) * EV (L - μ) F‖ ≤ M * B :=
    fun y x hyx hx F M hF => transfer hPNT hC hc₃ hc₄ hP2 hC₂ hlam1 hyx hx hμexp
      (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
      (le_max_right _ _) hF
  have hB0 : 0 ≤ B := le_trans (by positivity) (le_max_of_le_left (le_max_left _ _))
  have hbf := bound_fixed_n hP1 hK₁ hc₁ hPNT hC hc₃ hc₄ hn3 hT hμ1 hq0 hμT hsplit hkq hB0 hTr
    hη hη1 ht K hbig hcm
  set G := (range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u) ∧ InC n L T u) with hG
  have hcg := count_good (by omega) hmer hpow T
  have hcgR : (2 : ℝ) ^ L ≤ 16 * ((G.card : ℝ) +
      ((range L).filter (fun k => IsRunStart n k)).card * 2 ^ (L - T)) := by
    have : 2 ^ L ≤ 16 * (G.card + ((range L).filter (fun k => IsRunStart n k)).card *
        2 ^ (L - T)) := hcg
    exact_mod_cast this
  have hV := card_keys_le n L T G
  have hVR : ((G.image (key n L T)).card : ℝ) ≤ 2 ^ (Wset n L T).card := by exact_mod_cast hV
  set cm : ℝ := (1 - 2 * (((Wset n L T).card + 2 * μ : ℕ) : ℝ) *
        (((Wset n L T).card + 2 * μ : ℕ) + 1) / (Iset n T μ (L - μ)).card) /
        Real.sqrt (2 * (Iset n T μ (L - μ)).card + 2) with hcmdef
  set f : ℝ := 4 * η + 2 / ((2 ^ L : ℕ) : ℝ) with hf
  have hf0 : 0 ≤ f := by positivity
  have hEJ : 0 ≤ EJq L C c₄ := by unfold EJq; positivity
  have hE12 : 0 ≤ E12q (L - μ) (Wlow n L T (L - μ)).card (Iset n T μ (L - μ)).card q₀ K η B := by
    unfold E12q; positivity
  have hE3 : 0 ≤ E3q (Iset n T μ (L - μ)).card K η t := by unfold E3q; positivity
  have hEL : 0 ≤ ELq L (Wset n L T).card n c₁ K₁ η := by
    unfold ELq
    have : (0 : ℝ) ≤ Real.log (n - 1 : ℕ) := Real.log_nonneg (by
      have : 1 ≤ n - 1 := by omega
      exact_mod_cast this)
    positivity
  have hX : (0 : ℝ) ≤ 6 * 2 ^ L := by positivity
  set Vn : ℝ := ((G.image (key n L T)).card : ℝ)
  set Vm : ℝ := 2 ^ (Wset n L T).card
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hVR
    (by positivity : (0 : ℝ) ≤ 1 + 2 ^ q₀ * EJq L C c₄)) hcm
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hVR
    (by positivity : (0 : ℝ) ≤ L + E12q (L - μ) (Wlow n L T (L - μ)).card
      (Iset n T μ (L - μ)).card q₀ K η B + L * Real.log 2)) hf0
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hVR hX) (by positivity : (0 : ℝ) ≤
      4 * E3q (Iset n T μ (L - μ)).card K η t)) hf0
  have h5 := mul_le_mul_of_nonneg_right hVR hEL
  have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hVR hX)
    (Real.exp_pos (-(Real.pi ^ 2 * η ^ 2 * (Iset n T μ (L - μ)).card))).le
  have h2 : cm * (2 * ((2 : ℝ) ^ L / 16 - ((range L).filter (fun k => IsRunStart n k)).card *
      2 ^ (L - T))) ≤ cm * (2 * (G.card : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hcm
    linarith
  have hpr := primes_from_Lambda n
  have hnp := sum_nonprime_Icc (n - 1)
  unfold LBR at hfinal
  linarith

/-- `Σ_{k<N} z^k/k! ≤ N · max(1, z)^N` for `z ≥ 0`. -/
theorem sum_pow_div_fact_le {z : ℝ} (hz : 0 ≤ z) (N : ℕ) :
    ∑ k ∈ range N, z ^ k / (k.factorial : ℝ) ≤ N * max 1 z ^ N := by
  calc ∑ k ∈ range N, z ^ k / (k.factorial : ℝ) ≤ ∑ k ∈ range N, max 1 z ^ N := by
        apply sum_le_sum; intro k hk
        rw [mem_range] at hk
        have h1 : z ^ k / (k.factorial : ℝ) ≤ z ^ k :=
          div_le_self (pow_nonneg hz k) (by exact_mod_cast Nat.factorial_pos k)
        have h2 : z ^ k ≤ max 1 z ^ k := pow_le_pow_left₀ hz (le_max_right _ _) k
        have h3 : max 1 z ^ k ≤ max 1 z ^ N := pow_le_pow_right₀ (le_max_left _ _) hk.le
        linarith
    _ = N * max 1 z ^ N := by rw [sum_const, card_range, nsmul_eq_mul]

/-- `z^N/N! ≤ max(1, z)^N`. -/
theorem pow_div_fact_le {z : ℝ} (hz : 0 ≤ z) (N : ℕ) : z ^ N / (N.factorial : ℝ) ≤ max 1 z ^ N :=
  (div_le_self (pow_nonneg hz N) (by exact_mod_cast Nat.factorial_pos N)).trans
    (pow_le_pow_left₀ hz (le_max_right _ _) N)

/-- The moment error with `t = √(8K/ℓ)`: `E3q ≤ (2π²η²ℓe/K)^K`. -/
theorem E3q_le {ℓ K : ℕ} (hℓ : 1 ≤ ℓ) (hK : 1 ≤ K) (η : ℝ) :
    E3q ℓ K η (Real.sqrt (8 * K / ℓ)) ≤ (2 * Real.pi ^ 2 * η ^ 2 * ℓ * Real.exp 1 / K) ^ K := by
  unfold E3q
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  set t := Real.sqrt (8 * K / ℓ) with htdef
  have ht2 : t ^ 2 = 8 * K / ℓ := Real.sq_sqrt (by positivity)
  have htpos : 0 < t := Real.sqrt_pos.2 (by positivity)
  have hcosh : Real.cosh (t / 2) ^ ℓ ≤ Real.exp K := by
    calc Real.cosh (t / 2) ^ ℓ ≤ Real.exp ((t / 2) ^ 2 / 2) ^ ℓ :=
          pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) ℓ
      _ = Real.exp K := by
          rw [← Real.exp_nat_mul]; congr 1
          rw [div_pow, ht2]; field_simp; ring
  have hpow : (2 * Real.pi * (2 * η) / t) ^ (2 * K) = (2 * Real.pi ^ 2 * η ^ 2 * ℓ / K) ^ K := by
    rw [pow_mul, div_pow, ht2]
    congr 1
    field_simp
    ring
  rw [hpow]
  calc (2 * Real.pi ^ 2 * η ^ 2 * ℓ / K) ^ K * Real.cosh (t / 2) ^ ℓ
      ≤ (2 * Real.pi ^ 2 * η ^ 2 * ℓ / K) ^ K * Real.exp K :=
        mul_le_mul_of_nonneg_left hcosh (by positivity)
    _ = (2 * Real.pi ^ 2 * η ^ 2 * ℓ * Real.exp 1 / K) ^ K := by
        rw [show Real.exp K = Real.exp 1 ^ K by rw [← Real.exp_nat_mul, mul_one], ← mul_pow]
        congr 1; ring

/-- `E12q` is monotone in `|W_low|` and in `ℓ`. -/
theorem E12q_mono {lam0 wl w ℓ ℓ' q₀ K : ℕ} {η B : ℝ} (hη : 0 ≤ η) (hB : 0 ≤ B) (hw : wl ≤ w)
    (hℓ : ℓ ≤ ℓ') : E12q lam0 wl ℓ q₀ K η B ≤ E12q lam0 w ℓ' q₀ K η B := by
  unfold E12q
  have hbase : (1 : ℝ) ≤ ((lam0 : ℕ) : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) lam0; linarith
  have hp : (((lam0 : ℕ) : ℝ) + 2) ^ wl ≤ (((lam0 : ℕ) : ℝ) + 2) ^ w := pow_le_pow_right₀ hbase hw
  have hz0 : 0 ≤ 2 * Real.pi * (2 * η) * ((ℓ : ℝ) * ((lam0 : ℕ) + 2)) := by positivity
  have hz : 2 * Real.pi * (2 * η) * ((ℓ : ℝ) * ((lam0 : ℕ) + 2)) ≤
      2 * Real.pi * (2 * η) * ((ℓ' : ℝ) * ((lam0 : ℕ) + 2)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast hℓ
  have hs : ∑ k ∈ range (2 * K), (2 * Real.pi * (2 * η) * ((ℓ : ℝ) * ((lam0 : ℕ) + 2))) ^ k /
      (k.factorial : ℝ) ≤ ∑ k ∈ range (2 * K), (2 * Real.pi * (2 * η) * ((ℓ' : ℝ) *
        ((lam0 : ℕ) + 2))) ^ k / (k.factorial : ℝ) :=
    sum_le_sum fun k _ => div_le_div_of_nonneg_right (pow_le_pow_left₀ hz0 hz k) (Nat.cast_nonneg _)
  have hq : (2 * Real.pi * (2 * η) * ((ℓ : ℝ) * ((lam0 : ℕ) + 2))) ^ (2 * K) /
      ((2 * K).factorial : ℝ) ≤ (2 * Real.pi * (2 * η) * ((ℓ' : ℝ) * ((lam0 : ℕ) + 2))) ^ (2 * K) /
      ((2 * K).factorial : ℝ) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hz0 hz _) (Nat.cast_nonneg _)
  have hs0 : 0 ≤ ∑ k ∈ range (2 * K), (2 * Real.pi * (2 * η) * ((ℓ : ℝ) * ((lam0 : ℕ) + 2))) ^ k /
      (k.factorial : ℝ) := sum_nonneg fun _ _ => by positivity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (mul_le_mul hp hs hs0 (by positivity)) hB
  · exact mul_le_mul_of_nonneg_right (mul_le_mul hp hq (by positivity) (by positivity)) hB

/-- The simplified lower bound, in terms of `L`, `μ`, `w ≥ |W|`, `r₀ ≥ r` and `ℓ_min ≤ ℓ′`. -/
noncomputable def LBS (L T μ q₀ K w r₀ ℓmin n : ℕ) (η B c₁ K₁ C c₄ : ℝ) : ℝ :=
  (1 - 2 * ((w + 2 * μ : ℕ) : ℝ) * (((w + 2 * μ : ℕ) : ℝ) + 1) / ℓmin) / Real.sqrt (2 * L + 2) *
      (2 * ((2 : ℝ) ^ L / 16 - r₀ * 2 ^ (L - T))) -
    2 ^ w * (1 + 2 ^ q₀ * EJq L C c₄) -
    (4 * η + 2 / ((2 ^ L : ℕ) : ℝ)) * (4 * Real.pi * η * (2 * μ) * (6 * 2 ^ L) +
      2 ^ w * (L + E12q (L - μ) w L q₀ K η B + L * Real.log 2) +
      4 * (2 * Real.pi ^ 2 * η ^ 2 * L * Real.exp 1 / K) ^ K * (2 ^ w * (6 * 2 ^ L))) -
    2 ^ w * ELq L w n c₁ K₁ η -
    Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓmin)) * (2 ^ w * (6 * 2 ^ L))

/-- `LBS ≤ LBR` under the bounds `|W| ≤ w`, `|W_low| ≤ w`, `ℓ_min ≤ ℓ ≤ L`, `r ≤ r₀`. -/
theorem LBS_le_LBR {L T μ q₀ K wc wl w ℓ ℓmin r r₀ n : ℕ} {η B c₁ K₁ C c₄ : ℝ}
    (hwc : wc ≤ w) (hwl : wl ≤ w) (hℓmin : 1 ≤ ℓmin) (hℓ1 : ℓmin ≤ ℓ) (hℓL : ℓ ≤ L) (hr : r ≤ r₀)
    (hK : 1 ≤ K) (hη : 0 ≤ η) (hB : 0 ≤ B) (hK₁ : 0 ≤ K₁) (hC : 0 ≤ C) (hn : 2 ≤ n)
    (hnum : 0 ≤ 1 - 2 * ((w + 2 * μ : ℕ) : ℝ) * (((w + 2 * μ : ℕ) : ℝ) + 1) / ℓmin)
    (hg : 0 ≤ (2 : ℝ) ^ L / 16 - r₀ * 2 ^ (L - T)) :
    LBS L T μ q₀ K w r₀ ℓmin n η B c₁ K₁ C c₄ ≤
      LBR L T μ q₀ K wc wl ℓ r n η (Real.sqrt (8 * K / ℓ)) B c₁ K₁ C c₄ := by
  unfold LBS LBR
  have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓmin.trans hℓ1
  have hℓminR : (1 : ℝ) ≤ ℓmin := by exact_mod_cast hℓmin
  have hℓ1R : (ℓmin : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
  have hℓLR : (ℓ : ℝ) ≤ L := by exact_mod_cast hℓL
  have hsS' : ((wc + 2 * μ : ℕ) : ℝ) ≤ ((w + 2 * μ : ℕ) : ℝ) := by
    exact_mod_cast (by omega : wc + 2 * μ ≤ w + 2 * μ)
  set S : ℝ := ((w + 2 * μ : ℕ) : ℝ)
  set s0 : ℝ := ((wc + 2 * μ : ℕ) : ℝ)
  have hsS : s0 ≤ S := hsS'
  have hs0 : 0 ≤ s0 := Nat.cast_nonneg _
  -- `c_m`
  have hnumA : 1 - 2 * S * (S + 1) / ℓmin ≤ 1 - 2 * s0 * (s0 + 1) / ℓ := by
    have : 2 * s0 * (s0 + 1) / ℓ ≤ 2 * S * (S + 1) / ℓmin := by
      calc 2 * s0 * (s0 + 1) / ℓ ≤ 2 * S * (S + 1) / ℓ :=
            div_le_div_of_nonneg_right (by nlinarith) (by linarith)
        _ ≤ 2 * S * (S + 1) / ℓmin := div_le_div_of_nonneg_left (by positivity) (by linarith) hℓ1R
    linarith
  have hsqA : Real.sqrt (2 * ℓ + 2) ≤ Real.sqrt (2 * L + 2) := Real.sqrt_le_sqrt (by linarith)
  have hsq1 : 1 ≤ Real.sqrt (2 * ℓ + 2) := Real.one_le_sqrt.2 (by linarith)
  have hcmS : (1 - 2 * S * (S + 1) / ℓmin) / Real.sqrt (2 * L + 2) ≤
      (1 - 2 * s0 * (s0 + 1) / ℓ) / Real.sqrt (2 * ℓ + 2) :=
    div_le_div₀ (by linarith) hnumA (by linarith) hsqA
  have hcm1 : (1 - 2 * s0 * (s0 + 1) / ℓ) / Real.sqrt (2 * ℓ + 2) ≤ 1 := by
    rw [div_le_one (by linarith)]
    have : 0 ≤ 2 * s0 * (s0 + 1) / ℓ := by positivity
    linarith
  have hcmS0 : 0 ≤ (1 - 2 * S * (S + 1) / ℓmin) / Real.sqrt (2 * L + 2) := by positivity
  -- the main term
  have hgr : (2 : ℝ) ^ L / 16 - r₀ * 2 ^ (L - T) ≤ (2 : ℝ) ^ L / 16 - r * 2 ^ (L - T) := by
    have : (r : ℝ) ≤ r₀ := by exact_mod_cast hr
    have := mul_le_mul_of_nonneg_right this (pow_pos (two_pos (α := ℝ)) (L - T)).le
    linarith
  have hEJ : 0 ≤ EJq L C c₄ := by unfold EJq; positivity
  have hpw : (2 : ℝ) ^ wc ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) hwc
  have ha : 0 ≤ 1 + 2 ^ q₀ * EJq L C c₄ := by positivity
  have hM1 := mul_le_mul hcmS (mul_le_mul_of_nonneg_left hgr (by norm_num : (0 : ℝ) ≤ 2))
    (by positivity) (le_trans hcmS0 hcmS)
  have hM2 : (1 - 2 * s0 * (s0 + 1) / ℓ) / Real.sqrt (2 * ℓ + 2) * (2 ^ wc * (1 + 2 ^ q₀ * EJq L C c₄)) ≤
      2 ^ w * (1 + 2 ^ q₀ * EJq L C c₄) := by
    calc _ ≤ 1 * (2 ^ wc * (1 + 2 ^ q₀ * EJq L C c₄)) :=
          mul_le_mul_of_nonneg_right hcm1 (by positivity)
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hpw ha
  -- the small-frequency errors
  have hf0 : 0 ≤ 4 * η + 2 / ((2 ^ L : ℕ) : ℝ) := by positivity
  have hE12 := E12q_mono (lam0 := L - μ) (q₀ := q₀) (K := K) hη hB hwl hℓL
  have hE3 := E3q_le (ℓ := ℓ) (K := K) (by omega) hK η
  have hE3' : (2 * Real.pi ^ 2 * η ^ 2 * ℓ * Real.exp 1 / K) ^ K ≤
      (2 * Real.pi ^ 2 * η ^ 2 * L * Real.exp 1 / K) ^ K := by
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 0 ≤ 2 * Real.pi ^ 2 * η ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓLR this) (Real.exp_pos 1).le
  have hE12a : 0 ≤ E12q (L - μ) wl ℓ q₀ K η B := by unfold E12q; positivity
  have hE3a : 0 ≤ E3q ℓ K η (Real.sqrt (8 * K / ℓ)) := by unfold E3q; positivity
  have hF : 4 * Real.pi * η * (2 * μ) * (6 * 2 ^ L) +
      2 ^ wc * (L + E12q (L - μ) wl ℓ q₀ K η B + L * Real.log 2) +
      4 * E3q ℓ K η (Real.sqrt (8 * K / ℓ)) * (2 ^ wc * (6 * 2 ^ L)) ≤
      4 * Real.pi * η * (2 * μ) * (6 * 2 ^ L) +
      2 ^ w * (L + E12q (L - μ) w L q₀ K η B + L * Real.log 2) +
      4 * (2 * Real.pi ^ 2 * η ^ 2 * L * Real.exp 1 / K) ^ K * (2 ^ w * (6 * 2 ^ L)) := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have t1 : 2 ^ wc * (L + E12q (L - μ) wl ℓ q₀ K η B + L * Real.log 2) ≤
        2 ^ w * (L + E12q (L - μ) w L q₀ K η B + L * Real.log 2) :=
      mul_le_mul hpw (by linarith) (by positivity) (by positivity)
    have t2 : 4 * E3q ℓ K η (Real.sqrt (8 * K / ℓ)) * (2 ^ wc * (6 * 2 ^ L)) ≤
        4 * (2 * Real.pi ^ 2 * η ^ 2 * L * Real.exp 1 / K) ^ K * (2 ^ w * (6 * 2 ^ L)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hpw (by positivity)) (by positivity)
        (by positivity)
    linarith
  have hFF := mul_le_mul_of_nonneg_left hF hf0
  -- the large frequencies and the tail
  have hEL : ELq L wc n c₁ K₁ η ≤ ELq L w n c₁ K₁ η := by
    unfold ELq
    apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) L]) hwc)
    have : (0 : ℝ) ≤ Real.log (n - 1 : ℕ) := Real.log_nonneg (by
      have : 1 ≤ n - 1 := by omega
      exact_mod_cast this)
    positivity
  have hEL0 : 0 ≤ ELq L wc n c₁ K₁ η := by
    unfold ELq
    have : (0 : ℝ) ≤ Real.log (n - 1 : ℕ) := Real.log_nonneg (by
      have : 1 ≤ n - 1 := by omega
      exact_mod_cast this)
    positivity
  have hEL' := mul_le_mul hpw hEL hEL0 (by positivity)
  have hexp : Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓ)) ≤ Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓmin)) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg (Real.pi * η)])
  have hT' := mul_le_mul hexp (mul_le_mul_of_nonneg_right hpw (by positivity : (0 : ℝ) ≤ 6 * 2 ^ L))
    (by positivity) (Real.exp_pos _).le
  linarith

/-- `⌈(log L)^3⌉₊ / L → 0` and polynomial variants: `(c₀ + c₁ ⌈(log L)^3⌉₊)^k / L → 0` for `k ≤ 2`
reduce to `(log L)^6 / L → 0`. -/
theorem tendsto_logcube_sq_div (a b : ℝ) :
    Tendsto (fun L : ℕ => (a + b * Real.log L ^ 3) ^ 2 / (L : ℝ)) atTop (𝓝 0) := by
  have h6 := tendsto_logrpow_div_rpow 6 (s := 1) one_pos
  have h3 := tendsto_logrpow_div_rpow 3 (s := 1) one_pos
  have h0 : Tendsto (fun L : ℕ => (1 : ℝ) / L) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hsum := ((h0.const_mul (a ^ 2)).add (h3.const_mul (2 * a * b))).add (h6.const_mul (b ^ 2))
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with L hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  simp only [Real.rpow_one, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp
  ring

/-- **The main term** (proof of Theorem R, "Summing over the patterns"): with `2^T ≥ 1024 r₀`,
`T ≤ L`, `L ≥ 1000` and `2S(S+1)/ℓ_min ≤ 1/500`, the main term is at least `0.0866 · 2^L/√L`;
`(1 - 1/64)/(8√2) = 0.0870…`. -/
theorem main_term_lower {L T r₀ : ℕ} {δ : ℝ} (hT : 1024 * r₀ ≤ 2 ^ T) (hTL : T ≤ L)
    (hL : 1000 ≤ L) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 500) :
    0.0866 * ((2 : ℝ) ^ L / Real.sqrt L) ≤
      (1 - δ) / Real.sqrt (2 * L + 2) * (2 * ((2 : ℝ) ^ L / 16 - r₀ * 2 ^ (L - T))) := by
  have hLR : (1000 : ℝ) ≤ L := by exact_mod_cast hL
  have hX : (0 : ℝ) < 2 ^ L := by positivity
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
  -- `r₀ 2^{L-T} ≤ 2^L / 1024`
  have hr : (r₀ : ℝ) * 2 ^ (L - T) ≤ 2 ^ L / 1024 := by
    have h1 : ((1024 * r₀ : ℕ) : ℝ) ≤ ((2 ^ T : ℕ) : ℝ) := by exact_mod_cast hT
    push_cast at h1
    have h2 : (2 : ℝ) ^ L = 2 ^ T * 2 ^ (L - T) := by rw [← pow_add, Nat.add_sub_cancel' hTL]
    rw [h2]
    have : (0 : ℝ) ≤ 2 ^ (L - T) := by positivity
    nlinarith
  have hbr : 63 / 512 * (2 : ℝ) ^ L ≤ 2 * ((2 : ℝ) ^ L / 16 - r₀ * 2 ^ (L - T)) := by linarith
  -- `√(2L+2) ≤ 1.4150 √L`
  have hsq : Real.sqrt (2 * L + 2) ≤ 1.4150 * Real.sqrt L := by
    rw [show (1.4150 : ℝ) * Real.sqrt L = Real.sqrt (1.4150 ^ 2 * L) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hs2 : 0 < Real.sqrt (2 * L + 2) := Real.sqrt_pos.2 (by linarith)
  have hfac : 0.998 / (1.4150 * Real.sqrt L) ≤ (1 - δ) / Real.sqrt (2 * L + 2) :=
    div_le_div₀ (by linarith) (by linarith) hs2 hsq
  have hfac0 : 0 ≤ 0.998 / (1.4150 * Real.sqrt L) := by positivity
  calc 0.0866 * ((2 : ℝ) ^ L / Real.sqrt L)
      ≤ 0.998 / (1.4150 * Real.sqrt L) * (63 / 512 * (2 : ℝ) ^ L) := by
        rw [show (0.998 : ℝ) / (1.4150 * Real.sqrt L) * (63 / 512 * 2 ^ L) =
          (0.998 * (63 / 512) / 1.4150) * (2 ^ L / Real.sqrt L) by field_simp]
        apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ (1 - δ) / Real.sqrt (2 * L + 2) * (2 * ((2 : ℝ) ^ L / 16 - r₀ * 2 ^ (L - T))) :=
        mul_le_mul hfac hbr (by positivity) (le_trans hfac0 hfac)

/-- `A L^{-p} ≤ ε/√L` eventually, for `p > 1/2`. -/
theorem eventually_rpow_small {A ε p : ℝ} (hε : 0 < ε) (hp : 1 / 2 < p) :
    ∀ᶠ L : ℕ in atTop, A * (L : ℝ) ^ (-p) ≤ ε / Real.sqrt L := by
  have h : Tendsto (fun L : ℕ => A * (L : ℝ) ^ (1 / 2 - p)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < p - 1 / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul A
    simp only [mul_zero] at this
    refine this.congr fun L => ?_
    simp only [Function.comp, neg_sub]
  filter_upwards [eventually_le_of_tendsto_zero h hε, eventually_ge_atTop 1] with L hL hL1
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL1
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.2 hLR
  rw [le_div_iff₀ hs]
  calc A * (L : ℝ) ^ (-p) * Real.sqrt L = A * (L : ℝ) ^ (1 / 2 - p) := by
        rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hLR]; ring_nf
    _ ≤ ε := hL

/-- The tail of the model integral with `η = K₂ √(log L / L)` and `ℓ_min ≥ L/2`:
`e^{-π²η²ℓ_min} ≤ L^{-π²K₂²/2}`. -/
theorem exp_tail_le {L ℓmin : ℕ} {K₂ : ℝ} (hL : 1 ≤ L) (hℓ : (L : ℝ) / 2 ≤ ℓmin) :
    Real.exp (-(Real.pi ^ 2 * (K₂ * Real.sqrt (Real.log L / L)) ^ 2 * ℓmin)) ≤
      (L : ℝ) ^ (-(Real.pi ^ 2 * K₂ ^ 2 / 2)) := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  rw [Real.rpow_def_of_pos hLR, mul_pow, Real.sq_sqrt (by positivity)]
  apply Real.exp_le_exp.2
  have h1 : Real.pi ^ 2 * K₂ ^ 2 / 2 * Real.log L ≤
      Real.pi ^ 2 * (K₂ ^ 2 * (Real.log L / L)) * ℓmin := by
    have h2 : Real.log L / 2 ≤ Real.log L / L * ℓmin := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hLR]
      nlinarith
    have h3 : 0 ≤ Real.pi ^ 2 * K₂ ^ 2 := by positivity
    nlinarith
  linarith

/-- **The large frequencies**: with `η = K₂ √(log L/L)`, `4c₁η² ≤ 1` and
`4c₁K₂² log 2 ≥ w + 6`, for `2 ≤ n ≤ 2^L`: `E_L ≤ 3^w K₁ 2^L L^{-2}`. -/
theorem ELq_le {L w n : ℕ} {c₁ K₁ K₂ : ℝ} (hL : 1 ≤ L) (hn : 2 ≤ n) (hnX : n ≤ 2 ^ L)
    (hc₁ : 0 ≤ c₁) (hK₁ : 0 ≤ K₁)
    (ha : 4 * c₁ * (K₂ * Real.sqrt (Real.log L / L)) ^ 2 ≤ 1)
    (hK₂ : (w : ℝ) + 6 ≤ 4 * c₁ * K₂ ^ 2 * Real.log 2) :
    ELq L w n c₁ K₁ (K₂ * Real.sqrt (Real.log L / L)) ≤ 3 ^ w * K₁ * (2 ^ L * (L : ℝ) ^ (-2 : ℝ)) := by
  unfold ELq
  set η := K₂ * Real.sqrt (Real.log L / L) with hη
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hLR
  have hl2 := Real.log_two_lt_d9
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set a := 4 * c₁ * η ^ 2 with hadef
  have ha0 : 0 ≤ a := by positivity
  have hm1 : (1 : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
  have hmX : ((n - 1 : ℕ) : ℝ) ≤ 2 ^ L := by exact_mod_cast (by omega : n - 1 ≤ 2 ^ L)
  -- `log (n - 1) ≤ L`
  have hlog : Real.log (n - 1 : ℕ) ≤ L := by
    have := Real.log_le_log (by linarith) hmX
    rw [Real.log_pow] at this
    nlinarith
  have hlog0 : 0 ≤ Real.log (n - 1 : ℕ) := Real.log_nonneg hm1
  have hlog4 : Real.log (n - 1 : ℕ) ^ 4 ≤ (L : ℝ) ^ 4 := pow_le_pow_left₀ hlog0 hlog 4
  -- `(n-1)^{1-a} ≤ X^{1-a} = X · L^{-4c₁K₂² log 2}`
  have hpow1 : ((n - 1 : ℕ) : ℝ) ^ (1 - a) ≤ ((2 : ℝ) ^ L) ^ (1 - a) :=
    Real.rpow_le_rpow (by linarith) hmX (by linarith)
  have hXa : ((2 : ℝ) ^ L) ^ (1 - a) = 2 ^ L * (L : ℝ) ^ (-(4 * c₁ * K₂ ^ 2 * Real.log 2)) := by
    rw [Real.rpow_sub (by positivity), Real.rpow_one, div_eq_mul_inv]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num),
      Real.rpow_def_of_pos hLpos, ← Real.exp_neg]
    congr 1
    rw [hadef, hη, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hLp : (L : ℝ) ^ (-(4 * c₁ * K₂ ^ 2 * Real.log 2)) ≤ (L : ℝ) ^ (-((w : ℝ) + 6)) :=
    Real.rpow_le_rpow_of_exponent_le hLR (by linarith)
  -- `(L+2)^w ≤ 3^w L^w`
  have hL2 : ((L : ℝ) + 2) ^ w ≤ 3 ^ w * (L : ℝ) ^ w := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) w
  have hcombine : (L : ℝ) ^ w * (L : ℝ) ^ 4 * (L : ℝ) ^ (-((w : ℝ) + 6)) = (L : ℝ) ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    congr 1; push_cast; ring
  calc ((L : ℝ) + 2) ^ w * (K₁ * Real.log (n - 1 : ℕ) ^ 4 * ((n - 1 : ℕ) : ℝ) ^ (1 - a))
      ≤ (3 ^ w * (L : ℝ) ^ w) * (K₁ * (L : ℝ) ^ 4 * (2 ^ L * (L : ℝ) ^ (-((w : ℝ) + 6)))) := by
        apply mul_le_mul hL2 _ (by positivity) (by positivity)
        apply mul_le_mul (mul_le_mul_of_nonneg_left hlog4 hK₁) _ (by positivity) (by positivity)
        calc ((n - 1 : ℕ) : ℝ) ^ (1 - a) ≤ ((2 : ℝ) ^ L) ^ (1 - a) := hpow1
          _ = 2 ^ L * (L : ℝ) ^ (-(4 * c₁ * K₂ ^ 2 * Real.log 2)) := hXa
          _ ≤ 2 ^ L * (L : ℝ) ^ (-((w : ℝ) + 6)) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hLR (by linarith))
                (by positivity)
    _ = 3 ^ w * K₁ * (2 ^ L * ((L : ℝ) ^ w * (L : ℝ) ^ 4 * (L : ℝ) ^ (-((w : ℝ) + 6)))) := by ring
    _ = 3 ^ w * K₁ * (2 ^ L * (L : ℝ) ^ (-2 : ℝ)) := by rw [hcombine]

/-- **The moment error**: with `η = K₂ √(log L/L)` and `K ≥ C log L`, `C ≥ 4π²e K₂²`,
`C log 2 ≥ 2`: `(2π²η²Le/K)^K ≤ L^{-2}`. -/
theorem E3_small {L K : ℕ} {K₂ C : ℝ} (hL : 2 ≤ L) (hK : C * Real.log L ≤ K)
    (hC1 : 4 * Real.pi ^ 2 * Real.exp 1 * K₂ ^ 2 ≤ C) (hC2 : 2 ≤ C * Real.log 2) :
    (2 * Real.pi ^ 2 * (K₂ * Real.sqrt (Real.log L / L)) ^ 2 * L * Real.exp 1 / K) ^ K ≤
      (L : ℝ) ^ (-2 : ℝ) := by
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC0 : 0 < C := by nlinarith
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK
  have hbase : 2 * Real.pi ^ 2 * (K₂ * Real.sqrt (Real.log L / L)) ^ 2 * L * Real.exp 1 / K =
      2 * Real.pi ^ 2 * K₂ ^ 2 * Real.exp 1 * Real.log L / K := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp
  have hb0 : 0 ≤ 2 * Real.pi ^ 2 * K₂ ^ 2 * Real.exp 1 * Real.log L / K := by positivity
  have hb : 2 * Real.pi ^ 2 * K₂ ^ 2 * Real.exp 1 * Real.log L / K ≤ 1 / 2 := by
    rw [div_le_iff₀ hKpos]
    nlinarith [Real.exp_pos 1, sq_nonneg K₂]
  rw [hbase]
  calc (2 * Real.pi ^ 2 * K₂ ^ 2 * Real.exp 1 * Real.log L / K) ^ K ≤ (1 / 2 : ℝ) ^ K :=
        pow_le_pow_left₀ hb0 hb K
    _ = Real.exp (-(K * Real.log 2)) := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div, inv_pow]
    _ ≤ Real.exp (-(2 * Real.log L)) := Real.exp_le_exp.2 (by nlinarith)
    _ = (L : ℝ) ^ (-2 : ℝ) := by
        rw [Real.rpow_def_of_pos hLpos]; ring_nf

/-- `E12q ≤ 2^{q₀} (L+2)^w (2K+1) max(1, z)^{2K} B` with `z = 2π(2η) ℓ (λ₀ + 2)`. -/
theorem E12q_le {lam0 w ℓ q₀ K L : ℕ} {η B : ℝ} (hη : 0 ≤ η) (hB : 0 ≤ B) (hlam : lam0 ≤ L) :
    E12q lam0 w ℓ q₀ K η B ≤ 2 ^ q₀ * ((L : ℝ) + 2) ^ w * (2 * K + 1) *
      max 1 (2 * Real.pi * (2 * η) * ((ℓ : ℝ) * ((lam0 : ℕ) + 2))) ^ (2 * K) * B := by
  unfold E12q
  set z := 2 * Real.pi * (2 * η) * ((ℓ : ℝ) * ((lam0 : ℕ) + 2)) with hz
  have hz0 : 0 ≤ z := by positivity
  have h1 := sum_pow_div_fact_le hz0 (2 * K)
  have h2 := pow_div_fact_le hz0 (2 * K)
  have hlamR : (lam0 : ℝ) ≤ L := by exact_mod_cast hlam
  have hL : (((lam0 : ℕ) : ℝ) + 2) ^ w ≤ ((L : ℝ) + 2) ^ w :=
    pow_le_pow_left₀ (by positivity) (by linarith) w
  have hM : 0 ≤ max 1 z ^ (2 * K) := by positivity
  have hA : 0 ≤ (((lam0 : ℕ) : ℝ) + 2) ^ w := by positivity
  push_cast at h1
  have e1 := mul_le_mul_of_nonneg_right (mul_le_mul hL h1 (sum_nonneg fun _ _ => by positivity)
    (by positivity)) hB
  have e2 := mul_le_mul_of_nonneg_right (mul_le_mul hL h2 (by positivity) (by positivity)) hB
  have hq : (0 : ℝ) ≤ 2 ^ q₀ := by positivity
  calc 2 ^ q₀ * ((((lam0 : ℕ) : ℝ) + 2) ^ w * (∑ k ∈ range (2 * K), z ^ k / k.factorial) * B +
        (((lam0 : ℕ) : ℝ) + 2) ^ w * (z ^ (2 * K) / (2 * K).factorial) * B)
      ≤ 2 ^ q₀ * (((L : ℝ) + 2) ^ w * (2 * K * max 1 z ^ (2 * K)) * B +
        ((L : ℝ) + 2) ^ w * max 1 z ^ (2 * K) * B) :=
        mul_le_mul_of_nonneg_left (add_le_add e1 e2) hq
    _ = 2 ^ q₀ * ((L : ℝ) + 2) ^ w * (2 * K + 1) * max 1 z ^ (2 * K) * B := by ring

end DigitSums

#print axioms DigitSums.theoremR_core
#print axioms DigitSums.E3q_le
#print axioms DigitSums.LBS_le_LBR
#print axioms DigitSums.main_term_lower
