import DigitSums.H1.D1220.B3TerminalAssembly

/-!
# D1220 / (b3): `Node_TermSTail` and `Node_TermEndpoint` are proved (no inputs)

Paper 1 v4.3, proof of `thm:typeI-level-one`, Step 2 (l.1861-1871).

* `Node_TermSTail` (l.1866-1871): for `1 ≤ u ≤ U_0 ≤ b^n`, `s_u = gcd(u, b^u)` divides
  `B := b^{nb}` (its `p`-adic valuation is `≤ log_2 u ≤ nb`), so `s_u ≤ gcd(u, B)` and
  `1_{s_u > S} ≤ gcd(u,B)/S`.  The trivial bound (`typeISum_le_gen`) and
  `Σ_{u ≤ U} τ_{C_0}(u) gcd(u,B)/u ≤ (τ(B)(1 + log U))^{C_0}` (`sum_tauK_gcd_div_le`, with
  `τ(B) ≤ b(nb+1)^b`) give `≪ n^{C'} M_G (N S^{-1} + U_0 Q_0)`, and `S^{-1} ≤ S^{-1/2}`.
  (The paper's `S_0^{-1/2}` comes from Cauchy-Schwarz with `#{u : s_u > S_0} ≪ U S_0^{-1}
  n^{ω(b)}`; the polynomial loss `τ(B) ≤ n^{O_b(1)}` is harmless here.)
* `Node_TermEndpoint` (l.1863-1865): for `m ∈ [L, R)` the non-interior cylinders vanish
  unless the top value `⌊m / b^{n-l}⌋` is `⌊L / b^{n-l}⌋` or `⌊(R-1)/b^{n-l}⌋`; there
  `|T_end(m)| ≤ n^{c_T}`.  `node_cellTriv` at depth `l' = l` (when `2l ≤ n`) gives
  `≪ n^{C_5 + c_T} b^l (b^{n-2l} + U_0Q_0) = n^{C_5+c_T}(N b^{-l} + b^l U_0 Q_0)`, which is
  `≪ N n^{-A}`; for `2l > n` (only `n ≤ 2`) `node_cellTriv` at depth `0` suffices.
-/

namespace D1220.B3

open SpecB1B5 D1220.B3Div
open scoped BigOperators Classical
open Finset

/-! ## A trivial bound with a general weight and a bounded test function -/

/-- Trivial bound for one modulus, `‖G‖ ≤ M_G` on `I ⊂ [0, X)`. -/
theorem norm_typeIDisc_le_gen {X : ℕ} (G : ℕ → ℂ) (I : Finset ℕ) (hI : ∀ m ∈ I, m < X)
    {MG : ℝ} (hMG : 0 ≤ MG) (hG : ∀ m ∈ I, ‖G m‖ ≤ MG) (U0 : ℕ) (α : ℕ → ℂ)
    {q : ℕ} (hq : 1 ≤ q) (a : ℕ) :
    ‖typeIDisc G I U0 α q a‖ ≤
      ∑ u ∈ Finset.Icc 1 U0, ‖α u‖ * (2 * MG * ((X : ℝ) / ((u : ℝ) * q) + 1)) := by
  unfold typeIDisc
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (fun u hu => ?_))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun u _ _ => by positivity))
  rw [Finset.mem_filter, Finset.mem_Icc] at hu
  have hu0 : 0 < u := hu.1.1
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
  have hsum : ∀ S : Finset ℕ, S ⊆ I → ‖∑ m ∈ S, G m‖ ≤ MG * S.card := fun S hS => by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ S, ‖G m‖ ≤ ∑ _m ∈ S, MG := Finset.sum_le_sum fun m hm => hG m (hS hm)
      _ = MG * S.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hA := card_class_le (X := X) (c := a % q) hu0 hq hu.2
    (I.filter (fun m => u ∣ m ∧ m % q = a % q)) fun m hm => by
      rw [Finset.mem_filter] at hm; exact ⟨hI m hm.1, hm.2.1, hm.2.2⟩
  have hB := card_unit_le (X := X) hu0 hq hu.2
    (I.filter (fun m => u ∣ m ∧ Nat.Coprime m q)) fun m hm => by
      rw [Finset.mem_filter] at hm; exact ⟨hI m hm.1, hm.2.1, hm.2.2⟩
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  set Y : ℝ := (X : ℝ) / ((u : ℝ) * q) + 1
  have h1 : ‖∑ m ∈ I.filter (fun m => u ∣ m ∧ m % q = a % q), G m‖ ≤ MG * Y :=
    (hsum _ (Finset.filter_subset _ _)).trans (mul_le_mul_of_nonneg_left hA hMG)
  have h2 : (Nat.totient q : ℝ)⁻¹ * ‖∑ m ∈ I.filter (fun m => u ∣ m ∧ Nat.Coprime m q), G m‖ ≤
      MG * Y := by
    rw [inv_mul_le_iff₀ hφ]
    refine (hsum _ (Finset.filter_subset _ _)).trans ?_
    calc MG * ((I.filter (fun m => u ∣ m ∧ Nat.Coprime m q)).card : ℝ)
        ≤ MG * ((Nat.totient q : ℝ) * Y) := mul_le_mul_of_nonneg_left hB hMG
      _ = (Nat.totient q : ℝ) * (MG * Y) := by ring
  linarith

/-- The trivial bound summed over `q`. -/
theorem typeISum_le_gen {X : ℕ} (W : ℕ) (G : ℕ → ℂ) (I : Finset ℕ) (hI : ∀ m ∈ I, m < X)
    {MG : ℝ} (hMG : 0 ≤ MG) (hG : ∀ m ∈ I, ‖G m‖ ≤ MG) (U0 Q0 : ℕ) (α : ℕ → ℂ) :
    typeISum W G I U0 Q0 α ≤
      2 * MG * X * Lg Q0 * (∑ u ∈ Finset.Icc 1 U0, ‖α u‖ / u) +
        2 * MG * Q0 * ∑ u ∈ Finset.Icc 1 U0, ‖α u‖ := by
  unfold typeISum
  have hq : ∀ q ∈ (Finset.Icc 1 Q0).filter (fun q => Nat.Coprime q W),
      maxUnitNorm q (fun a => typeIDisc G I U0 α q a) ≤
        ∑ u ∈ Finset.Icc 1 U0, ‖α u‖ * (2 * MG * ((X : ℝ) / ((u : ℝ) * q) + 1)) := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    exact maxUnitNorm_le (Finset.sum_nonneg fun u _ => by positivity) fun a _ =>
      norm_typeIDisc_le_gen G I hI hMG hG U0 α hq.1.1 a
  refine (Finset.sum_le_sum hq).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun q _ _ => Finset.sum_nonneg fun u _ => by positivity).trans ?_
  set S1 := ∑ u ∈ Finset.Icc 1 U0, ‖α u‖ / u
  set S2 := ∑ u ∈ Finset.Icc 1 U0, ‖α u‖
  have hexp : ∀ q ∈ Finset.Icc 1 Q0, ∑ u ∈ Finset.Icc 1 U0,
      ‖α u‖ * (2 * MG * ((X : ℝ) / ((u : ℝ) * q) + 1)) =
      (1 / (q : ℝ)) * (2 * MG * X * S1) + 2 * MG * S2 := by
    intro q hq
    simp only [S1, S2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu0 : (0 : ℝ) < u := by exact_mod_cast (Finset.mem_Icc.mp hu).1
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    field_simp
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
    Nat.card_Icc, nsmul_eq_mul]
  have h1 := sum_inv_le_log Q0
  have hS1 : 0 ≤ S1 := Finset.sum_nonneg fun _ _ => by positivity
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have e1 : (∑ q ∈ Finset.Icc 1 Q0, (1 : ℝ) / q) * (2 * MG * X * S1) ≤
      Lg Q0 * (2 * MG * X * S1) := by
    unfold Lg
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  simp only [Nat.add_sub_cancel]
  nlinarith

/-! ## The `b^∞`-part -/

/-- For `1 ≤ u ≤ b^n`, `s_u ∣ b^{nb}`. -/
theorem sPart_dvd {b n u : ℕ} (hb : 2 ≤ b) (hu : 1 ≤ u) (hun : u ≤ b ^ n) :
    sPart b u ∣ b ^ (n * b) := by
  unfold sPart
  have hu0 : u ≠ 0 := by omega
  have hg0 : Nat.gcd u (b ^ u) ≠ 0 := (Nat.gcd_pos_of_pos_left _ (by omega)).ne'
  have hB0 : b ^ (n * b) ≠ 0 := pow_ne_zero _ (by omega)
  rw [← Nat.factorization_le_iff_dvd hg0 hB0, Finsupp.le_def]
  intro p
  have h1 : (Nat.gcd u (b ^ u)).factorization p ≤ u.factorization p :=
    (Finsupp.le_def.mp ((Nat.factorization_le_iff_dvd hg0 hu0).mpr (Nat.gcd_dvd_left _ _))) p
  have h2 : (Nat.gcd u (b ^ u)).factorization p ≤ (b ^ u).factorization p :=
    (Finsupp.le_def.mp ((Nat.factorization_le_iff_dvd hg0 (pow_ne_zero _ (by omega))).mpr
      (Nat.gcd_dvd_right _ _))) p
  rw [Nat.factorization_pow] at h2 ⊢
  simp only [Finsupp.smul_apply, smul_eq_mul] at h2 ⊢
  rcases Nat.eq_zero_or_pos (b.factorization p) with h0 | h0
  · rw [h0, mul_zero] at h2; omega
  -- `v_p(u) ≤ nb`
  have h3 : u.factorization p ≤ n * b := by
    by_cases hp : p.Prime
    · have hd := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd u p)
      have h4 : 2 ^ u.factorization p ≤ p ^ u.factorization p :=
        Nat.pow_le_pow_left hp.two_le _
      have h5 : b ^ n ≤ 2 ^ (n * b) := by
        rw [mul_comm, pow_mul]
        exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      exact (Nat.pow_le_pow_iff_right (by norm_num)).mp (h4.trans (hd.trans (hun.trans h5)))
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
  calc (Nat.gcd u (b ^ u)).factorization p ≤ n * b := h1.trans h3
    _ ≤ n * b * b.factorization p := Nat.le_mul_of_pos_right _ h0

/-- For `1 ≤ u ≤ b^n`, `s_u ≤ gcd(u, b^{nb})`. -/
theorem sPart_le_gcd {b n u : ℕ} (hb : 2 ≤ b) (hu : 1 ≤ u) (hun : u ≤ b ^ n) :
    sPart b u ≤ Nat.gcd u (b ^ (n * b)) :=
  Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (sPart_dvd hb hu hun))

/-- `|α_high(u)| ≤ τ_{C_0}(u) gcd(u, b^{nb}) / S` for `1 ≤ u ≤ b^n`. -/
theorem norm_alphaHigh_le {b n C0 u : ℕ} (hb : 2 ≤ b) (hu : 1 ≤ u) (hun : u ≤ b ^ n)
    {S : ℝ} (hS : 0 < S) {α : ℕ → ℂ} (hα : ∀ u, ‖α u‖ ≤ (tauK C0 u : ℝ)) :
    ‖alphaHigh b S α u‖ ≤ (tauK C0 u : ℝ) * (Nat.gcd u (b ^ (n * b)) : ℝ) / S := by
  unfold alphaHigh
  split_ifs with h
  · rw [norm_zero]; positivity
  · push Not at h
    have hg : (sPart b u : ℝ) ≤ (Nat.gcd u (b ^ (n * b)) : ℝ) := by
      exact_mod_cast sPart_le_gcd hb hu hun
    have h1 : 1 ≤ (Nat.gcd u (b ^ (n * b)) : ℝ) / S := by
      rw [le_div_iff₀ hS]; linarith
    calc ‖α u‖ ≤ (tauK C0 u : ℝ) := hα u
      _ = (tauK C0 u : ℝ) * 1 := (mul_one _).symm
      _ ≤ (tauK C0 u : ℝ) * ((Nat.gcd u (b ^ (n * b)) : ℝ) / S) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = _ := by ring

theorem norm_alphaHigh_le' {b : ℕ} {S : ℝ} {α : ℕ → ℂ} {C0 : ℕ}
    (hα : ∀ u, ‖α u‖ ≤ (tauK C0 u : ℝ)) (u : ℕ) : ‖alphaHigh b S α u‖ ≤ (tauK C0 u : ℝ) := by
  unfold alphaHigh; split_ifs
  · simp
  · exact hα u

/-! ## `Node_TermSTail` -/

/-- **`Node_TermSTail` is proved** (l.1866-1871, with `S^{-1/2}`; in fact `S^{-1}`). -/
theorem node_termSTail (b r C0 : ℕ) : Node_TermSTail b r C0 := by
  intro hb hr hC0
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlog : 0 < Real.log b := Real.log_pos hb1
  set β : ℝ := 1 + Real.log b with hβ
  have hβ1 : 1 ≤ β := by linarith
  set K : ℝ := 2 * β ^ (C0 + 1) * (b : ℝ) ^ C0 * (2 * (b : ℝ)) ^ (b * C0) with hK
  have hK2 : 2 * β ^ C0 ≤ K := by
    have h1 : β ^ C0 ≤ β ^ (C0 + 1) := pow_le_pow_right₀ hβ1 (Nat.le_succ _)
    have h2 : (1 : ℝ) ≤ (b : ℝ) ^ C0 := one_le_pow₀ hb1.le
    have h3 : (1 : ℝ) ≤ (2 * (b : ℝ)) ^ (b * C0) := one_le_pow₀ (by linarith)
    have h4 : (1 : ℝ) ≤ (b : ℝ) ^ C0 * (2 * (b : ℝ)) ^ (b * C0) := one_le_mul_of_one_le_of_one_le h2 h3
    have h5 : (0 : ℝ) ≤ β ^ (C0 + 1) := by positivity
    calc 2 * β ^ C0 ≤ 2 * β ^ (C0 + 1) * 1 := by linarith
      _ ≤ 2 * β ^ (C0 + 1) * ((b : ℝ) ^ C0 * (2 * (b : ℝ)) ^ (b * C0)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = K := by rw [hK]; ring
  refine ⟨K, ((1 + C0 + b * C0 : ℕ) : ℝ), by positivity, ?_⟩
  intro n hn S MG hS1 hMG G hG L R hL hLR hR U0 Q0 α hU hQ hα
  have hS0 : (0 : ℝ) < S := by linarith
  set N : ℝ := ((b ^ n : ℕ) : ℝ) with hN
  have hI : ∀ m ∈ Finset.Ico L R, m < b ^ n := fun m hm => by
    rw [Finset.mem_Ico] at hm; omega
  have hG' : ∀ m ∈ Finset.Ico L R, ‖G m‖ ≤ MG := fun m hm => by
    rw [Finset.mem_Ico] at hm; exact hG m (by omega) (by omega)
  refine (typeISum_le_gen (radNat (b * r)) G _ hI hMG hG' U0 Q0 (alphaHigh b S α)).trans ?_
  set B := b ^ (n * b) with hB
  have hB0 : 0 < B := pow_pos (by omega) _
  -- the two `u`-sums
  have hs1 : ∑ u ∈ Finset.Icc 1 U0, ‖alphaHigh b S α u‖ / u ≤
      S⁻¹ * ((B.divisors.card : ℝ) * Lg U0) ^ C0 := by
    have h := sum_tauK_gcd_div_le U0 B C0 hB0
    calc ∑ u ∈ Finset.Icc 1 U0, ‖alphaHigh b S α u‖ / u
        ≤ ∑ u ∈ Finset.Icc 1 U0, S⁻¹ * ((tauK C0 u : ℝ) * (Nat.gcd u B : ℝ) / u) := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [Finset.mem_Icc] at hu
          have := norm_alphaHigh_le (n := n) hb hu.1 (hu.2.trans hU) hS0 hα
          have hu0 : (0 : ℝ) < u := by exact_mod_cast hu.1
          rw [div_le_iff₀ hu0]
          calc ‖alphaHigh b S α u‖ ≤ (tauK C0 u : ℝ) * (Nat.gcd u B : ℝ) / S := this
            _ = _ := by field_simp
      _ = S⁻¹ * ∑ u ∈ Finset.Icc 1 U0, (tauK C0 u : ℝ) * (Nat.gcd u B : ℝ) / u :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have hs2 : ∑ u ∈ Finset.Icc 1 U0, ‖alphaHigh b S α u‖ ≤ U0 * Lg U0 ^ C0 :=
    (Finset.sum_le_sum fun u _ => norm_alphaHigh_le' hα u).trans (sum_tauK_le U0 C0)
  -- sizes
  set x : ℝ := (n : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by show (1 : ℝ) ≤ (n : ℝ); exact_mod_cast hn
  have hLgN : Lg (b ^ n) ≤ β * x := by
    unfold Lg; rw [Nat.cast_pow, Real.log_pow]
    simp only [hβ, hx]; nlinarith
  have hLU : Lg U0 ≤ β * x := (Lg_mono hU).trans hLgN
  have hLQ : Lg Q0 ≤ β * x := (Lg_mono hQ).trans hLgN
  have hLU0 := Lg_nonneg U0
  have hLQ0 := Lg_nonneg Q0
  have hτ : (B.divisors.card : ℝ) ≤ (b : ℝ) * (2 * (b : ℝ) * x) ^ b := by
    refine (card_divisors_pow_le b (n * b) (by omega)).trans ?_
    have : ((n * b : ℕ) : ℝ) + 1 ≤ 2 * (b : ℝ) * x := by
      push_cast; simp only [hx]; nlinarith
    gcongr
  have hτ0 : (0 : ℝ) ≤ (B.divisors.card : ℝ) := Nat.cast_nonneg _
  set P : ℝ := x ^ (1 + C0 + b * C0) with hP
  have hPr : (n : ℝ) ^ (((1 + C0 + b * C0 : ℕ) : ℝ)) = P := by rw [Real.rpow_natCast]
  have hP1 : 1 ≤ P := one_le_pow₀ hx1
  rw [hPr]
  have hSi : S⁻¹ ≤ S ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have hSi0 : 0 ≤ S⁻¹ := by positivity
  have hNn : 0 ≤ N := by positivity
  -- term 1
  have t1 : 2 * MG * ((b ^ n : ℕ) : ℝ) * Lg Q0 *
      (S⁻¹ * ((B.divisors.card : ℝ) * Lg U0) ^ C0) ≤ K * P * MG * (N * S ^ (-(1 : ℝ) / 2)) := by
    calc 2 * MG * ((b ^ n : ℕ) : ℝ) * Lg Q0 * (S⁻¹ * ((B.divisors.card : ℝ) * Lg U0) ^ C0)
        ≤ 2 * MG * N * (β * x) * (S ^ (-(1 : ℝ) / 2) *
            (((b : ℝ) * (2 * (b : ℝ) * x) ^ b) * (β * x)) ^ C0) := by gcongr
      _ = K * P * MG * (N * S ^ (-(1 : ℝ) / 2)) := by
          simp only [hK, hP]
          rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
          ring_nf
  -- term 2
  have t2 : 2 * MG * (Q0 : ℝ) * (U0 * Lg U0 ^ C0) ≤ K * P * MG * ((U0 : ℝ) * Q0) := by
    have hUQ0 : (0 : ℝ) ≤ (U0 : ℝ) * Q0 := by positivity
    have h1 : Lg U0 ^ C0 ≤ (β * x) ^ C0 := pow_le_pow_left₀ hLU0 hLU C0
    have h2 : 2 * (β * x) ^ C0 ≤ K * P := by
      have hxp : x ^ C0 ≤ P := by
        simp only [hP]; exact pow_le_pow_right₀ hx1 ((Nat.le_add_left C0 1).trans (Nat.le_add_right _ _))
      rw [mul_pow]
      calc 2 * (β ^ C0 * x ^ C0) = (2 * β ^ C0) * x ^ C0 := by ring
        _ ≤ K * P := mul_le_mul hK2 hxp (by positivity) (le_trans (by positivity) hK2)
    calc 2 * MG * (Q0 : ℝ) * (U0 * Lg U0 ^ C0) = MG * ((U0 : ℝ) * Q0) * (2 * Lg U0 ^ C0) := by ring
      _ ≤ MG * ((U0 : ℝ) * Q0) * (K * P) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      _ = _ := by ring
  have hst1 := mul_le_mul_of_nonneg_left hs1
    (show (0 : ℝ) ≤ 2 * MG * ((b ^ n : ℕ) : ℝ) * Lg Q0 by positivity)
  have hst2 := mul_le_mul_of_nonneg_left hs2
    (show (0 : ℝ) ≤ 2 * MG * (Q0 : ℝ) by positivity)
  calc 2 * MG * ((b ^ n : ℕ) : ℝ) * Lg Q0 * (∑ u ∈ Finset.Icc 1 U0, ‖alphaHigh b S α u‖ / u) +
        2 * MG * Q0 * ∑ u ∈ Finset.Icc 1 U0, ‖alphaHigh b S α u‖
      ≤ K * P * MG * (N * S ^ (-(1 : ℝ) / 2)) + K * P * MG * ((U0 : ℝ) * Q0) :=
        add_le_add (hst1.trans t1) (hst2.trans t2)
    _ = _ := by ring

/-! ## `Node_TermEndpoint` -/

/-- A top value whose cell meets `[L, R)` but is not contained in it is `⌊L/B⌋` or
`⌊(R-1)/B⌋`. -/
theorem endpoint_top {B L R m : ℕ} (hB : 0 < B) (hm1 : L ≤ m) (hm2 : m < R)
    (hni : ¬ (L ≤ m / B * B ∧ (m / B + 1) * B ≤ R)) : m / B = L / B ∨ m / B = (R - 1) / B := by
  have h1 : m / B * B ≤ m := Nat.div_mul_le_self m B
  have h2 : m < (m / B + 1) * B := by
    have := Nat.lt_div_mul_add (a := m) hB; rw [add_mul, one_mul]; exact this
  generalize hτ : m / B = τ at h1 h2 hni ⊢
  rw [not_and_or] at hni
  rcases hni with h | h
  · left
    symm
    refine Nat.div_eq_of_lt_le (by omega) (by omega)
  · right
    symm
    refine Nat.div_eq_of_lt_le (by omega) (by omega)

/-- The endpoint part vanishes on interior top values. -/
theorem termEval_end_eq_zero {b n l L R m : ℕ} (hb : 1 ≤ b) (T : List (ℂ × TwCyl))
    (hm1 : L ≤ m) (hm2 : m < R)
    (hne : ¬ (m / b ^ (n - l) = L / b ^ (n - l) ∨ m / b ^ (n - l) = (R - 1) / b ^ (n - l))) :
    termEval b n l (T.filter (fun p => ¬ p.2.Interior b n l L R)) m = 0 := by
  unfold termEval
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  rw [List.mem_filter] at hp
  have hni : ¬ p.2.Interior b n l L R := by simpa using hp.2
  rw [eval_eq_zero_of, mul_zero]
  rintro ⟨htop, -⟩
  apply hne
  refine endpoint_top (pow_pos (by omega) _) hm1 hm2 ?_
  rw [← htop]; exact hni

/-- The endpoint part is bounded by `n^{c_T}` (eq:T-pointwise). -/
theorem norm_termEval_end_le {b r n l L R : ℕ} {K cT : ℝ} {T : List (ℂ × TwCyl)}
    (hT : TermWF b r n l K cT T) (m : ℕ) :
    ‖termEval b n l (T.filter (fun p => ¬ p.2.Interior b n l L R)) m‖ ≤ (n : ℝ) ^ cT := by
  refine (norm_termEval_le_cell b n l _ m).trans ?_
  refine le_trans ?_ (hT.2 (m / b ^ (n - l)) (m % b ^ l))
  rw [List.filter_comm]
  exact list_filter_sum_le _ _ (fun p => norm_nonneg _) _

/-- `b^{n-l} ≤ N b^{-κ n}` for `l = ⌈κ n⌉ ≤ n`. -/
theorem bpow_sub_collar_le {b : ℕ} (hb : 2 ≤ b) (ε : ℝ) (n : ℕ) (hl : collar b ε n ≤ n) :
    ((b ^ (n - collar b ε n) : ℕ) : ℝ) ≤
      ((b ^ n : ℕ) : ℝ) * (b : ℝ) ^ (-(kappaQ1 b ε * n)) := by
  set l := collar b ε n with hl'
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0 : ℝ) < b := by linarith
  have hκ : kappaQ1 b ε * n ≤ l := Nat.le_ceil _
  have e : ((b ^ n : ℕ) : ℝ) = ((b ^ (n - l) : ℕ) : ℝ) * (b : ℝ) ^ (l : ℝ) := by
    rw [Real.rpow_natCast]; push_cast; rw [← pow_add]; congr 1; omega
  have h2 : (b : ℝ) ^ (-(l : ℝ)) ≤ (b : ℝ) ^ (-(kappaQ1 b ε * n)) :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
  rw [e]
  have h3 : (b : ℝ) ^ (l : ℝ) * (b : ℝ) ^ (-(l : ℝ)) = 1 := by
    rw [← Real.rpow_add hb0]; simp
  have h4 : (0 : ℝ) ≤ ((b ^ (n - l) : ℕ) : ℝ) * (b : ℝ) ^ (l : ℝ) := by positivity
  calc ((b ^ (n - l) : ℕ) : ℝ) = ((b ^ (n - l) : ℕ) : ℝ) * (b : ℝ) ^ (l : ℝ) * (b : ℝ) ^ (-(l : ℝ)) := by
        rw [mul_assoc, h3, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 h4

/-- **`Node_TermEndpoint` is proved** (l.1863-1865), from `node_cellTriv`. -/
theorem node_termEndpoint (b r C0 : ℕ) : Node_TermEndpoint b r C0 := by
  intro hb hr hC0 ε A Kc cT hε hε1 hA
  obtain ⟨Cc, C5, hCc, hcell⟩ := node_cellTriv b r C0 hb hr hC0
  have hκ := kappaQ1_pos hb hε
  obtain ⟨K1, hK1, hK1b⟩ := poly_mul_bpow_le' b hb (C5 + cT) (kappaQ1 b ε) A hκ
  obtain ⟨K2, hK2, hK2b⟩ := poly_mul_bpow_le' b hb (C5 + cT) (ε / 2) A (by linarith)
  set K0 : ℝ := (2 : ℝ) ^ (|C5 + cT| + A) with hK0
  have hK00 : 0 < K0 := by positivity
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  refine ⟨2 * Cc * (K1 + (b : ℝ) ^ 2 * K2) + 2 * Cc * K0, by positivity, ?_⟩
  intro n hn L R hL hLR hR U0 Q0 α hUQ hα T hT
  set l := collar b ε n with hl
  set N : ℝ := ((b ^ n : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnA : 0 ≤ (n : ℝ) ^ (-A) := by positivity
  set W := radNat (b * r)
  set Tend := T.filter (fun p => ¬ p.2.Interior b n l L R)
  by_cases h0 : U0 = 0 ∨ Q0 = 0
  · rw [typeISum_eq_zero_of _ _ _ U0 Q0 α h0]; positivity
  push Not at h0
  have hN1 : (1 : ℝ) ≤ N := by simp only [hN]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hNle : N ^ (1 - ε) ≤ N := by
    calc N ^ (1 - ε) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N := Real.rpow_one _
  have hU1 : (1 : ℝ) ≤ U0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0.1
  have hQ1 : (1 : ℝ) ≤ Q0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0.2
  have hUN : U0 ≤ b ^ n := by
    have : (U0 : ℝ) ≤ N := by nlinarith
    exact_mod_cast (show (U0 : ℝ) ≤ ((b ^ n : ℕ) : ℝ) from this)
  have hQN : Q0 ≤ b ^ n := by
    have : (Q0 : ℝ) ≤ N := by nlinarith
    exact_mod_cast (show (Q0 : ℝ) ≤ ((b ^ n : ℕ) : ℝ) from this)
  -- the endpoint part, restricted to `[L, R)`
  set Eb : ℕ → ℂ := fun m => if m ∈ Finset.Ico L R then termEval b n l Tend m else 0 with hEb
  have hcongr : typeISum W (termEval b n l Tend) (Finset.Ico L R) U0 Q0 α =
      typeISum W Eb (Finset.Ico L R) U0 Q0 α :=
    typeISum_congr W _ U0 Q0 α fun m hm => by simp only [hEb, if_pos hm]
  rw [hcongr]
  have hEbn : ∀ m, ‖Eb m‖ ≤ (n : ℝ) ^ cT := fun m => by
    simp only [hEb]; split_ifs
    · exact norm_termEval_end_le hT m
    · rw [norm_zero]; positivity
  have hUQ0 : (0 : ℝ) ≤ (U0 : ℝ) * Q0 := by positivity
  by_cases h2l : 2 * l ≤ n
  · -- depth `l`, two top values
    set τL := L / b ^ (n - l)
    set τR := (R - 1) / b ^ (n - l)
    set μ : ℕ → ℕ → ℝ := fun τ _ => (n : ℝ) ^ cT *
      ((if τ = τL then 1 else 0) + (if τ = τR then 1 else 0)) with hμ
    have hBad : CellBad b n l μ Eb := by
      refine ⟨fun τ ρ => by simp only [hμ]; positivity, fun m _ _ => ?_⟩
      by_cases hm : m ∈ Finset.Ico L R
      · rw [Finset.mem_Ico] at hm
        by_cases hτ : m / b ^ (n - l) = τL ∨ m / b ^ (n - l) = τR
        · refine (hEbn m).trans ?_
          simp only [hμ]
          have : (1 : ℝ) ≤ (if m / b ^ (n - l) = τL then 1 else 0) +
              (if m / b ^ (n - l) = τR then 1 else 0) := by
            rcases hτ with h | h
            · rw [if_pos h]; split_ifs <;> norm_num
            · rw [if_pos h]; split_ifs <;> norm_num
          have hp : (0 : ℝ) ≤ (n : ℝ) ^ cT := by positivity
          nlinarith
        · have : Eb m = 0 := by
            simp only [hEb, if_pos (Finset.mem_Ico.mpr hm)]
            exact termEval_end_eq_zero (by omega) T hm.1 hm.2 hτ
          rw [this, norm_zero]; simp only [hμ]; positivity
      · simp only [hEb, if_neg hm, norm_zero, hμ]; positivity
    have hc := hcell n hn l h2l μ Eb hBad L R hL hLR hR U0 Q0 α hUN hQN hα
    refine hc.trans ?_
    set Mz : ℝ := ((b ^ (n - 2 * l) : ℕ) : ℝ) with hMz
    set Bl : ℝ := ((b ^ l : ℕ) : ℝ) with hBl
    have hsum : ∑ τ ∈ Finset.range (b ^ l), ∑ ρ ∈ Finset.range (b ^ l),
        μ τ ρ * (Mz + (U0 : ℝ) * Q0) ≤ 2 * (n : ℝ) ^ cT * (Bl * Mz + Bl * ((U0 : ℝ) * Q0)) := by
      have e : ∀ τ ∈ Finset.range (b ^ l), ∑ ρ ∈ Finset.range (b ^ l),
          μ τ ρ * (Mz + (U0 : ℝ) * Q0) = ((if τ = τL then 1 else 0) + (if τ = τR then 1 else 0)) *
            ((n : ℝ) ^ cT * Bl * (Mz + (U0 : ℝ) * Q0)) := by
        intro τ _
        simp only [hμ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hBl]; push_cast; ring
      rw [Finset.sum_congr rfl e, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq']
      have hX : 0 ≤ (n : ℝ) ^ cT * Bl * (Mz + (U0 : ℝ) * Q0) := by positivity
      have h2 : ((if τL ∈ Finset.range (b ^ l) then (1 : ℝ) else 0) +
          (if τR ∈ Finset.range (b ^ l) then (1 : ℝ) else 0)) ≤ 2 := by
        split_ifs <;> norm_num
      calc _ ≤ 2 * ((n : ℝ) ^ cT * Bl * (Mz + (U0 : ℝ) * Q0)) := mul_le_mul_of_nonneg_right h2 hX
        _ = _ := by ring
    have hBM : Bl * Mz ≤ N * (b : ℝ) ^ (-(kappaQ1 b ε * n)) := by
      have e : Bl * Mz = ((b ^ (n - l) : ℕ) : ℝ) := by
        simp only [hBl, hMz]; push_cast; rw [← pow_add]; congr 1; omega
      rw [e]; exact bpow_sub_collar_le hb ε n (by omega)
    have hBU : Bl * ((U0 : ℝ) * Q0) ≤ (b : ℝ) ^ 2 * N * (b : ℝ) ^ (-(ε / 2 * n)) := by
      have h := cells_level hb hε n l le_rfl
      rw [Real.rpow_two] at h
      have hBl1 : 1 ≤ Bl := by simp only [hBl]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
      calc Bl * ((U0 : ℝ) * Q0) ≤ Bl * Bl * N ^ (1 - ε) := by
            have := mul_le_mul_of_nonneg_left hUQ (show (0 : ℝ) ≤ Bl by positivity)
            nlinarith [mul_le_mul_of_nonneg_right hBl1
              (show (0 : ℝ) ≤ Bl * N ^ (1 - ε) by positivity)]
        _ ≤ _ := h
    have e5 : (n : ℝ) ^ C5 * (n : ℝ) ^ cT = (n : ℝ) ^ (C5 + cT) := (Real.rpow_add hn0 _ _).symm
    have hk1 := hK1b n hn
    have hk2 := hK2b n hn
    have hp : 0 ≤ (n : ℝ) ^ (C5 + cT) := by positivity
    calc Cc * (n : ℝ) ^ C5 * ∑ τ ∈ Finset.range (b ^ l), ∑ ρ ∈ Finset.range (b ^ l),
          μ τ ρ * (Mz + (U0 : ℝ) * Q0)
        ≤ Cc * (n : ℝ) ^ C5 * (2 * (n : ℝ) ^ cT * (Bl * Mz + Bl * ((U0 : ℝ) * Q0))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * Cc * ((n : ℝ) ^ (C5 + cT) * (Bl * Mz) + (n : ℝ) ^ (C5 + cT) * (Bl * ((U0 : ℝ) * Q0))) := by
          rw [← e5]; ring
      _ ≤ 2 * Cc * ((n : ℝ) ^ (C5 + cT) * (N * (b : ℝ) ^ (-(kappaQ1 b ε * n))) +
            (n : ℝ) ^ (C5 + cT) * ((b : ℝ) ^ 2 * N * (b : ℝ) ^ (-(ε / 2 * n)))) := by gcongr
      _ = 2 * Cc * (N * ((n : ℝ) ^ (C5 + cT) * (b : ℝ) ^ (-(kappaQ1 b ε * n))) +
            (b : ℝ) ^ 2 * N * ((n : ℝ) ^ (C5 + cT) * (b : ℝ) ^ (-(ε / 2 * n)))) := by ring
      _ ≤ 2 * Cc * (N * (K1 * (n : ℝ) ^ (-A)) + (b : ℝ) ^ 2 * N * (K2 * (n : ℝ) ^ (-A))) := by
          gcongr
      _ ≤ (2 * Cc * (K1 + (b : ℝ) ^ 2 * K2) + 2 * Cc * K0) * N * (n : ℝ) ^ (-A) := by
          have : 0 ≤ 2 * Cc * K0 * N * (n : ℝ) ^ (-A) := by positivity
          nlinarith
  · -- `2l > n`, so `n ≤ 2`: depth `0`
    have hn2 : (n : ℝ) ≤ 2 := by
      have h1 : (l : ℝ) ≤ ε / 10000 * n + 1 := collar_le hb hε n
      have h2 : (n : ℝ) < 2 * l := by exact_mod_cast (by omega : n < 2 * l)
      have h3 : ε * n ≤ 1 / 100 * n := mul_le_mul_of_nonneg_right hε1.le (by positivity)
      have h4 : (n : ℝ) < 3 := by linarith
      have h5 : n < 3 := by exact_mod_cast h4
      exact_mod_cast (by omega : n ≤ 2)
    set μ : ℕ → ℕ → ℝ := fun _ _ => (n : ℝ) ^ cT with hμ
    have hBad : CellBad b n 0 μ Eb :=
      ⟨fun τ ρ => by simp only [hμ]; positivity, fun m _ _ => by simpa [hμ] using hEbn m⟩
    have hc := hcell n hn 0 (by omega) μ Eb hBad L R hL hLR hR U0 Q0 α hUN hQN hα
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, mul_zero, hμ] at hc
    refine hc.trans ?_
    have hUQN : (U0 : ℝ) * Q0 ≤ N := hUQ.trans hNle
    have hpow : (n : ℝ) ^ C5 * (n : ℝ) ^ cT ≤ K0 * (n : ℝ) ^ (-A) := by
      rw [← Real.rpow_add hn0]
      have e : (n : ℝ) ^ (C5 + cT) = (n : ℝ) ^ (C5 + cT + A) * (n : ℝ) ^ (-A) := by
        rw [← Real.rpow_add hn0]; ring_nf
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ hnA
      calc (n : ℝ) ^ (C5 + cT + A) ≤ (n : ℝ) ^ (|C5 + cT| + A) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [le_abs_self (C5 + cT)])
        _ ≤ (2 : ℝ) ^ (|C5 + cT| + A) :=
            Real.rpow_le_rpow hn0.le hn2 (by positivity)
    have hp : 0 ≤ (n : ℝ) ^ C5 * (n : ℝ) ^ cT := by positivity
    calc Cc * (n : ℝ) ^ C5 * ((n : ℝ) ^ cT * (N + (U0 : ℝ) * Q0))
        = Cc * ((n : ℝ) ^ C5 * (n : ℝ) ^ cT) * (N + (U0 : ℝ) * Q0) := by ring
      _ ≤ Cc * (K0 * (n : ℝ) ^ (-A)) * (2 * N) := by gcongr; linarith
      _ ≤ (2 * Cc * (K1 + (b : ℝ) ^ 2 * K2) + 2 * Cc * K0) * N * (n : ℝ) ^ (-A) := by
          have : 0 ≤ 2 * Cc * (K1 + (b : ℝ) ^ 2 * K2) * N * (n : ℝ) ^ (-A) := by positivity
          nlinarith

end D1220.B3
