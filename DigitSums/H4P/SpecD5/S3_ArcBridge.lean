import DigitSums.H4P.SpecD5.S3_Nodes
import DigitSums.H4P.SpecD5.N38_GaussBound

/-!
# Q13143: `ArcNode` (N3.8, real `X`) from the natural-`X` Arc lemma of Q13045,
i.e. `ArcNode` is PROVED from `SelbergNode` (N3.6) alone.

Bridge: `lmsSet X = Ioc ⌊X⌋ ⌊4X⌋₊`; the Arc lemma is for `Ioc X₀ (4 X₀)`, `X₀ = ⌊X⌋₊`.
The difference `Ioc (4X₀) ⌊4X⌋₊` has at most 3 elements, each coefficient has norm `≤ log(4X)+1`.
-/

open Finset

namespace H4P.SpecD5.LMS.S3

open H4P.HL.D.G10 (Gw)

lemma Gw_sdiff {s₁ s₂ : Finset ℕ} (h : s₁ ⊆ s₂) (c : ℕ → ℂ) (U m : ℕ) :
    Gw s₂ c U m = Gw s₁ c U m + Gw (s₂ \ s₁) c U m := by
  unfold Gw
  rw [add_comm, ← Finset.sum_sdiff (Finset.filter_subset_filter (fun n => n ≤ m ∧ m < n + U) h)]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext n
  simp only [mem_sdiff, mem_filter]
  tauto

lemma Gw_comb (s : Finset ℕ) (A B : ℕ → ℂ) (c : ℂ) (U m : ℕ) :
    Gw s A U m - c * Gw s B U m = Gw s (fun n => A n - c * B n) U m := by
  unfold Gw
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]

/-- small-set window sums: if `T` has `≤ k` elements and `‖d n‖ ≤ B` on `T`,
`∑_{m<N} ‖∑_{n∈T, m-U<n≤m} d n‖² ≤ k² B² U`. -/
lemma small_set_sq (T : Finset ℕ) (d : ℕ → ℂ) (B : ℝ) (k U N : ℕ) (hk : T.card ≤ k)
    (hB0 : 0 ≤ B) (hB : ∀ n ∈ T, ‖d n‖ ≤ B) :
    ∑ m ∈ range N, ‖Gw T d U m‖ ^ 2 ≤ (k : ℝ) ^ 2 * B ^ 2 * U := by
  set F : ℕ → Finset ℕ := fun m => T.filter (fun n => n ≤ m ∧ m < n + U) with hF
  have h1 : ∀ m, ‖Gw T d U m‖ ^ 2 ≤ (k : ℝ) * ((F m).card : ℝ) * B ^ 2 := by
    intro m
    have h2 : ‖Gw T d U m‖ ≤ ((F m).card : ℝ) * B := by
      unfold Gw
      calc ‖∑ n ∈ T.filter (fun n => n ≤ m ∧ m < n + U), d n‖
          ≤ ∑ n ∈ T.filter (fun n => n ≤ m ∧ m < n + U), ‖d n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ T.filter (fun n => n ≤ m ∧ m < n + U), B :=
            Finset.sum_le_sum (fun n hn => hB n (Finset.filter_subset _ _ hn))
        _ = ((F m).card : ℝ) * B := by simp [hF]
    have hc : ((F m).card : ℝ) ≤ k := by
      exact_mod_cast (Finset.card_filter_le _ _).trans hk
    calc ‖Gw T d U m‖ ^ 2 ≤ (((F m).card : ℝ) * B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = ((F m).card : ℝ) * ((F m).card : ℝ) * B ^ 2 := by ring
      _ ≤ (k : ℝ) * ((F m).card : ℝ) * B ^ 2 := by
          have : (0 : ℝ) ≤ ((F m).card : ℝ) := Nat.cast_nonneg _
          have hB2 : (0 : ℝ) ≤ B ^ 2 := by positivity
          nlinarith [mul_nonneg this hB2, mul_nonneg (sub_nonneg.2 hc) (mul_nonneg this hB2)]
  have h3 : ∑ m ∈ range N, (F m).card ≤ k * U := by
    have e1 : ∀ m, (F m).card = ∑ n ∈ T, if (n ≤ m ∧ m < n + U) then 1 else 0 := by
      intro m; simp only [hF]; exact Finset.card_filter _ _
    simp_rw [e1]
    rw [Finset.sum_comm]
    calc ∑ n ∈ T, ∑ m ∈ range N, (if (n ≤ m ∧ m < n + U) then 1 else 0)
        ≤ ∑ n ∈ T, U := by
          refine Finset.sum_le_sum (fun n _ => ?_)
          rw [← Finset.card_filter]
          calc ((range N).filter (fun m => n ≤ m ∧ m < n + U)).card ≤ (Finset.Ico n (n + U)).card :=
                Finset.card_le_card (by
                  intro m hm
                  simp only [mem_filter, mem_Ico] at hm ⊢
                  exact hm.2)
            _ = U := by simp
      _ = T.card * U := by simp
      _ ≤ k * U := Nat.mul_le_mul_right _ hk
  calc ∑ m ∈ range N, ‖Gw T d U m‖ ^ 2 ≤ ∑ m ∈ range N, (k : ℝ) * ((F m).card : ℝ) * B ^ 2 :=
        Finset.sum_le_sum (fun m _ => h1 m)
    _ = (k : ℝ) * B ^ 2 * ((∑ m ∈ range N, (F m).card : ℕ) : ℝ) := by
        push_cast; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_); ring
    _ ≤ (k : ℝ) * B ^ 2 * ((k * U : ℕ) : ℝ) := by
        gcongr
    _ = (k : ℝ) ^ 2 * B ^ 2 * U := by push_cast; ring

open H4P.SpecD5.LMS.Arc in
/-- **N3.8 `lem:arc` for real `X`, from N3.6 alone.** -/
theorem arcNode_of_selberg {C1 : ℝ} (hC1 : 0 ≤ C1) (hS : SelbergNode C1) : ArcNode := by
  intro _
  refine ⟨2 * (128 * Real.pi ^ 2 * C1 + 8) + 81, by positivity, ?_⟩
  intro X U q a η hU hUX hq hqX hcop hη
  have hX2 : (2 : ℝ) ≤ X := le_trans (by exact_mod_cast hU) hUX
  have hX0 : 0 ≤ X := by linarith
  obtain ⟨X0, hX0def⟩ : ∃ X0, X0 = ⌊X⌋₊ := ⟨_, rfl⟩
  have hUX0 : U ≤ X0 := hX0def ▸ Nat.le_floor hUX
  have hqX0 : q ≤ X0 := hX0def ▸ Nat.le_floor hqX
  have hX0le : (X0 : ℝ) ≤ X := hX0def ▸ Nat.floor_le hX0
  have hXlt : X < (X0 : ℝ) + 1 := hX0def ▸ Nat.lt_floor_add_one X
  haveI : NeZero q := ⟨by omega⟩
  have hgcd : Int.gcd a q = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
  have harc := arc_lemma_of_selberg hC1 hS X0 U q hU hUX0 hqX0 a hgcd η hη
  set c : ℂ := (ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ) with hc
  set d : ℕ → ℂ := fun n => aSeq q a η n - c * tSeq η n with hd
  have hdS : ∀ (s : Finset ℕ) (m : ℕ),
      Gw s (coefA ((a : ℝ) / q + η)) U m - c * Gw s (tseq η) U m = Gw s d U m := by
    intro s m
    exact Gw_comb s (coefA ((a : ℝ) / q + η)) (tseq η) c U m
  -- the two sets
  set S : Finset ℕ := lmsSet X with hSdef
  set S0 : Finset ℕ := Finset.Ioc X0 (4 * X0) with hS0def
  have h4X0 : 4 * X0 ≤ ⌊4 * X⌋₊ := Nat.le_floor (by push_cast; linarith)
  have h4Xlt : ⌊4 * X⌋₊ < 4 * X0 + 4 := by
    rw [Nat.floor_lt (by linarith)]; push_cast; linarith
  have hS0S : S0 ⊆ S := by
    intro n hn
    simp only [hS0def, hSdef, lmsSet, mem_Ioc] at hn ⊢
    rw [← hX0def]; omega
  set T : Finset ℕ := S \ S0 with hTdef
  have hTsub : T ⊆ Finset.Ioc (4 * X0) ⌊4 * X⌋₊ := by
    intro n hn
    simp only [hTdef, hS0def, hSdef, lmsSet, mem_sdiff, mem_Ioc] at hn ⊢
    rw [← hX0def] at hn
    omega
  have hTcard : T.card ≤ 3 := by
    refine le_trans (Finset.card_le_card hTsub) ?_
    rw [Nat.card_Ioc]; omega
  -- logs
  have hL1 : (1 : ℝ) < Real.log (2 * X) := by
    have h4 : (4 : ℝ) ≤ 2 * X := by linarith
    have : Real.log 4 ≤ Real.log (2 * X) := Real.log_le_log (by norm_num) h4
    have h42 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  have hlog4 : Real.log (4 * X) ≤ Real.log (2 * X) + 1 := by
    have : Real.log (4 * X) = Real.log 2 + Real.log (2 * X) := by
      rw [show 4 * X = 2 * (2 * X) by ring, Real.log_mul (by norm_num) (by linarith)]
    have := Real.log_two_lt_d9
    linarith
  set B : ℝ := Real.log (4 * X) + 1 with hBdef
  set L : ℝ := Real.log (2 * X) with hLdef
  have hlog4pos : 0 ≤ Real.log (4 * X) := Real.log_nonneg (by linarith)
  have hB0 : 0 ≤ B := by rw [hBdef]; linarith
  have hBL : B ≤ 3 * L := by rw [hBdef]; linarith
  -- coefficient bound on T
  have hc1 : ‖c‖ ≤ 1 := by
    rw [hc, norm_div]
    have h1 : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
      have := ArithmeticFunction.abs_moebius_le_one (n := q)
      rw [Complex.norm_intCast]
      exact_mod_cast this
    have h2 : (1 : ℝ) ≤ ‖(Nat.totient q : ℂ)‖ := by
      have : 1 ≤ Nat.totient q := Nat.totient_pos.2 (by omega)
      simpa using this
    exact (div_le_one (by linarith)).2 (le_trans h1 h2)
  have hdT : ∀ n ∈ T, ‖d n‖ ≤ B := by
    intro n hn
    have hn' := hTsub hn
    simp only [mem_Ioc] at hn'
    have hnpos : 0 < n := by omega
    have hnle : (n : ℝ) ≤ 4 * X := by
      have : (n : ℝ) ≤ ((⌊4 * X⌋₊ : ℕ) : ℝ) := by exact_mod_cast hn'.2
      exact le_trans this (Nat.floor_le (by linarith))
    have hΛ : ‖aSeq q a η n‖ ≤ Real.log (4 * X) := by
      unfold aSeq
      rw [norm_mul, H4P.SpecD5.LMS.norm_e, mul_one]
      have h1 : ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ = ArithmeticFunction.vonMangoldt n := by
        rw [Complex.norm_real]; exact abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg
      rw [h1]
      exact le_trans ArithmeticFunction.vonMangoldt_le_log
        (Real.log_le_log (by exact_mod_cast hnpos) hnle)
    have ht : ‖c * tSeq η n‖ ≤ 1 := by
      unfold tSeq
      rw [norm_mul, H4P.SpecD5.LMS.norm_e, mul_one]; exact hc1
    calc ‖d n‖ ≤ ‖aSeq q a η n‖ + ‖c * tSeq η n‖ := norm_sub_le _ _
      _ ≤ B := by rw [hBdef]; linarith
  have hExtra := small_set_sq T d B 3 U (⌊4 * X⌋₊ + 1 + U) hTcard hB0 hdT
  push_cast at hExtra
  -- splitting
  have hsplit : ∀ m, ‖Gw S d U m‖ ^ 2 ≤ 2 * ‖Gw S0 d U m‖ ^ 2 + 2 * ‖Gw T d U m‖ ^ 2 := by
    intro m
    have h : Gw S d U m = Gw S0 d U m + Gw T d U m := Gw_sdiff hS0S d U m
    rw [h]
    have h1 := norm_add_le (Gw S0 d U m) (Gw T d U m)
    have h2 := norm_nonneg (Gw S0 d U m)
    have h3 := norm_nonneg (Gw T d U m)
    nlinarith [sq_nonneg (‖Gw S0 d U m‖ - ‖Gw T d U m‖), norm_nonneg (Gw S0 d U m + Gw T d U m)]
  have hN0N : 4 * X0 + 1 + U ≤ ⌊4 * X⌋₊ + 1 + U := by omega
  have hz : ∀ m ∈ range (⌊4 * X⌋₊ + 1 + U), m ∉ range (4 * X0 + 1 + U) →
      ‖Gw S0 d U m‖ ^ 2 = 0 := by
    intro m _ hm
    simp only [mem_range, not_lt] at hm
    have : Gw S0 d U m = 0 := by
      unfold Gw
      apply Finset.sum_eq_zero
      intro n hn
      simp only [mem_filter, hS0def, mem_Ioc] at hn
      omega
    rw [this]; simp
  have hS0sum : ∑ m ∈ range (⌊4 * X⌋₊ + 1 + U), ‖Gw S0 d U m‖ ^ 2 =
      ∑ m ∈ range (4 * X0 + 1 + U), ‖Gw S0 d U m‖ ^ 2 :=
    (Finset.sum_subset (Finset.range_subset_range.2 hN0N) hz).symm
  have hmain : ∑ m ∈ range (4 * X0 + 1 + U), ‖Gw S0 d U m‖ ^ 2 ≤
      (128 * Real.pi ^ 2 * C1 + 8) * q * X0 * (U : ℝ) ^ 2 * (1 / (U : ℝ) + |η|) *
        Real.log (2 * X0) ^ 4 := by
    calc ∑ m ∈ range (4 * X0 + 1 + U), ‖Gw S0 d U m‖ ^ 2
        = ∑ m ∈ range (4 * X0 + 1 + U), ‖Gw S0 (aSeq q a η) U m -
            c * Gw S0 (tSeq η) U m‖ ^ 2 := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [Gw_comb S0 (aSeq q a η) (tSeq η) c U m]
      _ ≤ _ := harc
  -- numerics
  have hX02 : (2 : ℝ) ≤ X0 := by exact_mod_cast (hU.trans hUX0)
  have hlog0 : 0 ≤ Real.log (2 * X0) := Real.log_nonneg (by linarith)
  have hlogle : Real.log (2 * X0) ≤ L := Real.log_le_log (by linarith) (by linarith)
  have hpow : Real.log (2 * X0) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ hlog0 hlogle 4
  have hU1 : (2 : ℝ) ≤ U := by exact_mod_cast hU
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hηa : 0 ≤ |η| := abs_nonneg η
  have hUinv : (U : ℝ) ^ 2 * (1 / (U : ℝ)) = U := by field_simp
  have hP : (U : ℝ) ≤ (q : ℝ) * (U : ℝ) ^ 2 * (1 / (U : ℝ) + |η|) := by
    have h1 : (U : ℝ) ≤ (U : ℝ) ^ 2 * (1 / (U : ℝ) + |η|) := by
      rw [mul_add, hUinv]; nlinarith [mul_nonneg (sq_nonneg (U : ℝ)) hηa]
    nlinarith [mul_nonneg (sub_nonneg.2 hq1) (le_trans (by linarith) h1)]
  set A : ℝ := 128 * Real.pi ^ 2 * C1 + 8 with hAdef
  have hA : 0 ≤ A := by rw [hAdef]; positivity
  set P : ℝ := (q : ℝ) * (U : ℝ) ^ 2 * (1 / (U : ℝ) + |η|) with hPdef
  have hP0 : 0 ≤ P := le_trans (by linarith) hP
  have hLpos : 0 < L := by linarith
  have hB2 : B ^ 2 ≤ 9 * L ^ 4 := by
    have h1 : B ^ 2 ≤ (3 * L) ^ 2 := pow_le_pow_left₀ hB0 hBL 2
    have h2 : L ^ 2 ≤ L ^ 4 := by nlinarith [sq_nonneg L, sq_nonneg (L ^ 2 - L), mul_pos hLpos hLpos]
    nlinarith
  have hfinal1 : A * q * X0 * (U : ℝ) ^ 2 * (1 / (U : ℝ) + |η|) * Real.log (2 * X0) ^ 4 ≤
      A * (X * P * L ^ 4) := by
    have e1 : A * q * X0 * (U : ℝ) ^ 2 * (1 / (U : ℝ) + |η|) * Real.log (2 * X0) ^ 4 =
        A * ((X0 : ℝ) * P * Real.log (2 * X0) ^ 4) := by rw [hPdef]; ring
    rw [e1]
    have hlp : 0 ≤ Real.log (2 * X0) ^ 4 := by positivity
    have : (X0 : ℝ) * P * Real.log (2 * X0) ^ 4 ≤ X * P * L ^ 4 := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hX0le hP0) hpow hlp (by positivity)
    exact mul_le_mul_of_nonneg_left this hA
  have hfinal2 : 2 * (3 ^ 2 * B ^ 2 * (U : ℝ)) ≤ 81 * (X * P * L ^ 4) := by
    have h1 : 18 * B ^ 2 * (U : ℝ) ≤ 18 * (9 * L ^ 4) * U := by
      gcongr
    have h2 : (U : ℝ) * 2 ≤ X * P := by
      have := mul_le_mul hX2 hP (by positivity) hX0
      linarith
    have h3 : (U : ℝ) * 2 * L ^ 4 ≤ X * P * L ^ 4 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : 2 * (3 ^ 2 * B ^ 2 * (U : ℝ)) = 18 * B ^ 2 * U := by ring
    have h5 : 18 * (9 * L ^ 4) * (U : ℝ) = 81 * ((U : ℝ) * 2 * L ^ 4) := by ring
    rw [h4]
    linarith
  calc ∑ m ∈ range (⌊4 * X⌋₊ + 1 + U), ‖Gw S (coefA ((a : ℝ) / q + η)) U m -
          c * Gw S (tseq η) U m‖ ^ 2
      = ∑ m ∈ range (⌊4 * X⌋₊ + 1 + U), ‖Gw S d U m‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [hdS S m]
    _ ≤ ∑ m ∈ range (⌊4 * X⌋₊ + 1 + U), (2 * ‖Gw S0 d U m‖ ^ 2 + 2 * ‖Gw T d U m‖ ^ 2) :=
        Finset.sum_le_sum (fun m _ => hsplit m)
    _ = 2 * ∑ m ∈ range (⌊4 * X⌋₊ + 1 + U), ‖Gw S0 d U m‖ ^ 2 +
          2 * ∑ m ∈ range (⌊4 * X⌋₊ + 1 + U), ‖Gw T d U m‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (A * (X * P * L ^ 4)) + 2 * (3 ^ 2 * B ^ 2 * (U : ℝ)) := by
        rw [hS0sum]
        have := le_trans hmain hfinal1
        linarith
    _ ≤ (2 * A + 81) * q * X * (U : ℝ) ^ 2 * (1 / (U : ℝ) + |η|) * L ^ 4 := by
        have e2 : (2 * A + 81) * q * X * (U : ℝ) ^ 2 * (1 / (U : ℝ) + |η|) * L ^ 4 =
            2 * (A * (X * P * L ^ 4)) + 81 * (X * P * L ^ 4) := by rw [hPdef]; ring
        rw [e2]; linarith

end H4P.SpecD5.LMS.S3

#print axioms H4P.SpecD5.LMS.S3.arcNode_of_selberg
