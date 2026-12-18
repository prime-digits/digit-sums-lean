import DigitSums.H1A.Spec
namespace D40Bridge

open DigitSums.H1A.Spec Finset
open scoped BigOperators

noncomputable section

/-- Internal analytic obligation on a prefix chosen independently in each cell. -/
def independentPrefixes : Prop :=
  ∃ k : ℕ → ℕ, Computable k ∧ ∀ d : ℕ, 1 ≤ d →
    ∀ n : ℕ, 1 ≤ n → ∀ (P : Label → Phase n) (T : Label → ℕ),
      (∀ z ∈ cells n (width n (k d)), degreeLE d (P z)) →
      ∑ z ∈ cells n (width n (k d)), ‖cellSum (width n (k d)) z (P z) 0 (T z)‖ ≤
        scale (k d) * Real.exp (-(Z n / scale (k d)))

theorem sub_prefix {n l L U : ℕ} (h : L ≤ U) (z : Label) (P : Phase n) :
    cellSum l z P L U = cellSum l z P 0 U - cellSum l z P 0 L := by
  classical
  unfold cellSum
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  by_cases hm : m < L
  · simp [inInterval, hm, hm.trans_le h, Nat.not_le.mpr hm]
  · simp [inInterval, hm, Nat.le_of_not_gt hm]

theorem partition_sum {n : ℕ} (l : ℕ) (P : Phase n) (L U : ℕ) :
    ∑ z ∈ cells n l, cellSum l z P L U = globalSum P L U := by
  classical
  exact sum_fiberwise_of_maps_to (fun m hm => mem_image_of_mem (label n l) hm)
    (inInterval P L U)

theorem scale_lower {β : ℝ} (hb : β < 1/4) :
    ∃ K > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → (n : ℝ)^β ≤ K * Z n := by
  let u : ℝ := (1/4 - β) / (7/4)
  have hu : 0 < u := by dsimp [u]; linarith
  let K : ℝ := ((2 : ℝ)^u / u) ^ (7/4 : ℝ)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log (2 * n) := Real.log_pos (by linarith)
  have hbase := Real.log_le_rpow_div (x := 2 * (n : ℝ)) (by positivity) hu
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hn0.le] at hbase
  have hden : Real.log (2 * n) ^ (7/4 : ℝ) ≤ K * (n : ℝ)^(1/4 - β) := by
    calc
      _ ≤ (((2 : ℝ)^u / u) * (n : ℝ)^u) ^ (7/4 : ℝ) :=
        Real.rpow_le_rpow hlog.le (by linarith only [hbase, (show
          (2 : ℝ)^u * (n : ℝ)^u / u = 2^u / u * (n : ℝ)^u by ring)]) (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn0.le]
        have he : u * (7/4) = 1/4 - β := by dsimp [u]; ring
        rw [he]
  unfold Z
  rw [← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos hlog _)]
  calc
    _ ≤ (n : ℝ)^β * (K * (n : ℝ)^(1/4 - β)) :=
      mul_le_mul_of_nonneg_left hden (Real.rpow_nonneg hn0.le _)
    _ = K * (n : ℝ)^(1/4 : ℝ) := by
      rw [mul_left_comm, ← Real.rpow_add hn0, add_sub_cancel]

theorem thm_main_part_prefix (h : independentPrefixes) : DigitSums.H1A.Spec.thm_main := by
  classical
  obtain ⟨k, hk, hp⟩ := h
  refine ⟨k, hk, ?_⟩
  intro d hd
  have hs : sharp d (k d) := by
    intro n hn P L U hP hLU
    let zs := cells n (width n (k d))
    calc
      _ ≤ ∑ z ∈ zs, (‖cellSum (width n (k d)) z (P z) 0 (U z)‖ +
                        ‖cellSum (width n (k d)) z (P z) 0 (L z)‖) := by
        apply sum_le_sum
        intro z hz
        rw [sub_prefix (hLU z hz)]
        exact norm_sub_le _ _
      _ ≤ _ := by
        rw [sum_add_distrib]
        linarith only [hp d hd n hn P U hP, hp d hd n hn P L hP]
  refine ⟨hs, ?_⟩
  intro β _ hb
  obtain ⟨K, hK, hscale⟩ := scale_lower hb
  let M := scale (k d)
  have hM : 0 < M := by dsimp [M, scale]; positivity
  refine ⟨1 / (K * M), by positivity, 2 * M, by positivity, ?_⟩
  intro n hn P hP L U hLU
  calc
    _ ≤ ∑ z ∈ cells n (width n (k d)), ‖cellSum (width n (k d)) z P L U‖ := by
      rw [← partition_sum (width n (k d)) P L U]
      exact norm_sum_le _ _
    _ ≤ 2 * M * Real.exp (-(Z n / M)) :=
      hs n hn (fun _ => P) (fun _ => L) (fun _ => U) (fun _ _ => hP) (fun _ _ => hLU)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have h' := (div_le_iff₀ hK).mpr (by linarith only [hscale n hn] :
        (n : ℝ)^β ≤ Z n * K)
      have h'' := div_le_div_of_nonneg_right h' hM.le
      convert neg_le_neg h'' using 1
      · ring

end

end D40Bridge
