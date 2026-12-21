import DigitSums.H1.D1220.B3SubcaseBCore

/-!
# D1220 / (b3): reusable parts of `Node_PCFejer` (Paper 1 Step 2) -- partial

* `list_prod_sub_le`: telescoping `|Π a_i - Π b_i| ≤ Σ |a_i - b_i|` for `|a_i|, |b_i| ≤ 1`
  (the "by telescoping, the replacement error is at most `Σ_ρ |g_ρ - g̃_ρ|`" step).
* `d1_ge_inv_of_not_dvd`, `jump_block_sum`, `jump_range_sum`: the arithmetic ℓ² bound of the
  third bullet of Step 2: for `(c, M) = 1`,
  `Σ_{w ∈ [w0, w0+K)} min(L, ‖c w / M‖^{-1})² ≤ (K/M + 1)(4 B² + 2 B M)`.
-/

namespace D1220.B3

open Finset

theorem list_prod_norm_le_one (l : List ℂ) (h : ∀ x ∈ l, ‖x‖ ≤ 1) : ‖l.prod‖ ≤ 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons, norm_mul]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    calc ‖x‖ * ‖l.prod‖ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem list_prod_sub_le (l : List (ℂ × ℂ)) (h : ∀ p ∈ l, ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1) :
    ‖(l.map (fun p => p.1)).prod - (l.map (fun p => p.2)).prod‖ ≤
      (l.map (fun p => ‖p.1 - p.2‖)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := h p (List.mem_cons_self ..)
    have hl : ∀ q ∈ l, ‖q.1‖ ≤ 1 ∧ ‖q.2‖ ≤ 1 := fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hA : ‖(l.map (fun p => p.1)).prod‖ ≤ 1 := by
      refine list_prod_norm_le_one _ (fun x hx => ?_)
      rw [List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx; exact (hl y hy).1
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have e : p.1 * (l.map (fun p => p.1)).prod - p.2 * (l.map (fun p => p.2)).prod =
        (p.1 - p.2) * (l.map (fun p => p.1)).prod +
          p.2 * ((l.map (fun p => p.1)).prod - (l.map (fun p => p.2)).prod) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖p.1 - p.2‖ * ‖(l.map (fun p => p.1)).prod‖ ≤ ‖p.1 - p.2‖ := by
      calc _ ≤ ‖p.1 - p.2‖ * 1 := mul_le_mul_of_nonneg_left hA (norm_nonneg _)
        _ = _ := mul_one _
    have h2 : ‖p.2‖ * ‖(l.map (fun p => p.1)).prod - (l.map (fun p => p.2)).prod‖ ≤
        (l.map (fun p => ‖p.1 - p.2‖)).sum := by
      calc _ ≤ 1 * ‖(l.map (fun p => p.1)).prod - (l.map (fun p => p.2)).prod‖ :=
            mul_le_mul_of_nonneg_right hp.2 (norm_nonneg _)
        _ = _ := one_mul _
        _ ≤ _ := ih hl
    linarith

/-- If `M ∤ x` then `‖x / M‖ ≥ 1/M`. -/
theorem d1_ge_inv_of_not_dvd (x : ℤ) (M : ℕ) (hM : 1 ≤ M) (h : ¬ (M : ℤ) ∣ x) :
    1 / (M : ℝ) ≤ d1 ((x : ℝ) / M) := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  unfold d1
  set m := round ((x : ℝ) / M)
  have hne : x - m * M ≠ 0 := by
    intro h0; exact h ⟨m, by linarith⟩
  have hge : (1 : ℝ) ≤ |((x : ℝ) - m * M)| := by
    have : (1 : ℤ) ≤ |x - m * M| := Int.one_le_abs hne
    exact_mod_cast this
  have e : |(x : ℝ) / M - m| = |(x : ℝ) - m * M| / M := by
    rw [← abs_of_pos hMR, ← abs_div, abs_of_pos hMR]; congr 1; field_simp
  rw [e]; exact div_le_div_of_nonneg_right hge hMR.le

/-- One block of `M` consecutive `w`: the points `c w / M` are `1/M`-separated. -/
theorem jump_block_sum (c : ℤ) (M : ℕ) (hM : 1 ≤ M) (hc : Nat.Coprime c.natAbs M)
    (w0 : ℕ) (F : ℕ → ℝ) (B : ℝ) (hB : 0 < B) (hF0 : ∀ w, 0 ≤ F w) (hFB : ∀ w, F w ≤ B)
    (hFd : ∀ w : ℕ, d1 ((c : ℝ) * w / M) * F w ≤ 1 / 2) :
    ∑ w ∈ Finset.Ico w0 (w0 + M), F w ^ 2 ≤ 4 * B ^ 2 + 2 * B * M := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have h := sep_sum (Finset.Ico w0 (w0 + M)) (fun w : ℕ => (c : ℝ) * w / M) F B (1 / (M : ℝ)) hB
    (by positivity) hF0 (fun w _ => hFB w) (fun w _ => hFd w) (by
      intro i hi j hj hij
      simp only [Finset.mem_Ico] at hi hj
      have e : (c : ℝ) * i / M - (c : ℝ) * j / M = ((c * ((i : ℤ) - j) : ℤ) : ℝ) / M := by
        push_cast; ring
      rw [e]
      refine d1_ge_inv_of_not_dvd _ M hM ?_
      intro hdvd
      have hcopZ : IsCoprime (M : ℤ) c := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; simpa [Int.gcd, Int.natAbs_natCast] using hc
      have hdk : (M : ℤ) ∣ ((i : ℤ) - j) := hcopZ.dvd_of_dvd_mul_left hdvd
      have hk0 : ((i : ℤ) - j) ≠ 0 := by omega
      have := Int.le_of_dvd (abs_pos.2 hk0) ((dvd_abs _ _).2 hdk)
      have : |((i : ℤ) - j)| < M := by rw [abs_lt]; omega
      omega)
  have e : 2 * B / (1 / (M : ℝ)) = 2 * B * M := by field_simp
  rw [e] at h; exact h

/-- Range version: `K` consecutive `w` need `⌈K/M⌉` blocks. -/
theorem jump_range_sum (c : ℤ) (M : ℕ) (hM : 1 ≤ M) (hc : Nat.Coprime c.natAbs M)
    (w0 K : ℕ) (F : ℕ → ℝ) (B : ℝ) (hB : 0 < B) (hF0 : ∀ w, 0 ≤ F w) (hFB : ∀ w, F w ≤ B)
    (hFd : ∀ w : ℕ, d1 ((c : ℝ) * w / M) * F w ≤ 1 / 2) :
    ∑ w ∈ Finset.Ico w0 (w0 + K), F w ^ 2 ≤ ((K : ℝ) / M + 1) * (4 * B ^ 2 + 2 * B * M) := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  set E := 4 * B ^ 2 + 2 * B * M with hE
  have hE0 : 0 ≤ E := by positivity
  have hblk : ∀ cc : ℕ, ∑ w ∈ Finset.Ico w0 (w0 + cc * M), F w ^ 2 ≤ cc * E := by
    intro cc
    induction cc with
    | zero => simp
    | succ cc ih =>
      rw [show w0 + (cc + 1) * M = (w0 + cc * M) + M by ring,
        ← Finset.sum_Ico_consecutive _ (show w0 ≤ w0 + cc * M by omega)
          (show w0 + cc * M ≤ w0 + cc * M + M by omega)]
      have := jump_block_sum c M hM hc (w0 + cc * M) F B hB hF0 hFB hFd
      push_cast; linarith
  set cc := K / M + 1 with hcc
  have hKc : K ≤ cc * M := by
    have := Nat.lt_div_mul_add (a := K) (b := M) (by omega)
    rw [hcc]; nlinarith [Nat.div_add_mod K M, Nat.mod_lt K (show 0 < M by omega)]
  calc ∑ w ∈ Finset.Ico w0 (w0 + K), F w ^ 2 ≤ ∑ w ∈ Finset.Ico w0 (w0 + cc * M), F w ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
          fun w _ _ => sq_nonneg _
    _ ≤ cc * E := hblk cc
    _ ≤ ((K : ℝ) / M + 1) * E := by
        refine mul_le_mul_of_nonneg_right ?_ hE0
        rw [hcc]; push_cast
        have h1 : ((K / M : ℕ) : ℝ) ≤ (K : ℝ) / M := Nat.cast_div_le
        linarith

end D1220.B3
