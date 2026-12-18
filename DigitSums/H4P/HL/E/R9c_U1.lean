import DigitSums.H4P.HL.E.R9b_Win

/-!
# Node R9 (Duet E seat r9c): local `U¹` closeness from fooling `U¹`-duals (Steps 3+5, `U¹` part)

Paper: H4 v7.3 (`duetE-work/T2/h4v73.tex`), `lem:transfer-T1`, Step 3 (l.343, the conclusion
`‖G_j - f'_j‖_{U^{D_*}_{q[L_3]}} = o(1)`) and Step 5 (l.347, monotonicity `U¹ ≤ U^{D_*}`), which
the paper takes from [TZ18, Corollary 3.9] (densification). For the local `U¹` norm that
`ModelStepL3` needs, this file gives a direct elementary argument, with no `U^{D_*}` norm and no
densification:

* `u1Dual N q L s` — the test function `n ↦ L⁻¹ ∑_{t ≤ L} 1_{intW}(n - qt) s(n - qt)` (an
  interior-restricted `U¹_{q[L]}` dual function of a `[-1,1]`-valued `s`); `|u1Dual| ≤ 1`.
* `sum_mul_u1Dual` — `∑_{n∈[N]} g(n) u1Dual(s)(n) = ∑_{x∈intW} s(x) avgL g x`.
* `intU1_le_of_fool` — if `|g| ≤ C' μ` on `[N]`, `g` fools `u1Dual(sign ∘ avgL g)` to accuracy
  `η'` and `∑_{x ∈ intW} (avgL μ x - 1)² ≤ B N`, then `IntU1(g) ≤ 2C'η' + 4C'²B`
  (pointwise `a² ≤ 2C'|a| + 4C'²(m-1)²` for `|a| ≤ C'm`).
* `u1Moment_of_majorant` — from `MajorantM4` (one- and two-form systems `x + qt_i` on `[1,L_3]^m`,
  `L ≤ 2`, `m ≤ 2`): for every `ε > 0`, eventually, `∑_{x∈intW}(avgL_{q,L_3} μ_k x - 1)² ≤ 3ε N_*`
  uniformly in `1 ≤ q ≤ A^{D_*}`.
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8

namespace H4P.HL.E.R9

/-- `E_{n∈[N]} g(n)`. -/
noncomputable def EN (N : ℕ) (g : ℤ → ℝ) : ℝ := (1 / (N : ℝ)) * ∑ n ∈ Icc (1 : ℤ) N, g n

/-- The interior-restricted `U¹_{q[L]}` dual function of `s`. -/
noncomputable def u1Dual (N q L : ℕ) (s : ℤ → ℝ) (n : ℤ) : ℝ :=
  (1 / (L : ℝ)) * ∑ t ∈ Icc 1 L,
    if n - (q : ℤ) * t ∈ intW N q L then s (n - (q : ℤ) * t) else 0

theorem abs_u1Dual_le (N q L : ℕ) (s : ℤ → ℝ) (hs : ∀ n, |s n| ≤ 1) (n : ℤ) :
    |u1Dual N q L s n| ≤ 1 := by
  unfold u1Dual
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL; simp
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (L : ℝ))]
  calc 1 / (L : ℝ) * |∑ t ∈ Icc 1 L,
        if n - (q : ℤ) * t ∈ intW N q L then s (n - (q : ℤ) * t) else 0|
      ≤ 1 / (L : ℝ) * ∑ _t ∈ Icc 1 L, (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun t _ => ?_)) (by positivity)
        split_ifs
        · exact hs _
        · simp
    _ = 1 := by simp; field_simp

theorem mem_intW {N q L : ℕ} {x : ℤ} :
    x ∈ intW N q L ↔ 1 ≤ x ∧ x + ((q * L : ℕ) : ℤ) ≤ N := by
  unfold intW U1win
  simp only [mem_filter, mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨?_, ?_⟩, h⟩
    · have : (0 : ℤ) ≤ ((q * L : ℕ) : ℤ) := by positivity
      omega
    · have : (0 : ℤ) ≤ ((q * L : ℕ) : ℤ) := by positivity
      omega

/-- `∑_{n∈[N]} g(n) u1Dual(s)(n) = ∑_{x∈intW} s(x) · avgL g x`. -/
theorem sum_mul_u1Dual (N q L : ℕ) (g s : ℤ → ℝ) :
    ∑ n ∈ Icc (1 : ℤ) N, g n * u1Dual N q L s n =
      ∑ x ∈ intW N q L, s x * avgL q L g x := by
  unfold u1Dual avgL
  have hstep : ∀ t ∈ Icc 1 L, ∑ n ∈ Icc (1 : ℤ) N,
      (if n - (q : ℤ) * t ∈ intW N q L then g n * s (n - (q : ℤ) * t) else 0) =
      ∑ x ∈ intW N q L, s x * g (x + (q : ℤ) * t) := by
    intro t ht
    rw [← sum_filter]
    refine Finset.sum_nbij' (fun n => n - (q : ℤ) * t) (fun x => x + (q : ℤ) * t) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [mem_filter] at hn
      exact hn.2
    · intro x hx
      have hx' := mem_intW.mp hx
      rw [mem_Icc] at ht
      have hqt0 : (0 : ℤ) ≤ (q : ℤ) * t := by positivity
      have hqtL : (q : ℤ) * t ≤ ((q * L : ℕ) : ℤ) := by
        push_cast; exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht.2) (by positivity)
      simp only [mem_filter, mem_Icc, add_sub_cancel_right]
      exact ⟨⟨by omega, by omega⟩, hx⟩
    · intro n _; simp
    · intro x _; simp
    · intro n _; ring
  calc ∑ n ∈ Icc (1 : ℤ) N, g n * (1 / (L : ℝ) * ∑ t ∈ Icc 1 L,
        if n - (q : ℤ) * t ∈ intW N q L then s (n - (q : ℤ) * t) else 0)
      = 1 / (L : ℝ) * ∑ t ∈ Icc 1 L, ∑ n ∈ Icc (1 : ℤ) N,
          (if n - (q : ℤ) * t ∈ intW N q L then g n * s (n - (q : ℤ) * t) else 0) := by
        simp_rw [Finset.mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun t _ => sum_congr rfl fun n _ => ?_
        split_ifs <;> ring
    _ = 1 / (L : ℝ) * ∑ t ∈ Icc 1 L, ∑ x ∈ intW N q L, s x * g (x + (q : ℤ) * t) := by
        rw [sum_congr rfl hstep]
    _ = ∑ x ∈ intW N q L, s x * (1 / (L : ℝ) * ∑ t ∈ Icc 1 L, g (x + (q : ℤ) * t)) := by
        rw [sum_comm, Finset.mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine sum_congr rfl fun t _ => ?_
        ring

/-- The sign `±1` of a real number (`1` at `0`). -/
noncomputable def sgn1 (a : ℝ) : ℝ := if 0 ≤ a then 1 else -1

theorem sgn1_mul (a : ℝ) : sgn1 a * a = |a| := by
  unfold sgn1; split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · push Not at h; rw [abs_of_neg h]; ring

theorem abs_sgn1 (a : ℝ) : |sgn1 a| ≤ 1 := by unfold sgn1; split_ifs <;> simp

/-- `a² ≤ 2C'|a| + 4C'²(m-1)²` for `|a| ≤ C'm`, `m ≥ 0`, `C' ≥ 0`. -/
theorem sq_le_split (a m Cp : ℝ) (hCp : 0 ≤ Cp) (hm : 0 ≤ m) (ha : |a| ≤ Cp * m) :
    a ^ 2 ≤ 2 * Cp * |a| + 4 * Cp ^ 2 * (m - 1) ^ 2 := by
  have hsq : a ^ 2 = |a| * |a| := by rw [← sq, sq_abs]
  have h0 : 0 ≤ |a| := abs_nonneg a
  by_cases h2 : m ≤ 2
  · have : |a| * |a| ≤ |a| * (2 * Cp) := mul_le_mul_of_nonneg_left (by nlinarith) h0
    nlinarith [sq_nonneg (m - 1), sq_nonneg Cp]
  · push Not at h2
    have hm1 : m ≤ 2 * (m - 1) := by linarith
    have h3 : |a| * |a| ≤ (Cp * m) * (Cp * m) := mul_le_mul ha ha h0 (by positivity)
    have h4 : (Cp * m) * (Cp * m) ≤ 4 * Cp ^ 2 * (m - 1) ^ 2 := by
      have : m * m ≤ (2 * (m - 1)) * (2 * (m - 1)) := mul_le_mul hm1 hm1 hm (by linarith)
      nlinarith [sq_nonneg Cp]
    nlinarith

/-- **`U¹` closeness from fooling.** Let `|g| ≤ C' μ` on `[N]`, `μ ≥ 0`, let `g` fool the dual
`u1Dual(sgn ∘ avgL g)` to accuracy `η'`, and let `∑_{x∈intW}(avgL μ x - 1)² ≤ B N`. Then
`IntU1(g) ≤ 2C'η' + 4C'²B`. -/
theorem intU1_le_of_fool (N q L : ℕ) (hN : 1 ≤ N) (g μ : ℤ → ℝ) (Cp η' B : ℝ) (hCp : 0 ≤ Cp)
    (hμ : ∀ n, 0 ≤ μ n) (hg : ∀ n ∈ Icc (1 : ℤ) N, |g n| ≤ Cp * μ n)
    (hfool : |EN N (fun n => g n * u1Dual N q L (fun x => sgn1 (avgL q L g x)) n)| ≤ η')
    (hmom : ∑ x ∈ intW N q L, (avgL q L μ x - 1) ^ 2 ≤ B * N) :
    IntU1 N q L g ≤ 2 * Cp * η' + 4 * Cp ^ 2 * B := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  -- the `L¹` sum is a fooled test
  have hL1 : (1 / (N : ℝ)) * ∑ x ∈ intW N q L, |avgL q L g x| ≤ η' := by
    have h1 : ∑ x ∈ intW N q L, |avgL q L g x| =
        ∑ n ∈ Icc (1 : ℤ) N, g n * u1Dual N q L (fun x => sgn1 (avgL q L g x)) n := by
      rw [sum_mul_u1Dual]
      exact sum_congr rfl fun x _ => (sgn1_mul _).symm
    rw [h1]
    exact (le_abs_self _).trans hfool
  -- pointwise domination on the interior
  have hdom : ∀ x ∈ intW N q L, |avgL q L g x| ≤ Cp * avgL q L μ x := by
    intro x hx
    have hx' := mem_intW.mp hx
    unfold avgL
    rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL; simp
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (L : ℝ))]
    calc 1 / (L : ℝ) * |∑ t ∈ Icc 1 L, g (x + (q : ℤ) * t)|
        ≤ 1 / (L : ℝ) * ∑ t ∈ Icc 1 L, Cp * μ (x + (q : ℤ) * t) := by
          refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun t ht => hg _ ?_)) (by positivity)
          rw [mem_Icc] at ht ⊢
          have hqt0 : (0 : ℤ) ≤ (q : ℤ) * t := by positivity
          have hqtL : (q : ℤ) * t ≤ ((q * L : ℕ) : ℤ) := by
            push_cast; exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht.2) (by positivity)
          constructor <;> omega
      _ = Cp * (1 / (L : ℝ) * ∑ t ∈ Icc 1 L, μ (x + (q : ℤ) * t)) := by
          rw [← Finset.mul_sum]; ring
  have hm0 : ∀ x, 0 ≤ avgL q L μ x := fun x => by
    unfold avgL; exact mul_nonneg (by positivity) (sum_nonneg fun t _ => hμ _)
  have hsum : ∑ x ∈ intW N q L, avgL q L g x ^ 2 ≤
      2 * Cp * ∑ x ∈ intW N q L, |avgL q L g x| +
        4 * Cp ^ 2 * ∑ x ∈ intW N q L, (avgL q L μ x - 1) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun x hx => sq_le_split _ _ Cp hCp (hm0 x) (hdom x hx)
  rw [IntU1_eq]
  calc 1 / (N : ℝ) * ∑ x ∈ intW N q L, avgL q L g x ^ 2
      ≤ 1 / (N : ℝ) * (2 * Cp * ∑ x ∈ intW N q L, |avgL q L g x| +
          4 * Cp ^ 2 * ∑ x ∈ intW N q L, (avgL q L μ x - 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * Cp * ((1 / (N : ℝ)) * ∑ x ∈ intW N q L, |avgL q L g x|) +
          4 * Cp ^ 2 * ((1 / (N : ℝ)) * ∑ x ∈ intW N q L, (avgL q L μ x - 1) ^ 2) := by ring
    _ ≤ 2 * Cp * η' + 4 * Cp ^ 2 * B := by
        gcongr
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hN0]; exact hmom

/-! ## The one-form system and the second moment from `MajorantM4` -/

/-- The single form `x + q t` on `ℤ¹`. -/
noncomputable def P1r9 (q : ℕ) : Fin 1 → MvPolynomial (Fin 1) ℤ :=
  fun _ => MvPolynomial.C (q : ℤ) * MvPolynomial.X 0

theorem eval_P1r9 (q : ℕ) (tt : Fin 1 → ℤ) (i : Fin 1) :
    MvPolynomial.eval tt (P1r9 q i) = (q : ℤ) * tt 0 := by
  simp [P1r9]

theorem tzForms_P1r9 (d : ℕ) (hd : 1 ≤ d) (q L : ℕ) (AC : ℝ) (Ntz : ℕ)
    (hqA : (q : ℝ) ≤ AC) (hA1 : 1 ≤ AC) (hrange : ((q * L : ℕ) : ℤ) ≤ (Ntz : ℤ)) :
    TZForms d AC Ntz (fun _ : Fin 1 => (0 : ℤ)) (fun _ => L) (P1r9 q) := by
  refine { deg := ?_, coeff := ?_, nonconst := ?_, range := ?_ }
  · intro i
    unfold P1r9
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]; omega
  · intro i s hs
    have hcs : (P1r9 q i).coeff s = if Finsupp.single 0 1 = s then (q : ℤ) else 0 := by
      unfold P1r9
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      split_ifs <;> simp
    rw [hcs]
    split_ifs
    · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]; exact hqA
    · rw [Int.cast_zero, abs_zero]; linarith
  · intro i i' hii'
    exact absurd (Subsingleton.elim i i') hii'
  · intro i tt htt
    have hm := (Fintype.mem_piFinset.mp htt) 0
    rw [mem_Icc] at hm
    have h1 : 1 ≤ tt 0 := by simpa using hm.1
    have h2 : tt 0 ≤ (L : ℤ) := by simpa using hm.2
    rw [eval_P1r9]
    have hqt0 : 0 ≤ (q : ℤ) * tt 0 := mul_nonneg (by positivity) (by omega)
    have hqL : (q : ℤ) * tt 0 ≤ ((q * L : ℕ) : ℤ) := by
      push_cast; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hR : |(((q : ℤ) * tt 0 : ℤ) : ℝ)| ≤ (Ntz : ℝ) := by
      rw [← Int.cast_abs, abs_of_nonneg hqt0]; exact_mod_cast hqL.trans hrange
    calc |(((q : ℤ) * tt 0 : ℤ) : ℝ)| ≤ (Ntz : ℝ) := hR
      _ = 1 * Ntz := (one_mul _).symm
      _ ≤ AC * Ntz := mul_le_mul_of_nonneg_right hA1 (Nat.cast_nonneg _)

/-- The one-form average is the mean of `avgL μ̃`. -/
theorem formsAvg_P1r9 (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (b r : ℕ) (y u : ℤ) (Ntz : ℕ) (I : Finset ℤ)
    (q L k : ℕ) :
    formsAvg χ w R b r y u Ntz I (fun _ => 0) (fun _ => L) (P1r9 q) (fun _ => k) =
      (1 / (#I : ℝ)) * ∑ x ∈ I,
        avgL q L (fun n => muP χ w R (bJ b r k) y (u + wrapN Ntz n)) x := by
  set μ : ℤ → ℝ := fun n => muP χ w R (bJ b r k) y (u + wrapN Ntz n)
  have hconv : ∀ x : ℤ, ∑ t ∈ Icc 1 L, μ (x + (q : ℤ) * t) =
      ∑ s ∈ Icc ((0 : ℤ) + 1) (0 + (L : ℤ)), μ (x + (q : ℤ) * s) := by
    intro x
    refine Finset.sum_nbij' (fun t => (t : ℤ)) (fun s => s.toNat) ?_ ?_ ?_ ?_ ?_
    · intro t ht; rw [mem_Icc] at ht ⊢; omega
    · intro s hs; rw [mem_Icc] at hs ⊢; omega
    · intro t _; simp
    · intro s hs; rw [mem_Icc] at hs; exact Int.toNat_of_nonneg (by omega)
    · intro t _; rfl
  have hbox : ∀ x : ℤ, ∑ mv ∈ boxM (fun _ : Fin 1 => (0 : ℤ)) (fun _ => L),
      ∏ i, μ (x + MvPolynomial.eval mv (P1r9 q i)) = ∑ t ∈ Icc 1 L, μ (x + (q : ℤ) * t) := by
    intro x
    rw [hconv, boxM]
    simp only [eval_P1r9, Fin.prod_univ_one]
    have := (Finset.prod_univ_sum (fun _ : Fin 1 => Icc ((0 : ℤ) + 1) (0 + (L : ℤ)))
      (fun _ s => μ (x + (q : ℤ) * s))).symm
    simp only [Fin.prod_univ_one] at this
    exact this
  have hcard : #(boxM (fun _ : Fin 1 => (0 : ℤ)) (fun _ => L)) = L := by
    simp [boxM, Fintype.card_piFinset, Int.card_Icc]
  unfold formsAvg
  rw [hcard]
  simp only [avgL]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← hbox x]
  ring

/-- **The second moment of the `U¹` window averages of `μ_k`, from `MajorantM4`.** For every
`ε > 0`, eventually, uniformly in the data and in `1 ≤ q ≤ A^{D_*}`:
`∑_{x∈intW} (avgL_{q,L_3} μ_k x - 1)² ≤ 3ε N_*`. -/
theorem u1Moment_of_majorant (K : KappaData) (κ : ℝ) (hκ : 0 < κ) (Cbox : ℕ) (hCbox : 1 ≤ Cbox)
    (χ : ℝ → ℝ) (d k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (η : ℝ) (hη : 0 < η) (w : ℝ → ℕ)
    (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) (Lmax Cc : ℝ)
    (hL2 : 2 ≤ Lmax) (hC2 : 2 ≤ Cc) (hCD : (K.Dstar : ℝ) ≤ Cc)
    (hM : MajorantM4 d η Lmax Cc κ χ w) (ε : ℝ) (hε : 0 < ε) :
    EvU d η w fun X H b r =>
      ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X, ∀ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ qMax K κ (w X) →
        ∑ x ∈ intW (Ns d (w X) H) q (L3 K κ Cbox k (w X) H),
          (avgL q (L3 K κ Cbox k (w X) H) (fun n => mu χ κ (w X) H b r k y u n) x - 1) ^ 2 ≤
            3 * ε * Ns d (w X) H := by
  have hd : 1 ≤ d := le_trans hk hkd
  filter_upwards [hM ε hε,
    r9Params K κ hκ Cbox hCbox d k hk hkd η hη w hw hWlog 1 one_pos] with X hMX hPX
  intro H b r hv y hy u hu q hq1 hqM
  obtain ⟨hR1, -, hL31, -, hL3s, hL30, hNs, hN1, hqf⟩ := hPX H b r hv
  obtain ⟨-, hqLN⟩ := hqf q hqM
  set N := Ns d (w X) H with hNdef
  set L3' := L3 K κ Cbox k (w X) H with hL3def
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (8 * N) (by omega)
  have hNp : N ≤ p := by omega
  have hA1 := one_le_Apar_rpow κ hκ (w X) Cc (by linarith)
  have hqA := le_Apar_rpow_of_le_qMax K κ hκ (w X) Cc hCD q hqM
  have hqL3 : q * L3' ≤ N :=
    (Nat.mul_le_mul_left q hL30).trans hqLN
  set μ : ℤ → ℝ := fun n => mu χ κ (w X) H b r k y u n with hμdef
  set μw : ℤ → ℝ := fun n => muP χ (w X) (Rpar κ (w X) H) (bJ b r k) y (u + wrapN p n)
    with hμwdef
  have hμw0 : ∀ n, 0 ≤ μw n := fun n => by
    have := muP_ge χ (w X) (Rpar κ (w X) H) hR1 (bJ b r k) y (u + wrapN p n)
    simp only [μw]; linarith
  -- on the interior, `μ` agrees with its wrapped version
  have hagree : ∀ x ∈ intW N q L3', avgL q L3' μ x = avgL q L3' μw x := by
    intro x hx
    have hx' := mem_intW.mp hx
    unfold avgL
    congr 1
    refine sum_congr rfl fun t ht => ?_
    rw [mem_Icc] at ht
    have hqt0 : (0 : ℤ) ≤ (q : ℤ) * t := by positivity
    have hqtL : (q : ℤ) * t ≤ ((q * L3' : ℕ) : ℤ) := by
      push_cast; exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht.2) (by positivity)
    simp only [μ, μw, mu]
    rw [wrapN_of_mem_r9 hNp ⟨by omega, by omega⟩]
  have hIsub : intW N q L3' ⊆ Icc 1 (N : ℤ) := by
    intro x hx
    have hx' := mem_intW.mp hx
    have : (0 : ℤ) ≤ ((q * L3' : ℕ) : ℤ) := by positivity
    rw [mem_Icc]; omega
  have hcardI : #(Icc (1 : ℤ) N) = N := by simp [Int.card_Icc]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hIs : (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) ≤ (#(Icc (1 : ℤ) N) : ℝ) := by
    rw [hcardI]; exact hNs
  have hL3p : L3' ≤ p := hL30.trans ((Nat.le_mul_of_pos_left _ hq1).trans (hqLN.trans hNp))
  -- the forms condition for the one- and two-form systems
  have h1 := hMX H b r hv y hy u hu p hp hp1.le (by omega) 1 1 le_rfl (by push_cast; linarith) le_rfl
    (by push_cast; linarith)
    (fun _ => k) (fun _ => hkd) (fun _ => 0) (fun _ => L3') (fun _ => ⟨hL3s, hL3p⟩)
    (Icc 1 (N : ℤ)) ⟨_, _, rfl⟩ (Icc_subset_Icc le_rfl (by exact_mod_cast hNp)) hIs
    (P1r9 q) (tzForms_P1r9 d hd q L3' _ p hqA hA1 (by exact_mod_cast hqL3.trans hNp))
  have h2 := hMX H b r hv y hy u hu p hp hp1.le (by omega) 2 2 (by norm_num) (by exact_mod_cast hL2)
    (by norm_num) (by exact_mod_cast hC2)
    (fun _ => k) (fun _ => hkd) (fun _ => 0) (fun _ => L3') (fun _ => ⟨hL3s, hL3p⟩)
    (Icc 1 (N : ℤ)) ⟨_, _, rfl⟩ (Icc_subset_Icc le_rfl (by exact_mod_cast hNp)) hIs
    (P2r9 q 0) (tzForms_P2r9 d hd q L3' hq1 0 _ p hqA hA1
      (by rw [abs_zero, zero_add]; exact_mod_cast hqL3.trans hNp))
  rw [formsAvg_P1r9] at h1
  have hsq := piece_le_r9 χ (w X) (Rpar κ (w X) H) b r k μw 1 zero_le_one hR1 y u p
    (fun n => by rw [one_mul, abs_of_nonneg (hμw0 n)]) q L3' hL31 0 (Icc 1 (N : ℤ))
    (by rw [hcardI]; omega)
  simp only [add_zero] at hsq
  rw [hcardI] at h1 hsq
  have hmean : (1 - ε) * N ≤ ∑ x ∈ Icc (1 : ℤ) N, avgL q L3' μw x := by
    have := (abs_le.mp h1).1
    have h' : (1 / (N : ℝ)) * ∑ x ∈ Icc (1 : ℤ) N, avgL q L3' μw x ≥ 1 - ε := by linarith
    rw [ge_iff_le, div_mul_eq_mul_div, one_mul, le_div_iff₀ hN0] at h'
    linarith
  have hsecond : ∑ x ∈ Icc (1 : ℤ) N, avgL q L3' μw x ^ 2 ≤ (1 + ε) * N := by
    have := (abs_le.mp h2).2
    calc ∑ x ∈ Icc (1 : ℤ) N, avgL q L3' μw x ^ 2
        ≤ 1 ^ 2 * (N : ℝ) * formsAvg χ (w X) (Rpar κ (w X) H) b r y u p (Icc 1 (N : ℤ))
            (fun _ => 0) (fun _ => L3') (P2r9 q 0) (fun _ => k) := hsq
      _ ≤ 1 ^ 2 * (N : ℝ) * (1 + ε) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (1 + ε) * N := by ring
  calc ∑ x ∈ intW N q L3', (avgL q L3' μ x - 1) ^ 2
      = ∑ x ∈ intW N q L3', (avgL q L3' μw x - 1) ^ 2 :=
        sum_congr rfl fun x hx => by rw [hagree x hx]
    _ ≤ ∑ x ∈ Icc (1 : ℤ) N, (avgL q L3' μw x - 1) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hIsub fun x _ _ => sq_nonneg _
    _ = ∑ x ∈ Icc (1 : ℤ) N, avgL q L3' μw x ^ 2 -
          2 * ∑ x ∈ Icc (1 : ℤ) N, avgL q L3' μw x + N := by
        have : ∑ x ∈ Icc (1 : ℤ) N, (avgL q L3' μw x - 1) ^ 2 =
            ∑ x ∈ Icc (1 : ℤ) N, (avgL q L3' μw x ^ 2 - 2 * avgL q L3' μw x + 1) :=
          sum_congr rfl fun x _ => by ring
        rw [this, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, sum_const, hcardI,
          nsmul_eq_mul, mul_one]
    _ ≤ 3 * ε * N := by nlinarith

end H4P.HL.E.R9
