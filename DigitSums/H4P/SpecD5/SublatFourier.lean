import DigitSums.H4P.SpecD5.SublatBase
import DigitSums.H4P.SpecD5.SublatWrap

/-!
# Q12909: Fourier input for `lem:sublattice-l1` (1): generic DFT on `ℤ/N`:
integer orthogonality, Parseval, inversion, Dirichlet kernel bound.
-/

open Finset
open scoped BigOperators

namespace H4P.SpecD5
open H4P.SpecHL

/-- generic DFT, `ĝ(t) = N⁻¹ ∑_{r<N} g(r) e(-rt/N)`. -/
noncomputable def dft (N : ℕ) (g : ℕ → ℂ) (t : ℤ) : ℂ :=
  (1 / (N : ℂ)) * ∑ r ∈ range N, g r * e (-((r : ℝ) * (t : ℝ) / (N : ℝ)))

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem e_neg (x : ℝ) : e (-x) = (starRingEnd ℂ) (e x) := by
  unfold e
  rw [← Complex.exp_conj]; congr 1
  simp [map_mul, Complex.conj_ofReal, map_ofNat]

theorem e_int (n : ℤ) : e (n : ℝ) = 1 := by
  unfold e
  have : (2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ)) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem e_pow (x : ℝ) (n : ℕ) : e (x) ^ n = e (n * x) := by
  unfold e; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring

/-- integer orthogonality: `∑_{t<N} e(-k t / N) = N` if `N ∣ k` and `0` otherwise. -/
theorem orth_int (N : ℕ) (hN : 0 < N) (k : ℤ) :
    ∑ t ∈ range N, e (-((k : ℝ) * (t : ℝ) / (N : ℝ))) = if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  split_ifs with hd
  · obtain ⟨m, rfl⟩ := hd
    have : ∀ t ∈ range N, e (-(((N : ℤ) * m : ℤ) * (t : ℝ) / (N : ℝ))) = 1 := by
      intro t _
      have : -((((N : ℤ) * m : ℤ) : ℝ) * (t : ℝ) / (N : ℝ)) = ((-(m * t) : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [this, e_int]
    rw [Finset.sum_congr rfl this]; simp
  · set ζ : ℂ := e (-((k : ℝ) / (N : ℝ))) with hζ
    have hpow : ∀ t : ℕ, e (-((k : ℝ) * (t : ℝ) / (N : ℝ))) = ζ ^ t := by
      intro t
      rw [hζ, e_pow]; congr 1; field_simp
    simp_rw [hpow]
    have hne : ζ ≠ 1 := by
      intro h
      rw [hζ] at h; unfold e at h
      rw [Complex.exp_eq_one_iff] at h
      obtain ⟨n, hn⟩ := h
      apply hd
      have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      have h2 : (k : ℂ) = (-(n : ℂ)) * N := by
        have := hn
        push_cast at this
        field_simp at this
        linear_combination (-1 : ℂ) * this
      have h4 : k = -n * N := by exact_mod_cast h2
      exact ⟨-n, by rw [h4]; ring⟩
    have hN1 : ζ ^ N = 1 := by
      rw [hζ, e_pow, ← e_int (-k)]; congr 1; push_cast; field_simp
    rw [geom_sum_eq hne, hN1]; simp


theorem dvd_sub_iff_eq (N : ℕ) (r r' : ℕ) (hr : r < N) (hr' : r' < N) :
    (N : ℤ) ∣ ((r : ℤ) - r') ↔ r = r' := by
  constructor
  · intro h
    have h0 : (r : ℤ) - r' = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd h
      rw [abs_lt]; constructor <;> omega
    omega
  · rintro rfl; simp

/-- Fourier inversion on `ℤ/N`. -/
theorem dft_inv (N : ℕ) (hN : 0 < N) (g : ℕ → ℂ) (r : ℕ) (hr : r < N) :
    g r = ∑ t ∈ range N, dft N g (t : ℤ) * e ((r : ℝ) * (t : ℝ) / (N : ℝ)) := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have step : ∑ t ∈ range N, dft N g (t : ℤ) * e ((r : ℝ) * (t : ℝ) / (N : ℝ)) =
      ∑ t ∈ range N, ∑ r' ∈ range N, 1 / (N : ℂ) * (g r' * e (-((r' : ℝ) * (((t : ℤ) : ℝ)) / (N : ℝ)))) *
        e ((r : ℝ) * (t : ℝ) / (N : ℝ)) := by
    refine Finset.sum_congr rfl (fun t _ => ?_)
    unfold dft
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [step, Finset.sum_comm]
  have : ∀ r' ∈ range N, ∑ t ∈ range N, 1 / (N : ℂ) * (g r' * e (-((r' : ℝ) * (((t : ℤ) : ℝ)) / (N : ℝ)))) *
      e ((r : ℝ) * (t : ℝ) / (N : ℝ)) = 1 / (N : ℂ) * g r' * (if r' = r then (N : ℂ) else 0) := by
    intro r' hr'
    have hk := orth_int N hN ((r' : ℤ) - r)
    rw [if_congr (dvd_sub_iff_eq N r' r (mem_range.mp hr') hr) rfl rfl] at hk
    have h2 : ∀ t ∈ range N, 1 / (N : ℂ) * (g r' * e (-((r' : ℝ) * (((t : ℤ) : ℝ)) / (N : ℝ)))) *
        e ((r : ℝ) * (t : ℝ) / (N : ℝ)) = 1 / (N : ℂ) * g r' *
        e (-((((r' : ℤ) - r : ℤ) : ℝ) * (t : ℝ) / (N : ℝ))) := by
      intro t _
      have : -((((r' : ℤ) - r : ℤ) : ℝ) * (t : ℝ) / (N : ℝ)) =
          -((r' : ℝ) * (((t : ℤ) : ℝ)) / (N : ℝ)) + (r : ℝ) * (t : ℝ) / (N : ℝ) := by
        push_cast; ring
      rw [this, e_add]; ring
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, hk]
  rw [Finset.sum_congr rfl this, Finset.sum_eq_single r]
  · simp; field_simp
  · intro r' _ hne; simp [hne]
  · intro h; exact absurd (mem_range.mpr hr) h


theorem dft_parseval (N : ℕ) (hN : 0 < N) (g : ℕ → ℂ) :
    (N : ℝ) * ∑ t ∈ range N, ‖dft N g (t : ℤ)‖ ^ 2 = ∑ r ∈ range N, ‖g r‖ ^ 2 := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hc : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
    intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sum, Complex.ofReal_natCast]
  simp_rw [hc]
  have h1 : ∀ r ∈ range N, g r * (starRingEnd ℂ) (g r) =
      ∑ t ∈ range N, dft N g (t : ℤ) * (e ((r : ℝ) * (t : ℝ) / (N : ℝ)) * (starRingEnd ℂ) (g r)) := by
    intro r hr
    have := congrArg (fun z => z * (starRingEnd ℂ) (g r)) (dft_inv N hN g r (mem_range.mp hr))
    refine this.trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun t _ => by ring)
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  have h2 : ∑ r ∈ range N, e ((r : ℝ) * (t : ℝ) / (N : ℝ)) * (starRingEnd ℂ) (g r) =
      (N : ℂ) * (starRingEnd ℂ) (dft N g (t : ℤ)) := by
    unfold dft
    rw [map_mul, map_sum]
    simp only [map_mul, map_div₀, map_one, map_natCast]
    rw [Finset.mul_sum]
    have h3 : ∀ r ∈ range N, e ((r : ℝ) * (t : ℝ) / (N : ℝ)) * (starRingEnd ℂ) (g r) =
        (N : ℂ) * (1 / (N : ℂ) * ((starRingEnd ℂ) (g r) *
          (starRingEnd ℂ) (e (-((r : ℝ) * (((t : ℤ) : ℝ)) / (N : ℝ)))))) := by
      intro r _
      rw [e_neg, Complex.conj_conj]
      simp only [Int.cast_natCast]
      field_simp
    rw [Finset.sum_congr rfl h3, ← Finset.mul_sum]
  rw [← Finset.mul_sum, h2]; ring


theorem abs_sin_pi_ge (x : ℝ) : 2 * distZ x ≤ |Real.sin (Real.pi * x)| := by
  set n : ℤ := round x with hn
  set y : ℝ := x - n with hy
  have hy1 : |y| ≤ 1 / 2 := abs_sub_round x
  have hd : distZ x = |y| := rfl
  have : Real.pi * x = Real.pi * y + n * Real.pi := by rw [hy]; ring
  have hs : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * y)| := by
    rw [this, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hs, hd]
  have hpi : |Real.pi * y| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hpi, abs_mul, abs_of_pos Real.pi_pos]
  have := Real.mul_le_sin (x := Real.pi * |y|) (by positivity) (by nlinarith [Real.pi_pos])
  have h2 : 2 / Real.pi * (Real.pi * |y|) = 2 * |y| := by field_simp
  linarith

theorem norm_e_sub_one (x : ℝ) : 4 * distZ x ≤ ‖e x - 1‖ := by
  have : e x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
    unfold e; congr 1; push_cast; ring
  rw [this, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h2 : 2 * Real.pi * x / 2 = Real.pi * x := by ring
  rw [h2]
  have := abs_sin_pi_ge x
  norm_num
  linarith

/-- Dirichlet kernel: `‖∑_{r<M} e(xr)‖ ≤ 1/(2‖x‖)` when `‖x‖ > 0`. -/
theorem dirichlet_le (M : ℕ) (x : ℝ) (hx : 0 < distZ x) :
    ‖∑ r ∈ range M, e (x * r)‖ ≤ 1 / (2 * distZ x) := by
  have hne : e x ≠ 1 := by
    intro h
    have := norm_e_sub_one x
    rw [h, sub_self, norm_zero] at this
    linarith
  have hp : ∀ r : ℕ, e (x * r) = (e x) ^ r := by
    intro r; rw [e_pow]; congr 1; ring
  simp_rw [hp]
  rw [geom_sum_eq hne, norm_div]
  have h1 : ‖e x ^ M - 1‖ ≤ 2 := by
    calc ‖e x ^ M - 1‖ ≤ ‖e x ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_e]; norm_num
  have h2 := norm_e_sub_one x
  have hpos : 0 < ‖e x - 1‖ := by linarith
  rw [div_le_div_iff₀ hpos (by positivity)]
  nlinarith


theorem distZ_add_int (y : ℝ) (c : ℤ) : distZ (y + c) = distZ y := by
  unfold distZ
  rw [round_add_intCast]; congr 1; push_cast; ring

theorem le_distZ_of {a y : ℝ} (ha : 0 ≤ a) (h1 : a ≤ y) (h2 : a ≤ 1 - y) : a ≤ distZ y := by
  unfold distZ
  set n := round y with hn
  rcases le_or_gt n 0 with h | h
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]; linarith

/-- the kernel `‖M⁻¹ ∑_{r<M} e(x r)‖`. -/
noncomputable def Kd (M : ℕ) (x : ℝ) : ℝ := ‖(1 / (M : ℂ)) * ∑ r ∈ range M, e (x * r)‖

theorem Kd_le_one (M : ℕ) (hM : 0 < M) (x : ℝ) : Kd M x ≤ 1 := by
  unfold Kd
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have : ‖∑ r ∈ range M, e (x * r)‖ ≤ M := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_e]
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [one_div, inv_mul_le_iff₀ hM']; simpa using this

/-- majorant of the kernel by cyclic distance index `k` -/
noncomputable def Dm (M k : ℕ) : ℝ :=
  if k ≤ 1 then 1 else 1 / (2 * ((k : ℝ) - 1)) + 1 / (2 * ((M : ℝ) - k))

theorem Kd_le_Dm (M : ℕ) (hM : 0 < M) (k : ℕ) (hk : k < M) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 1) (c : ℤ) :
    Kd M (((k : ℝ) - θ) / M + c) ≤ Dm M k := by
  unfold Dm
  split_ifs with hk1
  · exact Kd_le_one M hM _
  · have hk1 := not_le.mp hk1
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk1
    have hkM : (k : ℝ) + 1 ≤ M := by exact_mod_cast hk
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    set y : ℝ := ((k : ℝ) - θ) / M with hy
    have hd : ((k : ℝ) - 1) / M ≤ distZ y ∨ ((M : ℝ) - k) / M ≤ distZ y ∨ True := Or.inr (Or.inr trivial)
    have hpos : 0 < min (((k : ℝ) - 1) / M) (((M : ℝ) - k) / M) := by
      apply lt_min <;> apply div_pos <;> linarith
    have hmin : min (((k : ℝ) - 1) / M) (((M : ℝ) - k) / M) ≤ distZ y := by
      apply le_distZ_of hpos.le
      · refine (min_le_left _ _).trans ?_
        rw [hy]; apply div_le_div_of_nonneg_right _ hMr.le; linarith
      · refine (min_le_right _ _).trans ?_
        rw [hy, le_sub_iff_add_le, ← add_div, div_le_one hMr]; linarith
    have hdp : 0 < distZ (y + c) := by rw [distZ_add_int]; linarith
    have hdir := dirichlet_le M (y + c) hdp
    rw [distZ_add_int] at hdir
    unfold Kd
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have e1 : 1 / (M : ℝ) * ‖∑ r ∈ range M, e ((y + c) * r)‖ ≤ 1 / (M : ℝ) * (1 / (2 * distZ y)) :=
      mul_le_mul_of_nonneg_left hdir (by positivity)
    refine e1.trans ?_
    -- 1/(M) * 1/(2 distZ y) ≤ 1/(2(k-1)) + 1/(2(M-k))
    have hdy : min ((k - 1 : ℝ) / M) ((M - k : ℝ) / M) = min (k - 1 : ℝ) (M - k) / M := by
      rw [min_div_div_right hMr.le]
    rw [hdy] at hmin
    have hm2 : 0 < min (k - 1 : ℝ) (M - k) := lt_min (by linarith) (by linarith)
    have : 1 / (M : ℝ) * (1 / (2 * distZ y)) ≤ 1 / (2 * min (k - 1 : ℝ) (M - k)) := by
      have hdy0 : min (k - 1 : ℝ) (M - k) / M ≤ distZ y := hmin
      have hdy1 : 0 < distZ y := lt_of_lt_of_le (by positivity) hdy0
      rw [show 1 / (M : ℝ) * (1 / (2 * distZ y)) = 1 / (2 * (M * distZ y)) by field_simp]
      apply one_div_le_one_div_of_le (by positivity)
      have : min (k - 1 : ℝ) (M - k) ≤ M * distZ y := by
        rw [div_le_iff₀ hMr] at hdy0; linarith
      linarith
    refine this.trans ?_
    rcases le_total ((k : ℝ) - 1) ((M : ℝ) - k) with h | h
    · rw [min_eq_left h]
      have : 0 ≤ 1 / (2 * ((M : ℝ) - k)) := by apply div_nonneg <;> linarith
      linarith
    · rw [min_eq_right h]
      have : 0 ≤ 1 / (2 * ((k : ℝ) - 1)) := by apply div_nonneg <;> linarith
      linarith


/-- `F(θ) = M⁻¹ ∑_{r<M} g(r) e(-θ r/M)`, the DFT at a real frequency. -/
noncomputable def Fb (M : ℕ) (g : ℕ → ℂ) (θ : ℝ) : ℂ :=
  (1 / (M : ℂ)) * ∑ r ∈ range M, g r * e (-(θ * (r : ℝ) / (M : ℝ)))

theorem Fb_le (M : ℕ) (hM : 0 < M) (g : ℕ → ℂ) (θ : ℝ) :
    ‖Fb M g θ‖ ≤ ∑ w ∈ range M, ‖dft M g (w : ℤ)‖ * Kd M (((w : ℝ) - θ) / M) := by
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have key : Fb M g θ = ∑ w ∈ range M, dft M g (w : ℤ) *
      ((1 / (M : ℂ)) * ∑ r ∈ range M, e ((((w : ℝ) - θ) / M) * r)) := by
    unfold Fb
    have : ∀ r ∈ range M, g r * e (-(θ * (r : ℝ) / (M : ℝ))) =
        ∑ w ∈ range M, dft M g (w : ℤ) * e ((((w : ℝ) - θ) / M) * r) := by
      intro r hr
      have hinv := dft_inv M hM g r (mem_range.mp hr)
      have : ∀ w ∈ range M, dft M g (w : ℤ) * e ((((w : ℝ) - θ) / M) * r) =
          dft M g (w : ℤ) * e ((r : ℝ) * (w : ℝ) / (M : ℝ)) * e (-(θ * (r : ℝ) / (M : ℝ))) := by
        intro w _
        have : (((w : ℝ) - θ) / M) * r = (r : ℝ) * (w : ℝ) / (M : ℝ) + -(θ * (r : ℝ) / (M : ℝ)) := by
          field_simp; ring
        rw [this, e_add]; ring
      rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← hinv]
    rw [Finset.sum_congr rfl this, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [← Finset.mul_sum]
    ring
  rw [key]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun w _ => ?_))
  rw [norm_mul]; rfl


theorem Dm_sum (M : ℕ) (hM : 0 < M) : ∑ k ∈ range M, Dm M k ≤ 3 + Real.log M := by
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  rcases (by omega : M = 1 ∨ M = 2 ∨ 3 ≤ M) with rfl | rfl | h3
  · simp [Dm] <;> linarith
  · have hlog2 : 0 ≤ Real.log ((2:ℕ):ℝ) := hlog
    simp [Finset.sum_range_succ, Dm] at hlog2 ⊢
    linarith
  · obtain ⟨n, rfl⟩ : ∃ n, M = n + 2 := ⟨M - 2, by omega⟩
    rw [show n + 2 = 2 + n by ring, Finset.sum_range_add]
    have h1 : ∑ k ∈ range 2, Dm (2 + n) k = 2 := by simp [Finset.sum_range_succ, Dm]; norm_num
    have h2 : ∀ j ∈ range n, Dm (2 + n) (2 + j) = 1 / (2 * ((j : ℝ) + 1)) + 1 / (2 * ((n : ℝ) - j)) := by
      intro j hj
      have hj' : j < n := mem_range.mp hj
      unfold Dm
      rw [if_neg (by omega)]
      push_cast
      congr 2 <;> ring_nf
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib]
    have hA : ∑ j ∈ range n, 1 / (2 * ((j : ℝ) + 1)) = (harmonic n : ℝ) / 2 := by
      rw [harmonic]; push_cast; rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun j _ => ?_); field_simp
    have hB : ∑ j ∈ range n, 1 / (2 * ((n : ℝ) - j)) = (harmonic n : ℝ) / 2 := by
      rw [← hA, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' : j < n := mem_range.mp hj
      have : ((n - 1 - j : ℕ) : ℝ) = (n : ℝ) - 1 - j := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [this]; congr 2; ring
    rw [hA, hB]
    have := harmonic_le_one_add_log n
    have hn : 0 < n := by omega
    have hl : Real.log (n : ℝ) ≤ Real.log ((2 + n : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hn) (by push_cast; linarith)
    linarith

/-- cyclic index `κ w v ≡ w - v (mod M)` without `%`. -/
def kap (M w v : ℕ) : ℕ := if v ≤ w then w - v else w + M - v

theorem sum_kap (M w : ℕ) (hw : w < M) (h : ℕ → ℝ) :
    ∑ v ∈ range M, h (kap M w v) = ∑ k ∈ range M, h k := by
  refine Finset.sum_nbij' (fun v => kap M w v) (fun k => kap M w k) ?_ ?_ ?_ ?_ ?_
  · intro v hv; simp only [mem_range, kap] at hv ⊢; split_ifs <;> omega
  · intro v hv; simp only [mem_range, kap] at hv ⊢; split_ifs <;> omega
  · intro v hv; simp only [mem_range, kap] at hv ⊢; split_ifs <;> omega
  · intro v hv; simp only [mem_range, kap] at hv ⊢; split_ifs <;> omega
  · intro v hv; rfl

end H4P.SpecD5
