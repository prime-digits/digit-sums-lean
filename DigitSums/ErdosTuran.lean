import Mathlib

/-!
# The Erdős–Turán inequality (one dimension), with explicit constants

Used in D11 (`papers/D11-level-half/level_half.tex`, Lemmas `lem:quadA`–`lem:quadC`, the proof of
Proposition `prop:k2_universal`, the cutout-window count of Section 5.1 and the torus steps), in
D12 and in D10.

Main result `erdos_turan`: for real `x_1, …, x_N`, an arc `I = [α, α+ℓ) mod 1` and `H ≥ 0`,
`|#{n : x_n mod 1 ∈ I} - Nℓ| ≤ 8N/(H+1) + 2 Σ_{h=1}^{H} |Σ_n e(h x_n)|/h`.

Proof (no integrals; everything is a finite sum).
1. Grid version (`grid_ET`): integer points `y_n` modulo `M = 2m(H+1)`, arcs of consecutive
   residues. Let `D` be the largest excess `#{y_n ∈ J} - N|J|/M` over all arcs `J`; complements
   show that the deficit is also at most `D`. Average the excess of the arcs `J₀ + k`
   (`J₀` = the maximising arc widened by `r = 4m` on each side) against the Fejér weights
   `K_H(k/M)/M`, `k` over a full period. The weights are nonnegative and sum to `1`
   (orthogonality of `e(hk/M)`, `|h| ≤ H < M/2`), so the average is at least
   `(D - 4N/(H+1)) - 2D·(tail weight)`, and the tail weight `Σ_{|k|>r}` is at most `1/4` by
   `K_H(θ) ≤ 1/(4(H+1)θ²)` and `Σ_{h>r} h⁻² ≤ 1/r`. Exchanging sums (the Kuipers–Niederreiter
   argument with the integral replaced by an average over a full period), the same average equals
   `(H+1)⁻¹ Σ_{j≠j'} S(j-j') G(j-j')` with `|G(d)| ≤ 1/(2|d|)` (geometric sums), hence is at most
   `Σ_{h ≤ H} |S(h)|/h`. So `D ≤ 8N/(H+1) + 2 Σ |S(h)|/h`.
2. Real points: round `x_n` and `α` to the grid `M⁻¹ℤ`; the arc grows by at most `2/M` and
   `|S_grid(h) - S(h)| ≤ 2πNh/M`; let `m → ∞`. The lower bound comes from the complementary arc.
-/

namespace DigitSums.ErdosTuran

open Finset Complex

/-- `e(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e; rw [Complex.norm_exp]; simp

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_int (n : ℤ) : e n = 1 := by
  unfold e; rw [Complex.exp_eq_one_iff]; exact ⟨n, by push_cast; ring⟩

lemma e_add_int (x : ℝ) (n : ℤ) : e (x + n) = e x := by rw [e_add, e_int, mul_one]

lemma e_nat_mul (n : ℕ) (x : ℝ) : e (n * x) = (e x) ^ n := by
  induction n with
  | zero => simp [e_zero]
  | succ n ih => rw [pow_succ, ← ih, ← e_add]; congr 1; push_cast; ring

lemma e_neg (x : ℝ) : e (-x) = (starRingEnd ℂ) (e x) := by
  unfold e; rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
  left; exact (map_ofNat (starRingEnd ℂ) 2).symm

lemma norm_e_sub_one_le (x : ℝ) : ‖e x - 1‖ ≤ 2 * Real.pi * |x| := by
  unfold e
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * x)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)] at this
  exact this

lemma norm_e_sub_e_le (u v : ℝ) : ‖e u - e v‖ ≤ 2 * Real.pi * |u - v| := by
  have : e u - e v = e v * (e (u - v) - 1) := by
    rw [mul_sub, ← e_add]; ring_nf
  rw [this, norm_mul, norm_e, one_mul]; exact norm_e_sub_one_le _

/-- `|1 - e(θ)| = 2|sin πθ| ≥ 4|θ|` for `|θ| ≤ 1/2`. -/
lemma four_abs_le_norm_e_sub_one {θ : ℝ} (hθ : |θ| ≤ 1 / 2) : 4 * |θ| ≤ ‖e θ - 1‖ := by
  unfold e
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h2 : (2 * Real.pi * θ) / 2 = Real.pi * θ := by ring
  rw [h2, abs_two]
  have hs : |Real.sin (Real.pi * θ)| = Real.sin (Real.pi * |θ|) := by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg]
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      have : θ ≤ 1 := by rw [abs_of_nonneg h] at hθ; linarith
      nlinarith [Real.pi_pos]
    · rw [abs_of_nonpos h, abs_of_nonpos, mul_neg, Real.sin_neg]
      rw [mul_comm]
      apply Real.sin_nonpos_of_nonpos_of_neg_pi_le
      · nlinarith [Real.pi_pos]
      · rw [abs_of_nonpos h] at hθ; nlinarith [Real.pi_pos]
  rw [hs]
  have := Real.mul_le_sin (x := Real.pi * |θ|) (by positivity)
    (by nlinarith [Real.pi_pos, abs_nonneg θ])
  have hp : 2 / Real.pi * (Real.pi * |θ|) = 2 * |θ| := by field_simp
  linarith

lemma e_ne_one {θ : ℝ} (hθ : |θ| ≤ 1 / 2) (h0 : θ ≠ 0) : e θ ≠ 1 := by
  intro h
  have := four_abs_le_norm_e_sub_one hθ
  rw [h, sub_self, norm_zero] at this
  have : 0 < |θ| := abs_pos.mpr h0
  linarith

/-- Geometric-sum bound: `|Σ_{i<n} e(iθ)| ≤ 2/|e(θ) - 1|`. -/
lemma norm_geom_le (θ : ℝ) (h : e θ ≠ 1) (n : ℕ) :
    ‖∑ i ∈ range n, e (i * θ)‖ ≤ 2 / ‖e θ - 1‖ := by
  simp_rw [e_nat_mul]
  rw [geom_sum_eq h, norm_div]
  have hpos : 0 < ‖e θ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  apply div_le_div_of_nonneg_right _ hpos.le
  calc ‖e θ ^ n - 1‖ ≤ ‖e θ ^ n‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, norm_e]; norm_num

/-- Combined: for `0 < |θ| ≤ 1/2`, `|Σ_{i<n} e(iθ)| ≤ 1/(2|θ|)`. -/
lemma norm_geom_le' {θ : ℝ} (hθ : |θ| ≤ 1 / 2) (h0 : θ ≠ 0) (n : ℕ) :
    ‖∑ i ∈ range n, e (i * θ)‖ ≤ 1 / (2 * |θ|) := by
  have h1 := norm_geom_le θ (e_ne_one hθ h0) n
  have h2 := four_abs_le_norm_e_sub_one hθ
  have hp : 0 < |θ| := abs_pos.mpr h0
  calc _ ≤ 2 / ‖e θ - 1‖ := h1
    _ ≤ 2 / (4 * |θ|) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
    _ = 1 / (2 * |θ|) := by field_simp; ring

/-- Orthogonality: if `e(θ) ≠ 1` and `e(Mθ) = 1` then `Σ_{i<M} e(iθ) = 0`. -/
lemma geom_eq_zero (θ : ℝ) (h : e θ ≠ 1) (M : ℕ) (hM : e (M * θ) = 1) :
    ∑ i ∈ range M, e (i * θ) = 0 := by
  simp_rw [e_nat_mul] at hM ⊢
  rw [geom_sum_eq h, hM, sub_self, zero_div]


/-! ## The Fejér kernel -/

/-- Fejér kernel `K_H(θ) = (H+1)^{-1} |Σ_{j=0}^{H} e(jθ)|²` (real and nonnegative). -/
noncomputable def K (H : ℕ) (θ : ℝ) : ℝ := ‖∑ j ∈ range (H + 1), e (j * θ)‖ ^ 2 / (H + 1)

lemma K_nonneg (H : ℕ) (θ : ℝ) : 0 ≤ K H θ := by unfold K; positivity

lemma K_add_int (H : ℕ) (θ : ℝ) (n : ℤ) : K H (θ + n) = K H θ := by
  unfold K; congr 3; refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (j : ℝ) * (θ + n) = j * θ + ((j * n : ℤ) : ℝ) by push_cast; ring, e_add_int]

lemma K_expand (H : ℕ) (θ : ℝ) : (K H θ : ℂ) =
    (1 / (H + 1 : ℂ)) * ∑ j ∈ range (H + 1), ∑ j' ∈ range (H + 1), e (((j : ℝ) - j') * θ) := by
  unfold K
  have h1 : ((‖∑ j ∈ range (H + 1), e (j * θ)‖ : ℝ) : ℂ) ^ 2 =
      (∑ j ∈ range (H + 1), e (j * θ)) * (starRingEnd ℂ) (∑ j ∈ range (H + 1), e (j * θ)) :=
    (Complex.mul_conj' _).symm
  push_cast
  rw [h1, map_sum, Finset.sum_mul_sum, div_eq_mul_inv, mul_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [← e_neg, ← e_add]; congr 1; ring

/-- Pointwise bound `K_H(θ) ≤ 1/(4(H+1)θ²)` for `0 < |θ| ≤ 1/2`. -/
lemma K_le {H : ℕ} {θ : ℝ} (hθ : |θ| ≤ 1 / 2) (h0 : θ ≠ 0) :
    K H θ ≤ 1 / (4 * (H + 1) * θ ^ 2) := by
  unfold K
  have h := norm_geom_le' hθ h0 (H + 1)
  have hp : 0 < |θ| := abs_pos.mpr h0
  have h2 : ‖∑ j ∈ range (H + 1), e (j * θ)‖ ^ 2 ≤ (1 / (2 * |θ|)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  have hsq : (1 / (2 * |θ|)) ^ 2 = 1 / (4 * θ ^ 2) := by
    rw [div_pow, mul_pow, sq_abs]; norm_num
  rw [hsq] at h2
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ 1 / (4 * θ ^ 2) := h2
    _ = _ := by field_simp

/-! ## Sums over a full period of a periodic function on `ℤ` -/

lemma sum_shift_periodic (φ : ℤ → ℝ) (M : ℕ) (hφ : ∀ k, φ (k + M) = φ k) (s t : ℤ) :
    ∑ i ∈ range M, φ (i + s) = ∑ i ∈ range M, φ (i + t) := by
  have step : ∀ s : ℤ, ∑ i ∈ range M, φ (i + (s + 1)) = ∑ i ∈ range M, φ (i + s) := by
    intro s
    have h1 := Finset.sum_range_succ' (fun i => φ (i + s)) M
    have h2 := Finset.sum_range_succ (fun i => φ (i + s)) M
    rw [h2] at h1
    have h3 : φ ((M : ℕ) + s) = φ ((0 : ℕ) + s) := by
      rw [add_comm, hφ]; simp
    have h4 : ∀ i : ℕ, φ (((i + 1 : ℕ) : ℤ) + s) = φ ((i : ℤ) + (s + 1)) := by
      intro i; congr 1; push_cast; ring
    simp only [h4] at h1
    linarith
  have key : ∀ s : ℤ, ∑ i ∈ range M, φ (i + s) = ∑ i ∈ range M, φ (i + 0) := by
    intro s
    induction s using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [step]; exact ih
    | pred n ih => rw [← ih, ← step]; congr 1; funext i; congr 2; ring
  rw [key s, key t]

/-- The exchange step: for `F` of period `M` and `L ≤ M`,
`Σ_{k in a full period} F(k) 1[(c - k) mod M < L] = Σ_{l < L} F(c - l)`. -/
lemma key_swap (F : ℤ → ℝ) (M : ℕ) (hF : ∀ k, F (k + M) = F k) (c s : ℤ)
    (L : ℕ) (hL : L ≤ M) :
    ∑ i ∈ range M, F (i + s) * (if (c - (i + s)) % (M : ℤ) < L then 1 else 0) =
      ∑ l ∈ range L, F (c - l) := by
  set φ : ℤ → ℝ := fun k => F k * (if (c - k) % (M : ℤ) < L then 1 else 0) with hφdef
  have hper : ∀ k, φ (k + M) = φ k := by
    intro k; simp only [hφdef, hF]
    rw [show c - (k + M) = (c - k) + (M : ℤ) * (-1) by ring, Int.add_mul_emod_self_left]
  change ∑ i ∈ range M, φ (i + s) = _
  rw [sum_shift_periodic φ M hper s (c - M + 1)]
  have hM1 : ∀ i ∈ range M, φ (i + (c - M + 1)) =
      (fun l : ℕ => F (c - l) * (if l < L then 1 else 0)) (M - 1 - i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hc : ((M - 1 - i : ℕ) : ℤ) = (M : ℤ) - 1 - i := by omega
    simp only [hφdef]
    have h5 : c - ((i : ℤ) + (c - M + 1)) = ((M - 1 - i : ℕ) : ℤ) := by rw [hc]; ring
    rw [h5, Int.emod_eq_of_lt (by positivity) (by omega)]
    congr 1
    · congr 1; omega
    · simp only [Nat.cast_lt]
  rw [Finset.sum_congr rfl hM1, Finset.sum_range_reflect (fun l : ℕ =>
    F (c - l) * (if l < L then 1 else 0)) M]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega


lemma swap3 {α β γ : Type*} (A : Finset α) (B : Finset β) (C : Finset γ) (f : α → β → γ → ℂ) :
    ∑ c ∈ C, ∑ a ∈ A, ∑ b ∈ B, f a b c = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, f a b c := by
  symm
  calc _ = ∑ a ∈ A, ∑ c ∈ C, ∑ b ∈ B, f a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Each value is hit at most twice. -/
lemma sum_le_two_mul {α : Type*} (s : Finset α) (t : Finset ℕ) (g : α → ℕ) (f : ℕ → ℝ)
    (hf : ∀ h, 0 ≤ f h) (hmap : ∀ x ∈ s, g x ∈ t)
    (hfib : ∀ h ∈ t, (s.filter (fun x => g x = h)).card ≤ 2) :
    ∑ x ∈ s, f (g x) ≤ 2 * ∑ h ∈ t, f h := by
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
  refine Finset.sum_le_sum fun h hh => ?_
  rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const,
    nsmul_eq_mul]
  have := hfib h hh
  have : ((s.filter (fun x => g x = h)).card : ℝ) ≤ 2 := by exact_mod_cast this
  nlinarith [hf h]


/-- Tail sum: `Σ_{r < h ≤ P} 1/h² ≤ 1/r`. -/
lemma sum_inv_sq_le (r : ℕ) (hr : 1 ≤ r) (P : ℕ) :
    ∑ h ∈ Ioc r P, 1 / ((h : ℝ) ^ 2) ≤ (1 : ℝ) / r := by
  rcases lt_or_ge P r with hP | hP
  · rw [Finset.Ioc_eq_empty (by omega)]; simp
  have key : ∀ P, r ≤ P → ∑ h ∈ Ioc r P, 1 / ((h : ℝ) ^ 2) ≤ (1 : ℝ) / r - 1 / P := by
    intro P hP
    induction P, hP using Nat.le_induction with
    | base => simp
    | succ P hP ih =>
      rw [Finset.sum_Ioc_succ_top (by omega)]
      have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hr.trans hP
      have : 1 / ((P + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (P : ℝ) - 1 / ((P + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      linarith
  have := key P hP
  have : (0 : ℝ) ≤ 1 / P := by positivity
  linarith

/-! ## The grid version: points in `ℤ/Mℤ`, arcs of consecutive residues -/

section Grid

variable {ι : Type*} [Fintype ι] (y : ι → ℤ) (M : ℕ)

/-- Number of `n` with `y n ∈ {a, a+1, …, a+L-1} (mod M)`. -/
def gcount (a : ℤ) (L : ℕ) : ℕ := (univ.filter fun n => (y n - a) % (M : ℤ) < L).card

/-- `S(h) = Σ_n e(h y_n / M)`. -/
noncomputable def gS (h : ℤ) : ℂ := ∑ n, e ((h : ℝ) * y n / M)

/-- `G(h) = M^{-1} Σ_{l<L} e(-h(b+l)/M)`. -/
noncomputable def gG (b : ℤ) (L : ℕ) (h : ℤ) : ℂ :=
  (1 / (M : ℂ)) * ∑ l ∈ range L, e (-((h : ℝ) * (b + l)) / M)

lemma gcount_eq_sum (a : ℤ) (L : ℕ) :
    (gcount y M a L : ℝ) = ∑ n, (if (y n - a) % (M : ℤ) < L then (1 : ℝ) else 0) := by
  unfold gcount; rw [Finset.card_filter]; push_cast; rfl

lemma gcount_le (a : ℤ) (L : ℕ) : gcount y M a L ≤ Fintype.card ι := by
  unfold gcount; exact (Finset.card_filter_le _ _).trans (by simp)

/-- Weighted average of arc counts over all shifts = smoothed count (exchange of sums). -/
lemma fubini (H : ℕ) (hM : 0 < M) (b s : ℤ) (L : ℕ) (hL : L ≤ M) :
    ∑ i ∈ range M, K H (((i : ℤ) + s : ℤ) / (M : ℝ)) / M * gcount y M (b + ((i : ℤ) + s)) L =
      ∑ n, ∑ l ∈ range L, K H ((y n - b - l : ℤ) / (M : ℝ)) / M := by
  simp_rw [gcount_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hMr : (M : ℝ) ≠ 0 := by positivity
  have hF : ∀ k : ℤ, K H (((k + M : ℤ) : ℝ) / M) / M = K H ((k : ℝ) / M) / M := by
    intro k
    rw [show (((k + M : ℤ) : ℝ) / M) = (k : ℝ) / M + ((1 : ℤ) : ℝ) by push_cast; field_simp,
      K_add_int]
  have := key_swap (fun k : ℤ => K H ((k : ℝ) / M) / M) M hF (y n - b) s L hL
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show y n - (b + ((i : ℤ) + s)) = y n - b - ((i : ℤ) + s) by ring]

/-- The weights `K_H(k/M)/M` over a full period sum to `1` (needs `2H ≤ M`). -/
lemma weights_sum (H : ℕ) (hM : 0 < M) (hHM : 2 * H ≤ M) (s : ℤ) :
    ∑ i ∈ range M, K H (((i : ℤ) + s : ℤ) / (M : ℝ)) / M = 1 := by
  have hMr : (M : ℝ) ≠ 0 := by positivity
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have inner : ∀ j ∈ range (H + 1), ∀ j' ∈ range (H + 1),
      ∑ i ∈ range M, e (((j : ℝ) - j') * ((((i : ℤ) + s : ℤ) : ℝ) / M)) =
        if j = j' then (M : ℂ) else 0 := by
    intro j hj j' hj'
    rw [Finset.mem_range] at hj hj'
    split_ifs with hjj
    · subst hjj; simp [e_zero]
    · set θ : ℝ := ((j : ℝ) - j') / M with hθ
      have hθ0 : θ ≠ 0 := by
        rw [hθ]; apply div_ne_zero _ hMr; rw [sub_ne_zero]; exact_mod_cast hjj
      have hθle : |θ| ≤ 1 / 2 := by
        rw [hθ, abs_div, abs_of_pos (by positivity : (0:ℝ) < M), div_le_iff₀ (by positivity)]
        have h1 : |(j : ℝ) - j'| ≤ H := by
          rw [abs_le]; constructor <;> [skip; skip] <;>
            · have : (j : ℝ) ≤ H := by exact_mod_cast Nat.lt_succ_iff.mp hj
              have : (j' : ℝ) ≤ H := by exact_mod_cast Nat.lt_succ_iff.mp hj'
              have : (0:ℝ) ≤ j := by positivity
              have : (0:ℝ) ≤ j' := by positivity
              linarith
        have h2 : (2 * H : ℝ) ≤ M := by exact_mod_cast hHM
        linarith
      have hterm : ∀ i : ℕ, e (((j : ℝ) - j') * ((((i : ℤ) + s : ℤ) : ℝ) / M)) =
          e (((j : ℝ) - j') * s / M) * e (i * θ) := by
        intro i; rw [← e_add]; congr 1; rw [hθ]; push_cast; field_simp; ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, geom_eq_zero θ (e_ne_one hθle hθ0) M, mul_zero]
      rw [hθ, show (M : ℝ) * (((j : ℝ) - j') / M) = (((j : ℤ) - j' : ℤ) : ℝ) by
        push_cast; field_simp]
      exact e_int _
  have hc : ((∑ i ∈ range M, K H (((i : ℤ) + s : ℤ) / (M : ℝ)) / M : ℝ) : ℂ) = 1 := by
    push_cast
    simp_rw [K_expand]
    calc _ = ∑ i ∈ range M, (1 / (M : ℂ)) * (1 / (H + 1 : ℂ)) * ∑ j ∈ range (H + 1),
          ∑ j' ∈ range (H + 1), e (((j : ℝ) - j') * ((((i : ℤ) + s : ℤ) : ℝ) / M)) := by
          refine Finset.sum_congr rfl fun i _ => ?_; push_cast; ring
      _ = (1 / (M : ℂ)) * (1 / (H + 1 : ℂ)) * ∑ j ∈ range (H + 1), ∑ j' ∈ range (H + 1),
          ∑ i ∈ range M, e (((j : ℝ) - j') * ((((i : ℤ) + s : ℤ) : ℝ) / M)) := by
          rw [← Finset.mul_sum, swap3]
      _ = (1 / (M : ℂ)) * (1 / (H + 1 : ℂ)) * ∑ j ∈ range (H + 1), (M : ℂ) := by
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.sum_congr rfl (inner j hj), Finset.sum_ite_eq (range (H + 1)) j]
          simp [hj]
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast
          field_simp
  exact_mod_cast hc

/-- The smoothed count, expanded in exponential sums. -/
lemma smoothed_eq (H : ℕ) (hM : 0 < M) (b : ℤ) (L : ℕ) :
    ((∑ n, ∑ l ∈ range L, K H ((y n - b - l : ℤ) / (M : ℝ)) / M : ℝ) : ℂ) =
      (1 / (H + 1 : ℂ)) * ∑ j ∈ range (H + 1), ∑ j' ∈ range (H + 1),
        gS y M ((j : ℤ) - j') * gG M b L ((j : ℤ) - j') := by
  have hMr : (M : ℝ) ≠ 0 := by positivity
  push_cast
  simp_rw [K_expand]
  have hprod : ∀ j j' : ℕ, gS y M ((j : ℤ) - j') * gG M b L ((j : ℤ) - j') =
      ∑ n, ∑ l ∈ range L, (1 / (M : ℂ)) *
        e (((j : ℝ) - j') * ((((y n - b - l : ℤ)) : ℝ) / M)) := by
    intro j j'
    unfold gS gG
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_left_comm, ← e_add]; congr 2; push_cast; field_simp; ring
  simp_rw [hprod]
  calc _ = (1 / (M : ℂ)) * (1 / (H + 1 : ℂ)) * ∑ n, ∑ l ∈ range L, ∑ j ∈ range (H + 1),
        ∑ j' ∈ range (H + 1), e (((j : ℝ) - j') * ((((y n - b - l : ℤ)) : ℝ) / M)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
        push_cast; ring
    _ = (1 / (M : ℂ)) * (1 / (H + 1 : ℂ)) * ∑ j ∈ range (H + 1), ∑ j' ∈ range (H + 1),
        ∑ n, ∑ l ∈ range L, e (((j : ℝ) - j') * ((((y n - b - l : ℤ)) : ℝ) / M)) := by
        congr 1
        rw [Finset.sum_congr rfl fun n _ => swap3 _ _ _ _, swap3]
    _ = _ := by
        rw [mul_comm (1 / (M : ℂ)), mul_assoc]; congr 1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]

lemma norm_gG_le (H : ℕ) (hM : 0 < M) (hHM : 2 * H ≤ M) (b : ℤ) (L : ℕ) (d : ℤ)
    (hd0 : d ≠ 0) (hd : d.natAbs ≤ H) : ‖gG M b L d‖ ≤ 1 / (2 * d.natAbs) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set θ : ℝ := -(d : ℝ) / M with hθ
  have hdr : (0 : ℝ) < |(d : ℝ)| := by rw [abs_pos]; exact_mod_cast hd0
  have habs : |(d : ℝ)| = (d.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hθabs : |θ| = |(d : ℝ)| / M := by rw [hθ, abs_div, abs_neg, abs_of_pos hMr]
  have hθ0 : θ ≠ 0 := by rw [hθ]; apply div_ne_zero _ hMr.ne'; rw [neg_ne_zero]; exact_mod_cast hd0
  have hθle : |θ| ≤ 1 / 2 := by
    rw [hθabs, div_le_iff₀ hMr, habs]
    have : (d.natAbs : ℝ) ≤ H := by exact_mod_cast hd
    have : (2 * H : ℝ) ≤ M := by exact_mod_cast hHM
    linarith
  have hrw : gG M b L d = (1 / (M : ℂ)) * (e (-((d : ℝ) * b) / M) *
      ∑ l ∈ range L, e (l * θ)) := by
    unfold gG; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← e_add]; congr 1; rw [hθ]; field_simp; ring
  rw [hrw, norm_mul, norm_mul, norm_e, one_mul, norm_div, norm_one]
  have hg := norm_geom_le' hθle hθ0 L
  rw [Complex.norm_natCast]
  calc 1 / (M : ℝ) * ‖∑ l ∈ range L, e (l * θ)‖ ≤ 1 / M * (1 / (2 * |θ|)) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
    _ = 1 / (2 * d.natAbs) := by rw [hθabs, ← habs]; field_simp

lemma norm_gS_neg (h : ℤ) : ‖gS y M (-h)‖ = ‖gS y M h‖ := by
  have : gS y M (-h) = (starRingEnd ℂ) (gS y M h) := by
    unfold gS; rw [map_sum]; refine Finset.sum_congr rfl fun n _ => ?_
    rw [← e_neg]; congr 1; push_cast; ring
  rw [this, Complex.norm_conj]

lemma norm_gS_natAbs (d : ℤ) : ‖gS y M d‖ = ‖gS y M (d.natAbs : ℤ)‖ := by
  rcases Int.natAbs_eq d with h | h
  · rw [← h]
  · conv_lhs => rw [h]
    rw [norm_gS_neg]

lemma gS_zero : gS y M 0 = Fintype.card ι := by simp [gS, e_zero]

lemma gG_zero (b : ℤ) (L : ℕ) : gG M b L 0 = L / M := by
  simp [gG, e_zero]; ring

lemma gcount_emod (a : ℤ) (L : ℕ) : gcount y M a L = gcount y M (a % M) L := by
  unfold gcount; congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Int.sub_emod, Int.sub_emod (y n), Int.emod_emod]

lemma gcount_zero (hM : 0 < M) (a : ℤ) : gcount y M a 0 = 0 := by
  unfold gcount; simp only [Nat.cast_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n _; rw [not_lt]
  exact Int.emod_nonneg _ (by exact_mod_cast hM.ne')

lemma gcount_full (hM : 0 < M) (a : ℤ) : gcount y M a M = Fintype.card ι := by
  unfold gcount; rw [Finset.filter_true_of_mem, Finset.card_univ]
  intro n _; exact Int.emod_lt_of_pos _ (by exact_mod_cast hM)

lemma gcount_compl (hM : 0 < M) (a : ℤ) (L : ℕ) (hL : L ≤ M) :
    gcount y M a L + gcount y M (a + L) (M - L) = Fintype.card ι := by
  unfold gcount
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM
  have : (univ.filter fun n => (y n - (a + L)) % (M : ℤ) < ((M - L : ℕ) : ℤ)) =
      univ.filter fun n => ¬ ((y n - a) % (M : ℤ) < L) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := Int.emod_add_mul_ediv (y n - a) M
    have h2 := Int.emod_nonneg (y n - a) hMz.ne'
    have h3 := Int.emod_lt_of_pos (y n - a) hMz
    set r := (y n - a) % (M : ℤ)
    set q := (y n - a) / (M : ℤ)
    have h4 : y n - (a + L) = (r - L) + (M : ℤ) * q := by linarith
    rw [h4, Int.add_mul_emod_self_left]
    push_cast [hL]
    by_cases hr : (L : ℤ) ≤ r
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · rw [show r - L = (r - L + M) + (M : ℤ) * (-1) by ring, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega)]; omega
  rw [this, Finset.card_filter_add_card_filter_not, Finset.card_univ]

lemma gcount_mono (h : 0 < M) (a : ℤ) (L₀ L' : ℕ) (s : ℕ) (h1 : s + L₀ ≤ L') (h2 : L' ≤ M) :
    gcount y M a L₀ ≤ gcount y M (a - s) L' := by
  unfold gcount
  apply Finset.card_le_card
  intro n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro hn
  have hMz : (0 : ℤ) < M := by exact_mod_cast h
  have e1 := Int.emod_add_mul_ediv (y n - a) M
  have e2 := Int.emod_nonneg (y n - a) hMz.ne'
  set r := (y n - a) % (M : ℤ)
  set q := (y n - a) / (M : ℤ)
  have h4 : y n - (a - s) = (r + s) + (M : ℤ) * q := by linarith
  rw [h4, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- Off-diagonal bound: the smoothed count minus its main term is at most `Σ_{h ≤ H} |S(h)|/h`. -/
lemma fourier_bound (H : ℕ) (hM : 0 < M) (hHM : 2 * H ≤ M) (b : ℤ) (L : ℕ) :
    ‖(1 / (H + 1 : ℂ)) * (∑ j ∈ range (H + 1), ∑ j' ∈ range (H + 1),
        gS y M ((j : ℤ) - j') * gG M b L ((j : ℤ) - j')) - (Fintype.card ι : ℂ) * L / M‖ ≤
      ∑ h ∈ Icc 1 H, ‖gS y M (h : ℤ)‖ / h := by
  set T : ℕ → ℕ → ℂ := fun j j' => gS y M ((j : ℤ) - j') * gG M b L ((j : ℤ) - j') with hT
  have hsplit : ∑ j ∈ range (H + 1), ∑ j' ∈ range (H + 1), T j j' =
      ∑ j ∈ range (H + 1), T j j + ∑ j ∈ range (H + 1), ∑ j' ∈ (range (H + 1)).erase j, T j j' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => (Finset.add_sum_erase _ _ hj).symm
  have hdiag : ∀ j, T j j = (Fintype.card ι : ℂ) * (L / M) := by
    intro j; simp only [hT, sub_self, gS_zero, gG_zero]
  rw [hsplit, Finset.sum_congr rfl fun j _ => hdiag j, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_add]
  have hH : (H + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero H
  have hcancel : (1 / (H + 1 : ℂ)) * (((H + 1 : ℕ) : ℂ) * ((Fintype.card ι : ℂ) * (L / M))) -
      (Fintype.card ι : ℂ) * L / M = 0 := by push_cast; field_simp; ring
  rw [add_sub_right_comm, hcancel, zero_add, norm_mul]
  set f : ℕ → ℝ := fun h => ‖gS y M (h : ℤ)‖ / (2 * h) with hf
  have hTle : ∀ j ∈ range (H + 1), ∀ j' ∈ (range (H + 1)).erase j,
      ‖T j j'‖ ≤ f ((j : ℤ) - j').natAbs := by
    intro j hj j' hj'
    rw [Finset.mem_range] at hj
    rw [Finset.mem_erase, Finset.mem_range] at hj'
    simp only [hT, hf, norm_mul]
    rw [norm_gS_natAbs y M ((j : ℤ) - j'), div_eq_mul_one_div ‖_‖]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have := norm_gG_le M H hM hHM b L ((j : ℤ) - j') (by omega) (by omega)
    simpa using this
  have hfib : ∀ j ∈ range (H + 1), ∑ j' ∈ (range (H + 1)).erase j, f ((j : ℤ) - j').natAbs ≤
      2 * ∑ h ∈ Icc 1 H, f h := by
    intro j hj
    rw [Finset.mem_range] at hj
    apply sum_le_two_mul
    · intro h; simp only [hf]; positivity
    · intro x hx; rw [Finset.mem_erase, Finset.mem_range] at hx
      rw [Finset.mem_Icc]; omega
    · intro h _
      calc _ ≤ ({j - h, j + h} : Finset ℕ).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hx
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        _ ≤ 2 := Finset.card_le_two
  calc ‖1 / (H + 1 : ℂ)‖ * ‖∑ j ∈ range (H + 1), ∑ j' ∈ (range (H + 1)).erase j, T j j'‖
      ≤ 1 / (H + 1 : ℝ) * ∑ j ∈ range (H + 1), 2 * ∑ h ∈ Icc 1 H, f h := by
        have hn : ‖1 / (H + 1 : ℂ)‖ = 1 / (H + 1 : ℝ) := by
          rw [norm_div, norm_one]; congr 1; exact_mod_cast Complex.norm_natCast (H + 1)
        rw [hn]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        refine (norm_sum_le _ _).trans ?_
        exact (Finset.sum_le_sum (hTle j hj)).trans (hfib j hj)
    _ = ∑ h ∈ Icc 1 H, ‖gS y M (h : ℤ)‖ / h := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun h hh => ?_
        simp only [hf]
        have : (0 : ℝ) < h := by rw [Finset.mem_Icc] at hh; exact_mod_cast hh.1
        push_cast; field_simp

/-- **Grid Erdős–Turán.** For integer points `y_n` taken modulo `M = 2m(H+1)` and any arc of
`L ≤ M` consecutive residues, `|#{n : y_n ∈ arc} - N L/M| ≤ 8N/(H+1) + 2 Σ_{h=1}^{H} |S(h)|/h`,
where `S(h) = Σ_n e(h y_n/M)`. -/
theorem grid_ET (m H : ℕ) (hm : 0 < m) (hMdef : M = 2 * m * (H + 1)) (a : ℤ) (L : ℕ)
    (hL : L ≤ M) :
    |(gcount y M a L : ℝ) - Fintype.card ι * L / M| ≤
      8 * Fintype.card ι / (H + 1) + 2 * ∑ h ∈ Icc 1 H, ‖gS y M (h : ℤ)‖ / h := by
  set P := m * (H + 1) with hPdef
  have hMP : M = 2 * P := by rw [hMdef, hPdef]; ring
  have hM : 0 < M := by rw [hMdef]; positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hHM : 2 * H ≤ M := by rw [hMdef]; nlinarith
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  set B := ∑ h ∈ Icc 1 H, ‖gS y M (h : ℤ)‖ / h with hBdef
  have hB : 0 ≤ B := Finset.sum_nonneg fun h _ => by positivity
  set E : ℤ → ℕ → ℝ := fun a L => (gcount y M a L : ℝ) - N * L / M with hE
  obtain ⟨⟨a0, L0⟩, hmem, hmax⟩ := Finset.exists_max_image ((range M) ×ˢ (range (M + 1)))
      (fun p : ℕ × ℕ => E p.1 p.2) ⟨(0, 0), by simp [hM]⟩
  simp only [Finset.mem_product, Finset.mem_range] at hmem
  set D := E a0 L0 with hD
  have hall : ∀ a : ℤ, ∀ L ≤ M, E a L ≤ D := by
    intro a L hL
    have h0 := Int.emod_nonneg a (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos a (by exact_mod_cast hM : (0 : ℤ) < M)
    have := hmax ((a % M).toNat, L) (by simp only [Finset.mem_product, Finset.mem_range]; omega)
    simp only at this
    rw [Int.toNat_of_nonneg h0] at this
    simp only [hE] at this ⊢
    rw [gcount_emod y M a L]; exact this
  have hneg : ∀ a : ℤ, ∀ L ≤ M, -E a L ≤ D := by
    intro a L hL
    have h1 := hall (a + L) (M - L) (Nat.sub_le _ _)
    have h2 := gcount_compl y M hM a L hL
    have h3 : (gcount y M (a + L) (M - L) : ℝ) = N - gcount y M a L := by
      rw [hN, ← h2]; push_cast; ring
    simp only [hE] at h1 ⊢
    rw [h3, Nat.cast_sub hL] at h1
    have : N - gcount y M a L - N * (M - L) / M = -((gcount y M a L : ℝ) - N * L / M) := by
      field_simp; ring
    linarith
  have hD0 : 0 ≤ D := by
    have := hall 0 0 (Nat.zero_le _)
    simp only [hE, gcount_zero y M hM, Nat.cast_zero, mul_zero, zero_div, sub_zero] at this
    exact this
  have hDle : D ≤ 8 * N / (H + 1) + 2 * B := by
    by_cases hH : H < 7
    · have h1 : D ≤ N := by
        simp only [hD, hE]
        have := gcount_le y M a0 L0
        have : (gcount y M a0 L0 : ℝ) ≤ N := by rw [hN]; exact_mod_cast this
        have : 0 ≤ N * L0 / M := by positivity
        linarith
      have h2 : N ≤ 8 * N / (H + 1) := by
        rw [le_div_iff₀ (by positivity)]
        have : (H : ℝ) + 1 ≤ 8 := by
          have : (H : ℝ) ≤ 6 := by exact_mod_cast (by omega : H ≤ 6)
          linarith
        nlinarith
      linarith
    rw [not_lt] at hH
    set r := 4 * m with hrdef
    have hrP : r ≤ P := by rw [hrdef, hPdef]; nlinarith
    have hr1 : 1 ≤ r := by omega
    set b : ℤ := (a0 : ℤ) - r with hb
    set Lj := min (L0 + 2 * r) M with hLjdef
    have hLj : Lj ≤ M := min_le_right _ _
    set s : ℤ := 1 - (P : ℤ) with hs
    set w : ℕ → ℝ := fun i => K H (((i : ℤ) + s : ℤ) / (M : ℝ)) / M with hw
    have hw0 : ∀ i, 0 ≤ w i := fun i => div_nonneg (K_nonneg _ _) hMr.le
    have hwsum : ∑ i ∈ range M, w i = 1 := weights_sum M H hM hHM s
    have hfub := fubini y M H hM b s Lj hLj
    set F := ∑ i ∈ range M, w i * E (b + ((i : ℤ) + s)) Lj with hF
    have hFeq : F = (∑ n, ∑ l ∈ range Lj, K H ((y n - b - l : ℤ) / (M : ℝ)) / M) -
        N * Lj / M := by
      simp only [hF, hE, mul_sub, Finset.sum_sub_distrib]
      rw [← hfub, ← Finset.sum_mul, hwsum, one_mul]
    have hFle : F ≤ B := by
      have hc : (F : ℂ) = (1 / (H + 1 : ℂ)) * (∑ j ∈ range (H + 1), ∑ j' ∈ range (H + 1),
          gS y M ((j : ℤ) - j') * gG M b Lj ((j : ℤ) - j')) - (Fintype.card ι : ℂ) * Lj / M := by
        rw [hFeq, ← smoothed_eq y M H hM b Lj]; push_cast; rfl
      have := fourier_bound y M H hM hHM b Lj
      rw [← hc, Complex.norm_real, Real.norm_eq_abs] at this
      exact (le_abs_self F).trans this
    -- the tail weight
    set ind : ℕ → ℝ := fun i => if r < ((i : ℤ) + s).natAbs then 1 else 0 with hind
    have htail : ∑ i ∈ range M, w i * ind i ≤ 1 / 4 := by
      simp only [hind, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      have hwle : ∀ i ∈ (range M).filter (fun i : ℕ => r < ((i : ℤ) + s).natAbs),
          w i ≤ (fun h : ℕ => (m : ℝ) / (2 * (h : ℝ) ^ 2)) (((i : ℤ) + s).natAbs) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        set k : ℤ := (i : ℤ) + s with hk
        have hk0 : k ≠ 0 := by omega
        have hkP : k.natAbs ≤ P := by omega
        have hkr : (0 : ℝ) < (k.natAbs : ℝ) := by exact_mod_cast (by omega : 0 < k.natAbs)
        have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
        have hθ : |(k : ℝ) / M| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hMr, habs, div_le_iff₀ hMr]
          have : (k.natAbs : ℝ) ≤ P := by exact_mod_cast hkP
          have : (M : ℝ) = 2 * P := by exact_mod_cast hMP
          linarith
        have hθ0 : (k : ℝ) / M ≠ 0 := div_ne_zero (by exact_mod_cast hk0) hMr.ne'
        have hK := K_le (H := H) hθ hθ0
        simp only [hw]
        have hsq : ((k : ℝ) / M) ^ 2 = (k.natAbs : ℝ) ^ 2 / (M : ℝ) ^ 2 := by
          rw [div_pow, ← sq_abs (k : ℝ), habs]
        rw [hsq] at hK
        have hMm : (M : ℝ) = 2 * m * (H + 1) := by exact_mod_cast hMdef
        rw [div_le_iff₀ hMr]
        calc K H ((k : ℝ) / M) ≤ 1 / (4 * (H + 1) * ((k.natAbs : ℝ) ^ 2 / (M : ℝ) ^ 2)) := hK
          _ = (m : ℝ) / (2 * (k.natAbs : ℝ) ^ 2) * M := by
            rw [hMm]; field_simp; ring
      refine (Finset.sum_le_sum hwle).trans ?_
      refine (sum_le_two_mul _ (Ioc r P) (fun i : ℕ => ((i : ℤ) + s).natAbs)
        (fun h : ℕ => (m : ℝ) / (2 * (h : ℝ) ^ 2)) (fun h => by positivity) ?_ ?_).trans ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        rw [Finset.mem_Ioc]; omega
      · intro h _
        calc _ ≤ ({P - 1 + h, P - 1 - h} : Finset ℕ).card := by
              apply Finset.card_le_card
              intro x hx
              simp only [Finset.mem_filter, Finset.mem_range] at hx
              simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          _ ≤ 2 := Finset.card_le_two
      · have h1 := sum_inv_sq_le r hr1 P
        have : ∑ h ∈ Ioc r P, (m : ℝ) / (2 * (h : ℝ) ^ 2) =
            ((m : ℝ) / 2) * ∑ h ∈ Ioc r P, 1 / ((h : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => ?_; field_simp
        rw [this]
        have hr' : (r : ℝ) = 4 * m := by rw [hrdef]; push_cast; ring
        have hm' : (0 : ℝ) < m := by exact_mod_cast hm
        calc 2 * (((m : ℝ) / 2) * ∑ h ∈ Ioc r P, 1 / ((h : ℝ) ^ 2)) ≤
            2 * (((m : ℝ) / 2) * ((1 : ℝ) / r)) := by
              gcongr
          _ = 1 / 4 := by rw [hr']; field_simp
    -- termwise lower bound
    have hterm : ∀ i ∈ range M,
        (D - 2 * r * N / M) - 2 * D * ind i ≤ E (b + ((i : ℤ) + s)) Lj := by
      intro i hi
      rw [Finset.mem_range] at hi
      simp only [hind]
      split_ifs with hk
      · have := hneg (b + ((i : ℤ) + s)) Lj hLj
        have : 0 ≤ 2 * r * N / M := by positivity
        linarith
      · have hcount : gcount y M a0 L0 ≤ gcount y M (b + ((i : ℤ) + s)) Lj := by
          have hbk : b + ((i : ℤ) + s) = (a0 : ℤ) - ((r : ℤ) - ((i : ℤ) + s)).toNat := by
            rw [Int.toNat_of_nonneg (by omega)]; rw [hb]; ring
          rw [hbk]
          by_cases hc : L0 + 2 * r ≤ M
          · apply gcount_mono y M hM _ _ _ _ _ hLj
            rw [hLjdef, min_eq_left hc]; omega
          · rw [hLjdef, min_eq_right (by omega), gcount_full y M hM]
            exact gcount_le y M _ _
        have hLjle : (Lj : ℝ) ≤ L0 + 2 * r := by
          have : Lj ≤ L0 + 2 * r := min_le_left _ _
          exact_mod_cast this
        simp only [hE, hD]
        have : (gcount y M a0 L0 : ℝ) ≤ gcount y M (b + ((i : ℤ) + s)) Lj := by
          exact_mod_cast hcount
        have : N * Lj / M ≤ N * (L0 + 2 * r) / M := by gcongr
        have : N * (L0 + 2 * r) / M = N * L0 / M + 2 * r * N / M := by ring
        linarith
    have hFge : (D - 2 * r * N / M) - 2 * D * (1 / 4) ≤ F := by
      calc (D - 2 * r * N / M) - 2 * D * (1 / 4)
          ≤ (D - 2 * r * N / M) - 2 * D * ∑ i ∈ range M, w i * ind i := by
            have := mul_le_mul_of_nonneg_left htail (by linarith : 0 ≤ 2 * D)
            linarith
        _ = ∑ i ∈ range M, w i * ((D - 2 * r * N / M) - 2 * D * ind i) := by
            rw [Finset.mul_sum]
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwsum, one_mul]
            congr 1; exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ F := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hterm i hi) (hw0 i)
    have hrN : 2 * r * N / M = 4 * N / (H + 1) := by
      have hMm : (M : ℝ) = 2 * m * (H + 1) := by exact_mod_cast hMdef
      have hr' : (r : ℝ) = 4 * m := by rw [hrdef]; push_cast; ring
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      rw [hMm, hr']; field_simp
    rw [hrN] at hFge
    have : 8 * N / (H + 1) = 2 * (4 * N / (H + 1)) := by ring
    linarith
  rw [abs_le]
  constructor
  · have := hneg a L hL; simp only [hE] at this; linarith
  · have := hall a L hL; simp only [hE] at this; linarith

end Grid

/-! ## From the grid to real points -/

section Real

variable {ι : Type*} [Fintype ι]

/-- `#{n : x_n mod 1 ∈ [α, α + ℓ)}`: the number of `n` with `{x_n - α} < ℓ`. -/
noncomputable def rcount (x : ι → ℝ) (α ℓ : ℝ) : ℕ :=
  (univ.filter fun n => Int.fract (x n - α) < ℓ).card

lemma rcount_compl (x : ι → ℝ) (α ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    rcount x α ℓ + rcount x (α + ℓ) (1 - ℓ) = Fintype.card ι := by
  unfold rcount
  have : (univ.filter fun n => Int.fract (x n - (α + ℓ)) < 1 - ℓ) =
      univ.filter fun n => ¬ (Int.fract (x n - α) < ℓ) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h0 := Int.fract_nonneg (x n - α)
    have h1 := Int.fract_lt_one (x n - α)
    by_cases hf : Int.fract (x n - α) < ℓ
    · have : Int.fract (x n - (α + ℓ)) = Int.fract (x n - α) - ℓ + 1 := by
        rw [Int.fract_eq_iff]
        refine ⟨by linarith, by linarith, ⌊x n - α⌋ - 1, ?_⟩
        have := Int.floor_add_fract (x n - α)
        push_cast; linarith
      rw [this]; constructor
      · intro h; linarith
      · intro h; exact absurd hf h
    · have : Int.fract (x n - (α + ℓ)) = Int.fract (x n - α) - ℓ := by
        rw [Int.fract_eq_iff]
        refine ⟨by linarith, by linarith, ⌊x n - α⌋, ?_⟩
        have := Int.floor_add_fract (x n - α)
        linarith
      rw [this]; constructor
      · intro _; exact hf
      · intro _; linarith
  rw [this, Finset.card_filter_add_card_filter_not, Finset.card_univ]

lemma rcount_le_gcount (x : ι → ℝ) (α ℓ : ℝ) (M : ℕ) (hM : 0 < M) :
    rcount x α ℓ ≤ gcount (fun n => ⌊(M : ℝ) * x n⌋) M ⌊(M : ℝ) * α⌋ (min (⌈(M : ℝ) * ℓ⌉₊ + 1) M) := by
  unfold rcount gcount
  apply Finset.card_le_card
  intro n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro hn
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM
  set q := ⌊x n - α⌋
  set φ := Int.fract (x n - α)
  have hqφ : (q : ℝ) + φ = x n - α := Int.floor_add_fract _
  have hφ0 : 0 ≤ φ := Int.fract_nonneg _
  have hy1 := Int.floor_le ((M : ℝ) * x n)
  have hy2 := Int.lt_floor_add_one ((M : ℝ) * x n)
  have ha1 := Int.floor_le ((M : ℝ) * α)
  have ha2 := Int.lt_floor_add_one ((M : ℝ) * α)
  set t : ℤ := ⌊(M : ℝ) * x n⌋ - ⌊(M : ℝ) * α⌋ - M * q with ht
  have htr : (t : ℝ) = ⌊(M : ℝ) * x n⌋ - ⌊(M : ℝ) * α⌋ - M * q := by rw [ht]; push_cast; ring
  have hMφ : (M : ℝ) * (x n - α) = M * q + M * φ := by rw [← hqφ]; ring
  have ht0 : 0 ≤ t := by
    have : (-1 : ℝ) < t := by rw [htr]; nlinarith
    have : (-1 : ℤ) < t := by exact_mod_cast this
    omega
  have hc := Nat.le_ceil ((M : ℝ) * ℓ)
  have htc : t < ((⌈(M : ℝ) * ℓ⌉₊ + 1 : ℕ) : ℤ) := by
    have : (t : ℝ) < ((⌈(M : ℝ) * ℓ⌉₊ + 1 : ℕ) : ℝ) := by
      rw [htr]; push_cast
      have : (M : ℝ) * φ < M * ℓ := mul_lt_mul_of_pos_left hn hMr
      nlinarith
    exact_mod_cast this
  have hyt : ⌊(M : ℝ) * x n⌋ - ⌊(M : ℝ) * α⌋ = t + (M : ℤ) * q := by rw [ht]; ring
  rw [hyt, Int.add_mul_emod_self_left]
  have h1 := Int.emod_add_mul_ediv t M
  have h2 : 0 ≤ t / (M : ℤ) := Int.ediv_nonneg ht0 hMz.le
  have h3 := Int.emod_lt_of_pos t hMz
  have h4 : t % (M : ℤ) ≤ t := by nlinarith
  push_cast
  rw [lt_min_iff]
  push_cast at htc
  constructor <;> omega

lemma norm_gS_le (x : ι → ℝ) (M : ℕ) (hM : 0 < M) (h : ℕ) :
    ‖gS (fun n => ⌊(M : ℝ) * x n⌋) M (h : ℤ)‖ ≤
      ‖∑ n, e (h * x n)‖ + Fintype.card ι * (2 * Real.pi * h / M) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  unfold gS
  have hdiff : ∀ n, ‖e ((h : ℤ) * (⌊(M : ℝ) * x n⌋ : ℤ) / M) - e (h * x n)‖ ≤
      2 * Real.pi * h / M := by
    intro n
    refine (norm_e_sub_e_le _ _).trans ?_
    have hy1 := Int.floor_le ((M : ℝ) * x n)
    have hy2 := Int.lt_floor_add_one ((M : ℝ) * x n)
    have : |((h : ℤ) : ℝ) * (⌊(M : ℝ) * x n⌋ : ℤ) / M - h * x n| ≤ h / M := by
      rw [abs_le]; push_cast
      have hh : (0 : ℝ) ≤ h := by positivity
      constructor
      · rw [show (h : ℝ) * ⌊(M : ℝ) * x n⌋ / M - h * x n = h * ((⌊(M : ℝ) * x n⌋ - M * x n) / M)
          by field_simp]
        rw [show -((h : ℝ) / M) = h * (-1 / M) by ring]
        apply mul_le_mul_of_nonneg_left _ hh
        rw [div_le_div_iff_of_pos_right hMr]; linarith
      · rw [show (h : ℝ) * ⌊(M : ℝ) * x n⌋ / M - h * x n = h * ((⌊(M : ℝ) * x n⌋ - M * x n) / M)
          by field_simp]
        rw [show ((h : ℝ) / M) = h * (1 / M) by ring]
        apply mul_le_mul_of_nonneg_left _ hh
        rw [div_le_div_iff_of_pos_right hMr]; linarith
    calc 2 * Real.pi * |((h : ℤ) : ℝ) * (⌊(M : ℝ) * x n⌋ : ℤ) / M - h * x n|
        ≤ 2 * Real.pi * (h / M) := by gcongr
      _ = 2 * Real.pi * h / M := by ring
  calc ‖∑ n, e ((h : ℤ) * (⌊(M : ℝ) * x n⌋ : ℤ) / M)‖
      = ‖∑ n, e (h * x n) + ∑ n, (e ((h : ℤ) * (⌊(M : ℝ) * x n⌋ : ℤ) / M) - e (h * x n))‖ := by
        rw [← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun n _ => by ring
    _ ≤ ‖∑ n, e (h * x n)‖ + ∑ n, ‖e ((h : ℤ) * (⌊(M : ℝ) * x n⌋ : ℤ) / M) - e (h * x n)‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)
    _ ≤ ‖∑ n, e (h * x n)‖ + ∑ _n : ι, 2 * Real.pi * h / M := by
        gcongr with n; exact hdiff n
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma le_of_forall_add_div {X Y C : ℝ} (h : ∀ m : ℕ, 0 < m → X ≤ Y + C / m) : X ≤ Y := by
  by_contra hc
  rw [not_le] at hc
  have hXY : 0 < X - Y := by linarith
  set m := ⌈C / (X - Y)⌉₊ + 1 with hm
  have hm0 : 0 < m := Nat.succ_pos _
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have hgt : C / (X - Y) < m := by
    have := Nat.le_ceil (C / (X - Y)); rw [hm]; push_cast; linarith
  have := h m hm0
  rw [div_lt_iff₀ hXY] at hgt
  have : C / m < X - Y := by rw [div_lt_iff₀ hmr]; linarith
  linarith

/-- Upper half of Erdős–Turán for real points. -/
lemma rcount_upper (x : ι → ℝ) (α ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (H : ℕ) :
    (rcount x α ℓ : ℝ) - Fintype.card ι * ℓ ≤
      8 * Fintype.card ι / (H + 1) + 2 * ∑ h ∈ Icc 1 H, ‖∑ n, e (h * x n)‖ / h := by
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  set B := ∑ h ∈ Icc 1 H, ‖∑ n, e (h * x n)‖ / h
  apply le_of_forall_add_div (C := 2 * N + 4 * Real.pi * N * H)
  intro m hm
  set M := 2 * m * (H + 1) with hMdef
  have hM : 0 < M := by positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set y : ι → ℤ := fun n => ⌊(M : ℝ) * x n⌋
  set L := min (⌈(M : ℝ) * ℓ⌉₊ + 1) M with hLdef
  have h1 := rcount_le_gcount x α ℓ M hM
  have h2 := grid_ET y M m H hm hMdef ⌊(M : ℝ) * α⌋ L (min_le_right _ _)
  have h3 : ∀ h ∈ Icc 1 H, ‖gS y M (h : ℤ)‖ / h ≤ ‖∑ n, e (h * x n)‖ / h + N * (2 * Real.pi / M) := by
    intro h hh
    have hpos : (0 : ℝ) < h := by rw [Finset.mem_Icc] at hh; exact_mod_cast hh.1
    have := norm_gS_le x M hM h
    calc ‖gS y M (h : ℤ)‖ / h ≤ (‖∑ n, e (h * x n)‖ + N * (2 * Real.pi * h / M)) / h :=
          div_le_div_of_nonneg_right this hpos.le
      _ = _ := by field_simp
  have h4 : ∑ h ∈ Icc 1 H, ‖gS y M (h : ℤ)‖ / h ≤ B + H * (N * (2 * Real.pi / M)) := by
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp [B]
  have hL : (L : ℝ) ≤ M * ℓ + 2 := by
    have : L ≤ ⌈(M : ℝ) * ℓ⌉₊ + 1 := min_le_left _ _
    have h' : (L : ℝ) ≤ ⌈(M : ℝ) * ℓ⌉₊ + 1 := by exact_mod_cast this
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ M * ℓ)
    linarith
  have h1' : (rcount x α ℓ : ℝ) ≤ gcount y M ⌊(M : ℝ) * α⌋ L := by exact_mod_cast h1
  have h2' := (abs_le.mp h2).2
  have hNL : N * L / M ≤ N * ℓ + 2 * N / M := by
    rw [div_le_iff₀ hMr]
    have : N * (2 * N / M) * 0 = 0 := by ring
    have hN0 : 0 ≤ N := by positivity
    have : N * ℓ * M + 2 * N / M * M = N * (M * ℓ + 2) := by field_simp
    nlinarith
  have hmM : (m : ℝ) ≤ M := by
    have : m ≤ M := by rw [hMdef]; nlinarith
    exact_mod_cast this
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hN0 : 0 ≤ N := by positivity
  have hfin : 2 * N / M + 2 * (H * (N * (2 * Real.pi / M))) ≤ (2 * N + 4 * Real.pi * N * H) / m := by
    have : 2 * N / M + 2 * (H * (N * (2 * Real.pi / M))) = (2 * N + 4 * Real.pi * N * H) / M := by
      field_simp; ring
    rw [this]
    apply div_le_div_of_nonneg_left (by positivity) hmr hmM
  have : (gcount y M ⌊(M : ℝ) * α⌋ L : ℝ) - N * L / M ≤ 8 * N / (H + 1) + 2 * (B + H * (N * (2 * Real.pi / M))) := by
    refine h2'.trans ?_
    have := h4; linarith
  linarith

/-- **The Erdős–Turán inequality** (explicit constants `8` and `2`).

Paper: D11 (`papers/D11-level-half/level_half.tex`), every "Erdős–Turán" step: Lemmas
`lem:quadA`–`lem:quadC` (steps (R2), (R3)), Proposition `prop:k2_universal`, the cutout-window
count of Section 5.1 (line 397), the jump neighbourhoods in Lemma `lem:torus_2d`; also D12
(`block_functions.tex`, lines 365 and 376) and D10.

For real numbers `x_n` (`n` in a finite index set of size `N`), every arc
`I = [α, α + ℓ) mod 1` (`0 ≤ ℓ ≤ 1`, the arc of the points with `{x - α} < ℓ`) and every
integer `H ≥ 0`:
`|#{n : x_n mod 1 ∈ I} - N ℓ| ≤ 8N/(H+1) + 2 Σ_{h=1}^{H} |Σ_n e(h x_n)| / h`.

Compared with the form `N/(H+1) + 3 Σ (1/h)|S_h|` (Montgomery, *Ten Lectures*, Ch. 1) the first
constant is weaker (`8` against `1`) and the second is better (`2` against `3`). Covered:
half-open arcs `[α, α+ℓ)` of the circle (all lengths, including arcs wrapping around `0`).
Not covered: closed or open arcs (they follow by a limit, not done here); higher dimensions. -/
theorem erdos_turan (x : ι → ℝ) (α ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (H : ℕ) :
    |(rcount x α ℓ : ℝ) - Fintype.card ι * ℓ| ≤
      8 * Fintype.card ι / (H + 1) + 2 * ∑ h ∈ Icc 1 H, ‖∑ n, e (h * x n)‖ / h := by
  rw [abs_le]
  refine ⟨?_, rcount_upper x α ℓ hℓ0 H⟩
  have h1 := rcount_upper x (α + ℓ) (1 - ℓ) (by linarith) H
  have h2 := rcount_compl x α ℓ hℓ0 hℓ1
  have h3 : (rcount x (α + ℓ) (1 - ℓ) : ℝ) = Fintype.card ι - rcount x α ℓ := by
    rw [← h2]; push_cast; ring
  rw [h3] at h1
  linarith

/-- Upper bound for a closed arc `[α, α+ℓ]` (`{x - α} ≤ ℓ`), as needed for the
"`‖·‖ ≤ η`" neighbourhoods in D11 §5.1 and Lemma `lem:torus_2d`:
`#{n : {x_n - α} ≤ ℓ} - Nℓ ≤ 8N/(H+1) + 2 Σ_{h=1}^{H} |Σ_n e(h x_n)|/h` (by a limit from
half-open arcs). -/
theorem erdos_turan_closed_upper (x : ι → ℝ) (α ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (H : ℕ) :
    ((univ.filter fun n => Int.fract (x n - α) ≤ ℓ).card : ℝ) - Fintype.card ι * ℓ ≤
      8 * Fintype.card ι / (H + 1) + 2 * ∑ h ∈ Icc 1 H, ‖∑ n, e (h * x n)‖ / h := by
  set N : ℝ := (Fintype.card ι : ℝ)
  set B := 8 * N / (H + 1) + 2 * ∑ h ∈ Icc 1 H, ‖∑ n, e (h * x n)‖ / h
  have hB : 0 ≤ B := by positivity
  have hN0 : 0 ≤ N := by positivity
  apply le_of_forall_add_div (C := N)
  intro m hm
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hcard : ((univ.filter fun n => Int.fract (x n - α) ≤ ℓ).card : ℝ) ≤ N := by
    have h := Finset.card_filter_le (univ : Finset ι) (fun n => Int.fract (x n - α) ≤ ℓ)
    rw [Finset.card_univ] at h; simp only [N]; exact_mod_cast h
  by_cases hc : ℓ + 1 / m ≤ 1
  · have h1 := rcount_upper x α (ℓ + 1 / m) (by positivity) H
    have h2 : (univ.filter fun n => Int.fract (x n - α) ≤ ℓ).card ≤ rcount x α (ℓ + 1 / m) := by
      unfold rcount; apply Finset.card_le_card
      intro n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hn; have : (0 : ℝ) < 1 / m := by positivity
      linarith
    have h2' : ((univ.filter fun n => Int.fract (x n - α) ≤ ℓ).card : ℝ) ≤
        rcount x α (ℓ + 1 / m) := by exact_mod_cast h2
    have : N * (ℓ + 1 / m) = N * ℓ + N / m := by ring
    linarith
  · rw [not_le] at hc
    have : N ≤ N * ℓ + N / m := by
      have := mul_le_mul_of_nonneg_left hc.le hN0
      have h' : N * (ℓ + 1 / m) = N * ℓ + N / m := by ring
      linarith
    linarith

/-- Erdős–Turán for an arithmetic progression `x_t = tξ + β`, `0 ≤ t < T`, in the form used in
D11 §5.1 (line 397: "fraction ≤ |I| + 2H⁻¹ + Σ_{h ≤ H} (hT‖hξ‖)⁻¹") and D12 (line 376):
`|#{t < T : x_t mod 1 ∈ I} - Tℓ| ≤ 8T/(H+1) + Σ_{h=1}^{H} 1/(h ‖hξ‖)`, where
`‖θ‖ = |θ - round θ|`, assuming `hξ ∉ ℤ` for `1 ≤ h ≤ H`. Dividing by `T` gives D11's form with
`8/(H+1)` in place of `2/H` (the sum term is exactly D11's). -/
theorem erdos_turan_AP (T : ℕ) (ξ β α ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (H : ℕ)
    (hξ : ∀ h ∈ Icc 1 H, (h : ℝ) * ξ - round ((h : ℝ) * ξ) ≠ 0) :
    |(rcount (fun t : Fin T => (t : ℝ) * ξ + β) α ℓ : ℝ) - T * ℓ| ≤
      8 * T / (H + 1) + ∑ h ∈ Icc 1 H, 1 / (h * |(h : ℝ) * ξ - round ((h : ℝ) * ξ)|) := by
  have hET := erdos_turan (fun t : Fin T => (t : ℝ) * ξ + β) α ℓ hℓ0 hℓ1 H
  simp only [Fintype.card_fin] at hET
  refine hET.trans ?_
  gcongr
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h hh => ?_
  have hpos : (0 : ℝ) < h := by rw [Finset.mem_Icc] at hh; exact_mod_cast hh.1
  set θ := (h : ℝ) * ξ - round ((h : ℝ) * ξ) with hθ
  have hθ0 : θ ≠ 0 := hξ h hh
  have hθle : |θ| ≤ 1 / 2 := abs_sub_round _
  have hsum : ∑ t : Fin T, e (h * ((t : ℝ) * ξ + β)) =
      e (h * β) * ∑ t ∈ range T, e (t * θ) := by
    rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => e (h * ((t : ℝ) * ξ + β))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← e_add, show (h : ℝ) * β + t * θ = (h * ((t : ℝ) * ξ + β)) +
      ((-(t * round ((h : ℝ) * ξ)) : ℤ) : ℝ) by rw [hθ]; push_cast; ring, e_add_int]
  rw [hsum, norm_mul, norm_e, one_mul]
  have hg := norm_geom_le' hθle hθ0 T
  have hθp : 0 < |θ| := abs_pos.mpr hθ0
  calc 2 * (‖∑ t ∈ range T, e (t * θ)‖ / h) ≤ 2 * ((1 / (2 * |θ|)) / h) := by gcongr
    _ = 1 / (h * |θ|) := by field_simp

end Real

/-! ## The two-dimensional version (target only, not proved) -/

/-- **Koksma–Szüsz inequality** in dimension 2 (Kuipers–Niederreiter, Ch. 2, Theorem 2.6; the
constants below are one admissible choice): for points `(x_n, y_n)`, a box
`[α₁, α₁+ℓ₁) × [α₂, α₂+ℓ₂)` of the torus and `H ≥ 1`,
`|#{n : box} - Nℓ₁ℓ₂| ≤ C (N/H + Σ_{0 < ‖(h₁,h₂)‖_∞ ≤ H} |Σ_n e(h₁x_n + h₂y_n)| / (r(h₁) r(h₂)))`
with `r(h) = max(1, |h|)`. Stated here as a target for later work; NOT proved and NOT used.
D11's Lemma `lem:torus_2d` does not call it: it smooths with a 2D Fejér kernel directly and uses
the one-dimensional inequality (`erdos_turan`) for the jump neighbourhoods. -/
def KoksmaSzusz2 (C : ℝ) : Prop :=
  ∀ (N : ℕ) (x y : Fin N → ℝ) (α₁ α₂ ℓ₁ ℓ₂ : ℝ), 0 ≤ ℓ₁ → ℓ₁ ≤ 1 → 0 ≤ ℓ₂ → ℓ₂ ≤ 1 →
    ∀ H : ℕ, 1 ≤ H →
      |((univ.filter fun n => Int.fract (x n - α₁) < ℓ₁ ∧ Int.fract (y n - α₂) < ℓ₂).card : ℝ)
          - N * ℓ₁ * ℓ₂| ≤
        C * (N / H + ∑ h₁ ∈ Icc (-(H : ℤ)) H, ∑ h₂ ∈ Icc (-(H : ℤ)) H,
          if h₁ = 0 ∧ h₂ = 0 then 0 else
            ‖∑ n, e (h₁ * x n + h₂ * y n)‖ / (max 1 |(h₁ : ℝ)| * max 1 |(h₂ : ℝ)|))

end DigitSums.ErdosTuran

#print axioms DigitSums.ErdosTuran.erdos_turan
#print axioms DigitSums.ErdosTuran.grid_ET
#print axioms DigitSums.ErdosTuran.erdos_turan_AP
#print axioms DigitSums.ErdosTuran.erdos_turan_closed_upper

