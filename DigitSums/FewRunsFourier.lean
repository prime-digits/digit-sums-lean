import DigitSums.FewRuns
import DigitSums.FiniteSystems

/-!
# Paper III, Section 9 (Theorem R): finite Fourier expansions of digit functions

Paper: `papers/paper-III-every-n/prime_plus_integer_every_n.tex`, Section `sec:fewruns`
("Fourier norms of patterns", and the digit functions `g_j` of Lemma `lem:moments2`).

`HasExp N F M`: `F(u) = Σ_{h < N} c_h e(h u / N)` for every `u ∈ ℕ`, with `Σ_h |c_h| ≤ M`
(an expansion modulo `N` with coefficient `ℓ¹`-norm at most `M`). It is closed under sums, scalar
multiples and products (`HasExp.mul`, the norms multiply), and passes to multiples of the modulus
(`HasExp.lift`).

`hasExp_bit`: the binary digit `u ↦ ε_j(u)` has an expansion modulo `2^{j+1}` with norm at most
`j + 2`. It is the indicator of `2^j` consecutive residues; its coefficients are at most
`1/(2 min(h, N - h))` (geometric sum, `|1 - e(x)| = 2|sin πx|`, Jordan's inequality), and
`Σ_{1 ≤ h < 2^m} 1/h ≤ m`. The paper bounds the indicator of a whole pattern on a collar at once
(norm `≤ L + 2`); here a pattern is a product of single digits, with norm `≤ Π_j (j + 2) ≤
(λ + 2)^{#positions}`, a polynomial in `L` of fixed degree `≤ r₀ T`. The proof of Theorem R then
needs `K₂` re-tuned to `((r₀ T + 5)/(4 c₁ ln 2))^{1/2}` (or the block bound proved).
-/

namespace DigitSums

open Finset

/-- `F` has an expansion modulo `N` with coefficients of `ℓ¹`-norm at most `M`. -/
def HasExp (N : ℕ) (F : ℕ → ℂ) (M : ℝ) : Prop :=
  ∃ c : ℕ → ℂ, (∀ u : ℕ, F u = ∑ h ∈ range N, c h * ee ((h : ℝ) * u / N)) ∧
    ∑ h ∈ range N, ‖c h‖ ≤ M

theorem HasExp.mono {N : ℕ} {F : ℕ → ℂ} {M M' : ℝ} (h : HasExp N F M) (hM : M ≤ M') :
    HasExp N F M' := by
  obtain ⟨c, hc, hn⟩ := h
  exact ⟨c, hc, hn.trans hM⟩

theorem HasExp.nonneg {N : ℕ} {F : ℕ → ℂ} {M : ℝ} (h : HasExp N F M) : 0 ≤ M := by
  obtain ⟨c, _, hn⟩ := h
  exact (sum_nonneg fun _ _ => norm_nonneg _).trans hn

theorem HasExp.congr {N : ℕ} {F G : ℕ → ℂ} {M : ℝ} (h : HasExp N F M) (hFG : ∀ u, F u = G u) :
    HasExp N G M := by
  obtain ⟨c, hc, hn⟩ := h
  exact ⟨c, fun u => (hFG u) ▸ hc u, hn⟩

theorem HasExp.add {N : ℕ} {F G : ℕ → ℂ} {M M' : ℝ} (h1 : HasExp N F M) (h2 : HasExp N G M') :
    HasExp N (fun u => F u + G u) (M + M') := by
  obtain ⟨c, hc, hn⟩ := h1
  obtain ⟨d, hd, hm⟩ := h2
  refine ⟨fun h => c h + d h, fun u => ?_, ?_⟩
  · dsimp only
    rw [hc, hd, ← sum_add_distrib]
    exact sum_congr rfl fun h _ => by ring
  · calc ∑ h ∈ range N, ‖c h + d h‖ ≤ ∑ h ∈ range N, (‖c h‖ + ‖d h‖) :=
          sum_le_sum fun h _ => norm_add_le _ _
      _ ≤ M + M' := by rw [sum_add_distrib]; linarith

theorem HasExp.smul {N : ℕ} {F : ℕ → ℂ} {M : ℝ} (a : ℂ) (h : HasExp N F M) :
    HasExp N (fun u => a * F u) (‖a‖ * M) := by
  obtain ⟨c, hc, hn⟩ := h
  refine ⟨fun h => a * c h, fun u => ?_, ?_⟩
  · dsimp only
    rw [hc, mul_sum]
    exact sum_congr rfl fun h _ => by ring
  · simp_rw [norm_mul]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)

theorem HasExp.const {N : ℕ} (hN : 0 < N) (a : ℂ) : HasExp N (fun _ => a) ‖a‖ := by
  refine ⟨fun h => if h = 0 then a else 0, fun u => ?_, ?_⟩
  · rw [sum_eq_single 0 (fun b _ hb => by simp [hb]) (fun h => absurd (mem_range.2 hN) h)]
    simp
  · rw [sum_eq_single 0 (fun b _ hb => by simp [hb]) (fun h => absurd (mem_range.2 hN) h)]
    simp

theorem ee_mod_mul {N : ℕ} (hN : 0 < N) (a u : ℕ) :
    ee (((a % N : ℕ) : ℝ) * u / N) = ee ((a : ℝ) * u / N) := by
  have h1 := ee_nat_mod_div hN (a % N * u)
  have h2 := ee_nat_mod_div hN (a * u)
  have h3 : a % N * u % N = a * u % N := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  push_cast at h1 h2
  rw [← h1, h3, h2]

theorem HasExp.mul {N : ℕ} (hN : 0 < N) {F G : ℕ → ℂ} {M M' : ℝ} (h1 : HasExp N F M)
    (h2 : HasExp N G M') : HasExp N (fun u => F u * G u) (M * M') := by
  obtain ⟨c, hc, hn⟩ := h1
  obtain ⟨d, hd, hm⟩ := h2
  set P := range N ×ˢ range N with hP
  set f : ℕ × ℕ → ℕ := fun p => (p.1 + p.2) % N with hf
  have hfm : ∀ p ∈ P, f p ∈ range N := fun p _ => mem_range.2 (Nat.mod_lt _ hN)
  refine ⟨fun g => ∑ p ∈ P.filter (fun p => f p = g), c p.1 * d p.2, fun u => ?_, ?_⟩
  · dsimp only
    rw [hc u, hd u, sum_mul_sum, ← sum_product']
    have key : ∀ g ∈ range N, (∑ p ∈ P.filter (fun p => f p = g), c p.1 * d p.2) *
        ee ((g : ℝ) * u / N) = ∑ p ∈ P.filter (fun p => f p = g),
          c p.1 * ee ((p.1 : ℝ) * u / N) * (d p.2 * ee ((p.2 : ℝ) * u / N)) := by
      intro g _
      rw [sum_mul]
      refine sum_congr rfl fun p hp => ?_
      rw [mem_filter] at hp
      rw [← hp.2, hf, ee_mod_mul hN]
      push_cast
      rw [show ((p.1 : ℝ) + p.2) * u / N = p.1 * u / N + p.2 * u / N by ring, ee_add]
      ring
    rw [sum_congr rfl key, sum_fiberwise_of_maps_to hfm]
  · calc ∑ g ∈ range N, ‖∑ p ∈ P.filter (fun p => f p = g), c p.1 * d p.2‖
        ≤ ∑ g ∈ range N, ∑ p ∈ P.filter (fun p => f p = g), ‖c p.1‖ * ‖d p.2‖ :=
          sum_le_sum fun g _ => (norm_sum_le _ _).trans (by simp_rw [norm_mul]; rfl)
      _ = ∑ p ∈ P, ‖c p.1‖ * ‖d p.2‖ := sum_fiberwise_of_maps_to hfm _
      _ = (∑ h ∈ range N, ‖c h‖) * ∑ h ∈ range N, ‖d h‖ := by
          rw [hP, sum_product, sum_mul_sum]
      _ ≤ M * M' := mul_le_mul hn hm (sum_nonneg fun _ _ => norm_nonneg _)
          ((sum_nonneg fun _ _ => norm_nonneg _).trans hn)

theorem HasExp.prod {N : ℕ} (hN : 0 < N) {ι : Type*} (S : Finset ι) (F : ι → ℕ → ℂ) (M : ι → ℝ)
    (h : ∀ i ∈ S, HasExp N (F i) (M i)) :
    HasExp N (fun u => ∏ i ∈ S, F i u) (∏ i ∈ S, M i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using HasExp.const hN 1
  | insert a S ha ih =>
    simp_rw [prod_insert ha]
    exact (h a (mem_insert_self a S)).mul hN (ih fun i hi => h i (mem_insert_of_mem hi))

/-- An expansion modulo `N` is one modulo `N K`. -/
theorem HasExp.lift {N K : ℕ} (hK : 0 < K) {F : ℕ → ℂ} {M : ℝ} (h : HasExp N F M) :
    HasExp (N * K) F M := by
  classical
  obtain ⟨c, hc, hn⟩ := h
  have hinj : Set.InjOn (fun h => h * K) (range N : Set ℕ) := fun a _ b _ hab =>
    Nat.eq_of_mul_eq_mul_right hK hab
  have himg : (range N).image (fun h => h * K) ⊆ range (N * K) := by
    intro x hx
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hx
    rw [mem_range] at hh ⊢
    exact Nat.mul_lt_mul_of_pos_right hh hK
  set c' : ℕ → ℂ := fun g => if K ∣ g then c (g / K) else 0 with hc'
  have hzero : ∀ g ∈ range (N * K), g ∉ (range N).image (fun h => h * K) → c' g = 0 := by
    intro g hg hgi
    show (if K ∣ g then c (g / K) else 0) = 0
    split_ifs with hd
    · exfalso
      obtain ⟨q, rfl⟩ := hd
      apply hgi
      rw [mem_image]
      refine ⟨q, mem_range.2 ?_, by ring⟩
      rw [mem_range] at hg
      by_contra hq
      push Not at hq
      have : N * K ≤ K * q := by nlinarith
      omega
    · rfl
  have hval : ∀ h, c' (h * K) = c h := fun h => by
    show (if K ∣ h * K then c (h * K / K) else 0) = c h
    rw [if_pos (dvd_mul_left K h), Nat.mul_div_cancel _ hK]
  refine ⟨c', fun u => ?_, ?_⟩
  · rw [hc u, ← sum_subset himg (fun g hg hgi => by rw [hzero g hg hgi, zero_mul]),
      sum_image hinj]
    refine sum_congr rfl fun h _ => ?_
    rw [hval]
    congr 2
    have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    push_cast
    field_simp
  · rw [← sum_subset himg (fun g hg hgi => by rw [hzero g hg hgi, norm_zero]), sum_image hinj]
    simpa [hval] using hn

/-- Lifting from `2^a` to `2^b`, `a ≤ b`. -/
theorem HasExp.lift_pow {a b : ℕ} (hab : a ≤ b) {F : ℕ → ℂ} {M : ℝ} (h : HasExp (2 ^ a) F M) :
    HasExp (2 ^ b) F M := by
  have := h.lift (K := 2 ^ (b - a)) (by positivity)
  rwa [← pow_add, Nat.add_sub_cancel' hab] at this

/-! ### The discrete Fourier transform of a periodic function -/

/-- Inversion: a function of period `N` is `Σ_{h<N} c_h e(hu/N)` with
`c_h = N⁻¹ Σ_{v<N} F(v) e(-hv/N)`. -/
theorem dft_inversion {N : ℕ} (hN : 0 < N) (F : ℕ → ℂ) (hF : ∀ u, F u = F (u % N)) (u : ℕ) :
    F u = ∑ h ∈ range N,
      ((1 / N : ℂ) * ∑ v ∈ range N, F v * ee (-((h : ℝ) * v / N))) * ee ((h : ℝ) * u / N) := by
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e1 : ∀ h v : ℕ, ee (-((h : ℝ) * v / N)) * ee ((h : ℝ) * u / N) =
      ee ((h : ℝ) * (((u : ℤ) - v : ℤ) : ℝ) / N) := by
    intro h v; rw [← ee_add]; congr 1; push_cast; ring
  calc F u = (1 / N : ℂ) * ∑ v ∈ range N, F v *
        (if (N : ℤ) ∣ ((u : ℤ) - v) then (N : ℂ) else 0) := by
        rw [sum_eq_single (u % N)]
        · have hdvd : (N : ℤ) ∣ ((u : ℤ) - ((u % N : ℕ) : ℤ)) := by
            refine ⟨(u / N : ℕ), ?_⟩
            have h0 := Nat.mod_add_div u N
            have h' : ((u % N : ℕ) : ℤ) + (N : ℤ) * ((u / N : ℕ) : ℤ) = (u : ℤ) := by
              exact_mod_cast h0
            linarith
          rw [if_pos hdvd, ← hF]
          field_simp
        · intro v hv hvu
          rw [if_neg, mul_zero]
          rintro ⟨k, hk⟩
          apply hvu
          rw [mem_range] at hv
          have h1 : (u : ℤ) = v + N * k := by linarith
          have h2 : ((u % N : ℕ) : ℤ) = v := by
            rw [Int.natCast_mod, h1, Int.add_mul_emod_self_left,
              Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hv)]
          exact_mod_cast h2.symm
        · intro h; exact absurd (mem_range.2 (Nat.mod_lt u hN)) h
    _ = _ := by
        rw [mul_sum]
        have key : ∀ v ∈ range N, (1 / N : ℂ) * (F v *
            (if (N : ℤ) ∣ ((u : ℤ) - v) then (N : ℂ) else 0)) =
            ∑ h ∈ range N, (1 / N : ℂ) * (F v * ee (-((h : ℝ) * v / N))) *
              ee ((h : ℝ) * u / N) := by
          intro v _
          rw [← sum_ee_div hN ((u : ℤ) - v), mul_sum, mul_sum]
          refine sum_congr rfl fun h _ => ?_
          rw [← e1]
          ring
        rw [sum_congr rfl key, sum_comm]
        refine sum_congr rfl fun h _ => ?_
        rw [mul_sum, sum_mul]

/-! ### One binary digit -/

theorem ee_half : ee (1 / 2) = -1 := by
  unfold ee
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_mul_I

/-- `|e(x) - 1| = 2 |sin πx|`. -/
theorem norm_ee_sub_one (x : ℝ) : ‖ee x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have h := norm_ee_add_ee (1 / 2) x
  rw [ee_half] at h
  rw [show ee x - 1 = -1 + ee x by ring, h,
    show Real.pi * (x - 1 / 2) = Real.pi * x - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]

theorem norm_geom_le {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (B : ℕ) :
    ‖∑ w ∈ range B, z ^ w‖ ≤ 2 / ‖z - 1‖ := by
  have hpos : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hz1)
  rw [geom_sum_eq hz1, norm_div]
  apply div_le_div_of_nonneg_right _ hpos.le
  calc ‖z ^ B - 1‖ ≤ ‖z ^ B‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num

/-- `Σ_{1 ≤ h < 2^m} 1/h ≤ m`. -/
theorem harmonic_dyadic (m : ℕ) : ∑ h ∈ Ico (1 : ℕ) (2 ^ m), 1 / (h : ℝ) ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← sum_Ico_consecutive (fun h : ℕ => 1 / (h : ℝ)) (Nat.one_le_two_pow)
      (show 2 ^ m ≤ 2 ^ (m + 1) from Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))]
    have h2 : ∑ h ∈ Ico (2 ^ m : ℕ) (2 ^ (m + 1)), 1 / (h : ℝ) ≤ 1 := by
      calc ∑ h ∈ Ico (2 ^ m : ℕ) (2 ^ (m + 1)), 1 / (h : ℝ)
          ≤ ∑ h ∈ Ico (2 ^ m : ℕ) (2 ^ (m + 1)), (1 / (2 ^ m : ℝ)) := by
            apply sum_le_sum; intro h hh
            rw [mem_Ico] at hh
            have : (2 : ℝ) ^ m ≤ h := by exact_mod_cast hh.1
            exact one_div_le_one_div_of_le (by positivity) this
        _ = 1 := by
            rw [sum_const, Nat.card_Ico, nsmul_eq_mul, pow_succ]
            have : 2 ^ m * 2 - 2 ^ m = 2 ^ m := by omega
            rw [this]; push_cast; field_simp
    push_cast
    linarith

/-- **One binary digit**: `u ↦ ε_j(u)` has an expansion modulo `2^{j+1}` with norm `≤ j + 2`. -/
theorem hasExp_bit (j : ℕ) : HasExp (2 ^ (j + 1)) (fun u => ((bit u j : ℕ) : ℂ)) (j + 2) := by
  set N := 2 ^ (j + 1) with hNdef
  set B := 2 ^ j with hBdef
  have hB : 0 < B := by positivity
  have hN : 0 < N := by positivity
  have hNB : N = B + B := by rw [hNdef, hBdef, pow_succ]; ring
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set c : ℕ → ℂ := fun h =>
    (1 / N : ℂ) * ∑ v ∈ range N, ((bit v j : ℕ) : ℂ) * ee (-((h : ℝ) * v / N)) with hc
  refine ⟨c, fun u => dft_inversion hN (fun u => ((bit u j : ℕ) : ℂ)) (fun u => by
    show ((bit u j : ℕ) : ℂ) = ((bit (u % N) j : ℕ) : ℂ)
    rw [hNdef, bit_mod_two_pow (by omega : j < j + 1)]) u, ?_⟩
  have hsplit : ∀ h : ℕ, ∑ v ∈ range N, ((bit v j : ℕ) : ℂ) * ee (-((h : ℝ) * v / N)) =
      ∑ w ∈ range B, ee (-((h : ℝ) * (B + w) / N)) := by
    intro h
    rw [hNB, sum_range_add]
    have h1 : ∑ v ∈ range B, ((bit v j : ℕ) : ℂ) * ee (-((h : ℝ) * v / (B + B : ℕ))) = 0 :=
      sum_eq_zero fun v hv => by
        rw [bit, Nat.div_eq_of_lt (mem_range.1 hv)]; simp
    rw [h1, zero_add]
    refine sum_congr rfl fun w hw => ?_
    have hb : bit (B + w) j = 1 := by
      unfold bit
      rw [← hBdef, add_comm, Nat.add_div_right _ hB, Nat.div_eq_of_lt (mem_range.1 hw)]
    rw [hb]; push_cast; ring_nf
  -- the coefficient at `h = 0`
  have hc0 : ‖c 0‖ = 1 / 2 := by
    rw [hc]; dsimp only
    rw [hsplit]
    simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero, ee_zero, sum_const, card_range,
      nsmul_eq_mul, mul_one]
    rw [hNB, norm_mul]
    push_cast
    rw [norm_div, norm_one]
    have : ‖(B : ℂ)‖ = B := by simp
    rw [this, show ‖((B : ℂ) + B)‖ = (B : ℝ) + B by
      rw [show ((B : ℂ) + B) = ((B + B : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast; ring]
    have hBR : (0 : ℝ) < B := by exact_mod_cast hB
    field_simp
    norm_num
  -- the coefficients at `0 < h < N`
  have hch : ∀ h ∈ Ico 1 N, ‖c h‖ ≤ 1 / (2 * h) + 1 / (2 * ((N - h : ℕ) : ℝ)) := by
    intro h hh
    rw [mem_Ico] at hh
    have hhR : (0 : ℝ) < h := by exact_mod_cast hh.1
    have hhN : (h : ℝ) < N := by exact_mod_cast hh.2
    set z := ee (-((h : ℝ) / N)) with hz
    have hzn : ‖z‖ = 1 := norm_ee _
    have hsin : 0 < Real.sin (Real.pi * (h / N)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · have : (h : ℝ) / N < 1 := (div_lt_one hNR).2 hhN
        nlinarith [Real.pi_pos]
    have hz1 : ‖z - 1‖ = 2 * Real.sin (Real.pi * (h / N)) := by
      rw [hz, norm_ee_sub_one, show Real.pi * -((h : ℝ) / N) = -(Real.pi * (h / N)) by ring,
        Real.sin_neg, abs_neg, abs_of_pos hsin]
    have hz1' : z ≠ 1 := by
      intro h1; rw [h1, sub_self, norm_zero] at hz1; linarith
    have hsum : ∑ w ∈ range B, ee (-((h : ℝ) * (B + w) / N)) =
        ee (-((h : ℝ) * B / N)) * ∑ w ∈ range B, z ^ w := by
      rw [mul_sum]
      refine sum_congr rfl fun w _ => ?_
      rw [hz, ← ee_mul_nat, ← ee_add]
      congr 1; ring
    have hcn : ‖c h‖ ≤ 1 / (N * Real.sin (Real.pi * (h / N))) := by
      rw [hc]; dsimp only
      rw [hsplit, hsum, norm_mul, norm_mul, norm_ee, one_mul]
      have hNC : ‖(1 / N : ℂ)‖ = 1 / N := by
        rw [norm_div, norm_one]; simp
      rw [hNC]
      calc 1 / (N : ℝ) * ‖∑ w ∈ range B, z ^ w‖ ≤ 1 / N * (2 / ‖z - 1‖) :=
            mul_le_mul_of_nonneg_left (norm_geom_le hzn hz1' B) (by positivity)
        _ = 1 / (N * Real.sin (Real.pi * (h / N))) := by rw [hz1]; field_simp
    refine hcn.trans ?_
    rcases le_or_gt (2 * h) N with h2 | h2
    · -- `sin(πh/N) ≥ 2h/N`
      have hj := Real.mul_le_sin (x := Real.pi * (h / N)) (by positivity) (by
        have : (h : ℝ) / N ≤ 1 / 2 := by
          rw [div_le_iff₀ hNR]; have : (2 * h : ℝ) ≤ N := by exact_mod_cast h2
          linarith
        nlinarith [Real.pi_pos])
      have : 2 * (h : ℝ) / N ≤ Real.sin (Real.pi * (h / N)) := by
        calc 2 * (h : ℝ) / N = 2 / Real.pi * (Real.pi * (h / N)) := by
              field_simp
          _ ≤ _ := hj
      have hNh : (0 : ℝ) < ((N - h : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - h)
      have h3 : 1 / (N * Real.sin (Real.pi * (h / N))) ≤ 1 / (2 * h) := by
        apply one_div_le_one_div_of_le (by positivity)
        calc (2 * h : ℝ) = N * (2 * h / N) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left this hNR.le
      have : 0 ≤ 1 / (2 * ((N - h : ℕ) : ℝ)) := by positivity
      linarith
    · -- reflect: `sin(πh/N) = sin(π(N-h)/N) ≥ 2(N-h)/N`
      have hk : ((N - h : ℕ) : ℝ) = N - h := by rw [Nat.cast_sub hh.2.le]
      have hNh : (0 : ℝ) < ((N - h : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - h)
      have hrefl : Real.sin (Real.pi * (h / N)) = Real.sin (Real.pi * (((N - h : ℕ) : ℝ) / N)) := by
        rw [hk, show Real.pi * (((N : ℝ) - h) / N) = Real.pi - Real.pi * (h / N) by
          field_simp, Real.sin_pi_sub]
      have hj := Real.mul_le_sin (x := Real.pi * (((N - h : ℕ) : ℝ) / N)) (by positivity) (by
        have : ((N - h : ℕ) : ℝ) / N ≤ 1 / 2 := by
          rw [div_le_iff₀ hNR, hk]; have : (N : ℝ) < 2 * h := by exact_mod_cast h2
          linarith
        nlinarith [Real.pi_pos])
      have : 2 * ((N - h : ℕ) : ℝ) / N ≤ Real.sin (Real.pi * (h / N)) := by
        rw [hrefl]
        calc 2 * ((N - h : ℕ) : ℝ) / N = 2 / Real.pi * (Real.pi * (((N - h : ℕ) : ℝ) / N)) := by
              field_simp
          _ ≤ _ := hj
      have h3 : 1 / (N * Real.sin (Real.pi * (h / N))) ≤ 1 / (2 * ((N - h : ℕ) : ℝ)) := by
        apply one_div_le_one_div_of_le (by positivity)
        calc (2 * ((N - h : ℕ) : ℝ)) = N * (2 * ((N - h : ℕ) : ℝ) / N) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left this hNR.le
      have : 0 ≤ 1 / (2 * (h : ℝ)) := by positivity
      linarith
  -- summing
  have hrefl : ∑ h ∈ Ico 1 N, (1 / (2 * ((N - h : ℕ) : ℝ))) = ∑ h ∈ Ico 1 N, (1 / (2 * (h : ℝ))) := by
    have := sum_Ico_reflect (fun k : ℕ => (1 / (2 * (k : ℝ)))) 1 (m := N) (n := N) (by omega)
    rw [this, show N + 1 - N = 1 by omega, show N + 1 - 1 = N by omega]
  have hharm := harmonic_dyadic (j + 1)
  rw [← hNdef] at hharm
  calc ∑ h ∈ range N, ‖c h‖ = ‖c 0‖ + ∑ h ∈ Ico 1 N, ‖c h‖ := by
        rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hN]
    _ ≤ 1 / 2 + ∑ h ∈ Ico 1 N, (1 / (2 * (h : ℝ)) + 1 / (2 * ((N - h : ℕ) : ℝ))) := by
        rw [hc0]; gcongr with h hh; exact hch h hh
    _ = 1 / 2 + ∑ h ∈ Ico 1 N, (1 / (h : ℝ)) := by
        rw [sum_add_distrib, hrefl, ← sum_add_distrib]
        congr 1; refine sum_congr rfl fun h _ => ?_; ring
    _ ≤ 1 / 2 + ((j + 1 : ℕ) : ℝ) := by linarith
    _ ≤ j + 2 := by push_cast; linarith

end DigitSums
#print axioms DigitSums.hasExp_bit
#print axioms DigitSums.HasExp.mul
#print axioms DigitSums.HasExp.lift
