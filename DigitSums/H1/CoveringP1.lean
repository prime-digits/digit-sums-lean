import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.SpecHeadline
import DigitSums.H1.HeadlineB6
import DigitSums.H1.MiddleBlock
import DigitSums.H1.CoveringSpec

/-!
# Full Proof of Paper 1 v4.2, Theorem `thm:covering` (P1) from `Lit_WeilKloosterman` (`Q11230`)

Proves `Spec_thm_covering_P1` (the Fourier `L^p` spectral envelope reaching level `4/9 - ε`
over all moduli, prime moduli included, for `f ∈ {Λ, μ, λ, 1_P}`) directly from
`Lit_WeilKloosterman` (Weil 1948 / Estermann 1961 / Iwaniec–Kowalski 2004 Cor. 11.12)
via `DigitSums.H1.headlineB6_of_weil` and `DigitSums.H1.MiddleBlock.prog_bound`.

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero circular hypotheses.
-/

set_option linter.style.longLine false
set_option linter.style.openClassical false

open Finset Real Complex
open scoped BigOperators Classical

noncomputable section

namespace DigitSums.H1.Covering

open DigitSums.H1.Spec
open DigitSums.H1.SpecHeadline
open DigitSums.H1.MiddleBlock

/-! ## 1. Positivity & Admissibility of `deltaInt` from `Lit_WeilKloosterman` -/

/-- `deltaInt θ ε σ` is positive, bounded by `(1/2) min(σ/4, ε/2, 1/10)`, and itself admissible
for `thm:interior` at `(θ + ε/2, σ/2)`, proved directly from `Lit_WeilKloosterman`. -/
theorem deltaInt_pos_and_admissible_from_weil (hW : Lit_WeilKloosterman)
    {θ ε σ : ℝ} (hθ1 : 1 / 3 < θ) (hθ2 : θ < 4 / 9)
    (hε1 : 0 < ε) (hε2 : ε < min (4 / 9 - θ) (1 / 10))
    (hσ1 : 0 < σ) (hσ2 : σ < 1 / 2) :
    0 < deltaInt θ ε σ ∧
    deltaInt θ ε σ ≤ (1 / 2) * min (σ / 4) (min (ε / 2) (1 / 10)) ∧
    IsAdmissibleInt θ ε σ (deltaInt θ ε σ) := by
  have hInt : headlineInterior := (DigitSums.H1.headlineB6_of_weil hW).1
  have hε_gap : ε < 4 / 9 - θ := lt_of_lt_of_le hε2 (min_le_left _ _)
  obtain ⟨c₀, hc₀, K₀, hK₀⟩ := hInt (θ + ε / 2) (by linarith) (by linarith) (σ / 2)
    (by linarith) (by linarith)
  set cap : ℝ := min (σ / 4) (min (ε / 2) (1 / 10))
  have hcap_pos : 0 < cap := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  set S : Set ℝ := { c : ℝ | IsAdmissibleInt θ ε σ c }
  have hmono : ∀ {c₁ c₂ : ℝ}, 0 < c₁ → c₁ ≤ c₂ → IsAdmissibleInt θ ε σ c₂ →
      IsAdmissibleInt θ ε σ c₁ := by
    intro c₁ c₂ hc₁ h12 ⟨_, hc₂_le, K, hKpos, hK⟩
    refine ⟨hc₁, le_trans h12 hc₂_le, K, hKpos, ?_⟩
    intro N Q ξ hN hQ hQ' hξ f hf a ha L U hLU
    have hpow : N ^ (1 - c₂) ≤ N ^ (1 - c₁) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    exact (hK N Q ξ hN hQ hQ' hξ f hf a ha L U hLU).trans
      (mul_le_mul_of_nonneg_left hpow hKpos.le)
  have hc1_mem : min c₀ cap ∈ S := by
    refine ⟨lt_min hc₀ hcap_pos, min_le_right _ _, max K₀ 1,
      lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
    intro N Q ξ hN hQ hQ' hξ f hf a ha L U hLU
    have h1 := hK₀ N Q ξ hN hQ hQ' hξ f hf a ha L U hLU
    have hpow : N ^ (1 - c₀) ≤ N ^ (1 - min c₀ cap) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [min_le_left c₀ cap])
    have hKpos : 0 < max K₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    calc SfChoice f N Q ξ a L U
        ≤ K₀ * N ^ (1 - c₀) := h1
      _ ≤ max K₀ 1 * N ^ (1 - c₀) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
      _ ≤ max K₀ 1 * N ^ (1 - min c₀ cap) :=
          mul_le_mul_of_nonneg_left hpow hKpos.le
  have hS_ne : S.Nonempty := ⟨min c₀ cap, hc1_mem⟩
  have hS_bdd : BddAbove S := ⟨cap, fun c hc => hc.2.1⟩
  have hsSup_pos : 0 < sSup S := lt_of_lt_of_le (lt_min hc₀ hcap_pos) (le_csSup hS_bdd hc1_mem)
  have hsSup_le : sSup S ≤ cap := csSup_le hS_ne (fun c hc => hc.2.1)
  have hδ_pos : 0 < deltaInt θ ε σ := by unfold deltaInt; linarith
  have hδ_le : deltaInt θ ε σ ≤ (1 / 2) * cap := by unfold deltaInt; linarith
  have hδ_lt : deltaInt θ ε σ < sSup S := by unfold deltaInt; linarith
  obtain ⟨c₂, hc₂_mem, hδ_lt_c₂⟩ := exists_lt_of_lt_csSup hS_ne hδ_lt
  exact ⟨hδ_pos, hδ_le, hmono hδ_pos hδ_lt_c₂.le hc₂_mem⟩

/-! ## 2. Exact Parseval `L²` Bound & LCM Overlap Bound for `S(h)` -/

/-- Exact Parseval identity on `ℤ / Mℤ`:
`∑_{h < M} ‖∑_{n < M} g(n) e(h n / M)‖² = M ∑_{n < M} ‖g(n)‖²`. -/
theorem parseval_dft_sq (M : ℕ) (hM : 1 ≤ M) (g : ℕ → ℂ) :
    ∑ h ∈ range M, ‖∑ n ∈ range M, g n * e ((h : ℝ) * (n : ℝ) / (M : ℝ))‖ ^ 2 =
      (M : ℝ) * ∑ n ∈ range M, ‖g n‖ ^ 2 := by
  have hMr0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hP := MiddleBlock.parseval_range M hM (fun n => starRingEnd ℂ (g n))
  have hlhs :
      ∑ h ∈ range M, ‖∑ n ∈ range M, g n * e ((h : ℝ) * (n : ℝ) / (M : ℝ))‖ ^ 2 =
      (M : ℝ) ^ 2 * ∑ h ∈ range M, ‖MiddleBlock.ghat M (fun n => starRingEnd ℂ (g n)) h‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    unfold MiddleBlock.ghat
    have hconj :
        starRingEnd ℂ (∑ n ∈ range M, g n * e ((h : ℝ) * (n : ℝ) / (M : ℝ))) =
        ∑ n ∈ range M, starRingEnd ℂ (g n) * e (-((h : ℝ) * (n : ℝ)) / (M : ℝ)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, MiddleBlock.conj_e]
      congr 2; ring
    have hnorm :
        ‖∑ n ∈ range M, g n * e ((h : ℝ) * (n : ℝ) / (M : ℝ))‖ =
        ‖∑ n ∈ range M, starRingEnd ℂ (g n) * e (-((h : ℝ) * (n : ℝ)) / (M : ℝ))‖ := by
      rw [← hconj, Complex.norm_conj]
    rw [hnorm, norm_mul, norm_div, norm_one, Complex.norm_natCast, mul_pow, one_div, inv_pow]
    field_simp [hMr0]
  rw [hlhs, hP]
  have hrhs : ∑ n ∈ range M, ‖starRingEnd ℂ (g n)‖ ^ 2 = ∑ n ∈ range M, ‖g n‖ ^ 2 := by
    refine Finset.sum_congr rfl fun n _ => by rw [Complex.norm_conj]
  rw [hrhs]
  field_simp [hMr0]

/-- Harmonic sum bound `∑_{k=1}^m 1/k ≤ 1 + log m`. -/
private lemma harmonic_le (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (m : ℝ) := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn1 : 1 ≤ n := by omega
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      have hlog : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have h1 : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) =
            -Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
          rw [Real.log_div hn_pos.ne' (by positivity)]; ring
        rw [h1]
        have hle := Real.log_le_sub_one_of_pos (div_pos hn_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ)))
        have hsub : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hn1]

/-- Divisor-LCM double sum bound:
`∑_{1 ≤ q₁, q₂ ≤ Q₀} 1 / lcm(q₁, q₂) ≤ (1 + log Q₀)³`. -/
theorem lcm_harmonic_cube_bound (Q0 : ℕ) (hQ0 : 1 ≤ Q0) :
    ∑ q1 ∈ Finset.Icc 1 Q0, ∑ q2 ∈ Finset.Icc 1 Q0, (1 : ℝ) / ((Nat.lcm q1 q2 : ℕ) : ℝ) ≤
      (1 + Real.log (Q0 : ℝ)) ^ 3 := by
  let S := Finset.Icc 1 Q0
  let T := S ×ˢ (S ×ˢ S)
  let φ : ℕ × ℕ → ℕ × (ℕ × ℕ) := fun p =>
    let d := Nat.gcd p.1 p.2
    (d, (p.1 / d, p.2 / d))
  have hmaps : ∀ p ∈ S ×ˢ S, φ p ∈ T := by
    intro ⟨q1, q2⟩ hp
    simp only [Finset.mem_product, S, Finset.mem_Icc] at hp
    have hd_pos : 1 ≤ Nat.gcd q1 q2 := Nat.gcd_pos_of_pos_left q2 (by omega)
    have hd_le1 : Nat.gcd q1 q2 ≤ q1 := Nat.gcd_le_left q2 (by omega)
    have hm1_pos : 1 ≤ q1 / Nat.gcd q1 q2 :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left q1 q2)) (by omega)
    have hm2_pos : 1 ≤ q2 / Nat.gcd q1 q2 :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right q1 q2)) (by omega)
    have hm1_le : q1 / Nat.gcd q1 q2 ≤ Q0 := (Nat.div_le_self q1 _).trans hp.1.2
    have hm2_le : q2 / Nat.gcd q1 q2 ≤ Q0 := (Nat.div_le_self q2 _).trans hp.2.2
    simp only [T, φ, Finset.mem_product, S, Finset.mem_Icc]
    exact ⟨⟨hd_pos, hd_le1.trans hp.1.2⟩, ⟨⟨hm1_pos, hm1_le⟩, ⟨hm2_pos, hm2_le⟩⟩⟩
  have hinj : Set.InjOn φ ↑(S ×ˢ S) := by
    intro ⟨q1, q2⟩ _ ⟨r1, r2⟩ _ heq
    simp only [φ, Prod.mk.injEq] at heq
    obtain ⟨hd, h1, h2⟩ := heq
    have hq1 : q1 = q1 / Nat.gcd q1 q2 * Nat.gcd q1 q2 :=
      (Nat.div_mul_cancel (Nat.gcd_dvd_left q1 q2)).symm
    have hr1 : r1 = r1 / Nat.gcd r1 r2 * Nat.gcd r1 r2 :=
      (Nat.div_mul_cancel (Nat.gcd_dvd_left r1 r2)).symm
    have hq2 : q2 = q2 / Nat.gcd q1 q2 * Nat.gcd q1 q2 :=
      (Nat.div_mul_cancel (Nat.gcd_dvd_right q1 q2)).symm
    have hr2 : r2 = r2 / Nat.gcd r1 r2 * Nat.gcd r1 r2 :=
      (Nat.div_mul_cancel (Nat.gcd_dvd_right r1 r2)).symm
    ext <;> dsimp
    · rw [hq1, hr1, h1, hd]
    · rw [hq2, hr2, h2, hd]
  have hval : ∀ p ∈ S ×ˢ S,
      (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ) =
      (1 : ℝ) / ((φ p).1 : ℝ) * ((1 : ℝ) / ((φ p).2.1 : ℝ) * ((1 : ℝ) / ((φ p).2.2 : ℝ))) := by
    intro ⟨q1, q2⟩ hp
    simp only [Finset.mem_product, S, Finset.mem_Icc] at hp
    have hd_pos : 0 < Nat.gcd q1 q2 := Nat.gcd_pos_of_pos_left q2 (by omega)
    have hlcm_eq : Nat.lcm q1 q2 = Nat.gcd q1 q2 * (q1 / Nat.gcd q1 q2) * (q2 / Nat.gcd q1 q2) := by
      have hgl := Nat.gcd_mul_lcm q1 q2
      have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left q1 q2)
      have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right q1 q2)
      have hmul : Nat.gcd q1 q2 * Nat.lcm q1 q2 =
          Nat.gcd q1 q2 * (Nat.gcd q1 q2 * (q1 / Nat.gcd q1 q2) * (q2 / Nat.gcd q1 q2)) := by
        calc Nat.gcd q1 q2 * Nat.lcm q1 q2 = q1 * q2 := hgl
          _ = (Nat.gcd q1 q2 * (q1 / Nat.gcd q1 q2)) * (Nat.gcd q1 q2 * (q2 / Nat.gcd q1 q2)) := by
              rw [h1, h2]
          _ = Nat.gcd q1 q2 * (Nat.gcd q1 q2 * (q1 / Nat.gcd q1 q2) * (q2 / Nat.gcd q1 q2)) := by
              ring
      exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
    simp only [φ]
    rw [hlcm_eq]
    push_cast
    ring
  have hsum_le :
      ∑ p ∈ S ×ˢ S, (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ) ≤
      ∑ t ∈ T, (1 : ℝ) / (t.1 : ℝ) * ((1 : ℝ) / (t.2.1 : ℝ) * ((1 : ℝ) / (t.2.2 : ℝ))) := by
    rw [Finset.sum_congr rfl hval]
    have h1 := Finset.sum_image (f := fun t : ℕ × (ℕ × ℕ) =>
        (1 : ℝ) / (t.1 : ℝ) * ((1 : ℝ) / (t.2.1 : ℝ) * ((1 : ℝ) / (t.2.2 : ℝ))))
        (s := S ×ˢ S) (g := φ) (fun x hx y hy h => hinj hx hy h)
    rw [← h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ => by positivity)
  have hT_eq :
      ∑ t ∈ T, (1 : ℝ) / (t.1 : ℝ) * ((1 : ℝ) / (t.2.1 : ℝ) * ((1 : ℝ) / (t.2.2 : ℝ))) =
      (∑ d ∈ S, (1 : ℝ) / (d : ℝ)) ^ 3 := by
    simp only [T, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hH := harmonic_le Q0 hQ0
  have hS_nn : 0 ≤ ∑ d ∈ S, (1 : ℝ) / (d : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  calc ∑ q1 ∈ S, ∑ q2 ∈ S, (1 : ℝ) / ((Nat.lcm q1 q2 : ℕ) : ℝ)
      = ∑ p ∈ S ×ˢ S, (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ) :=
        (Finset.sum_product (f := fun p : ℕ × ℕ => (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ)) S S).symm
    _ ≤ (∑ d ∈ S, (1 : ℝ) / (d : ℝ)) ^ 3 := hT_eq ▸ hsum_le
    _ ≤ (1 + Real.log (Q0 : ℝ)) ^ 3 := pow_le_pow_left₀ hS_nn hH 3

/-- Simultaneous AP count: for `q₁, q₂ ≥ 1`, the number of `n ∈ [1, N]` satisfying
`n ≡ a₁ (mod q₁)` and `n ≡ a₂ (mod q₂)` is at most `N / lcm(q₁, q₂) + 1`. -/
theorem ap_overlap_card_le (N q1 q2 a1 a2 : ℕ) (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2) :
    (((Finset.Icc 1 N).filter (fun n => n ≡ a1 [MOD q1] ∧ n ≡ a2 [MOD q2])).card : ℝ) ≤
      (N : ℝ) / ((Nat.lcm q1 q2 : ℕ) : ℝ) + 1 := by
  set F := (Finset.Icc 1 N).filter (fun n => n ≡ a1 [MOD q1] ∧ n ≡ a2 [MOD q2])
  set L := Nat.lcm q1 q2
  have hLpos : 0 < L := Nat.lcm_pos (by omega) (by omega)
  by_cases hne : F.Nonempty
  · set n0 := F.min' hne
    have hn0_mem : n0 ∈ F := Finset.min'_mem F hne
    have hn0_mod := (Finset.mem_filter.mp hn0_mem).2
    have hsub : F ⊆ (Finset.range (N / L + 1)).image (fun k => n0 + k * L) := by
      intro n hn
      have hn_le_N : n ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
      have hn_ge_n0 : n0 ≤ n := Finset.min'_le F n hn
      have hn_mod := (Finset.mem_filter.mp hn).2
      have hdvd1 : q1 ∣ (n - n0) := by
        have h := (Nat.modEq_iff_dvd' hn_ge_n0).mp (hn0_mod.1.trans hn_mod.1.symm)
        exact h
      have hdvd2 : q2 ∣ (n - n0) := by
        have h := (Nat.modEq_iff_dvd' hn_ge_n0).mp (hn0_mod.2.trans hn_mod.2.symm)
        exact h
      have hdvdL : L ∣ (n - n0) := Nat.lcm_dvd hdvd1 hdvd2
      obtain ⟨k, hk⟩ := hdvdL
      have hk_comm : n - n0 = k * L := by rw [hk, mul_comm]
      have hk_le : k ≤ N / L := (Nat.le_div_iff_mul_le hLpos).mpr (by omega)
      refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
      omega
    have hcard : F.card ≤ N / L + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hdiv : ((N / L : ℕ) : ℝ) ≤ (N : ℝ) / (L : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hLpos)]
      exact_mod_cast Nat.div_mul_le_self N L
    have hcardR : (F.card : ℝ) ≤ ((N / L : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-! ## 3. Hölder `(p, p')` + `L^{p'}` Interpolation Lemma -/

/-- For `p ∈ [1, 2)`, nonneg `u, v : ℕ → ℝ`, and `∀ h ∈ S, v h ≤ M_inf`:
`∑_{h ∈ S} u(h) v(h) ≤ (∑_{h ∈ S} u(h)^p)^{1/p} · M_inf^{(2-p)/p} · (∑_{h ∈ S} v(h)^2)^{(p-1)/p}`. -/
theorem holder_Lp_interp_bound (S : Finset ℕ) (u v : ℕ → ℝ) (p M_inf : ℝ)
    (hp1 : 1 ≤ p) (hp2 : p < 2) (hu : ∀ h ∈ S, 0 ≤ u h) (hv : ∀ h ∈ S, 0 ≤ v h)
    (hM0 : 0 ≤ M_inf) (hvM : ∀ h ∈ S, v h ≤ M_inf) :
    ∑ h ∈ S, u h * v h ≤
      (∑ h ∈ S, u h ^ p) ^ (1 / p) * M_inf ^ ((2 - p) / p) *
        (∑ h ∈ S, v h ^ 2) ^ ((p - 1) / p) := by
  rcases eq_or_lt_of_le hp1 with rfl | hp_gt1
  · simp only [one_div_one, Real.rpow_one, sub_self, zero_div, Real.rpow_zero, mul_one,
      show (2 - 1 : ℝ) / 1 = 1 by norm_num]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hvM h hh) (hu h hh)
  · set q := p / (p - 1)
    have hp0 : 0 < p := by linarith
    have hp1_pos : 0 < p - 1 := by linarith
    have hq_gt2 : 2 < q := by
      simp only [q]; rw [lt_div_iff₀ hp1_pos]; linarith
    have hq0 : 0 < q := by linarith
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp_gt1, ?_⟩
      simp only [q]; field_simp [hp0.ne', hp1_pos.ne']; ring
    have hHold := Real.inner_le_Lp_mul_Lq S u v hpq
    have hu_abs : ∑ h ∈ S, |u h| ^ p = ∑ h ∈ S, u h ^ p :=
      Finset.sum_congr rfl fun h hh => by rw [abs_of_nonneg (hu h hh)]
    have hv_abs : ∑ h ∈ S, |v h| ^ q = ∑ h ∈ S, v h ^ q :=
      Finset.sum_congr rfl fun h hh => by rw [abs_of_nonneg (hv h hh)]
    rw [hu_abs, hv_abs] at hHold
    have hv_interp :
        ∑ h ∈ S, v h ^ q ≤ M_inf ^ (q - 2) * ∑ h ∈ S, v h ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun h hh => ?_
      rcases eq_or_lt_of_le (hv h hh) with hv0 | hvpos
      · rw [← hv0, Real.zero_rpow hq0.ne', zero_pow (by norm_num), mul_zero]
      · have hsplit : v h ^ q = v h ^ (q - 2) * v h ^ 2 := by
          rw [← Real.rpow_natCast (v h) 2, ← Real.rpow_add hvpos]
          congr 1; push_cast; ring
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (hv h hh) (hvM h hh) (by linarith)) (sq_nonneg _)
    have hvq_nn : 0 ≤ ∑ h ∈ S, v h ^ q :=
      Finset.sum_nonneg fun h hh => Real.rpow_nonneg (hv h hh) q
    have hv2_nn : 0 ≤ ∑ h ∈ S, v h ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hv_rpow :
        (∑ h ∈ S, v h ^ q) ^ (1 / q) ≤
          M_inf ^ ((2 - p) / p) * (∑ h ∈ S, v h ^ 2) ^ ((p - 1) / p) := by
      calc (∑ h ∈ S, v h ^ q) ^ (1 / q)
          ≤ (M_inf ^ (q - 2) * ∑ h ∈ S, v h ^ 2) ^ (1 / q) :=
            Real.rpow_le_rpow hvq_nn hv_interp (by positivity)
        _ = (M_inf ^ (q - 2)) ^ (1 / q) * (∑ h ∈ S, v h ^ 2) ^ (1 / q) :=
            Real.mul_rpow (Real.rpow_nonneg hM0 _) hv2_nn
        _ = M_inf ^ ((q - 2) * (1 / q)) * (∑ h ∈ S, v h ^ 2) ^ (1 / q) := by
            rw [← Real.rpow_mul hM0]
        _ = M_inf ^ ((2 - p) / p) * (∑ h ∈ S, v h ^ 2) ^ ((p - 1) / p) := by
            have he1 : (q - 2) * (1 / q) = (2 - p) / p := by
              simp only [q]; field_simp [hp0.ne', hp1_pos.ne']; ring
            have he2 : 1 / q = (p - 1) / p := by
              simp only [q]; field_simp [hp0.ne', hp1_pos.ne']
            rw [he1, he2]
    have hup_nn : 0 ≤ (∑ h ∈ S, u h ^ p) ^ (1 / p) :=
      Real.rpow_nonneg (Finset.sum_nonneg fun h hh => Real.rpow_nonneg (hu h hh) p) _
    calc ∑ h ∈ S, u h * v h
        ≤ (∑ h ∈ S, u h ^ p) ^ (1 / p) * (∑ h ∈ S, v h ^ q) ^ (1 / q) := hHold
      _ ≤ (∑ h ∈ S, u h ^ p) ^ (1 / p) *
            (M_inf ^ ((2 - p) / p) * (∑ h ∈ S, v h ^ 2) ^ ((p - 1) / p)) :=
          mul_le_mul_of_nonneg_left hv_rpow hup_nn
      _ = (∑ h ∈ S, u h ^ p) ^ (1 / p) * M_inf ^ ((2 - p) / p) *
            (∑ h ∈ S, v h ^ 2) ^ ((p - 1) / p) := by ring

/-! ## 4. Helpers for `prog_bound` Extension to `primeInd` and `maxAPMod` Choice -/

private lemma norm_f_le_all4 (f : ℕ → ℂ)
    (hf : f ∈ ({vonMangoldtC, moebiusC, liouville, primeInd} : Set (ℕ → ℂ)))
    (N n : ℕ) (hN : 2 ≤ N) (hn : n ≤ N) :
    ‖f n‖ ≤ 1 + Real.log (N : ℝ) := by
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  by_cases hn0 : n = 0
  · subst hn0
    rcases hf with rfl | rfl | rfl | rfl
    · simp [vonMangoldtC]; linarith
    · simp [moebiusC]; linarith
    · simp [liouville]; linarith
    · simp [primeInd, Nat.not_prime_zero]; linarith
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    rcases hf with rfl | rfl | rfl | rfl
    · exact MiddleBlock.norm_f_le vonMangoldtC (by simp) N n hn1 hn
    · exact MiddleBlock.norm_f_le moebiusC (by simp) N n hn1 hn
    · exact MiddleBlock.norm_f_le liouville (by simp) N n hn1 hn
    · unfold primeInd; split_ifs <;> simp <;> linarith

private lemma abel_dec_Icc (w : ℕ → ℝ) (z : ℕ → ℂ) (t1 t2 : ℕ) (h12 : t1 ≤ t2)
    (hw0 : ∀ t, 0 ≤ w t) (hwdec : ∀ s t, t1 ≤ s → s ≤ t → w t ≤ w s)
    (M : ℝ) (hM : ∀ k ∈ Finset.Icc t1 t2, ‖∑ t ∈ Finset.Icc t1 k, z t‖ ≤ M) :
    ‖∑ t ∈ Finset.Icc t1 t2, (w t : ℂ) * z t‖ ≤ 2 * w t1 * M := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM t1 (Finset.left_mem_Icc.mpr h12))
  let S : ℕ → ℂ := fun k => ∑ t ∈ Finset.Icc t1 k, z t
  have hpart : ∀ n, t1 ≤ n → ∑ t ∈ Finset.Icc t1 n, (w t : ℂ) * z t =
      (w n : ℂ) * S n + ∑ k ∈ Finset.Ico t1 n, ((w k - w (k + 1) : ℝ) : ℂ) * S k := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp [S]
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm), ih, Finset.sum_Ico_succ_top hm]
      have hSm : S (m + 1) = S m + z (m + 1) := by
        simp only [S, Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm)]
      rw [hSm]; push_cast; ring
  have htel : ∀ n, t1 ≤ n → ∑ k ∈ Finset.Ico t1 n, (w k - w (k + 1)) = w t1 - w n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring
  rw [hpart t2 h12]
  have h1 : ‖(w t2 : ℂ) * S t2‖ ≤ w t2 * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 t2)]
    exact mul_le_mul_of_nonneg_left (hM t2 (Finset.right_mem_Icc.mpr h12)) (hw0 t2)
  have h2 : ‖∑ k ∈ Finset.Ico t1 t2, ((w k - w (k + 1) : ℝ) : ℂ) * S k‖ ≤ (w t1 - w t2) * M := by
    calc ‖∑ k ∈ Finset.Ico t1 t2, ((w k - w (k + 1) : ℝ) : ℂ) * S k‖
        ≤ ∑ k ∈ Finset.Ico t1 t2, ‖((w k - w (k + 1) : ℝ) : ℂ) * S k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico t1 t2, (w k - w (k + 1)) * M := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : t1 ≤ k := (Finset.mem_Ico.mp hk).1
          have hk2 : k ≤ t2 := (Finset.mem_Ico.mp hk).2.le
          have hdiff : 0 ≤ w k - w (k + 1) := sub_nonneg.mpr (hwdec k (k + 1) hk1 (Nat.le_succ k))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff]
          exact mul_le_mul_of_nonneg_left (hM k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)) hdiff
      _ = (∑ k ∈ Finset.Ico t1 t2, (w k - w (k + 1))) * M := (Finset.sum_mul _ _ _).symm
      _ = (w t1 - w t2) * M := by rw [htel t2 h12]
  calc ‖(w t2 : ℂ) * S t2 + ∑ k ∈ Finset.Ico t1 t2, ((w k - w (k + 1) : ℝ) : ℂ) * S k‖
      ≤ ‖(w t2 : ℂ) * S t2‖ + ‖∑ k ∈ Finset.Ico t1 t2, ((w k - w (k + 1) : ℝ) : ℂ) * S k‖ :=
        norm_add_le _ _
    _ ≤ w t2 * M + (w t1 - w t2) * M := add_le_add h1 h2
    _ = w t1 * M := by ring
    _ ≤ 2 * w t1 * M := by linarith [mul_nonneg (hw0 t1) hM0]

private lemma prime_defect_bound (n : ℕ) (hn : 2 ≤ n) :
    ‖primeInd n - ((Real.log n)⁻¹ : ℂ) * vonMangoldtC n‖ ≤
      if IsPrimePow n ∧ ¬ n.Prime then 1 else 0 := by
  by_cases hp : n.Prime
  · have hlog : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    simp only [primeInd, vonMangoldtC, hp, ↓reduceIte, ArithmeticFunction.vonMangoldt_apply_prime hp,
      not_true_eq_false, and_false]
    have hmul : ((Real.log (n : ℝ))⁻¹ : ℂ) * ((Real.log (n : ℝ) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hlog, Complex.ofReal_one]
    rw [hmul, sub_self, norm_zero]
  · simp only [primeInd, hp, ↓reduceIte, zero_sub, norm_neg, not_false_eq_true, and_true]
    by_cases hpp : IsPrimePow n
    · simp only [hpp, ↓reduceIte, vonMangoldtC, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs]
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hvm_nonneg : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have hvm_le : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
      rw [abs_of_pos hlog_pos, abs_of_nonneg hvm_nonneg]
      calc (Real.log (n : ℝ))⁻¹ * ArithmeticFunction.vonMangoldt n
          ≤ (Real.log (n : ℝ))⁻¹ * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_left hvm_le (inv_nonneg.mpr hlog_pos.le)
        _ = 1 := inv_mul_cancel₀ hlog_pos.ne'
    · simp [hpp, vonMangoldtC, ArithmeticFunction.vonMangoldt_apply]

private lemma card_prime_powers_le (M : ℕ) (hM : 2 ≤ M) :
    (((Finset.Icc 2 M).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card : ℝ) ≤
      Real.sqrt (M : ℝ) * (Real.log (M : ℝ) / Real.log 2 + 1) := by
  let K := Nat.log 2 M
  let S := (Finset.Icc 2 (Nat.sqrt M)) ×ˢ (Finset.Icc 2 (K + 1))
  have hsub : ((Finset.Icc 2 M).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)) ⊆
      S.image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn2, hnM⟩, hpp, hnp⟩ := hn
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hk1, rfl⟩ := hpp
    have hk2 : 2 ≤ k := by
      rcases eq_or_ne k 1 with rfl | hk_ne
      · simp at hnp; exact absurd hp hnp
      · omega
    have hp2 : 2 ≤ p := hp.two_le
    have hp_sq : p ^ 2 ≤ M := le_trans (Nat.pow_le_pow_right hp.pos hk2) hnM
    have hp_sqrt : p ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by simpa [sq] using hp_sq)
    have hk_le : k ≤ K :=
      Nat.le_log_of_pow_le (by norm_num) (le_trans (Nat.pow_le_pow_left hp2 k) hnM)
    exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp2, hp_sqrt⟩, Finset.mem_Icc.mpr ⟨hk2, by omega⟩⟩, rfl⟩
  have hcard_le : ((Finset.Icc 2 M).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card ≤ S.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hScard : (S.card : ℝ) ≤ Real.sqrt (M : ℝ) * (Real.log (M : ℝ) / Real.log 2 + 1) := by
    simp only [S, Finset.card_product, Nat.card_Icc, Nat.cast_mul]
    have h1 : ((Nat.sqrt M + 1 - 2 : ℕ) : ℝ) ≤ Real.sqrt (M : ℝ) := by
      have hle : Nat.sqrt M + 1 - 2 ≤ Nat.sqrt M := by omega
      calc ((Nat.sqrt M + 1 - 2 : ℕ) : ℝ) ≤ (Nat.sqrt M : ℝ) := by exact_mod_cast hle
        _ ≤ Real.sqrt (M : ℝ) := by
            rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
            exact_mod_cast Nat.sqrt_le M
    have h2 : ((K + 1 + 1 - 2 : ℕ) : ℝ) ≤ Real.log (M : ℝ) / Real.log 2 + 1 := by
      have hK_eq : K + 1 + 1 - 2 = K := by omega
      rw [hK_eq]
      have h2K : (2 : ℝ) ^ K ≤ (M : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      have hlog : (K : ℝ) * Real.log 2 ≤ Real.log (M : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) h2K
      have : (K : ℝ) ≤ Real.log (M : ℝ) / Real.log 2 := (le_div_iff₀ hlog2).mpr hlog
      linarith
    exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  exact le_trans (by exact_mod_cast hcard_le) hScard

/-- Extension of `MiddleBlock.prog_bound` to all four `f ∈ {Λ, μ, λ, 1_P}` via unconditional
Abel summation from `vonMangoldtC` to `primeInd`. -/
lemma prog_bound_all4 (θ θ' σ' c K : ℝ) (hIB : IntBound θ' σ' c K) (hc1 : c ≤ 1) (hK : 0 ≤ K)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθ'0 : 0 ≤ θ')
    (N : ℕ) (hN2 : 2 ≤ N) (X0 : ℝ) (hX0 : 2 ≤ X0) (hX0N : X0 ≤ N) (hθ : (N : ℝ) ^ θ ≤ X0 ^ θ')
    (ξ : ℝ) (hξ : ∀ M : ℝ, X0 ≤ M → M ≤ N → heightAtLeast M ξ (M ^ σ'))
    (f : ℕ → ℂ) (hf : f ∈ ({vonMangoldtC, moebiusC, liouville, primeInd} : Set (ℕ → ℂ)))
    (a : ℕ → ℕ) (ha : ∀ q, Nat.Coprime (a q) q) (y : ℕ → ℕ) (hy : ∀ q, y q ≤ N) :
    ∑ q ∈ Icc 1 ⌊(N : ℝ) ^ θ⌋₊, ‖progSum f ξ y a q‖
      ≤ 6 * ((1 + Real.log N) * (2 * X0 * (1 + Real.log N) + (N : ℝ) ^ θ)
        + (Real.log N / Real.log 2) *
            ((2 + Real.log N / Real.log 2) * (K * (N : ℝ) ^ (1 - c))))
        + (N : ℝ) ^ θ * (Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / Real.log 2 + 1)) := by
  set B := (1 + Real.log N) * (2 * X0 * (1 + Real.log N) + (N : ℝ) ^ θ) +
    (Real.log N / Real.log 2) * ((2 + Real.log N / Real.log 2) * (K * (N : ℝ) ^ (1 - c)))
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hB0 : 0 ≤ B := by
    have : 0 ≤ (N : ℝ) ^ (1 - c) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have : 0 ≤ (N : ℝ) ^ θ := Real.rpow_nonneg (Nat.cast_nonneg N) _
    positivity
  rcases hf with rfl | rfl | rfl | rfl
  · have h := MiddleBlock.prog_bound θ θ' σ' c K hIB hc1 hK hθ0 hθ1 hθ'0 N X0 hX0 hX0N hθ ξ hξ
      vonMangoldtC (by simp) a ha y hy
    have hnn : 0 ≤ (N : ℝ) ^ θ * (Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / Real.log 2 + 1)) := by
      positivity
    linarith
  · have h := MiddleBlock.prog_bound θ θ' σ' c K hIB hc1 hK hθ0 hθ1 hθ'0 N X0 hX0 hX0N hθ ξ hξ
      moebiusC (by simp) a ha y hy
    have hnn : 0 ≤ (N : ℝ) ^ θ * (Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / Real.log 2 + 1)) := by
      positivity
    linarith
  · have h := MiddleBlock.prog_bound θ θ' σ' c K hIB hc1 hK hθ0 hθ1 hθ'0 N X0 hX0 hX0N hθ ξ hξ
      liouville (by simp) a ha y hy
    have hnn : 0 ≤ (N : ℝ) ^ θ * (Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / Real.log 2 + 1)) := by
      positivity
    linarith
  · -- f = primeInd: transfer from vonMangoldtC via Abel summation on Icc 2 (y q)
    let w : ℕ → ℝ := fun n => (Real.log n)⁻¹
    have hw0 : ∀ t, 0 ≤ w t := fun t => inv_nonneg.mpr (Real.log_natCast_nonneg t)
    have hwdec : ∀ s t, 2 ≤ s → s ≤ t → w t ≤ w s := fun s t hs hst =>
      inv_anti₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < s)))
        (Real.log_le_log (by positivity) (by exact_mod_cast hst))
    let z : ℕ → ℕ → ℂ := fun q n =>
      if n ≡ a q [MOD q] then vonMangoldtC n * e (ξ * n) else 0
    have hex : ∀ q, ∃ k : ℕ, k ≤ y q ∧
        (2 ≤ y q → ∀ k' ∈ Finset.Icc 2 (y q),
          ‖∑ t ∈ Finset.Icc 2 k', z q t‖ ≤ ‖∑ t ∈ Finset.Icc 2 k, z q t‖) := by
      intro q
      by_cases h2 : 2 ≤ y q
      · obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.Icc 2 (y q))
          (fun k => ‖∑ t ∈ Finset.Icc 2 k, z q t‖) (Finset.nonempty_Icc.mpr h2)
        exact ⟨k, (Finset.mem_Icc.mp hk).2, fun _ => hmax⟩
      · exact ⟨0, Nat.zero_le _, fun h => absurd h h2⟩
    choose k hk_le hk_max using hex
    have hkN : ∀ q, k q ≤ N := fun q => (hk_le q).trans (hy q)
    have hlog2_inv : 2 * w 2 ≤ 3 := by
      simp only [w]
      have h1 : (2 / 3 : ℝ) ≤ Real.log (2 : ℝ) := by
        have := Real.log_two_gt_d9; linarith
      have : (Real.log (2 : ℝ))⁻¹ ≤ 3 / 2 := by
        rw [inv_le_comm₀ hlog2 (by norm_num)]; linarith
      push_cast; linarith
    have hper_q : ∀ q ∈ Icc 1 ⌊(N : ℝ) ^ θ⌋₊,
        ‖progSum primeInd ξ y a q‖ ≤
          3 * ‖progSum vonMangoldtC ξ k a q‖ +
            Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / Real.log 2 + 1) := by
      intro q _
      unfold progSum
      by_cases hy2 : 2 ≤ y q
      · have hsplit1 : Finset.Icc 1 (y q) = insert 1 (Finset.Icc 2 (y q)) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit1, Finset.sum_insert (by simp)]
        have hp1 : primeInd 1 = 0 := by simp [primeInd, Nat.not_prime_one]
        simp only [hp1, zero_mul, ite_self, zero_add]
        have hdecomp :
            (∑ n ∈ Finset.Icc 2 (y q),
              if n ≡ a q [MOD q] then primeInd n * e (ξ * n) else 0) =
            (∑ n ∈ Finset.Icc 2 (y q), (w n : ℂ) * z q n) +
            (∑ n ∈ Finset.Icc 2 (y q),
              if n ≡ a q [MOD q] then
                (primeInd n - (w n : ℂ) * vonMangoldtC n) * e (ξ * n)
              else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [z]; split_ifs <;> ring
        rw [hdecomp]
        have habel := abel_dec_Icc w (z q) 2 (y q) hy2 hw0 hwdec
          ‖∑ t ∈ Finset.Icc 2 (k q), z q t‖ (hk_max q hy2)
        have hSk_eq : ∑ t ∈ Finset.Icc 2 (k q), z q t =
            ∑ n ∈ Finset.Icc 1 (k q), if n ≡ a q [MOD q] then vonMangoldtC n * e (ξ * n) else 0 := by
          rcases Nat.eq_zero_or_pos (k q) with hk0 | hkpos
          · simp [hk0]
          · have hsp : Finset.Icc 1 (k q) = insert 1 (Finset.Icc 2 (k q)) := by
              ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsp, Finset.sum_insert (by simp)]
            have hv1 : vonMangoldtC 1 = 0 := by simp [vonMangoldtC]
            simp [hv1, z]
        rw [hSk_eq] at habel
        have herr :
            ‖∑ n ∈ Finset.Icc 2 (y q),
              if n ≡ a q [MOD q] then
                (primeInd n - (w n : ℂ) * vonMangoldtC n) * e (ξ * n)
              else 0‖ ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / Real.log 2 + 1) := by
          calc _ ≤ ∑ n ∈ Finset.Icc 2 (y q),
                ‖if n ≡ a q [MOD q] then
                  (primeInd n - (w n : ℂ) * vonMangoldtC n) * e (ξ * n)
                else 0‖ := norm_sum_le _ _
            _ ≤ ∑ n ∈ Finset.Icc 2 (y q), (if IsPrimePow n ∧ ¬ n.Prime then (1 : ℝ) else 0) := by
                refine Finset.sum_le_sum fun n hn => ?_
                have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
                by_cases hmod : n ≡ a q [MOD q]
                · rw [if_pos hmod, norm_mul, MiddleBlock.norm_e', mul_one]
                  simpa [w] using prime_defect_bound n hn2
                · rw [if_neg hmod, norm_zero]; split_ifs <;> norm_num
            _ ≤ ∑ n ∈ Finset.Icc 2 N, (if IsPrimePow n ∧ ¬ n.Prime then (1 : ℝ) else 0) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; exact ⟨hn.1, hn.2.trans (hy q)⟩
                · intro _ _ _; split_ifs <;> norm_num
            _ = (((Finset.Icc 2 N).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card : ℝ) := by
                rw [Finset.sum_boole]
            _ ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / Real.log 2 + 1) := card_prime_powers_le N hN2
        have h1 : 2 * w 2 * ‖∑ n ∈ Finset.Icc 1 (k q),
            if n ≡ a q [MOD q] then vonMangoldtC n * e (ξ * n) else 0‖ ≤
            3 * ‖∑ n ∈ Finset.Icc 1 (k q),
            if n ≡ a q [MOD q] then vonMangoldtC n * e (ξ * n) else 0‖ :=
          mul_le_mul_of_nonneg_right hlog2_inv (norm_nonneg _)
        exact (norm_add_le _ _).trans (add_le_add (habel.trans h1) herr)
      · have hzero : ∑ n ∈ Finset.Icc 1 (y q),
            (if n ≡ a q [MOD q] then primeInd n * e (ξ * n) else 0) = 0 := by
          refine Finset.sum_eq_zero fun n hn => ?_
          have hn1 : n = 1 := by
            have := Finset.mem_Icc.mp hn; omega
          subst hn1; simp [primeInd, Nat.not_prime_one]
        rw [hzero, norm_zero]
        positivity
    have hVM := MiddleBlock.prog_bound θ θ' σ' c K hIB hc1 hK hθ0 hθ1 hθ'0 N X0 hX0 hX0N hθ ξ hξ
      vonMangoldtC (by simp) a ha k hkN
    have hcard_Q : ((Icc 1 ⌊(N : ℝ) ^ θ⌋₊).card : ℝ) ≤ (N : ℝ) ^ θ := by
      rw [Nat.card_Icc]
      have hle : ⌊(N : ℝ) ^ θ⌋₊ + 1 - 1 = ⌊(N : ℝ) ^ θ⌋₊ := by omega
      rw [hle]
      exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    calc ∑ q ∈ Icc 1 ⌊(N : ℝ) ^ θ⌋₊, ‖progSum primeInd ξ y a q‖
        ≤ ∑ q ∈ Icc 1 ⌊(N : ℝ) ^ θ⌋₊,
            (3 * ‖progSum vonMangoldtC ξ k a q‖ +
              Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / Real.log 2 + 1)) :=
          Finset.sum_le_sum hper_q
      _ = 3 * (∑ q ∈ Icc 1 ⌊(N : ℝ) ^ θ⌋₊, ‖progSum vonMangoldtC ξ k a q‖) +
            ((Icc 1 ⌊(N : ℝ) ^ θ⌋₊).card : ℝ) *
              (Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / Real.log 2 + 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * B + (N : ℝ) ^ θ * (Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / Real.log 2 + 1)) := by
          apply add_le_add
          · linarith
          · exact mul_le_mul_of_nonneg_right hcard_Q (by positivity)
      _ ≤ 6 * B + (N : ℝ) ^ θ * (Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / Real.log 2 + 1)) := by
          linarith

private lemma fold_max_nonneg_attained {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (g : α → ℝ) (hg : ∀ x ∈ s, 0 ≤ g x) :
    ∃ x ∈ s, s.fold max 0 g = g x := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨x, hxt, hfold⟩ := ih ht (fun y hy => hg y (Finset.mem_insert_of_mem hy))
      rw [Finset.fold_insert ha, hfold]
      by_cases hle : g x ≤ g a
      · exact ⟨a, Finset.mem_insert_self a t, max_eq_left hle⟩
      · exact ⟨x, Finset.mem_insert_of_mem hxt, max_eq_right (le_of_not_ge hle)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      refine ⟨a, Finset.mem_singleton_self a, ?_⟩
      simp [max_eq_left (hg a (Finset.mem_singleton_self a))]

private lemma maxAPMod_eq_choice (N : ℕ) (hN : 1 ≤ N) (term : ℕ → ℕ → ℕ → ℂ) :
    ∃ (y a : ℕ → ℕ), (∀ q, y q ≤ N) ∧ (∀ q, Nat.Coprime (a q) q) ∧
      ∀ q, 1 ≤ q → maxAPMod N q term = ‖term (y q) q (a q)‖ := by
  have hex : ∀ q : ℕ, ∃ y a : ℕ, y ≤ N ∧ Nat.Coprime a q ∧
      (1 ≤ q → maxAPMod N q term = ‖term y q a‖) := by
    intro q
    by_cases hq : 1 ≤ q
    · have hIcc : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hN⟩⟩
      have hCop1 : ((Finset.range q).filter (fun a => Nat.Coprime a q)).Nonempty := by
        refine ⟨1 % q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt 1 (by omega)), ?_⟩⟩
        by_cases hq1 : q = 1
        · subst hq1; simp
        · rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.coprime_one_left q
      have hinner_nn : ∀ y ∈ Finset.Icc 1 N,
          0 ≤ ((Finset.range q).filter (fun a => Nat.Coprime a q)).fold max 0
            (fun a => ‖term y q a‖) := by
        intro y _
        obtain ⟨a₀, ha₀, hfa₀⟩ := fold_max_nonneg_attained _ hCop1 (fun a => ‖term y q a‖)
          (fun _ _ => norm_nonneg _)
        rw [hfa₀]; exact norm_nonneg _
      obtain ⟨y₀, hy₀, hfold_y⟩ := fold_max_nonneg_attained _ hIcc _ hinner_nn
      obtain ⟨a₀, ha₀, hfold_a⟩ := fold_max_nonneg_attained _ hCop1 (fun a => ‖term y₀ q a‖)
        (fun _ _ => norm_nonneg _)
      refine ⟨y₀, a₀, (Finset.mem_Icc.mp hy₀).2, (Finset.mem_filter.mp ha₀).2, fun _ => ?_⟩
      unfold maxAPMod
      rw [hfold_y, hfold_a]
    · exact ⟨0, 1, Nat.zero_le N, Nat.coprime_one_left q, fun h => absurd h hq⟩
  choose y a hy ha hatt using hex
  exact ⟨y, a, hy, ha, hatt⟩

private lemma dftOn_eq_coef (M : ℕ) (F : ℕ → ℂ) (h : ℕ) :
    dftOn M F h = MiddleBlock.coef M F h := by
  unfold dftOn MiddleBlock.coef
  rw [one_div]

private lemma height_scale_high (Ntilde : ℕ) (N M σ η0 : ℝ) (b : ℕ) (h : ℕ)
    (hN : 2 ≤ N) (hM_lo : N ^ (1 - η0) ≤ M) (hM_hi : M ≤ N)
    (hNt_ge_N : N ≤ (Ntilde : ℝ))
    (hNt_hi : (Ntilde : ℝ) ≤ (b : ℝ) * N) (hNt_pos : 0 < (Ntilde : ℝ))
    (hb_le : (b : ℝ) ≤ N ^ (σ / 4)) (hη0_le : η0 ≤ σ / 4) (hσ0 : 0 < σ)
    (hh : heightAtLeast (Ntilde : ℝ) ((h : ℝ) / (Ntilde : ℝ)) (N ^ σ)) :
    heightAtLeast M ((h : ℝ) / (Ntilde : ℝ)) (M ^ (σ / 2)) := by
  intro j hj
  have hNpos : 0 < N := by linarith
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hM_lo
  have hMNt : M ≤ (Ntilde : ℝ) := hM_hi.trans hNt_ge_N
  have hratio_le1 : M / (Ntilde : ℝ) ≤ 1 := (div_le_one hNt_pos).mpr hMNt
  have hratio_nn : 0 ≤ M / (Ntilde : ℝ) := div_nonneg hMpos.le hNt_pos.le
  have h1 := hh j hj
  have h2 : (M / (Ntilde : ℝ)) * N ^ σ ≤ (j : ℝ) + M * dnint ((j : ℝ) * ((h : ℝ) / (Ntilde : ℝ))) := by
    calc (M / (Ntilde : ℝ)) * N ^ σ
        ≤ (M / (Ntilde : ℝ)) * ((j : ℝ) + (Ntilde : ℝ) * dnint ((j : ℝ) * ((h : ℝ) / (Ntilde : ℝ)))) :=
          mul_le_mul_of_nonneg_left h1 hratio_nn
      _ = (M / (Ntilde : ℝ)) * (j : ℝ) + M * dnint ((j : ℝ) * ((h : ℝ) / (Ntilde : ℝ))) := by
          field_simp [hNt_pos.ne']
      _ ≤ 1 * (j : ℝ) + M * dnint ((j : ℝ) * ((h : ℝ) / (Ntilde : ℝ))) := by
          have : (M / (Ntilde : ℝ)) * (j : ℝ) ≤ 1 * (j : ℝ) :=
            mul_le_mul_of_nonneg_right hratio_le1 (Nat.cast_nonneg j)
          linarith
      _ = (j : ℝ) + M * dnint ((j : ℝ) * ((h : ℝ) / (Ntilde : ℝ))) := by rw [one_mul]
  have h3 : M ^ (σ / 2) ≤ (M / (Ntilde : ℝ)) * N ^ σ := by
    have hM_le_N : M ^ (σ / 2) ≤ N ^ (σ / 2) :=
      Real.rpow_le_rpow hMpos.le hM_hi (by linarith)
    have hN_step : N ^ (σ / 2) ≤ (M / (Ntilde : ℝ)) * N ^ σ := by
      have hb_pos : 0 < (b : ℝ) := by
        have hNt_pos' : 0 < (Ntilde : ℝ) := hNt_pos
        nlinarith
      have hdiv_ge : N ^ (1 - η0) / ((b : ℝ) * N) ≤ M / (Ntilde : ℝ) := by
        calc N ^ (1 - η0) / ((b : ℝ) * N)
            ≤ N ^ (1 - η0) / (Ntilde : ℝ) :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg hNpos.le _) hNt_pos hNt_hi
          _ ≤ M / (Ntilde : ℝ) := div_le_div_of_nonneg_right hM_lo hNt_pos.le
      have hmul_ge : (N ^ (1 - η0) / ((b : ℝ) * N)) * N ^ σ ≤ (M / (Ntilde : ℝ)) * N ^ σ :=
        mul_le_mul_of_nonneg_right hdiv_ge (Real.rpow_nonneg hNpos.le _)
      have hLHS : N ^ (σ / 2) ≤ (N ^ (1 - η0) / ((b : ℝ) * N)) * N ^ σ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hb_pos hNpos)]
        calc N ^ (σ / 2) * ((b : ℝ) * N)
            ≤ N ^ (σ / 2) * (N ^ (σ / 4) * N) := by
              apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hNpos.le _)
              exact mul_le_mul_of_nonneg_right hb_le hNpos.le
          _ = N ^ (σ / 2 + σ / 4 + 1) := by
              rw [← mul_assoc, ← Real.rpow_add hNpos, ← Real.rpow_add_one hNpos.ne']
          _ ≤ N ^ (1 - η0 + σ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = N ^ (1 - η0) * N ^ σ := Real.rpow_add hNpos _ _
      exact hLHS.trans hmul_ge
    exact hM_le_N.trans hN_step
  exact h3.trans h2

private lemma one_add_log_le_rpow {x α : ℝ} (hx : 1 ≤ x) (hα : 0 < α) :
    1 + Real.log x ≤ (1 + 1 / α) * x ^ α := by
  have hxpos : 0 < x := by linarith
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos α)
  rw [Real.log_rpow hxpos] at h1
  have hlog : Real.log x ≤ (1 / α) * x ^ α := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hα]; linarith
  have hx1 : 1 ≤ x ^ α := Real.one_le_rpow hx hα.le
  nlinarith

/-! ## 5. Main Theorem: Full Proof of `thm:covering` (P1) from `Lit_WeilKloosterman` -/

set_option maxHeartbeats 1200000 in
-- long self-contained Parseval + Holder + interior assembly proof
/-- **Paper 1 v4.2, Theorem `thm:covering` (P1)** proved in full directly from
`Lit_WeilKloosterman` (Weil 1948 / Estermann 1961 / Iwaniec–Kowalski 2004 Cor. 11.12). -/
theorem thm_covering_P1_from_weil (hW : Lit_WeilKloosterman) : Spec_thm_covering_P1 := by
  intro b hb θ ε σ hθ1 hθ2 hε1 hε2 hσ1 hσ2
  obtain ⟨hδ₀_pos, hδ₀_le, hδ₀_adm⟩ :=
    deltaInt_pos_and_admissible_from_weil hW hθ1 hθ2 hε1 hε2 hσ1 hσ2
  refine ⟨hδ₀_pos, ?_⟩
  set δ₀ := deltaInt θ ε σ
  obtain ⟨_, _, K_int, hK_int_pos, hK_int⟩ := hδ₀_adm
  have hIB : IntBound (θ + ε / 2) (σ / 2) δ₀ K_int := by
    intro N Q ξ hN hQ hQ' hξ f hf a ha L U hLU
    exact hK_int N Q ξ hN hQ hQ' hξ f hf a ha L U hLU
  intro c₀ C₀ hc₀ hC₀ p γ hp1 hp2 hγ0 hγ_lt Cη hCη
  have hδ₀_le_σ4 : δ₀ ≤ σ / 4 := le_trans hδ₀_le (by linarith [min_le_left (σ / 4) (min (ε / 2) (1 / 10))])
  have hδ₀_le_ε2 : δ₀ ≤ ε / 2 := le_trans hδ₀_le (by
    have h1 := min_le_right (σ / 4) (min (ε / 2) (1 / 10))
    have h2 := min_le_left (ε / 2) (1 / 10)
    linarith)
  have hδ₀_le_20 : δ₀ ≤ 1 / 20 := le_trans hδ₀_le (by
    have h1 := min_le_right (σ / 4) (min (ε / 2) (1 / 10))
    have h2 := min_le_right (ε / 2) (1 / 10)
    linarith)
  have hp0 : 0 < p := by linarith
  set η0 : ℝ := min (σ / 4) (ε / 2)
  have hη0_pos : 0 < η0 := lt_min (by linarith) (by linarith)
  have hη0_σ : η0 ≤ σ / 4 := min_le_left _ _
  have hη0_ε : η0 ≤ ε / 2 := min_le_right _ _
  have hδ₀_le_η0 : δ₀ ≤ η0 := le_min hδ₀_le_σ4 hδ₀_le_ε2
  have hθ_ineq : θ ≤ (1 - η0) * (θ + ε / 2) := by
    have hε_gap : ε < 4 / 9 - θ := lt_of_lt_of_le hε2 (min_le_left _ _)
    have hθe_lt : θ + ε / 2 < 1 / 2 := by linarith
    nlinarith
  set s_high : ℝ := ((2 - p) / p) * (δ₀ - γ)
  have hs_high_pos : 0 < s_high := mul_pos (div_pos (by linarith) hp0) (by linarith)
  set c : ℝ := min (c₀ / 2) (min (s_high / 2) (1 / 20))
  have hc_pos : 0 < c := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hc_c0 : c ≤ c₀ / 2 := min_le_left _ _
  have hc_sh : c ≤ s_high / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hc_20 : c ≤ 1 / 20 := le_trans (min_le_right _ _) (min_le_right _ _)
  set η_hi : ℝ := s_high / 4
  have hη_hi_pos : 0 < η_hi := by simp only [η_hi]; linarith
  -- Large-N threshold N0
  set N0 : ℝ := max (2 : ℝ) (max ((2 : ℝ) ^ (1 / (1 - η0))) ((b : ℝ) ^ (4 / σ)))
  have hN0_ge2 : 2 ≤ N0 := le_max_left _ _
  -- Constant for high-height L∞ bound
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  set K_inf : ℝ := 6 * (3 + (2 + 1 / Real.log 2) * (2 + 1 / Real.log 2) * K_int) + (1 / Real.log 2 + 1)
  have hK_inf_pos : 0 < K_inf := by positivity
  -- Constant for L² bound
  set K_l2 : ℝ := Real.sqrt (2 * (b : ℝ))
  have hK_l2_pos : 0 < K_l2 := Real.sqrt_pos.mpr (by positivity)
  -- Absorbing (1 + log N)^3 into N^(min (c₀/2) (s_high/4) / 3)
  set α_log : ℝ := min (c₀ / 2) (s_high / 4) / 3
  have hα_log_pos : 0 < α_log := by
    have : 0 < min (c₀ / 2) (s_high / 4) := lt_min (by linarith) (by linarith)
    positivity
  set C_log3 : ℝ := (1 + 1 / α_log) ^ 3
  have hC_log3_pos : 0 < C_log3 := by positivity
  -- Big constant C covering both N < N0 and N ≥ N0
  set C_main : ℝ := C_log3 * (1 + C₀ * K_l2 + Cη η_hi * K_inf ^ ((2 - p) / p) * K_l2 ^ (2 * (p - 1) / p))
  have hC_main_pos : 0 < C_main := by
    have h1 : 0 ≤ C₀ * K_l2 := mul_nonneg hC₀ hK_l2_pos.le
    have h2 : 0 ≤ Cη η_hi * K_inf ^ ((2 - p) / p) * K_l2 ^ (2 * (p - 1) / p) := by
      have := hCη η_hi hη_hi_pos
      positivity
    positivity
  set C_triv : ℝ := (1 + Real.log N0) * N0 ^ 2
  set C : ℝ := max C_triv C_main
  have hC_pos : 0 < C := lt_of_lt_of_le hC_main_pos (le_max_right _ _)
  refine ⟨c, hc_pos, C, hC_pos, ?_⟩
  intro N hN2
  dsimp only
  intro F hF hLow hHigh f hf
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have h1logN_ge1 : 1 ≤ 1 + Real.log (N : ℝ) := by linarith
  set Q0 : ℕ := ⌊(N : ℝ) ^ θ⌋₊
  have hNθ_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ θ := Real.one_le_rpow hN1 (by linarith)
  have hQ0_ge1 : 1 ≤ Q0 := (Nat.le_floor_iff (by linarith)).2 (by exact_mod_cast hNθ_ge1)
  have hQ0_le : (Q0 : ℝ) ≤ (N : ℝ) ^ θ := Nat.floor_le (by linarith)
  have hNθ_le_N : (N : ℝ) ^ θ ≤ (N : ℝ) := by
    calc (N : ℝ) ^ θ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = (N : ℝ) := Real.rpow_one _
  -- Rewrite maxAPMod via choice functions y, a
  obtain ⟨y, a, hy, ha, hatt⟩ := maxAPMod_eq_choice N (by omega) (fun y q a => sumAP f F y q a)
  have hLHS_eq :
      ∑ q ∈ Icc 1 Q0, maxAPMod N q (fun y q a => sumAP f F y q a) =
      ∑ q ∈ Icc 1 Q0, ‖sumAP f F (y q) q (a q)‖ :=
    Finset.sum_congr rfl fun q hq => hatt q (Finset.mem_Icc.mp hq).1
  rw [hLHS_eq]
  -- Case 1: Small N < N0
  rcases lt_or_ge (N : ℝ) N0 with hN_small | hN_large
  · have htriv : ∑ q ∈ Icc 1 Q0, ‖sumAP f F (y q) q (a q)‖ ≤ (1 + Real.log (N : ℝ)) * (N : ℝ) ^ 2 := by
      have hper_q : ∀ q ∈ Icc 1 Q0, ‖sumAP f F (y q) q (a q)‖ ≤ (1 + Real.log (N : ℝ)) * (N : ℝ) := by
        intro q _
        unfold sumAP
        calc ‖∑ n ∈ Icc 1 (y q), if n ≡ a q [MOD q] then f n * F n else 0‖
            ≤ ∑ n ∈ Icc 1 (y q), ‖if n ≡ a q [MOD q] then f n * F n else 0‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Icc 1 (y q), (1 + Real.log (N : ℝ)) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2.trans (hy q)
              split_ifs
              · rw [norm_mul]
                calc ‖f n‖ * ‖F n‖ ≤ (1 + Real.log (N : ℝ)) * 1 :=
                      mul_le_mul (norm_f_le_all4 f hf N n hN2 hnN) (hF n) (norm_nonneg _) (by linarith)
                  _ = 1 + Real.log (N : ℝ) := mul_one _
              · rw [norm_zero]; linarith
          _ = ((Icc 1 (y q)).card : ℝ) * (1 + Real.log (N : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) := by
              apply mul_le_mul_of_nonneg_right _ (by linarith)
              rw [Nat.card_Icc]; exact_mod_cast (by have := hy q; omega : y q + 1 - 1 ≤ N)
          _ = (1 + Real.log (N : ℝ)) * (N : ℝ) := mul_comm _ _
      calc ∑ q ∈ Icc 1 Q0, ‖sumAP f F (y q) q (a q)‖
          ≤ ∑ _q ∈ Icc 1 Q0, ((1 + Real.log (N : ℝ)) * (N : ℝ)) := Finset.sum_le_sum hper_q
        _ = ((Icc 1 Q0).card : ℝ) * ((1 + Real.log (N : ℝ)) * (N : ℝ)) := by simp
        _ ≤ (N : ℝ) * ((1 + Real.log (N : ℝ)) * (N : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [Nat.card_Icc]
            have hle : Q0 + 1 - 1 = Q0 := by omega
            rw [hle]; exact hQ0_le.trans hNθ_le_N
        _ = (1 + Real.log (N : ℝ)) * (N : ℝ) ^ 2 := by ring
    have hC1 : (1 + Real.log (N : ℝ)) * (N : ℝ) ^ 2 ≤ C_triv := by
      apply mul_le_mul _ (pow_le_pow_left₀ hNpos.le hN_small.le 2) (by positivity) (by
        have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ N0); linarith)
      linarith [Real.log_le_log hNpos hN_small.le]
    have hN1c : 1 ≤ (N : ℝ) ^ (1 - c) := Real.one_le_rpow hN1 (by linarith)
    calc ∑ q ∈ Icc 1 Q0, ‖sumAP f F (y q) q (a q)‖
        ≤ C_triv := htriv.trans hC1
      _ ≤ C := le_max_left _ _
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (N : ℝ) ^ (1 - c) := mul_le_mul_of_nonneg_left hN1c hC_pos.le
  -- Case 2: Large N ≥ N0
  set Ntilde : ℕ := b ^ (Nat.clog b N)
  have hNt_ge : N ≤ Ntilde := Nat.le_pow_clog (by omega : 1 < b) N
  have hNt_ge2 : 2 ≤ Ntilde := hN2.trans hNt_ge
  have hNt_pos : (0 : ℝ) < (Ntilde : ℝ) := by exact_mod_cast (by omega : 0 < Ntilde)
  have hNt_lt_bN : Ntilde < b * N := by
    have hclog_pos : 1 ≤ Nat.clog b N := by
      by_contra h0
      have hc0' : Nat.clog b N = 0 := by omega
      have := hNt_ge; simp [Ntilde, hc0'] at this; omega
    have hlt : b ^ (Nat.clog b N - 1) < N := by
      by_contra hle
      have hge : N ≤ b ^ (Nat.clog b N - 1) := le_of_not_gt hle
      have := (Nat.clog_le_iff_le_pow (by omega : 1 < b)).mpr hge
      omega
    have hpow : Ntilde = b * b ^ (Nat.clog b N - 1) := by
      simp only [Ntilde]
      conv_lhs => rw [show Nat.clog b N = (Nat.clog b N - 1) + 1 by omega, pow_succ']
    rw [hpow]
    exact Nat.mul_lt_mul_of_pos_left hlt (by omega)
  have hNt_le_bN : (Ntilde : ℝ) ≤ (b : ℝ) * (N : ℝ) := by exact_mod_cast hNt_lt_bN.le
  -- Split off boundary term n = N if N = Ntilde (so all remaining n satisfy n < Ntilde)
  set y' : ℕ → ℕ := fun q => min (y q) (Ntilde - 1)
  have hy'_le_N : ∀ q, y' q ≤ N := fun q => (min_le_left _ _).trans (hy q)
  have hy'_lt_Nt : ∀ q, y' q < Ntilde := fun q =>
    lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hbdry :
      ∑ q ∈ Icc 1 Q0, ‖sumAP f F (y q) q (a q)‖ ≤
      ∑ q ∈ Icc 1 Q0, ‖sumAP f F (y' q) q (a q)‖ + (1 + Real.log (N : ℝ)) * (N : ℝ) ^ θ := by
    have hper_q : ∀ q ∈ Icc 1 Q0,
        ‖sumAP f F (y q) q (a q)‖ ≤ ‖sumAP f F (y' q) q (a q)‖ + (1 + Real.log (N : ℝ)) := by
      intro q _
      by_cases hlt : y q ≤ Ntilde - 1
      · have : y' q = y q := min_eq_left hlt
        rw [this]; linarith
      · have hyeq : y q = Ntilde := by have := hy q; omega
        have hy'eq : y' q = Ntilde - 1 := min_eq_right (by omega)
        have hNtN : Ntilde = N := by have := hy q; omega
        unfold sumAP
        rw [hyeq, hy'eq]
        conv_lhs =>
          rw [show Ntilde = (Ntilde - 1) + 1 by omega,
              Finset.sum_Icc_succ_top (by omega : 1 ≤ (Ntilde - 1) + 1)]
        refine (norm_add_le _ _).trans (add_le_add (le_refl _) ?_)
        split_ifs
        · rw [norm_mul, show (Ntilde - 1) + 1 = N by omega]
          calc ‖f N‖ * ‖F N‖ ≤ (1 + Real.log (N : ℝ)) * 1 :=
                mul_le_mul (norm_f_le_all4 f hf N N hN2 (le_refl N)) (hF N) (norm_nonneg _) (by linarith)
            _ = 1 + Real.log (N : ℝ) := mul_one _
        · rw [norm_zero]; linarith
    calc ∑ q ∈ Icc 1 Q0, ‖sumAP f F (y q) q (a q)‖
        ≤ ∑ q ∈ Icc 1 Q0, (‖sumAP f F (y' q) q (a q)‖ + (1 + Real.log (N : ℝ))) :=
          Finset.sum_le_sum hper_q
      _ = (∑ q ∈ Icc 1 Q0, ‖sumAP f F (y' q) q (a q)‖) +
            ((Icc 1 Q0).card : ℝ) * (1 + Real.log (N : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∑ q ∈ Icc 1 Q0, ‖sumAP f F (y' q) q (a q)‖) + (1 + Real.log (N : ℝ)) * (N : ℝ) ^ θ := by
          have hcardQ : ((Icc 1 Q0).card : ℝ) ≤ (N : ℝ) ^ θ := by
            rw [Nat.card_Icc, show Q0 + 1 - 1 = Q0 by omega]; exact hQ0_le
          have := mul_le_mul_of_nonneg_right hcardQ (by linarith : 0 ≤ 1 + Real.log (N : ℝ))
          linarith
  -- Choose unimodular phases ω q so ‖sumAP f F (y' q) q (a q)‖ = (ω q * sumAP f F (y' q) q (a q)).re
  let ω : ℕ → ℂ := fun q =>
    let z := sumAP f F (y' q) q (a q)
    if z = 0 then 1 else starRingEnd ℂ z / (‖z‖ : ℂ)
  have hω_norm : ∀ q, ‖ω q‖ = 1 := by
    intro q
    simp only [ω]
    split_ifs with hz
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (norm_pos_iff.mpr hz), div_self (norm_ne_zero_iff.mpr hz)]
  have hω_mul : ∀ q, ω q * sumAP f F (y' q) q (a q) = (‖sumAP f F (y' q) q (a q)‖ : ℂ) := by
    intro q
    simp only [ω]
    split_ifs with hz
    · simp [hz]
    · have hnorm_ne : (‖sumAP f F (y' q) q (a q)‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      rw [div_mul_eq_mul_div, Complex.conj_mul', pow_two, mul_div_cancel_right₀ _ hnorm_ne]
  -- Define F_per (Ntilde-periodic extension of F|[0, Ntilde)) and g(n) on [0, Ntilde)
  let F_per : ℕ → ℂ := fun n => F (n % Ntilde)
  have hF_per_eq : ∀ n < Ntilde, F_per n = F n := fun n hn => by simp [F_per, Nat.mod_eq_of_lt hn]
  have hdft_per : ∀ h, dftOn Ntilde F_per h = dftOn Ntilde F h := by
    intro h; unfold dftOn; congr 1
    refine Finset.sum_congr rfl fun n hn => by rw [hF_per_eq n (Finset.mem_range.mp hn)]
  let g : ℕ → ℂ := fun n =>
    if 1 ≤ n then
      f n * ∑ q ∈ Icc 1 Q0, if n ≤ y' q ∧ n ≡ a q [MOD q] then ω q else 0
    else 0
  let Sop : ℕ → ℂ := fun h => ∑ n ∈ range Ntilde, g n * e ((h : ℝ) * (n : ℝ) / (Ntilde : ℝ))
  -- Exact identity: ∑_{q ≤ Q0} ‖sumAP f F (y' q) q (a q)‖ = ‖∑_{h < Ntilde} dftOn Ntilde F h * Sop h‖
  have hSum_eq :
      ∑ q ∈ Icc 1 Q0, ‖sumAP f F (y' q) q (a q)‖ =
      ‖∑ h ∈ range Ntilde, dftOn Ntilde F h * Sop h‖ := by
    have hC :
        ((∑ q ∈ Icc 1 Q0, ‖sumAP f F (y' q) q (a q)‖ : ℝ) : ℂ) =
        ∑ h ∈ range Ntilde, dftOn Ntilde F h * Sop h := by
      push_cast
      have h1 :
          ∑ q ∈ Icc 1 Q0, (‖sumAP f F (y' q) q (a q)‖ : ℂ) =
          ∑ n ∈ range Ntilde, g n * F_per n := by
        have hrew : ∀ q ∈ Icc 1 Q0,
            (‖sumAP f F (y' q) q (a q)‖ : ℂ) =
            ∑ n ∈ range Ntilde,
              if 1 ≤ n ∧ n ≤ y' q ∧ n ≡ a q [MOD q] then ω q * (f n * F_per n) else 0 := by
          intro q _
          rw [← hω_mul q, sumAP, Finset.mul_sum]
          have hsub : Icc 1 (y' q) ⊆ range Ntilde := fun n hn =>
            Finset.mem_range.mpr (lt_of_le_of_lt (Finset.mem_Icc.mp hn).2 (hy'_lt_Nt q))
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun n hn => ?_
            have hn1 := (Finset.mem_Icc.mp hn).1
            have hny := (Finset.mem_Icc.mp hn).2
            have hnNt : n < Ntilde := lt_of_le_of_lt hny (hy'_lt_Nt q)
            simp only [hn1, hny, true_and, hF_per_eq n hnNt]
            split_ifs <;> simp
          · intro n _ hnot
            have hcond : ¬ (1 ≤ n ∧ n ≤ y' q ∧ n ≡ a q [MOD q]) := by
              intro ⟨h1, h2, _⟩; exact hnot (Finset.mem_Icc.mpr ⟨h1, h2⟩)
            simp [hcond]
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [g]
        split_ifs with hn1
        · rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [hn1, true_and]; split_ifs <;> ring
        · rw [zero_mul]
          refine Finset.sum_eq_zero fun q _ => by simp [hn1]
      rw [h1]
      have h2 :
          ∑ n ∈ range Ntilde, g n * F_per n =
          ∑ n ∈ range Ntilde, g n *
            ∑ h ∈ range Ntilde, dftOn Ntilde F h * e ((h : ℝ) * (n : ℝ) / (Ntilde : ℝ)) := by
        refine Finset.sum_congr rfl fun n _ => congrArg (g n * ·) ?_
        have hexp := MiddleBlock.dft_expand Ntilde (by omega) F_per
          (fun m => by simp [F_per]) n
        rw [hexp]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [← dftOn_eq_coef, hdft_per]
      rw [h2]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp only [Sop, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [← hC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  -- Step A: L² bound on Sop via Parseval + LCM overlap
  have hSop_l2_sq :
      ∑ h ∈ range Ntilde, ‖Sop h‖ ^ 2 ≤
        (2 * (b : ℝ)) * (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) ^ 5 := by
    rw [parseval_dft_sq Ntilde (by omega) g]
    have hg_sum : ∑ n ∈ range Ntilde, ‖g n‖ ^ 2 ≤
        2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 5 := by
      have hsub_supp : ∀ n ∈ range Ntilde, n ∉ Icc 1 N → g n = 0 := by
        intro n _ hnot
        simp only [g]
        split_ifs with hn1
        · have hngt : N < n := by
            simp only [Finset.mem_Icc] at hnot; omega
          have hsum0 : ∑ q ∈ Icc 1 Q0, (if n ≤ y' q ∧ n ≡ a q [MOD q] then ω q else 0) = 0 := by
            refine Finset.sum_eq_zero fun q _ => ?_
            have : ¬ n ≤ y' q := by have := hy'_le_N q; omega
            simp [this]
          rw [hsum0, mul_zero]
        · rfl
      have hsub_Icc : (Icc 1 N).filter (fun n => n < Ntilde) ⊆ range Ntilde :=
        fun n hn => Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
      have hsum_eq : ∑ n ∈ range Ntilde, ‖g n‖ ^ 2 =
          ∑ n ∈ (Icc 1 N).filter (fun n => n < Ntilde), ‖g n‖ ^ 2 := by
        symm
        apply Finset.sum_subset hsub_Icc
        intro n hn hnot
        have hnotIcc : n ∉ Icc 1 N := fun h => hnot (Finset.mem_filter.mpr ⟨h, Finset.mem_range.mp hn⟩)
        rw [hsub_supp n hn hnotIcc, norm_zero, zero_pow (by norm_num)]
      rw [hsum_eq]
      have hgn_le : ∀ n ∈ (Icc 1 N).filter (fun n => n < Ntilde),
          ‖g n‖ ^ 2 ≤ (1 + Real.log (N : ℝ)) ^ 2 *
            (∑ q ∈ Icc 1 Q0, if n ≡ a q [MOD q] then (1 : ℝ) else 0) ^ 2 := by
        intro n hn
        have hnIcc := (Finset.mem_filter.mp hn).1
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
        have hnN : n ≤ N := (Finset.mem_Icc.mp hnIcc).2
        simp only [g, hn1, ↓reduceIte, norm_mul, mul_pow]
        have hf_sq : ‖f n‖ ^ 2 ≤ (1 + Real.log (N : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_f_le_all4 f hf N n hN2 hnN) 2
        have hω_sum :
            ‖∑ q ∈ Icc 1 Q0, if n ≤ y' q ∧ n ≡ a q [MOD q] then ω q else 0‖ ≤
            ∑ q ∈ Icc 1 Q0, if n ≡ a q [MOD q] then (1 : ℝ) else 0 := by
          calc _ ≤ ∑ q ∈ Icc 1 Q0, ‖if n ≤ y' q ∧ n ≡ a q [MOD q] then ω q else 0‖ := norm_sum_le _ _
            _ ≤ ∑ q ∈ Icc 1 Q0, if n ≡ a q [MOD q] then (1 : ℝ) else 0 := by
                refine Finset.sum_le_sum fun q _ => ?_
                by_cases hmod : n ≡ a q [MOD q]
                · rw [if_pos hmod]
                  split_ifs
                  · rw [hω_norm]
                  · rw [norm_zero]; norm_num
                · simp [hmod]
        exact mul_le_mul hf_sq (pow_le_pow_left₀ (norm_nonneg _) hω_sum 2) (sq_nonneg _) (sq_nonneg _)
      have hsq_expand :
          ∑ n ∈ Icc 1 N, (∑ q ∈ Icc 1 Q0, if n ≡ a q [MOD q] then (1 : ℝ) else 0) ^ 2 ≤
          (N : ℝ) * (1 + Real.log (Q0 : ℝ)) ^ 3 + (Q0 : ℝ) ^ 2 := by
        have hexp :
            ∑ n ∈ Icc 1 N, (∑ q ∈ Icc 1 Q0, if n ≡ a q [MOD q] then (1 : ℝ) else 0) ^ 2 =
            ∑ q1 ∈ Icc 1 Q0, ∑ q2 ∈ Icc 1 Q0,
              (((Icc 1 N).filter (fun n => n ≡ a q1 [MOD q1] ∧ n ≡ a q2 [MOD q2])).card : ℝ) := by
          simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q2 _ => ?_
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          by_cases h1 : n ≡ a q1 [MOD q1] <;> by_cases h2 : n ≡ a q2 [MOD q2] <;> simp [h1, h2]
        rw [hexp]
        calc ∑ q1 ∈ Icc 1 Q0, ∑ q2 ∈ Icc 1 Q0,
                (((Icc 1 N).filter (fun n => n ≡ a q1 [MOD q1] ∧ n ≡ a q2 [MOD q2])).card : ℝ)
            ≤ ∑ q1 ∈ Icc 1 Q0, ∑ q2 ∈ Icc 1 Q0, ((N : ℝ) / ((Nat.lcm q1 q2 : ℕ) : ℝ) + 1) := by
              refine Finset.sum_le_sum fun q1 hq1 => Finset.sum_le_sum fun q2 hq2 => ?_
              exact ap_overlap_card_le N q1 q2 (a q1) (a q2)
                (Finset.mem_Icc.mp hq1).1 (Finset.mem_Icc.mp hq2).1
          _ = (N : ℝ) * (∑ q1 ∈ Icc 1 Q0, ∑ q2 ∈ Icc 1 Q0, (1 : ℝ) / ((Nat.lcm q1 q2 : ℕ) : ℝ)) +
                (Q0 : ℝ) ^ 2 := by
              have hdiv : ∀ q1 q2 : ℕ, (N : ℝ) / ((Nat.lcm q1 q2 : ℕ) : ℝ) =
                  (N : ℝ) * ((1 : ℝ) / ((Nat.lcm q1 q2 : ℕ) : ℝ)) := fun q1 q2 => by ring
              simp_rw [Finset.sum_add_distrib, hdiv, ← Finset.mul_sum, Finset.sum_const,
                Nat.card_Icc, show Q0 + 1 - 1 = Q0 by omega, nsmul_eq_mul, mul_one, ← sq]
          _ ≤ (N : ℝ) * (1 + Real.log (Q0 : ℝ)) ^ 3 + (Q0 : ℝ) ^ 2 := by
              have := lcm_harmonic_cube_bound Q0 hQ0_ge1
              nlinarith
      have hQ0_sq_le_N : (Q0 : ℝ) ^ 2 ≤ (N : ℝ) := by
        calc (Q0 : ℝ) ^ 2 ≤ ((N : ℝ) ^ θ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ0_le 2
          _ = (N : ℝ) ^ (2 * θ) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
          _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
          _ = (N : ℝ) := Real.rpow_one _
      have hlogQ0_le : Real.log (Q0 : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (hQ0_le.trans hNθ_le_N)
      have h1logN3 : 1 ≤ (1 + Real.log (N : ℝ)) ^ 3 := one_le_pow₀ h1logN_ge1
      calc ∑ n ∈ (Icc 1 N).filter (fun n => n < Ntilde), ‖g n‖ ^ 2
          ≤ ∑ n ∈ (Icc 1 N).filter (fun n => n < Ntilde),
              (1 + Real.log (N : ℝ)) ^ 2 *
                (∑ q ∈ Icc 1 Q0, if n ≡ a q [MOD q] then (1 : ℝ) else 0) ^ 2 :=
            Finset.sum_le_sum hgn_le
        _ ≤ ∑ n ∈ Icc 1 N,
              (1 + Real.log (N : ℝ)) ^ 2 *
                (∑ q ∈ Icc 1 Q0, if n ≡ a q [MOD q] then (1 : ℝ) else 0) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ = (1 + Real.log (N : ℝ)) ^ 2 *
              ∑ n ∈ Icc 1 N, (∑ q ∈ Icc 1 Q0, if n ≡ a q [MOD q] then (1 : ℝ) else 0) ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ (1 + Real.log (N : ℝ)) ^ 2 * ((N : ℝ) * (1 + Real.log (Q0 : ℝ)) ^ 3 + (Q0 : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_expand (sq_nonneg _)
        _ ≤ (1 + Real.log (N : ℝ)) ^ 2 * ((N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 + (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            have h1 : (1 + Real.log (Q0 : ℝ)) ^ 3 ≤ (1 + Real.log (N : ℝ)) ^ 3 :=
              pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast hQ0_ge1 : (1 : ℝ) ≤ Q0)]) (by linarith) 3
            nlinarith
        _ = 2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 5 := by ring
    calc (Ntilde : ℝ) * ∑ n ∈ range Ntilde, ‖g n‖ ^ 2
        ≤ ((b : ℝ) * (N : ℝ)) * (2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 5) :=
          mul_le_mul hNt_le_bN hg_sum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = (2 * (b : ℝ)) * (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) ^ 5 := by ring
  have hSop_l2 :
      Real.sqrt (∑ h ∈ range Ntilde, ‖Sop h‖ ^ 2) ≤
        K_l2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 := by
    have h1 : (2 * (b : ℝ)) * (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) ^ 5 ≤
        (K_l2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3) ^ 2 := by
      have hKsq : K_l2 ^ 2 = 2 * (b : ℝ) := Real.sq_sqrt (by positivity)
      rw [mul_pow, mul_pow, hKsq]
      have hpow56 : (1 + Real.log (N : ℝ)) ^ 5 ≤ ((1 + Real.log (N : ℝ)) ^ 3) ^ 2 := by
        rw [show ((1 + Real.log (N : ℝ)) ^ 3) ^ 2 = (1 + Real.log (N : ℝ)) ^ 6 by ring]
        exact pow_le_pow_right₀ h1logN_ge1 (by norm_num)
      exact mul_le_mul_of_nonneg_left hpow56 (by positivity)
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hSop_l2_sq.trans h1⟩
  -- Step B: L∞ bound on Sop for high-height frequencies h ∈ H_high
  set H_low := (range Ntilde).filter
    (fun h : ℕ => ¬ heightAtLeast (Ntilde : ℝ) ((h : ℝ) / (Ntilde : ℝ)) ((N : ℝ) ^ σ))
  set H_high := (range Ntilde).filter
    (fun h : ℕ => heightAtLeast (Ntilde : ℝ) ((h : ℝ) / (Ntilde : ℝ)) ((N : ℝ) ^ σ))
  have hSop_inf : ∀ h ∈ H_high,
      ‖Sop h‖ ≤ K_inf * (N : ℝ) ^ (1 - δ₀) * (1 + Real.log (N : ℝ)) ^ 2 := by
    intro h hh
    have hh_ht := (Finset.mem_filter.mp hh).2
    -- Rewrite Sop h as ∑ q ∈ Icc 1 Q0, ω q * progSum f (h / Ntilde) y' a q
    have hSop_eq : Sop h = ∑ q ∈ Icc 1 Q0, ω q * progSum f ((h : ℝ) / (Ntilde : ℝ)) y' a q := by
      simp only [Sop, g, progSum]
      have h1 :
          ∑ n ∈ range Ntilde,
              (if 1 ≤ n then f n * ∑ q ∈ Icc 1 Q0, if n ≤ y' q ∧ n ≡ a q [MOD q] then ω q else 0 else 0) *
                e ((h : ℝ) * (n : ℝ) / (Ntilde : ℝ)) =
          ∑ q ∈ Icc 1 Q0, ∑ n ∈ range Ntilde,
              if 1 ≤ n ∧ n ≤ y' q ∧ n ≡ a q [MOD q] then
                ω q * (f n * e (((h : ℝ) / (Ntilde : ℝ)) * (n : ℝ)))
              else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs with hn1
        · rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [hn1, true_and]
          split_ifs
          · have harg : (h : ℝ) * (n : ℝ) / (Ntilde : ℝ) = ((h : ℝ) / (Ntilde : ℝ)) * (n : ℝ) := by ring
            rw [harg]; ring
          · simp
        · rw [zero_mul]
          exact (Finset.sum_eq_zero fun q _ => by simp [hn1]).symm
      rw [h1]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      have hsub : Icc 1 (y' q) ⊆ range Ntilde := fun n hn =>
        Finset.mem_range.mpr (lt_of_le_of_lt (Finset.mem_Icc.mp hn).2 (hy'_lt_Nt q))
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 := (Finset.mem_Icc.mp hn).1
        have hny := (Finset.mem_Icc.mp hn).2
        simp only [hn1, hny, true_and]; split_ifs <;> simp
      · intro n _ hnot
        have : ¬ (1 ≤ n ∧ n ≤ y' q ∧ n ≡ a q [MOD q]) := fun ⟨h1, h2, _⟩ =>
          hnot (Finset.mem_Icc.mpr ⟨h1, h2⟩)
        simp [this]
    have htri : ‖Sop h‖ ≤ ∑ q ∈ Icc 1 Q0, ‖progSum f ((h : ℝ) / (Ntilde : ℝ)) y' a q‖ := by
      rw [hSop_eq]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => by rw [norm_mul, hω_norm, one_mul])
    -- Apply prog_bound_all4 with X0 = N^(1 - η0)
    set X0 : ℝ := (N : ℝ) ^ (1 - η0)
    have hX0_ge2 : 2 ≤ X0 := by
      have hge := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN_large
      have h1 : ((2 : ℝ) ^ (1 / (1 - η0))) ^ (1 - η0) ≤ (N : ℝ) ^ (1 - η0) :=
        Real.rpow_le_rpow (by positivity) hge (by linarith)
      rw [← Real.rpow_mul (by norm_num)] at h1
      have hcancel : 1 / (1 - η0) * (1 - η0) = 1 := by
        have : (1 - η0) ≠ 0 := by linarith
        field_simp [this]
      rw [hcancel, Real.rpow_one] at h1
      exact h1
    have hX0_le_N : X0 ≤ (N : ℝ) := by
      calc X0 = (N : ℝ) ^ (1 - η0) := rfl
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = (N : ℝ) := Real.rpow_one _
    have hNθ_le_X0 : (N : ℝ) ^ θ ≤ X0 ^ (θ + ε / 2) := by
      simp only [X0]
      rw [← Real.rpow_mul hNpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hN1 hθ_ineq
    have hb_le : (b : ℝ) ≤ (N : ℝ) ^ (σ / 4) := by
      have hge := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_large
      have h1 : ((b : ℝ) ^ (4 / σ)) ^ (σ / 4) ≤ (N : ℝ) ^ (σ / 4) :=
        Real.rpow_le_rpow (by positivity) hge (by linarith)
      rw [← Real.rpow_mul (Nat.cast_nonneg b)] at h1
      have hcancel : (4 / σ) * (σ / 4) = 1 := by field_simp [hσ1.ne']
      rw [hcancel, Real.rpow_one] at h1
      exact h1
    have hξ_all : ∀ M : ℝ, X0 ≤ M → M ≤ (N : ℝ) →
        heightAtLeast M ((h : ℝ) / (Ntilde : ℝ)) (M ^ (σ / 2)) :=
      fun M hM1 hM2 => height_scale_high Ntilde (N : ℝ) M σ η0 b h (by exact_mod_cast hN2)
        hM1 hM2 (by exact_mod_cast hNt_ge) hNt_le_bN hNt_pos hb_le hη0_σ hσ1 hh_ht
    have hPB := prog_bound_all4 θ (θ + ε / 2) (σ / 2) δ₀ K_int hIB (by linarith) hK_int_pos.le
      (by linarith) (by linarith) (by linarith) N hN2 X0 hX0_ge2 hX0_le_N hNθ_le_X0
      ((h : ℝ) / (Ntilde : ℝ)) hξ_all f hf a ha y' hy'_le_N
    -- Simplify every term in hPB into K_inf * N^(1 - δ₀) * (1 + log N)^2
    have hX0_le_Nd : X0 ≤ (N : ℝ) ^ (1 - δ₀) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hNθ_le_Nd : (N : ℝ) ^ θ ≤ (N : ℝ) ^ (1 - δ₀) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hNpp_le_Nd : (N : ℝ) ^ θ * Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ (1 - δ₀) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hterm1 : (1 + Real.log (N : ℝ)) * (2 * X0 * (1 + Real.log (N : ℝ)) + (N : ℝ) ^ θ) ≤
        3 * (N : ℝ) ^ (1 - δ₀) * (1 + Real.log (N : ℝ)) ^ 2 := by
      have h1 : 2 * X0 * (1 + Real.log (N : ℝ)) + (N : ℝ) ^ θ ≤
          3 * (N : ℝ) ^ (1 - δ₀) * (1 + Real.log (N : ℝ)) := by nlinarith
      nlinarith
    have hterm2 :
        (Real.log (N : ℝ) / Real.log 2) *
          ((2 + Real.log (N : ℝ) / Real.log 2) * (K_int * (N : ℝ) ^ (1 - δ₀))) ≤
        ((2 + 1 / Real.log 2) * (2 + 1 / Real.log 2) * K_int) *
          (N : ℝ) ^ (1 - δ₀) * (1 + Real.log (N : ℝ)) ^ 2 := by
      have hinv_pos : 0 < 1 / Real.log 2 := one_div_pos.mpr hlog2_pos
      have h1 : Real.log (N : ℝ) / Real.log 2 ≤ (2 + 1 / Real.log 2) * (1 + Real.log (N : ℝ)) := by
        rw [div_eq_mul_one_div]; nlinarith only [hinv_pos, hlogN_nn]
      have h2 : 2 + Real.log (N : ℝ) / Real.log 2 ≤ (2 + 1 / Real.log 2) * (1 + Real.log (N : ℝ)) := by
        rw [div_eq_mul_one_div]; nlinarith only [hinv_pos, hlogN_nn]
      have h3 : (Real.log (N : ℝ) / Real.log 2) * (2 + Real.log (N : ℝ) / Real.log 2) ≤
          (2 + 1 / Real.log 2) * (2 + 1 / Real.log 2) * (1 + Real.log (N : ℝ)) ^ 2 := by
        have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
        calc _ ≤ _ := hmul
          _ = _ := by ring
      have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hK_int_pos.le (Real.rpow_nonneg hNpos.le (1 - δ₀)))
      calc _ = ((Real.log (N : ℝ) / Real.log 2) * (2 + Real.log (N : ℝ) / Real.log 2)) *
              (K_int * (N : ℝ) ^ (1 - δ₀)) := by ring
        _ ≤ _ := h4
        _ = _ := by ring
    have hterm3 :
        (N : ℝ) ^ θ * (Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / Real.log 2 + 1)) ≤
        (1 / Real.log 2 + 1) * (N : ℝ) ^ (1 - δ₀) * (1 + Real.log (N : ℝ)) ^ 2 := by
      have hinv_pos : 0 < 1 / Real.log 2 := one_div_pos.mpr hlog2_pos
      have h1 : Real.log (N : ℝ) / Real.log 2 + 1 ≤ (1 / Real.log 2 + 1) * (1 + Real.log (N : ℝ)) ^ 2 := by
        have hsq : 1 + Real.log (N : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 2 := by nlinarith only [hlogN_nn]
        rw [div_eq_mul_one_div]
        nlinarith only [hinv_pos, hlogN_nn, hsq]
      have h2 : (N : ℝ) ^ θ * (Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / Real.log 2 + 1)) =
          ((N : ℝ) ^ θ * Real.sqrt (N : ℝ)) * (Real.log (N : ℝ) / Real.log 2 + 1) := by ring
      rw [h2]
      have hmul := mul_le_mul hNpp_le_Nd h1 (by positivity) (Real.rpow_nonneg hNpos.le _)
      calc _ ≤ _ := hmul
        _ = _ := by ring
    calc ‖Sop h‖ ≤ ∑ q ∈ Icc 1 Q0, ‖progSum f ((h : ℝ) / (Ntilde : ℝ)) y' a q‖ := htri
      _ ≤ 6 * ((1 + Real.log (N : ℝ)) * (2 * X0 * (1 + Real.log (N : ℝ)) + (N : ℝ) ^ θ)
          + (Real.log (N : ℝ) / Real.log 2) *
              ((2 + Real.log (N : ℝ) / Real.log 2) * (K_int * (N : ℝ) ^ (1 - δ₀))))
          + (N : ℝ) ^ θ * (Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / Real.log 2 + 1)) := hPB
      _ ≤ K_inf * (N : ℝ) ^ (1 - δ₀) * (1 + Real.log (N : ℝ)) ^ 2 := by
          simp only [K_inf]; linarith only [hterm1, hterm2, hterm3]
  -- Step C: Split frequency sum into H_low + H_high
  have hsplit_freq :
      ‖∑ h ∈ range Ntilde, dftOn Ntilde F h * Sop h‖ ≤
      (∑ h ∈ H_low, ‖dftOn Ntilde F h‖ * ‖Sop h‖) +
      (∑ h ∈ H_high, ‖dftOn Ntilde F h‖ * ‖Sop h‖) := by
    have hunion : range Ntilde = H_high ∪ H_low := by
      ext h; simp only [H_high, H_low, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint H_high H_low := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    rw [hunion, Finset.sum_union hdisj]
    have htri := norm_add_le (∑ h ∈ H_high, dftOn Ntilde F h * Sop h)
      (∑ h ∈ H_low, dftOn Ntilde F h * Sop h)
    have hhi : ‖∑ h ∈ H_high, dftOn Ntilde F h * Sop h‖ ≤ ∑ h ∈ H_high, ‖dftOn Ntilde F h‖ * ‖Sop h‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => by rw [norm_mul])
    have hlo : ‖∑ h ∈ H_low, dftOn Ntilde F h * Sop h‖ ≤ ∑ h ∈ H_low, ‖dftOn Ntilde F h‖ * ‖Sop h‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => by rw [norm_mul])
    linarith
  -- Step D: Low-height bound via Cauchy–Schwarz
  have hLow_bd :
      ∑ h ∈ H_low, ‖dftOn Ntilde F h‖ * ‖Sop h‖ ≤
        C₀ * K_l2 * (N : ℝ) ^ (1 - c₀) * (1 + Real.log (N : ℝ)) ^ 3 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq H_low (fun h => ‖dftOn Ntilde F h‖) (fun h => ‖Sop h‖)
    have hcs_sqrt :
        ∑ h ∈ H_low, ‖dftOn Ntilde F h‖ * ‖Sop h‖ ≤
          Real.sqrt (∑ h ∈ H_low, ‖dftOn Ntilde F h‖ ^ 2) *
          Real.sqrt (∑ h ∈ H_low, ‖Sop h‖ ^ 2) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le hcs
    have hsub_l2 : Real.sqrt (∑ h ∈ H_low, ‖Sop h‖ ^ 2) ≤ Real.sqrt (∑ h ∈ range Ntilde, ‖Sop h‖ ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _)
    calc ∑ h ∈ H_low, ‖dftOn Ntilde F h‖ * ‖Sop h‖
        ≤ (C₀ * (N : ℝ) ^ (-c₀)) * (K_l2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3) :=
          hcs_sqrt.trans (mul_le_mul hLow (hsub_l2.trans hSop_l2) (Real.sqrt_nonneg _) (by positivity))
      _ = C₀ * K_l2 * ((N : ℝ) ^ (-c₀) * (N : ℝ)) * (1 + Real.log (N : ℝ)) ^ 3 := by ring
      _ = C₀ * K_l2 * (N : ℝ) ^ (1 - c₀) * (1 + Real.log (N : ℝ)) ^ 3 := by
          rw [show (N : ℝ) ^ (-c₀) * (N : ℝ) = (N : ℝ) ^ (1 - c₀) by
            rw [← Real.rpow_add_one hNpos.ne']; congr 1; ring]
  -- Step E: High-height bound via Hölder (p, p') + L^{p'} interpolation
  have hHigh_bd :
      ∑ h ∈ H_high, ‖dftOn Ntilde F h‖ * ‖Sop h‖ ≤
        Cη η_hi * K_inf ^ ((2 - p) / p) * K_l2 ^ (2 * (p - 1) / p) *
          (N : ℝ) ^ (1 - s_high + η_hi) * (1 + Real.log (N : ℝ)) ^ 3 := by
    set M_inf := K_inf * (N : ℝ) ^ (1 - δ₀) * (1 + Real.log (N : ℝ)) ^ 2
    have hM_inf_nn : 0 ≤ M_inf := by positivity
    have hInterp := holder_Lp_interp_bound H_high (fun h => ‖dftOn Ntilde F h‖) (fun h => ‖Sop h‖)
      p M_inf hp1 hp2 (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) hM_inf_nn hSop_inf
    have hFp := hHigh η_hi hη_hi_pos
    have hSop_sub : ∑ h ∈ H_high, ‖Sop h‖ ^ 2 ≤ (K_l2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3) ^ 2 := by
      have h1 : ∑ h ∈ H_high, ‖Sop h‖ ^ 2 ≤ ∑ h ∈ range Ntilde, ‖Sop h‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      exact h1.trans (Real.sqrt_le_iff.mp hSop_l2).2
    have hSop_rpow :
        (∑ h ∈ H_high, ‖Sop h‖ ^ 2) ^ ((p - 1) / p) ≤
          (K_l2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3) ^ (2 * (p - 1) / p) := by
      have hpp1_nn : 0 ≤ (p - 1) / p := div_nonneg (by linarith) hp0.le
      have h1 := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) hSop_sub hpp1_nn
      have h2 : ((K_l2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3) ^ 2) ^ ((p - 1) / p) =
          (K_l2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3) ^ (2 * (p - 1) / p) := by
        have hbase : 0 ≤ K_l2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 := by positivity
        rw [← Real.rpow_natCast (K_l2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3) 2,
            ← Real.rpow_mul hbase]
        congr 1; push_cast; ring
      exact h1.trans_eq h2
    have hlog_exp :
        ((1 + Real.log (N : ℝ)) ^ 2) ^ ((2 - p) / p) *
          ((1 + Real.log (N : ℝ)) ^ 3) ^ (2 * (p - 1) / p) ≤
        (1 + Real.log (N : ℝ)) ^ 3 := by
      have h1 : ((1 + Real.log (N : ℝ)) ^ 2) ^ ((2 - p) / p) =
          (1 + Real.log (N : ℝ)) ^ (2 * ((2 - p) / p)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith)]; push_cast; rfl
      have h2 : ((1 + Real.log (N : ℝ)) ^ 3) ^ (2 * (p - 1) / p) =
          (1 + Real.log (N : ℝ)) ^ (3 * (2 * (p - 1) / p)) := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by linarith)]; push_cast; rfl
      rw [h1, h2, ← Real.rpow_add (by linarith), ← Real.rpow_natCast _ 3]
      apply Real.rpow_le_rpow_of_exponent_le h1logN_ge1
      have hcalc : 2 * ((2 - p) / p) + 3 * (2 * (p - 1) / p) = 2 * (2 * p - 1) / p := by
        field_simp [hp0.ne']; ring
      rw [hcalc]; push_cast
      rw [div_le_iff₀ hp0]; linarith
    have hMinf_split :
        M_inf ^ ((2 - p) / p) =
          K_inf ^ ((2 - p) / p) * (N : ℝ) ^ ((1 - δ₀) * ((2 - p) / p)) *
            ((1 + Real.log (N : ℝ)) ^ 2) ^ ((2 - p) / p) := by
      simp only [M_inf]
      rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hNpos.le _),
          ← Real.rpow_mul hNpos.le]
    have hL2_split :
        (K_l2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3) ^ (2 * (p - 1) / p) =
          K_l2 ^ (2 * (p - 1) / p) * (N : ℝ) ^ (2 * (p - 1) / p) *
            ((1 + Real.log (N : ℝ)) ^ 3) ^ (2 * (p - 1) / p) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow hK_l2_pos.le hNpos.le]
    have hN_exp :
        (N : ℝ) ^ (((2 - p) / p) * γ + η_hi) * (N : ℝ) ^ ((1 - δ₀) * ((2 - p) / p)) *
          (N : ℝ) ^ (2 * (p - 1) / p) =
        (N : ℝ) ^ (1 - s_high + η_hi) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 1
      simp only [s_high]
      field_simp [hp0.ne']; ring
    calc ∑ h ∈ H_high, ‖dftOn Ntilde F h‖ * ‖Sop h‖
        ≤ (∑ h ∈ H_high, ‖dftOn Ntilde F h‖ ^ p) ^ (1 / p) * M_inf ^ ((2 - p) / p) *
            (∑ h ∈ H_high, ‖Sop h‖ ^ 2) ^ ((p - 1) / p) := hInterp
      _ ≤ (Cη η_hi * (N : ℝ) ^ (((2 - p) / p) * γ + η_hi)) * M_inf ^ ((2 - p) / p) *
            (K_l2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3) ^ (2 * (p - 1) / p) := by
          apply mul_le_mul _ hSop_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
            (by have := hCη η_hi hη_hi_pos; positivity)
          exact mul_le_mul_of_nonneg_right hFp (Real.rpow_nonneg hM_inf_nn _)
      _ = (Cη η_hi * K_inf ^ ((2 - p) / p) * K_l2 ^ (2 * (p - 1) / p)) *
            ((N : ℝ) ^ (((2 - p) / p) * γ + η_hi) * (N : ℝ) ^ ((1 - δ₀) * ((2 - p) / p)) *
              (N : ℝ) ^ (2 * (p - 1) / p)) *
            (((1 + Real.log (N : ℝ)) ^ 2) ^ ((2 - p) / p) *
              ((1 + Real.log (N : ℝ)) ^ 3) ^ (2 * (p - 1) / p)) := by
          rw [hMinf_split, hL2_split]; ring
      _ ≤ (Cη η_hi * K_inf ^ ((2 - p) / p) * K_l2 ^ (2 * (p - 1) / p)) *
            (N : ℝ) ^ (1 - s_high + η_hi) * (1 + Real.log (N : ℝ)) ^ 3 := by
          rw [hN_exp]
          have := hCη η_hi hη_hi_pos
          exact mul_le_mul_of_nonneg_left hlog_exp (by positivity)
  -- Step F: Absorb (1 + log N)^3 into N^(3 * α_log) and combine all 3 terms
  have hlog3_le : (1 + Real.log (N : ℝ)) ^ 3 ≤ C_log3 * (N : ℝ) ^ (3 * α_log) := by
    have h1 := one_add_log_le_rpow hN1 hα_log_pos
    have h2 := pow_le_pow_left₀ (by linarith) h1 3
    have h3 : ((N : ℝ) ^ α_log) ^ 3 = (N : ℝ) ^ (3 * α_log) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
    rw [mul_pow, h3] at h2
    exact h2
  have h3α_le_c0 : 3 * α_log ≤ c₀ / 2 := by
    simp only [α_log]; linarith [min_le_left (c₀ / 2) (s_high / 4)]
  have h3α_le_sh : 3 * α_log ≤ s_high / 4 := by
    simp only [α_log]; linarith [min_le_right (c₀ / 2) (s_high / 4)]
  have hbdry_term :
      (1 + Real.log (N : ℝ)) * (N : ℝ) ^ θ ≤ C_log3 * (N : ℝ) ^ (1 - c) := by
    have h1 : 1 + Real.log (N : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 3 := le_self_pow₀ h1logN_ge1 (by norm_num)
    have h2 : (N : ℝ) ^ θ * (N : ℝ) ^ (3 * α_log) ≤ (N : ℝ) ^ (1 - c) := by
      rw [← Real.rpow_add hNpos]
      apply Real.rpow_le_rpow_of_exponent_le hN1
      -- Need θ + 3*α_log ≤ 1 - c; note s_high = ((2-p)/p)*(δ₀-γ) ≤ δ₀ ≤ 1/20, so 3*α_log ≤ 1/80
      have hs_le : s_high ≤ 1 / 20 := by
        simp only [s_high]
        have h1' : (2 - p) / p ≤ 1 := (div_le_one hp0).mpr (by linarith)
        have h2' : δ₀ - γ ≤ 1 / 20 := by linarith
        nlinarith
      linarith
    calc (1 + Real.log (N : ℝ)) * (N : ℝ) ^ θ
        ≤ (1 + Real.log (N : ℝ)) ^ 3 * (N : ℝ) ^ θ :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le _)
      _ ≤ (C_log3 * (N : ℝ) ^ (3 * α_log)) * (N : ℝ) ^ θ :=
          mul_le_mul_of_nonneg_right hlog3_le (Real.rpow_nonneg hNpos.le _)
      _ = C_log3 * ((N : ℝ) ^ θ * (N : ℝ) ^ (3 * α_log)) := by ring
      _ ≤ C_log3 * (N : ℝ) ^ (1 - c) := mul_le_mul_of_nonneg_left h2 hC_log3_pos.le
  have hLow_final :
      C₀ * K_l2 * (N : ℝ) ^ (1 - c₀) * (1 + Real.log (N : ℝ)) ^ 3 ≤
        C_log3 * (C₀ * K_l2) * (N : ℝ) ^ (1 - c) := by
    have h1 : (N : ℝ) ^ (1 - c₀) * (N : ℝ) ^ (3 * α_log) ≤ (N : ℝ) ^ (1 - c) := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    calc C₀ * K_l2 * (N : ℝ) ^ (1 - c₀) * (1 + Real.log (N : ℝ)) ^ 3
        ≤ C₀ * K_l2 * (N : ℝ) ^ (1 - c₀) * (C_log3 * (N : ℝ) ^ (3 * α_log)) :=
          mul_le_mul_of_nonneg_left hlog3_le (by positivity)
      _ = C_log3 * (C₀ * K_l2) * ((N : ℝ) ^ (1 - c₀) * (N : ℝ) ^ (3 * α_log)) := by ring
      _ ≤ C_log3 * (C₀ * K_l2) * (N : ℝ) ^ (1 - c) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hHigh_final :
      Cη η_hi * K_inf ^ ((2 - p) / p) * K_l2 ^ (2 * (p - 1) / p) *
          (N : ℝ) ^ (1 - s_high + η_hi) * (1 + Real.log (N : ℝ)) ^ 3 ≤
        C_log3 * (Cη η_hi * K_inf ^ ((2 - p) / p) * K_l2 ^ (2 * (p - 1) / p)) * (N : ℝ) ^ (1 - c) := by
    have h1 : (N : ℝ) ^ (1 - s_high + η_hi) * (N : ℝ) ^ (3 * α_log) ≤ (N : ℝ) ^ (1 - c) := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by simp only [η_hi]; linarith)
    have hCη_nn := hCη η_hi hη_hi_pos
    calc Cη η_hi * K_inf ^ ((2 - p) / p) * K_l2 ^ (2 * (p - 1) / p) *
            (N : ℝ) ^ (1 - s_high + η_hi) * (1 + Real.log (N : ℝ)) ^ 3
        ≤ Cη η_hi * K_inf ^ ((2 - p) / p) * K_l2 ^ (2 * (p - 1) / p) *
            (N : ℝ) ^ (1 - s_high + η_hi) * (C_log3 * (N : ℝ) ^ (3 * α_log)) :=
          mul_le_mul_of_nonneg_left hlog3_le (by positivity)
      _ = C_log3 * (Cη η_hi * K_inf ^ ((2 - p) / p) * K_l2 ^ (2 * (p - 1) / p)) *
            ((N : ℝ) ^ (1 - s_high + η_hi) * (N : ℝ) ^ (3 * α_log)) := by ring
      _ ≤ C_log3 * (Cη η_hi * K_inf ^ ((2 - p) / p) * K_l2 ^ (2 * (p - 1) / p)) * (N : ℝ) ^ (1 - c) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  calc ∑ q ∈ Icc 1 Q0, ‖sumAP f F (y q) q (a q)‖
      ≤ (∑ q ∈ Icc 1 Q0, ‖sumAP f F (y' q) q (a q)‖) + (1 + Real.log (N : ℝ)) * (N : ℝ) ^ θ := hbdry
    _ = ‖∑ h ∈ range Ntilde, dftOn Ntilde F h * Sop h‖ + (1 + Real.log (N : ℝ)) * (N : ℝ) ^ θ := by
        rw [hSum_eq]
    _ ≤ (∑ h ∈ H_low, ‖dftOn Ntilde F h‖ * ‖Sop h‖) +
        (∑ h ∈ H_high, ‖dftOn Ntilde F h‖ * ‖Sop h‖) +
        (1 + Real.log (N : ℝ)) * (N : ℝ) ^ θ := by linarith
    _ ≤ C_log3 * (C₀ * K_l2) * (N : ℝ) ^ (1 - c) +
        C_log3 * (Cη η_hi * K_inf ^ ((2 - p) / p) * K_l2 ^ (2 * (p - 1) / p)) * (N : ℝ) ^ (1 - c) +
        C_log3 * (N : ℝ) ^ (1 - c) := by linarith
    _ = C_main * (N : ℝ) ^ (1 - c) := by simp only [C_main]; ring
    _ ≤ C * (N : ℝ) ^ (1 - c) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hNpos.le _)

/-! ## 6. Concrete Non-Vacuity Check -/

/-- Non-vacuity check: `ap_overlap_card_le` and `lcm_harmonic_cube_bound` at small concrete values. -/
theorem covering_P1_nonvacuity :
    (((Finset.Icc 1 12).filter (fun n => n ≡ 1 [MOD 2] ∧ n ≡ 1 [MOD 3])).card : ℝ) ≤
      (12 : ℝ) / ((Nat.lcm 2 3 : ℕ) : ℝ) + 1 ∧
    ∑ q1 ∈ Finset.Icc 1 3, ∑ q2 ∈ Finset.Icc 1 3, (1 : ℝ) / ((Nat.lcm q1 q2 : ℕ) : ℝ) ≤
      (1 + Real.log (3 : ℝ)) ^ 3 :=
  ⟨ap_overlap_card_le 12 2 3 1 1 (by omega) (by omega), lcm_harmonic_cube_bound 3 (by omega)⟩

end DigitSums.H1.Covering
