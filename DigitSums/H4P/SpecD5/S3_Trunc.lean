import DigitSums.H4P.SpecD5.S3_Nodes
import DigitSums.H4P.SpecD5.S3_Assemble
import DigitSums.H4P.SpecD5.LMS_SupDecay

/-! Q13046: `Step3Node → TruncWindowNode` (Steps 1–2 vector form, Step 4 Hölder, Step 5 exponents,
choice of `L`). -/

open Finset
open H4P.SpecHL H4P.SpecD5 H4P.SpecD5.LMS H4P.SpecD5.LMS.S3 H4P.SpecD5.LMS.S45 LMSExp

namespace H4P.SpecD5.LMS.S3

lemma norm_chat_le_one (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (k : ℕ) (x : ℝ) : ‖chat b γ k x‖ ≤ 1 := by
  unfold chat
  rw [norm_prod]
  calc ∏ i ∈ range k, ‖phiB b (γ - (b : ℝ) ^ i * x)‖ ≤ ∏ _i ∈ range k, (1 : ℝ) :=
        by
          gcongr with i hi
          rw [norm_phiB]
          exact H4P.HL.UR.DC.IntMCQD2.Q12275.phi_le_one b hb γ _
    _ = 1 := by simp

lemma hypH_mono (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) {p p' ω : ℝ} (hp : 1 ≤ p) (hpp : p ≤ p')
    (h : HypH b γ p ω) : HypH b γ p' ω := by
  obtain ⟨CH, hCH⟩ := h
  refine ⟨CH, fun k hk y => le_trans ?_ (hCH k hk y)⟩
  unfold Fk
  apply sum_le_sum
  intro r _
  exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (norm_chat_le_one b hb γ k _)
    (by linarith) hpp

set_option maxHeartbeats 1600000 in
/-- **`Step3Node → TruncWindowNode`** (Steps 1–2 vector form, Step 4 Hölder, Step 5 exponents, and the
choice of `L` with `Q = b^L ≥ U X^{ε₁}`). `p` is first raised slightly so that `p > 1`
(`H(p,ω)` is monotone in `p`, as `|ĉ| ≤ 1`). -/
theorem trunc_of_step3 (hS : Step3Node) : TruncWindowNode := by
  intro b γ hb hcert hGRH β₀ hβ₀ hβ₁
  obtain ⟨-, hNR, p0, ω, hp0a, hp0b, hω0, hω1, hH0⟩ := hcert
  set p : ℝ := p0 + (2 - p0 - 4 * ω) / 2 with hp
  have hgap0 : 0 < 2 - p0 - 4 * ω := by linarith
  have hp1 : 1 < p := by rw [hp]; linarith
  have hp2 : p < 2 := by rw [hp]; linarith
  have hωp : ω < (2 - p) / 4 := by rw [hp]; linarith
  have hH : HypH b γ p ω := hypH_mono b hb γ hp0a (by rw [hp]; linarith) hH0
  obtain ⟨CH0, hCH0⟩ := hH
  set CH : ℝ := max CH0 1 with hCHdef
  have hCHpos : 0 < CH := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hCHk : ∀ k : ℕ, 1 ≤ k → ∀ y : ℝ, Fk b γ p k y ≤ CH * (b : ℝ) ^ (ω * k) := fun k hk y =>
    (hCH0 k hk y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨κ, Cκ, hκ, hCκ, hsd⟩ := supdecay b hb γ hNR
  obtain ⟨C3, C4, C5, h3, h4, h5, hmain⟩ :=
    hS b γ p ω CH κ Cκ hb hp1 hp2 hω0 hωp hCHk hκ hCκ hsd
  have hp0' : 0 < p := by linarith
  have hgap : 0 < gap p ω := by unfold gap; linarith
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  obtain ⟨C, hC, hnum⟩ := final_numeric (b := 2 * (b : ℝ)) (p := p) (ω := ω) (κ := κ) (β₀ := β₀)
    (CH := CH) (C3 := C3) (C4 := C4) (C5 := C5) (by linarith) hp1 hp2.le hω0 hgap hκ hβ₀
    hCHpos h3 h4 h5
  have hd := delta'_pos hβ₀ hκ hp0' hω0 hgap
  have hsav := three_savings hβ₀ hκ hp0' hω0 hgap
  have hε0 : 0 < eps1 β₀ κ p ω := eps1_pos hβ₀ hκ hp0' hω0 hgap
  refine ⟨delta' β₀ κ p ω / 2, by positivity, C, max 2 ((192 * (b : ℝ) ^ 2) ^ (1 / β₀)), ?_⟩
  intro X hX V hV1 hV2 θ
  have hX2 : 2 ≤ X := le_trans (le_max_left _ _) hX
  have hX0 : 0 < X := by linarith
  have hXb : 192 * (b : ℝ) ^ 2 ≤ X ^ β₀ := by
    have h1 : (192 * (b : ℝ) ^ 2) ^ (1 / β₀) ≤ X := le_trans (le_max_right _ _) hX
    calc 192 * (b : ℝ) ^ 2 = ((192 * (b : ℝ) ^ 2) ^ (1 / β₀)) ^ β₀ := by
          rw [← Real.rpow_mul (by positivity)]; field_simp; simp
      _ ≤ X ^ β₀ := Real.rpow_le_rpow (by positivity) h1 hβ₀.le
  have hV12 : 192 ≤ V := by nlinarith [hXb.trans hV1]
  set U : ℕ := ⌊V / 6⌋₊ with hUdef
  have hUlow : V / 12 ≤ (U : ℝ) := by
    have := Nat.lt_floor_add_one (V / 6)
    rw [← hUdef] at this
    linarith
  have hUX : (U : ℝ) ≤ X := by
    have : (U : ℝ) ≤ V / 6 := Nat.floor_le (by linarith)
    linarith
  have hXU : X ^ β₀ ≤ 12 * (U : ℝ) := by linarith
  have hU16R : 16 * (b : ℝ) ^ 2 ≤ (U : ℝ) := by nlinarith [hXb.trans hV1]
  have hU16 : 16 * b ^ 2 ≤ U := by exact_mod_cast hU16R
  have hU1 : (1 : ℝ) ≤ U := by nlinarith
  set ε := eps1 β₀ κ p ω with hε
  have hXε : 1 ≤ X ^ ε := Real.one_le_rpow (by linarith) hε0.le
  set t : ℝ := (U : ℝ) * X ^ ε with ht
  have ht1 : 1 ≤ t := by rw [ht]; nlinarith
  have hceil : 1 < ⌈t⌉₊ := by
    have : (2 : ℝ) ≤ t := by rw [ht]; nlinarith [hb2]
    have h2 : 2 ≤ ⌈t⌉₊ := by
      have := this.trans (Nat.le_ceil t)
      exact_mod_cast this
    omega
  set L := Nat.clog b ⌈t⌉₊ with hLdef
  have hbL1 : 1 < b := by omega
  have hL0 : 1 ≤ L := Nat.clog_pos hbL1 hceil
  have hL1 : t ≤ (b : ℝ) ^ L := by
    have := Nat.le_pow_clog hbL1 ⌈t⌉₊
    have h2 : (⌈t⌉₊ : ℝ) ≤ (b : ℝ) ^ L := by exact_mod_cast this
    exact (Nat.le_ceil t).trans h2
  have hL2 : (b : ℝ) ^ L ≤ 2 * (b : ℝ) * U * X ^ ε := by
    have h1 := Nat.pow_pred_clog_lt_self b hceil
    have h2 : (b : ℝ) ^ (L - 1) < ⌈t⌉₊ := by exact_mod_cast h1
    have h3 : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith)
    have h4 : (b : ℝ) ^ L = b * (b : ℝ) ^ (L - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [h4]
    have hb0 : (0 : ℝ) < b := by linarith
    calc (b : ℝ) * (b : ℝ) ^ (L - 1) ≤ b * (t + 1) := by
          apply mul_le_mul_of_nonneg_left (by linarith) hb0.le
      _ ≤ 2 * (b : ℝ) * t := by nlinarith
      _ = 2 * (b : ℝ) * U * X ^ ε := by rw [ht]; ring
  have hUL : U ≤ b ^ L := by
    have : (U : ℝ) ≤ (b : ℝ) ^ L := by nlinarith
    exact_mod_cast this
  refine ⟨L, ?_, ?_⟩
  · have h1 : X ^ (delta' β₀ κ p ω / 2) ≤ X ^ ε :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hsav.1])
    calc (U : ℝ) * X ^ (delta' β₀ κ p ω / 2) ≤ U * X ^ ε := by gcongr
      _ ≤ (b : ℝ) ^ L := hL1
  · rw [windowSqT_eq_norm b hb γ X U L θ]
    have hε1 : ε ≤ 1 := by
      have h1 := eps1_le_gap hβ₀ hκ hp0' hω0 hgap
      have h2 : gap p ω / (8 * (ω + p)) ≤ 1 := by
        rw [div_le_one (by linarith)]
        unfold gap; linarith
      have h3 : β₀ * (gap p ω / (8 * (ω + p))) ≤ 1 := by nlinarith [div_nonneg hgap.le (by linarith : (0:ℝ) ≤ 8 * (ω + p))]
      rw [hε]; linarith
    have hQX : (b : ℝ) ^ L ≤ 2 * (b : ℝ) * U * X := by
      have h1 : X ^ ε ≤ X := by
        calc X ^ ε ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hε1
          _ = X := Real.rpow_one X
      calc (b : ℝ) ^ L ≤ 2 * (b : ℝ) * U * X ^ ε := hL2
        _ ≤ 2 * (b : ℝ) * U * X := by gcongr
    obtain ⟨M, hM1, hM2, hM3⟩ := hmain X U L θ hX2 hU16 hUX hUL hQX hL0
    have hlog0 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    have hlog4 : 0 ≤ Real.log (4 * X) := Real.log_nonneg (by linarith)
    have hA1 : 0 ≤ C3 * X * (U : ℝ) ^ (3 / 2 : ℝ) * Real.log (2 * X) ^ 4 := by positivity
    have hdec : ∑ h ∈ range (b ^ L), chat b γ L ((h : ℝ) / (b : ℝ) ^ L) •
        wv (lmsSet X) (coefA (θ + (h : ℝ) / (b : ℝ) ^ L)) U (⌊4 * X⌋₊ + 1 + U) =
        ∑ h ∈ range (b ^ L), chat b γ L ((h : ℝ) / (b : ℝ) ^ L) •
          ((wv (lmsSet X) (coefA (θ + (h : ℝ) / (b : ℝ) ^ L)) U (⌊4 * X⌋₊ + 1 + U) - M h) + M h) := by
      simp
    rw [hdec]
    have hv := vec_step4 (range (b ^ L)) (fun h => chat b γ L ((h : ℝ) / (b : ℝ) ^ L))
      (fun h => wv (lmsSet X) (coefA (θ + (h : ℝ) / (b : ℝ) ^ L)) U (⌊4 * X⌋₊ + 1 + U) - M h) M
      hp1 hp2.le hA1 hM1
    have hsumP : ∑ h ∈ range (b ^ L), ‖chat b γ L ((h : ℝ) / (b : ℝ) ^ L)‖ ^ p ≤
        CH * ((b : ℝ) ^ L) ^ ω := by
      have h0 := hCHk L hL0 0
      have e : (b : ℝ) ^ (ω * L) = ((b : ℝ) ^ L) ^ ω := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
      rw [e] at h0
      simpa [Fk] using h0
    have hnn : 0 ≤ ∑ h ∈ range (b ^ L), ‖chat b γ L ((h : ℝ) / (b : ℝ) ^ L)‖ ^ p :=
      sum_nonneg fun h _ => by positivity
    have hnnE : 0 ≤ ∑ h ∈ range (b ^ L),
        ‖wv (lmsSet X) (coefA (θ + (h : ℝ) / (b : ℝ) ^ L)) U (⌊4 * X⌋₊ + 1 + U) - M h‖ ^ 2 :=
      sum_nonneg fun h _ => by positivity
    have hQ0 : (0 : ℝ) < (b : ℝ) ^ L := by positivity
    have hpa : 0 ≤ (2 - p) / p := div_nonneg (by linarith) hp0'.le
    have hpc : 0 ≤ 2 * (p - 1) / p := div_nonneg (by linarith) hp0'.le
    have hT : (∑ h ∈ range (b ^ L), ‖chat b γ L ((h : ℝ) / (b : ℝ) ^ L)‖ ^ p) ^ (2 / p) *
        (C3 * X * (U : ℝ) ^ (3 / 2 : ℝ) * Real.log (2 * X) ^ 4) ^ ((2 - p) / p) *
        (∑ h ∈ range (b ^ L),
          ‖wv (lmsSet X) (coefA (θ + (h : ℝ) / (b : ℝ) ^ L)) U (⌊4 * X⌋₊ + 1 + U) - M h‖ ^ 2) ^
            (2 * (p - 1) / p) ≤
        (CH * ((b : ℝ) ^ L) ^ ω) ^ (2 / p) *
        (C3 * X * (U : ℝ) ^ (3 / 2 : ℝ) * Real.log (2 * X) ^ 4) ^ ((2 - p) / p) *
        (C4 * X * ((b : ℝ) ^ L) * U * Real.log (4 * X)) ^ (2 * (p - 1) / p) := by
      have s1 := Real.rpow_le_rpow hnn hsumP (by positivity : (0 : ℝ) ≤ 2 / p)
      have s3 := Real.rpow_le_rpow hnnE hM2 hpc
      gcongr
    have hT3 : (∑ h ∈ range (b ^ L), ‖chat b γ L ((h : ℝ) / (b : ℝ) ^ L)‖ * ‖M h‖) ^ 2 ≤
        (C5 * X ^ (1 / 2 : ℝ) * ((b : ℝ) ^ L) ^ (1 - κ / 2) * Real.log (2 * X) ^ 3) ^ 2 :=
      pow_le_pow_left₀ (sum_nonneg fun h _ => by positivity) hM3 2
    have hfin := hnum X U ((b : ℝ) ^ L) hX2 hU1 (by nlinarith) hL2 hXU
    linarith


/-- **`Spec_thm_lms_all_scales` from the Step 3 claims.** -/
theorem lms_all_scales_of_step3 (hS : Step3Node) : Spec_thm_lms_all_scales :=
  lms_all_scales_of_trunc (trunc_of_step3 hS)

end H4P.SpecD5.LMS.S3

#print axioms H4P.SpecD5.LMS.S3.lms_all_scales_of_step3
#print axioms H4P.SpecD5.LMS.S3.trunc_of_step3
#print axioms H4P.SpecD5.LMS.S3.hypH_mono
