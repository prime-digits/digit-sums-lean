import DigitSums.H4P.SpecD5.SublatShifted
import DigitSums.H4P.SpecD5.SublatKS

/-!
# Q13145: the zero-`K`-loss carry contraction (`thm:carry-contraction`, Paper 4 App. M).

Part A: exact integer-frequency identity `∑_u |ĝ_W(u)|² e(vKu/N) = A_W((Kv) mod N)`.
Part B: log-free Fejér-sum bound `∑_u |ĝ|² K_S(Ku/b^W - φ) ≤ (2/S) ∑_{v<S} |A_W((Kv) mod b^W)|`.
Part C: fibre count with bound `b²` (window starting at 0) and the averaged automaton bound.
Part D: clauses (i)-(iii) of the frozen `Spec_thm_carry_contraction`.
-/

open Finset
open scoped BigOperators

namespace H4P.SpecD5
open H4P.SpecHL

/-! ### Part A -/

theorem Tint (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W K v : ℕ) :
    ∑ u ∈ range (b ^ W), ((‖ghat b γ W (u : ℤ)‖ ^ 2 : ℝ) : ℂ) *
        e (((v : ℝ) * (K : ℝ)) * (u : ℝ) / ((b ^ W : ℕ) : ℝ))
      = autoA b γ W ((K * v) % b ^ W) := by
  have hN : 0 < b ^ W := pow_pos (by omega) W
  have hNc : ((b ^ W : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [T_eq b hb γ W ((v : ℝ) * (K : ℝ))]
  have hker : ∀ d ∈ range (b ^ W),
      (1 / ((b ^ W : ℕ) : ℂ)) * ∑ u ∈ range (b ^ W),
          e ((((v : ℝ) * (K : ℝ) - (d : ℝ)) / ((b ^ W : ℕ) : ℝ)) * (u : ℝ))
        = if ((b ^ W : ℕ) : ℤ) ∣ ((d : ℤ) - ((K * v : ℕ) : ℤ)) then 1 else 0 := by
    intro d _
    have hq : ∀ u ∈ range (b ^ W),
        e ((((v : ℝ) * (K : ℝ) - (d : ℝ)) / ((b ^ W : ℕ) : ℝ)) * (u : ℝ))
          = e (-((((d : ℤ) - ((K * v : ℕ) : ℤ) : ℤ) : ℝ) * (u : ℝ) / ((b ^ W : ℕ) : ℝ))) := by
      intro u _
      congr 1
      push_cast
      ring
    rw [sum_congr rfl hq, orth_int (b ^ W) hN]
    split_ifs
    · field_simp
    · simp
  rw [sum_congr rfl (fun d hd => by rw [hker d hd])]
  rw [Finset.sum_eq_single ((K * v) % b ^ W)]
  · have : ((b ^ W : ℕ) : ℤ) ∣ ((((K * v) % b ^ W : ℕ) : ℤ) - ((K * v : ℕ) : ℤ)) := by
      have h := Nat.mod_modEq (K * v) (b ^ W)
      have h2 : (((K * v) % b ^ W : ℕ) : ℤ) ≡ ((K * v : ℕ) : ℤ) [ZMOD ((b ^ W : ℕ) : ℤ)] :=
        Int.natCast_modEq_iff.mpr h
      exact Int.modEq_iff_dvd.mp h2.symm
    rw [if_pos this, mul_one]
  · intro d hd hne
    rw [if_neg, mul_zero]
    intro hdvd
    apply hne
    have hd' : d < b ^ W := mem_range.mp hd
    have h2 : (((K * v : ℕ)) : ℤ) ≡ (d : ℤ) [ZMOD ((b ^ W : ℕ) : ℤ)] := Int.modEq_iff_dvd.mpr hdvd
    have h3 : (K * v) ≡ d [MOD b ^ W] := Int.natCast_modEq_iff.mp h2
    have h4 : (K * v) % b ^ W = d % b ^ W := h3
    rw [h4, Nat.mod_eq_of_lt hd']
  · intro h; exact absurd (mem_range.mpr (Nat.mod_lt _ hN)) h

theorem autoA_zero (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W : ℕ) : autoA b γ W 0 = 1 := by
  have hN : 0 < b ^ W := pow_pos (by omega) W
  unfold autoA
  have : ∀ x ∈ range (b ^ W), e (γ * ((sb b (((x + 0) % b ^ W : ℕ) : ℤ) : ℝ) - (sb b (x : ℤ) : ℝ))) = 1 := by
    intro x hx
    have : (x + 0) % b ^ W = x := Nat.mod_eq_of_lt (mem_range.mp hx)
    rw [this]; simp [e]
  rw [sum_congr rfl this]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  have hc : ((b : ℂ) ^ W) ≠ 0 := by
    have : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    exact pow_ne_zero _ this
  push_cast
  field_simp

/-- Parseval for `ĝ_W`: `∑_u |ĝ_W(u)|² = 1`. -/
theorem ghat_parseval (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W : ℕ) :
    ∑ u ∈ range (b ^ W), ‖ghat b γ W (u : ℤ)‖ ^ 2 = 1 := by
  have h := Tint b hb γ W 1 0
  simp only [Nat.cast_zero, zero_mul, mul_zero, Nat.zero_mod] at h
  rw [autoA_zero b hb γ W] at h
  have h2 : ∑ u ∈ range (b ^ W), ((‖ghat b γ W (u : ℤ)‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]
    refine sum_congr rfl (fun u _ => ?_)
    simp [e]
  exact_mod_cast (by rw [← Complex.ofReal_sum] at h2; exact h2 : ((∑ u ∈ range (b ^ W), ‖ghat b γ W (u : ℤ)‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ))

/-! ### Part B -/

theorem Tz_int_norm (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W K v : ℕ) :
    ‖Tz b γ W (K : ℝ) (v : ℤ)‖ = ‖autoA b γ W ((K * v) % b ^ W)‖ := by
  rw [← Tint b hb γ W K v]
  unfold Tz
  congr 1

theorem KS_sum_exact (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W K S : ℕ) (hS : 1 ≤ S) (φ : ℝ) :
    ∑ u ∈ range (b ^ W), ‖ghat b γ W (u : ℤ)‖ ^ 2 *
        KS S ((K : ℝ) * (u : ℝ) / (b : ℝ) ^ W - φ)
      ≤ (2 / (S : ℝ)) * ∑ v ∈ range S, ‖autoA b γ W ((K * v) % b ^ W)‖ := by
  have hN : 0 < b ^ W := pow_pos (by omega) W
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  set α : ℝ := (K : ℝ) with hα
  set Z : ℝ := ∑ u ∈ range (b ^ W), ‖ghat b γ W (u : ℤ)‖ ^ 2 *
        KS S ((K : ℝ) * (u : ℝ) / (b : ℝ) ^ W - φ) with hZ
  have hθ : ∀ u : ℕ, (K : ℝ) * (u : ℝ) / (b : ℝ) ^ W = α * (u : ℝ) / ((b ^ W : ℕ) : ℝ) := by
    intro u
    rw [hα]; push_cast; ring
  have hZc : (Z : ℂ) = (1 / (S : ℂ)) ^ 2 * ∑ s ∈ range S, ∑ s' ∈ range S,
      (e (-((((s : ℤ) - (s' : ℤ) : ℤ) : ℝ) * φ)) * Tz b γ W α ((s : ℤ) - (s' : ℤ))) := by
    rw [hZ, Complex.ofReal_sum]
    have h1 : ∀ u ∈ range (b ^ W), (((‖ghat b γ W (u : ℤ)‖ ^ 2 *
        KS S ((K : ℝ) * (u : ℝ) / (b : ℝ) ^ W - φ) : ℝ)) : ℂ)
        = (1 / (S : ℂ)) ^ 2 * ∑ s ∈ range S, ∑ s' ∈ range S,
          (((‖ghat b γ W (u : ℤ)‖ ^ 2 : ℝ) : ℂ) *
            (e (-((((s : ℤ) - (s' : ℤ) : ℤ) : ℝ) * φ)) *
              e ((((s : ℤ) - (s' : ℤ) : ℤ) : ℝ) * α * (u : ℝ) / ((b ^ W : ℕ) : ℝ)))) := by
      intro u _
      rw [Complex.ofReal_mul, KS_expand, hθ u]
      rw [mul_comm, mul_assoc]
      refine congrArg (fun z => (1 / (S : ℂ)) ^ 2 * z) ?_
      rw [mul_comm, Finset.mul_sum]
      refine sum_congr rfl (fun s _ => ?_)
      rw [Finset.mul_sum]
      refine sum_congr rfl (fun s' _ => ?_)
      rw [← e_add]
      congr 2
      push_cast; ring
    rw [sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
    refine congrArg (fun z => (1 / (S : ℂ)) ^ 2 * z) ?_
    refine sum_congr rfl (fun s _ => ?_)
    rw [Finset.sum_comm]
    refine sum_congr rfl (fun s' _ => ?_)
    unfold Tz
    rw [Finset.mul_sum]
    refine sum_congr rfl (fun u _ => ?_)
    ring
  have hZle : Z ≤ (1 / (S : ℝ)) ^ 2 * ∑ s ∈ range S, ∑ s' ∈ range S,
      ‖Tz b γ W α (((s : ℤ) - (s' : ℤ)).natAbs : ℤ)‖ := by
    have h0 : Z ≤ ‖(Z : ℂ)‖ := by
      rw [Complex.norm_real]; exact le_trans (le_abs_self Z) (by simp [Real.norm_eq_abs])
    refine h0.trans ?_
    rw [hZc, norm_mul, norm_pow, norm_div, norm_one, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans (sum_le_sum (fun s _ => ?_))
    refine (norm_sum_le _ _).trans (sum_le_sum (fun s' _ => ?_))
    rw [norm_mul, norm_e, one_mul, Tz_norm_natAbs]
  set F : ℕ → ℝ := fun v => ‖Tz b γ W α (v : ℤ)‖ with hF
  have hF0 : ∀ v, 0 ≤ F v := fun v => norm_nonneg _
  have hpc := pair_count S F hF0
  have hFe : ∀ v, F v = ‖autoA b γ W ((K * v) % b ^ W)‖ := fun v => Tz_int_norm b hb γ W K v
  calc Z ≤ (1 / (S : ℝ)) ^ 2 * ∑ s ∈ range S, ∑ s' ∈ range S, F (((s : ℤ) - s').natAbs) := hZle
    _ ≤ (1 / (S : ℝ)) ^ 2 * (2 * S * ∑ v ∈ range S, F v) :=
        mul_le_mul_of_nonneg_left hpc (by positivity)
    _ = (2 / (S : ℝ)) * ∑ v ∈ range S, ‖autoA b γ W ((K * v) % b ^ W)‖ := by
        rw [sum_congr rfl (fun v _ => hFe v)]
        field_simp

/-! ### Part C -/

/-- fibres of the middle block have at most `b²` elements (window starting at `0`). -/
theorem fiber0 (b : ℕ) (hb : 2 ≤ b) (m L S K : ℕ)
    (hKm : b ^ m ≤ K) (hKM : K < b ^ (m + 1)) (hS : S < b ^ (L + 1)) (r : ℕ) :
    ((range S).filter (fun v => (K * v / b ^ m) % b ^ L = r)).card ≤ b ^ 2 := by
  have hb0 : 0 < b := by omega
  have hc : 0 < b ^ m := pow_pos hb0 m
  have hbL : 0 < b ^ L := pow_pos hb0 L
  set c := b ^ m with hcdef
  set F : ℕ → ℕ := fun v => K * v / c with hF
  have hmono : ∀ v w, v < w → F v < F w := by
    intro v w hvw
    obtain ⟨d, rfl⟩ : ∃ d, w = v + d := ⟨w - v, by omega⟩
    have h1 : c ≤ K * d := by
      calc c = c * 1 := by ring
        _ ≤ K * d := Nat.mul_le_mul hKm (by omega)
    have h2 : K * v + c ≤ K * (v + d) := by rw [mul_add]; omega
    have h3 : (K * v + c) / c = K * v / c + 1 := by
      rw [Nat.add_div_right _ hc]
    simp only [hF]
    have := Nat.div_le_div_right (c := c) h2
    omega
  have hrange : ∀ v ∈ range S, F v / b ^ L < b ^ 2 := by
    intro v hv
    have hvS : v < S := mem_range.mp hv
    rw [Nat.div_lt_iff_lt_mul hbL]
    simp only [hF]
    rw [Nat.div_lt_iff_lt_mul hc]
    have hv' : v ≤ b ^ (L + 1) := by omega
    have h1 : K * v ≤ K * b ^ (L + 1) := Nat.mul_le_mul_left _ hv'
    have h2 : K * b ^ (L + 1) < b ^ (m + 1) * b ^ (L + 1) :=
      Nat.mul_lt_mul_of_pos_right hKM (pow_pos hb0 _)
    have h3 : b ^ (m + 1) * b ^ (L + 1) = b ^ 2 * b ^ L * c := by
      rw [hcdef, pow_succ, pow_succ]; ring
    calc K * v < b ^ 2 * b ^ L * c := by omega
      _ = b ^ 2 * b ^ L * c := rfl
      _ = b ^ 2 * b ^ L * c := rfl
  have hcard : ((range S).filter (fun v => F v % b ^ L = r)).card ≤ (range (b ^ 2)).card := by
    apply Finset.card_le_card_of_injOn (fun v => F v / b ^ L)
    · intro v hv
      simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_range] at hv
      simpa using hrange v (mem_range.mpr hv.1)
    · intro v hv w hw hvw
      simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_range] at hv hw
      have e1 := Nat.div_add_mod (F v) (b ^ L)
      have e2 := Nat.div_add_mod (F w) (b ^ L)
      have hFeq : F v = F w := by
        simp only at hvw
        rw [← e1, ← e2, hvw, hv.2, hw.2]
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact absurd hFeq (hmono v w h).ne
      · exact absurd hFeq (hmono w v h).ne'
  simpa using hcard

theorem avg0 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W K S : ℕ) (hS : 1 ≤ S) (hK : 1 ≤ K)
    (hKS : K * S ≤ b ^ W) :
    (1 / (S : ℝ)) * ∑ v ∈ range S, ‖autoA b γ W ((K * v) % b ^ W)‖
      ≤ (b : ℝ) ^ 2 * lambda3bar b γ ^ (Nat.log b S / 3) := by
  have hb0 : 0 < b := by omega
  have hb1 : 1 < b := by omega
  have hNpos : 0 < b ^ W := pow_pos hb0 _
  set m := Nat.log b K with hm
  set L := Nat.log b S with hL
  have hm1 : b ^ m ≤ K := Nat.pow_log_le_self b (by omega)
  have hm2 : K < b ^ (m + 1) := Nat.lt_pow_succ_log_self hb1 _
  have hL1 : b ^ L ≤ S := Nat.pow_log_le_self b (by omega)
  have hL2 : S < b ^ (L + 1) := Nat.lt_pow_succ_log_self hb1 _
  have hmL : m + L ≤ W := by
    have : b ^ (m + L) ≤ b ^ W := by
      rw [pow_add]; exact (Nat.mul_le_mul hm1 hL1).trans hKS
    exact (Nat.pow_le_pow_iff_right hb1).1 this
  have hdvd : b ^ (m + L) ∣ b ^ W := pow_dvd_pow b hmL
  set f : ℕ → ℝ := fun r => norm1 (prodFrom b γ r 0 L) with hf
  have hfnn : ∀ r, 0 ≤ f r := fun r => norm1_nonneg' _
  set g : ℕ → ℕ := fun v => ((K * v) / b ^ m) % b ^ L with hg
  have hpt : ∀ v, ‖autoA b γ W ((K * v) % b ^ W)‖ ≤ f (g v) := by
    intro v
    refine (autoA_norm_le b hb γ W m L _ hmL).trans ?_
    rw [prodFrom_block b hb γ, mod_div_mod_eq b m L _ _ hdvd hNpos]
  have hsum1 : ∑ v ∈ range S, ‖autoA b γ W ((K * v) % b ^ W)‖ ≤
      ∑ v ∈ range S, f (g v) := Finset.sum_le_sum (fun v _ => hpt v)
  have hmaps : ∀ v ∈ range S, g v ∈ range (b ^ L) := by
    intro v _
    exact mem_range.mpr (Nat.mod_lt _ (pow_pos hb0 L))
  have hfib : ∑ v ∈ range S, f (g v) =
      ∑ r ∈ range (b ^ L), (((range S).filter (fun v => g v = r)).card : ℝ) * f r := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2])]
    simp
  have hcard : ∀ r, (((range S).filter (fun v => g v = r)).card : ℝ) ≤ (b : ℝ) ^ 2 := by
    intro r
    have h1 : ((range S).filter (fun v => g v = r)).card ≤ b ^ 2 :=
      fiber0 b hb m L S K hm1 hm2 hL2 r
    exact_mod_cast h1
  have hsum2 : ∑ v ∈ range S, f (g v) ≤ (b : ℝ) ^ 2 * ∑ r ∈ range (b ^ L), f r := by
    rw [hfib, Finset.mul_sum]
    exact Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_right (hcard r) (hfnn r))
  have hT2 := sum_norm1_prodFrom_le b hb γ L
  have hlam : 0 < lambda3bar b γ := lt_trans (by positivity) (lambda3bar_gt b hb γ)
  have hSpos : (0 : ℝ) < S := by exact_mod_cast hS
  have hbL : (b : ℝ) ^ L ≤ S := by exact_mod_cast hL1
  have hlp : 0 ≤ lambda3bar b γ ^ (L / 3) := by positivity
  have hb2 : (0 : ℝ) ≤ (b : ℝ) ^ 2 := by positivity
  calc (1 / (S : ℝ)) * ∑ v ∈ range S, ‖autoA b γ W ((K * v) % b ^ W)‖
      ≤ (1 / (S : ℝ)) * ((b : ℝ) ^ 2 * ((b : ℝ) ^ L * lambda3bar b γ ^ (L / 3))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc _ ≤ ∑ v ∈ range S, f (g v) := hsum1
          _ ≤ (b : ℝ) ^ 2 * ∑ r ∈ range (b ^ L), f r := hsum2
          _ ≤ _ := mul_le_mul_of_nonneg_left hT2 hb2
    _ = (b : ℝ) ^ 2 * lambda3bar b γ ^ (L / 3) * ((b : ℝ) ^ L / S) := by
        field_simp
    _ ≤ (b : ℝ) ^ 2 * lambda3bar b γ ^ (L / 3) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_one hSpos]; exact hbL
    _ = _ := by ring

/-- **clause (ii)** of `thm:carry-contraction`: no logarithm, no `K`-loss. -/
theorem KS_sum_clause_ii (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W K S : ℕ) (hS : 1 ≤ S) (hK : 1 ≤ K)
    (hKS : K * S ≤ b ^ W) (φ : ℝ) :
    ∑ u ∈ range (b ^ W), ‖ghat b γ W (u : ℤ)‖ ^ 2 *
        KS S ((K : ℝ) * (u : ℝ) / (b : ℝ) ^ W - φ)
      ≤ 2 * (b : ℝ) ^ 2 * (lambda3bar b γ)⁻¹ * (S : ℝ) ^ (-kappaAuto b γ) := by
  have h1 := KS_sum_exact b hb γ W K S hS φ
  have h2 := avg0 b hb γ W K S hS hK hKS
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have h3 := lambda3_decay b hb γ S hS
  have hb2 : (0 : ℝ) ≤ (b : ℝ) ^ 2 := by positivity
  have h4 : (2 / (S : ℝ)) * ∑ v ∈ range S, ‖autoA b γ W ((K * v) % b ^ W)‖
      = 2 * ((1 / (S : ℝ)) * ∑ v ∈ range S, ‖autoA b γ W ((K * v) % b ^ W)‖) := by ring
  rw [h4] at h1
  refine h1.trans ?_
  calc 2 * ((1 / (S : ℝ)) * ∑ v ∈ range S, ‖autoA b γ W ((K * v) % b ^ W)‖)
      ≤ 2 * ((b : ℝ) ^ 2 * lambda3bar b γ ^ (Nat.log b S / 3)) := by linarith
    _ ≤ 2 * ((b : ℝ) ^ 2 * ((lambda3bar b γ)⁻¹ * (S : ℝ) ^ (-kappaAuto b γ))) := by
        gcongr
    _ = _ := by ring

end H4P.SpecD5

#print axioms H4P.SpecD5.KS_sum_clause_ii
#print axioms H4P.SpecD5.ghat_parseval
