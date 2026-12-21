import DigitSums.H4P.SpecD5.SublatAuto
import DigitSums.H4P.SpecD5.SublatLam

/-! Q13048 fork D: fibre counting for the middle digit block and the averaged automaton bound
(`avg_autoA_le`, last paragraph of the proof of `cor:shifted-sublattice-contraction`). -/

open Finset
open scoped BigOperators

namespace H4P.SpecD5
open H4P.SpecHL

theorem norm1_nonneg' (M : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ norm1 M := by
  unfold norm1
  exact le_max_of_le_left (by positivity)

/-- `x % N / b^m % b^L = x / b^m % b^L` when `b^(m+L) ∣ N`. -/
theorem mod_div_mod_eq (b m L N x : ℕ) (hN : b ^ (m + L) ∣ N) (hNpos : 0 < N) :
    x % N / b ^ m % b ^ L = x / b ^ m % b ^ L := by
  have h1 : x % N % b ^ (m + L) = x % b ^ (m + L) := Nat.mod_mod_of_dvd x hN
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← pow_add, h1]

/-- Fibres of the middle digit block have at most `b^2 + 1` elements. -/
theorem fiber_card (b : ℕ) (hb : 2 ≤ b) (m L S j K P : ℕ) (hP : 0 < P)
    (hKm : b ^ m * P ≤ K) (hKM : K < b ^ (m + 1) * P) (hS : S < b ^ (L + 1)) (r : ℕ) :
    ((range S).filter (fun v => ((K * v / P + j) / b ^ m) % b ^ L = r)).card ≤ b ^ 2 + 1 := by
  have hb0 : 0 < b := by omega
  have hc : 0 < b ^ m := pow_pos hb0 m
  have hbL : 0 < b ^ L := pow_pos hb0 L
  set c := b ^ m with hcdef
  set F : ℕ → ℕ := fun v => (K * v / P + j) / c with hF
  -- growth of h
  have hgrow : ∀ v d, K * v / P + c * d ≤ K * (v + d) / P := by
    intro v d
    have h1 : K * v / P + K * d / P ≤ (K * v + K * d) / P := Nat.add_div_le_add_div _ _ _
    have h2 : c * d ≤ K * d / P := by
      rw [Nat.le_div_iff_mul_le hP]
      calc c * d * P = (c * P) * d := by ring
        _ ≤ K * d := Nat.mul_le_mul_right _ hKm
    have : K * (v + d) = K * v + K * d := by ring
    rw [this]; omega
  have hmono : StrictMonoOn F (↑(range S) : Set ℕ) := by
    intro v _ w _ hvw
    obtain ⟨d, rfl⟩ : ∃ d, w = v + d := ⟨w - v, by omega⟩
    have hd : 1 ≤ d := by omega
    have h1 := hgrow v d
    have h2 : c ≤ c * d := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : (K * v / P + j) / c + 1 ≤ (K * (v + d) / P + j) / c := by
      rw [← Nat.add_div_right _ hc]
      exact Nat.div_le_div_right (by omega)
    simp only [hF]; omega
  -- range of F
  have hF0 : F 0 = j / c := by simp [hF]
  have hrange : ∀ v ∈ range S, F v < F 0 + b ^ 2 * b ^ L := by
    intro v hv
    have hvS : v < S := mem_range.mp hv
    rw [hF0]
    simp only [hF]
    rw [Nat.div_lt_iff_lt_mul hc]
    have hh : K * v / P ≤ b ^ (m + 1) * v := by
      have : K * v / P * P ≤ K * v := Nat.div_mul_le_self _ _
      have h2 : K * v ≤ b ^ (m + 1) * P * v := Nat.mul_le_mul_right _ hKM.le
      have h3 : K * v / P * P ≤ b ^ (m + 1) * v * P := by nlinarith
      exact Nat.le_of_mul_le_mul_right h3 hP
    have hA : b ^ (m + 1) = c * b := by rw [hcdef, pow_succ]
    have hB : b ^ (L + 1) = b ^ L * b := pow_succ _ _
    have hcA : c ≤ b ^ (m + 1) := by rw [hA]; nlinarith
    have hAB : b ^ (m + 1) * (v + 1) ≤ b ^ (m + 1) * (b ^ (L + 1) - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hApos : 0 < b ^ (m + 1) := pow_pos hb0 _
    have hBpos : 0 < b ^ (L + 1) := pow_pos hb0 _
    have hAB2 : b ^ (m + 1) * (b ^ (L + 1) - 1) + b ^ (m + 1) ≤ b ^ (m + 1) * b ^ (L + 1) := by
      have : b ^ (m + 1) * (b ^ (L + 1) - 1) + b ^ (m + 1) = b ^ (m + 1) * b ^ (L + 1) := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    have hprod : b ^ (m + 1) * b ^ (L + 1) = b ^ 2 * b ^ L * c := by
      rw [hA, hB]; ring
    have hjd := Nat.div_add_mod j c
    have hjm := Nat.mod_lt j hc
    have hX : K * v / P + c ≤ b ^ 2 * b ^ L * c := by
      have : b ^ (m + 1) * (v + 1) = b ^ (m + 1) * v + b ^ (m + 1) := by ring
      nlinarith
    nlinarith
  have hq : ∀ v ∈ range S, F v / b ^ L ∈ Finset.Icc (F 0 / b ^ L) (F 0 / b ^ L + b ^ 2) := by
    intro v hv
    rw [Finset.mem_Icc]
    constructor
    · apply Nat.div_le_div_right
      have hS0 : 0 < S := by have := mem_range.mp hv; omega
      have := hmono.monotoneOn (by simpa using hS0 : (0 : ℕ) ∈ (↑(range S) : Set ℕ))
        (by exact_mod_cast hv) (Nat.zero_le v)
      exact this
    · have h1 := hrange v hv
      calc F v / b ^ L ≤ (F 0 + b ^ 2 * b ^ L) / b ^ L := Nat.div_le_div_right h1.le
        _ = F 0 / b ^ L + b ^ 2 := by rw [Nat.add_mul_div_right _ _ hbL]
  have hcard : ((range S).filter (fun v => F v % b ^ L = r)).card ≤
      (Finset.Icc (F 0 / b ^ L) (F 0 / b ^ L + b ^ 2)).card := by
    apply Finset.card_le_card_of_injOn (fun v => F v / b ^ L)
    · intro v hv
      simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_range] at hv
      exact hq v (mem_range.mpr hv.1)
    · intro v hv w hw hvw
      simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_range] at hv hw
      have e1 := Nat.div_add_mod (F v) (b ^ L)
      have e2 := Nat.div_add_mod (F w) (b ^ L)
      have hFeq : F v = F w := by
        simp only at hvw
        rw [← e1, ← e2, hvw, hv.2, hw.2]
      exact hmono.injOn (by simpa using hv.1) (by simpa using hw.1) hFeq
  have h3 : F 0 / b ^ L + b ^ 2 + 1 - F 0 / b ^ L = b ^ 2 + 1 := by omega
  rw [Nat.card_Icc, h3] at hcard
  exact hcard

theorem avg_autoA_le (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W0 r1 K S j : ℕ) (hS : 1 ≤ S)
    (hK : b ^ r1 ≤ K) (hKS : K * S ≤ b ^ (W0 + r1)) :
    (1 / (S : ℝ)) * ∑ v ∈ range S, ‖autoA b γ W0 ((K * v / b ^ r1 + j) % b ^ W0)‖
      ≤ 2 * (b : ℝ) ^ 2 * lambda3bar b γ ^ (Nat.log b S / 3) := by
  have hb0 : 0 < b := by omega
  have hb1 : 1 < b := by omega
  have hP : 0 < b ^ r1 := pow_pos hb0 _
  have hNpos : 0 < b ^ W0 := pow_pos hb0 _
  set P := b ^ r1 with hPdef
  have hK'1 : 1 ≤ K / P := (Nat.le_div_iff_mul_le hP).2 (by simpa using hK)
  set m := Nat.log b (K / P) with hm
  set L := Nat.log b S with hL
  have hm1 : b ^ m ≤ K / P := Nat.pow_log_le_self b (by omega)
  have hm2 : K / P < b ^ (m + 1) := Nat.lt_pow_succ_log_self hb1 _
  have hL1 : b ^ L ≤ S := Nat.pow_log_le_self b (by omega)
  have hL2 : S < b ^ (L + 1) := Nat.lt_pow_succ_log_self hb1 _
  have hKm : b ^ m * P ≤ K := (Nat.le_div_iff_mul_le hP).1 hm1
  have hKM : K < b ^ (m + 1) * P := (Nat.div_lt_iff_lt_mul hP).1 hm2
  have hKS' : K / P * S ≤ b ^ W0 := by
    have h1 : K / P * S * P ≤ K * S := by
      calc K / P * S * P = (K / P * P) * S := by ring
        _ ≤ K * S := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    have h2 : K * S ≤ b ^ W0 * P := by rw [← pow_add]; exact hKS
    exact Nat.le_of_mul_le_mul_right (h1.trans h2) hP
  have hmL : m + L ≤ W0 := by
    have : b ^ (m + L) ≤ b ^ W0 := by
      rw [pow_add]; exact (Nat.mul_le_mul hm1 hL1).trans hKS'
    exact (Nat.pow_le_pow_iff_right hb1).1 this
  have hdvd : b ^ (m + L) ∣ b ^ W0 := pow_dvd_pow b hmL
  set f : ℕ → ℝ := fun r => norm1 (prodFrom b γ r 0 L) with hf
  have hfnn : ∀ r, 0 ≤ f r := fun r => norm1_nonneg' _
  set g : ℕ → ℕ := fun v => ((K * v / P + j) / b ^ m) % b ^ L with hg
  have hpt : ∀ v, ‖autoA b γ W0 ((K * v / P + j) % b ^ W0)‖ ≤ f (g v) := by
    intro v
    refine (autoA_norm_le b hb γ W0 m L _ hmL).trans ?_
    rw [prodFrom_block b hb γ, mod_div_mod_eq b m L _ _ hdvd hNpos]
  have hsum1 : ∑ v ∈ range S, ‖autoA b γ W0 ((K * v / P + j) % b ^ W0)‖ ≤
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
  have hcard : ∀ r, (((range S).filter (fun v => g v = r)).card : ℝ) ≤ 2 * (b : ℝ) ^ 2 := by
    intro r
    have h1 : ((range S).filter (fun v => g v = r)).card ≤ b ^ 2 + 1 :=
      fiber_card b hb m L S j K P hP hKm hKM hL2 r
    have h2 : ((range S).filter (fun v => g v = r)).card ≤ 2 * b ^ 2 := by
      have : 1 ≤ b ^ 2 := Nat.one_le_pow _ _ hb0
      omega
    exact_mod_cast h2
  have hsum2 : ∑ v ∈ range S, f (g v) ≤ 2 * (b : ℝ) ^ 2 * ∑ r ∈ range (b ^ L), f r := by
    rw [hfib, Finset.mul_sum]
    exact Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_right (hcard r) (hfnn r))
  have hT2 := sum_norm1_prodFrom_le b hb γ L
  have hlam : 0 < lambda3bar b γ := lt_trans (by positivity) (lambda3bar_gt b hb γ)
  have hSpos : (0 : ℝ) < S := by exact_mod_cast hS
  have hbL : (b : ℝ) ^ L ≤ S := by exact_mod_cast hL1
  have hlp : 0 ≤ lambda3bar b γ ^ (L / 3) := by positivity
  have hb2 : (0 : ℝ) ≤ 2 * (b : ℝ) ^ 2 := by positivity
  calc (1 / (S : ℝ)) * ∑ v ∈ range S, ‖autoA b γ W0 ((K * v / P + j) % b ^ W0)‖
      ≤ (1 / (S : ℝ)) * (2 * (b : ℝ) ^ 2 * ((b : ℝ) ^ L * lambda3bar b γ ^ (L / 3))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc _ ≤ ∑ v ∈ range S, f (g v) := hsum1
          _ ≤ 2 * (b : ℝ) ^ 2 * ∑ r ∈ range (b ^ L), f r := hsum2
          _ ≤ _ := mul_le_mul_of_nonneg_left hT2 hb2
    _ = 2 * (b : ℝ) ^ 2 * lambda3bar b γ ^ (L / 3) * ((b : ℝ) ^ L / S) := by
        field_simp
    _ ≤ 2 * (b : ℝ) ^ 2 * lambda3bar b γ ^ (L / 3) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_one hSpos]; exact hbL
    _ = _ := by ring

end H4P.SpecD5

#print axioms H4P.SpecD5.avg_autoA_le
