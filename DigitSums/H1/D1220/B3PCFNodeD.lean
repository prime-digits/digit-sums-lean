import DigitSums.H1.D1220.B3PCFNodeC
import DigitSums.H1.D1220.B3PCFNodeE

/-!
# D1220 / (b3): PCF-7c, part D: `Node_PCFejer ⇐ Node_PCJump`
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

theorem MF_one_le (BF : ℝ) (hBF : 0 < BF) (n : ℕ) (hn : 1 ≤ n) : 1 ≤ MF BF n := by
  unfold MF
  have : (1 : ℝ) ≤ (n : ℝ) ^ BF := Real.one_le_rpow (by exact_mod_cast hn) hBF.le
  have h1 : 1 ≤ ⌊(n : ℝ) ^ BF⌋₊ := Nat.le_floor (by simpa using this)
  exact_mod_cast h1

theorem MF_le (BF : ℝ) (hBF : 0 < BF) (n : ℕ) : MF BF n ≤ (n : ℝ) ^ BF :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem eps_bound (M : ℝ) (hM : 1 ≤ M) :
    2 * Real.pi * M ^ (-(1 : ℝ) / 2) + 2 / (M * M ^ (-(1 : ℝ) / 2)) ≤ (2 * Real.pi + 2) * M ^ (-(1 : ℝ) / 16) := by
  have hM0 : 0 < M := by linarith
  have h1 : M ^ (-(1 : ℝ) / 2) ≤ M ^ (-(1 : ℝ) / 16) :=
    Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
  have e : M * M ^ (-(1 : ℝ) / 2) = M ^ ((1 : ℝ) / 2) := by
    rw [show M * M ^ (-(1 : ℝ) / 2) = M ^ (1 : ℝ) * M ^ (-(1 : ℝ) / 2) by rw [Real.rpow_one],
      ← Real.rpow_add hM0]; norm_num
  rw [e]
  have h2 : 2 / M ^ ((1 : ℝ) / 2) ≤ 2 * M ^ (-(1 : ℝ) / 16) := by
    have hA : M ^ (-(1 : ℝ) / 16) = (M ^ ((1 : ℝ) / 16))⁻¹ := by
      rw [show -(1 : ℝ) / 16 = -((1 : ℝ) / 16) by ring, Real.rpow_neg hM0.le]
    rw [hA, div_eq_mul_inv]
    have hle : M ^ ((1 : ℝ) / 16) ≤ M ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
    have hp : 0 < M ^ ((1 : ℝ) / 16) := Real.rpow_pos_of_pos hM0 _
    have := inv_anti₀ hp hle
    linarith
  have := Real.pi_pos
  nlinarith


theorem small_chain (Lhs CT nC5 n1abs bn bn1 UQ Mz a m1 : ℝ) (h1 : Lhs ≤ CT * nC5 * (bn + UQ))
    (hCT : 0 ≤ CT) (hn5 : nC5 ≤ n1abs) (hn5' : 0 ≤ nC5) (hbn0 : 0 ≤ bn) (hbn : bn ≤ bn1) (hbn1 : 1 ≤ bn1)
    (hMz : 1 ≤ Mz) (hUQ : 0 ≤ UQ) (hm1 : 0 < m1) (hma : m1 ≤ a) :
    Lhs ≤ (CT * n1abs * bn1 / m1) * ((Mz + UQ) * a) := by
  have hX : 0 ≤ Mz + UQ := by linarith
  have hsum : bn + UQ ≤ bn1 * (Mz + UQ) := by nlinarith
  have h2 : CT * nC5 * (bn + UQ) ≤ CT * n1abs * (bn1 * (Mz + UQ)) := by
    have hbn1' : 0 ≤ bn1 := by linarith
    have : CT * nC5 ≤ CT * n1abs := mul_le_mul_of_nonneg_left hn5 hCT
    exact mul_le_mul this hsum (by linarith) (mul_nonneg hCT (hn5'.trans hn5))
  have h3 : (Mz + UQ) * m1 ≤ (Mz + UQ) * a := mul_le_mul_of_nonneg_left hma hX
  have h4 : (Mz + UQ) ≤ (Mz + UQ) * a / m1 := by
    rw [le_div_iff₀ hm1]; exact h3
  have hC : 0 ≤ CT * n1abs * bn1 := by
    have : 0 ≤ n1abs := hn5'.trans hn5
    have : 0 ≤ bn1 := by linarith
    positivity
  calc Lhs ≤ CT * nC5 * (bn + UQ) := h1
    _ ≤ CT * n1abs * (bn1 * (Mz + UQ)) := h2
    _ = (CT * n1abs * bn1) * (Mz + UQ) := by ring
    _ ≤ (CT * n1abs * bn1) * ((Mz + UQ) * a / m1) := mul_le_mul_of_nonneg_left h4 hC
    _ = (CT * n1abs * bn1 / m1) * ((Mz + UQ) * a) := by ring

set_option maxHeartbeats 4000000 in
theorem node_pcfejer_of_jump (b r C0 : ℕ) (hJ : Node_PCJump b r C0) : Node_PCFejer b r C0 := by
  intro hb hr hC0 ε Kc hε hε1 R0
  obtain ⟨C6J, hJ1⟩ := hJ hb hr hC0 ε Kc hε hε1 R0
  obtain ⟨CT, C5, hCTpos, hT⟩ := node_cellTriv b r C0 hb hr hC0
  have hb0 : 0 < b := by omega
  have hbR : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set Kp : ℝ := max Kc 0 with hKp
  have hKp0 : 0 ≤ Kp := le_max_right _ _
  have hR0 : (0 : ℝ) ≤ R0 := Nat.cast_nonneg _
  set Cθ : ℝ := 1 + 3 * R0 + 4 * Kp * (R0 + 1) with hCθ
  have hCθ1 : 1 ≤ Cθ := by rw [hCθ]; have : 0 ≤ 4 * Kp * (R0 + 1) := by positivity
                           linarith
  set C6 : ℝ := max (max (C5 + 1) (C6J + 2)) 0 with hC6
  refine ⟨C6, Cθ, hCθ1, fun BF hBF => ?_⟩
  obtain ⟨CJ, n0J, hCJ, hJb⟩ := hJ1 BF hBF
  obtain ⟨n1', hn13, hn1⟩ := large_n b hb ε hε hε1 BF
  set n1 : ℕ := max n0J n1' with hn1def
  have hpi := Real.pi_pos
  set e1 : ℝ := 2 * Real.pi + 2 with he1
  have he10 : 0 ≤ e1 := by rw [he1]; positivity
  set k1 : ℝ := 3 * Kp with hk1
  have hk10 : 0 ≤ k1 := by rw [hk1]; positivity
  set Cmain : ℝ := CT * k1 * e1 + (2 + e1 * k1) * k1 * CJ with hCmain
  have hCmain0 : 0 ≤ Cmain := by rw [hCmain]; positivity
  have hn1pos : (0 : ℝ) < n1 := by
    have : 3 ≤ n1 := hn13.trans ((le_max_right _ _))
    have : (3 : ℝ) ≤ n1 := by exact_mod_cast this
    linarith
  set m1 : ℝ := (((n1 : ℝ) ^ BF) ^ ((1 : ℝ) / 16))⁻¹ with hm1
  have hm1pos : 0 < m1 := by rw [hm1]; positivity
  set Csmall : ℝ := CT * (n1 : ℝ) ^ |C5| * (b : ℝ) ^ n1 / m1 with hCsmall
  have hCsmall0 : 0 ≤ Csmall := by rw [hCsmall]; positivity
  refine ⟨Cmain + Csmall + 1, by positivity, fun n hn L R U0 Q0 α f hctx => ?_⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hMF1 : 1 ≤ MF BF n := MF_one_le BF hBF n hn
  have hMF0 : 0 < MF BF n := by linarith
  set l := collar b ε n with hl
  set Mz : ℝ := ((b ^ (n - 2 * l) : ℕ) : ℝ) with hMz
  set a : ℝ := MF BF n ^ (-(1 : ℝ) / 16) with ha
  set z : ℝ := ((b ^ n : ℕ) : ℝ) ^ (-(ε / 3)) with hz
  have hMz1 : 1 ≤ Mz := by
    rw [hMz]; exact_mod_cast Nat.one_le_pow _ _ hb0
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1 : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hMF1 (by norm_num)
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  set X : ℝ := Mz + (U0 : ℝ) * Q0 with hX
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  set Tn : ℝ := X * a + Mz * z with hTn
  have hTn0 : 0 ≤ Tn := by rw [hTn]; positivity
  have hn6 : 0 ≤ (n : ℝ) ^ C6 := by positivity
  have hnC6 : 1 ≤ (n : ℝ) ^ C6 := Real.one_le_rpow hnR (le_max_right _ _)
  have hgoalpos : 0 ≤ (Cmain + Csmall + 1) * (n : ℝ) ^ C6 * Tn := by positivity
  -- mass / shape part needs Θ; degenerate and small cases use Θ = []
  have hmassF0 : 0 ≤ massF Cθ BF n := by
    unfold massF
    refine Real.rpow_nonneg (mul_nonneg (by linarith) ?_) _
    have : 0 ≤ Real.log (MF BF n) := Real.log_nonneg hMF1
    linarith
  have hempty : ∀ Θ : List (ℂ × ℝ), Θ = [] → ∀ (hE : typeISum (radNat (b * r))
        (fun m => f.eval b n l m - ((Θ.map fun p => p.1 * expCell b n l f p.2 m).sum))
        (Finset.Ico L R) U0 Q0 (alphaLow b (S0F BF n) α) ≤ (Cmain + Csmall + 1) * (n : ℝ) ^ C6 * Tn),
      ∃ Θ : List (ℂ × ℝ), (Θ.map (fun p => ‖p.1‖)).sum ≤ massF Cθ BF n ∧
        (∀ p ∈ Θ, ThetaShape b n l f.r0 Cθ (MF BF n) p.2) ∧
        typeISum (radNat (b * r))
          (fun m => f.eval b n l m - (Θ.map (fun p => p.1 * expCell b n l f p.2 m)).sum)
          (Finset.Ico L R) U0 Q0 (alphaLow b (S0F BF n) α) ≤
        (Cmain + Csmall + 1) * (n : ℝ) ^ C6 * Tn := by
    intro Θ hΘ hE
    subst hΘ
    exact ⟨[], by simpa using hmassF0, by simp, hE⟩
  by_cases hdeg : U0 = 0 ∨ Q0 = 0
  · refine hempty [] rfl ?_
    simp only [List.map_nil, List.sum_nil, sub_zero]
    rcases hdeg with h | h
    · rw [h, typeISum_zero_U]; exact hgoalpos
    · rw [h, typeISum_zero_Q]; exact hgoalpos
  push_neg at hdeg
  obtain ⟨hU0, hQ0⟩ := hdeg
  have hctx' := hctx
  obtain ⟨hL1, hLR, hRb, hUQ, hα, hWF, hr0, hint⟩ := hctx
  obtain ⟨htop, hrz, hr1, hcop, hprime, hpresN, hcardP, hcardR, hrunsN⟩ := hWF
  obtain ⟨hU0b, hQ0b⟩ := UQ_le b n U0 Q0 hb ε hε (Nat.pos_of_ne_zero hU0) (Nat.pos_of_ne_zero hQ0) hUQ
  set αL := alphaLow b (S0F BF n) α with hαLdef
  have hαL : ∀ u, ‖αL u‖ ≤ (tauK C0 u : ℝ) := fun u => by
    rw [hαLdef]; unfold alphaLow; split_ifs
    · exact hα u
    · simp
  have hCTl : ∀ l' : ℕ, 2 * l' ≤ n → ∀ (μ : ℕ → ℕ → ℝ) (Eb : ℕ → ℂ), CellBad b n l' μ Eb →
      typeISum (radNat (b * r)) Eb (Finset.Ico L R) U0 Q0 αL ≤
        (CT * (n : ℝ) ^ C5) * ∑ τ ∈ Finset.range (b ^ l'), ∑ ρ ∈ Finset.range (b ^ l'),
          μ τ ρ * (((b ^ (n - 2 * l') : ℕ) : ℝ) + (U0 : ℝ) * Q0) := by
    intro l' hl' μ Eb hbad
    exact hT n hn l' hl' μ Eb hbad L R hL1 hLR hRb U0 Q0 αL hU0b hQ0b hαL
  by_cases hsmall : n < n1
  · refine hempty [] rfl ?_
    simp only [List.map_nil, List.sum_nil, sub_zero]
    have hbad : CellBad b n 0 (fun _ _ => (1 : ℝ)) (fun m => f.eval b n l m) :=
      ⟨fun _ _ => zero_le_one, fun m _ _ => eval_norm_le b n l f m⟩
    have h1 := hCTl 0 (by omega) _ _ hbad
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, one_mul, Nat.mul_zero, Nat.sub_zero] at h1
    have hbn : (b : ℝ) ^ n ≤ (b : ℝ) ^ n1 := pow_le_pow_right₀ hbR.le hsmall.le
    have hbn1 : (1 : ℝ) ≤ (b : ℝ) ^ n1 := one_le_pow₀ hbR.le
    have hUQ0 : (0 : ℝ) ≤ (U0 : ℝ) * Q0 := by positivity
    have hn5 : (n : ℝ) ^ C5 ≤ (n1 : ℝ) ^ |C5| := by
      calc (n : ℝ) ^ C5 ≤ (n : ℝ) ^ |C5| := Real.rpow_le_rpow_of_exponent_le hnR (le_abs_self _)
        _ ≤ (n1 : ℝ) ^ |C5| := Real.rpow_le_rpow hn0.le (by exact_mod_cast hsmall.le) (abs_nonneg _)
    have hma : m1 ≤ a := by
      rw [hm1, ha, show -(1 : ℝ) / 16 = -((1 : ℝ) / 16) by ring, Real.rpow_neg hMF0.le]
      have h1 : MF BF n ^ ((1 : ℝ) / 16) ≤ ((n1 : ℝ) ^ BF) ^ ((1 : ℝ) / 16) := by
        apply Real.rpow_le_rpow hMF0.le _ (by norm_num)
        calc MF BF n ≤ (n : ℝ) ^ BF := MF_le BF hBF n
          _ ≤ (n1 : ℝ) ^ BF := Real.rpow_le_rpow hn0.le (by exact_mod_cast hsmall.le) hBF.le
      exact inv_anti₀ (by positivity) h1
    have hfin := small_chain _ CT ((n : ℝ) ^ C5) ((n1 : ℝ) ^ |C5|) ((b : ℝ) ^ n) ((b : ℝ) ^ n1)
      ((U0 : ℝ) * Q0) Mz a m1 (by simpa using h1) hCTpos.le hn5 (by positivity) (by positivity) hbn hbn1 hMz1 hUQ0 hm1pos hma
    have hXa : (Mz + (U0 : ℝ) * Q0) * a ≤ Tn := by
      rw [hTn, hX]; have : 0 ≤ Mz * z := by positivity
      linarith
    refine hfin.trans ?_
    have hs : (CT * (n1 : ℝ) ^ |C5| * (b : ℝ) ^ n1 / m1) = Csmall := by rw [hCsmall]
    rw [hs]
    calc Csmall * ((Mz + (U0 : ℝ) * Q0) * a) ≤ Csmall * Tn := mul_le_mul_of_nonneg_left hXa hCsmall0
      _ = Csmall * Tn * 1 := by ring
      _ ≤ Csmall * Tn * (n : ℝ) ^ C6 := mul_le_mul_of_nonneg_left hnC6 (mul_nonneg hCsmall0 hTn0)
      _ ≤ (Cmain + Csmall + 1) * (n : ℝ) ^ C6 * Tn := by
          have h3 : 0 ≤ (Cmain + 1) * (n : ℝ) ^ C6 * Tn := by positivity
          have e : (Cmain + Csmall + 1) * (n : ℝ) ^ C6 * Tn =
              Csmall * Tn * (n : ℝ) ^ C6 + (Cmain + 1) * (n : ℝ) ^ C6 * Tn := by ring
          rw [e]; linarith
  · -- main case
    have hnn : n1 ≤ n := not_lt.mp hsmall
    have hn0J : n0J ≤ n := (le_max_left _ _).trans hnn
    have hn1' : n1' ≤ n := (le_max_right _ _).trans hnn
    obtain ⟨hl2, h2N⟩ := hn1 n hn1'
    set N : ℕ := ⌊(n : ℝ) ^ BF⌋₊ with hNdef
    have hMFN : MF BF n = (N : ℝ) := rfl
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) ≤ (N : ℝ) := by rw [← hMFN]; exact hMF1
      exact_mod_cast this
    set Dth : ℕ := ⌊MF BF n ^ ((1 : ℝ) / 2)⌋₊ with hDth
    have hDN : Dth ≤ N := by
      have h1 : MF BF n ^ ((1 : ℝ) / 2) ≤ MF BF n := by
        calc MF BF n ^ ((1 : ℝ) / 2) ≤ MF BF n ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hMF1 (by norm_num)
          _ = MF BF n := Real.rpow_one _
      calc Dth ≤ ⌊MF BF n⌋₊ := Nat.floor_le_floor h1
        _ = N := by rw [hMFN, Nat.floor_natCast]
    set δ : ℝ := MF BF n ^ (-(1 : ℝ) / 2) with hδdef
    have hδ : 0 < δ := by rw [hδdef]; positivity
    set w : ℕ → ℝ := fun u => if (sPart b u : ℝ) ≤ S0F BF n then (tauK C0 u : ℝ) else 0 with hwdef
    have hw : ∀ u, ‖αL u‖ ≤ w u := fun u => by
      simp only [hαLdef, hwdef, alphaLow]; split_ifs
      · exact hα u
      · simp
    set BJ : ℝ := CJ * (n : ℝ) ^ C6J * Tn with hBJdef
    have hBJ0 : 0 ≤ BJ := by rw [hBJdef]; positivity
    have hJ' : ∀ j, l ≤ j → j ≤ n - l → Dth < f.r0 * b ^ (j - l) →
        typeIAbs (radNat (b * r))
          (fun m => if (m / b ^ (n - l) = f.top ∧ m % b ^ l = f.rz) ∧ ¬ FarJ b f.r0 j δ m then 1 else 0)
          (Finset.Ico L R) U0 Q0 w ≤ BJ := fun j hj1 hj2 hjD =>
      hJb n hn0J L R U0 Q0 α f hctx' j hj1 hj2 hjD
    obtain ⟨Ls, fs, hLlen, hfslen, hfsc, hLsc, hLfreq, hmass, herr⟩ :=
      pcf_core b r n l N Dth hb f hr1 hrz htop hN1 h2N hDN δ hδ hpresN hrunsN L R U0 Q0 αL w hw
        (CT * (n : ℝ) ^ C5) (hCTl l hl2) BJ hBJ0 hJ'
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg hnR
    have hlognle : Real.log n ≤ n := by
      have := Real.log_le_sub_one_of_pos hn0; linarith
    have hKcK : ∀ x : ℝ, x ≤ Kc * Real.log n → x ≤ Kp * Real.log n := fun x hx =>
      hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogn)
    have hcP : (f.pres.card : ℝ) ≤ Kp * Real.log n := hKcK _ hcardP
    have hcR : (f.runs.length : ℝ) ≤ Kp * Real.log n := hKcK _ hcardR
    have hlogMF : 0 ≤ Real.log (MF BF n) := Real.log_nonneg hMF1
    have hbase1 : (f.r0 : ℝ) * (3 + 2 * Real.log N) ≤ Cθ * (1 + Real.log (MF BF n)) := by
      have hr0R : (f.r0 : ℝ) ≤ R0 := by exact_mod_cast hr0
      have hlN : Real.log (N : ℝ) = Real.log (MF BF n) := by rw [hMFN]
      rw [hlN]
      have h1 : (f.r0 : ℝ) * (3 + 2 * Real.log (MF BF n)) ≤ 3 * R0 * (1 + Real.log (MF BF n)) := by
        have h0 : (0 : ℝ) ≤ f.r0 := Nat.cast_nonneg _
        nlinarith [mul_nonneg hR0 hlogMF, mul_nonneg h0 hlogMF]
      refine h1.trans ?_
      have : 3 * (R0 : ℝ) ≤ Cθ := by rw [hCθ]; nlinarith [mul_nonneg hKp0 (by positivity : (0 : ℝ) ≤ R0 + 1)]
      nlinarith
    refine ⟨prodList (Ls.map Prod.snd), ?_, ?_, ?_⟩
    · -- mass
      have hKnat : (((f.pres.card + 2 * f.runs.length : ℕ)) : ℝ) ≤ Cθ * (1 + Real.log n) := by
        push_cast
        have : 3 * Kp ≤ Cθ := by rw [hCθ]; nlinarith [mul_nonneg hKp0 hR0]
        nlinarith [mul_nonneg hKp0 hlogn]
      have hb1 : 1 ≤ Cθ * (1 + Real.log (MF BF n)) := by nlinarith
      have hr3 : 0 ≤ (f.r0 : ℝ) * (3 + 2 * Real.log N) := by
        have : (0 : ℝ) ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
        positivity
      unfold massF
      calc ((prodList (Ls.map Prod.snd)).map (fun p => ‖p.1‖)).sum = massT (prodList (Ls.map Prod.snd)) := rfl
        _ ≤ ((f.r0 : ℝ) * (3 + 2 * Real.log N)) ^ (f.pres.card + 2 * f.runs.length) := hmass
        _ ≤ (Cθ * (1 + Real.log (MF BF n))) ^ (f.pres.card + 2 * f.runs.length) :=
            pow_le_pow_left₀ hr3 hbase1 _
        _ = (Cθ * (1 + Real.log (MF BF n))) ^ (((f.pres.card + 2 * f.runs.length : ℕ)) : ℝ) :=
            (Real.rpow_natCast _ _).symm
        _ ≤ (Cθ * (1 + Real.log (MF BF n))) ^ (Cθ * (1 + Real.log n)) :=
            Real.rpow_le_rpow_of_exponent_le hb1 hKnat
    · -- shape
      have hR : (Ls.length : ℝ) ≤ Cθ * (1 + Real.log n) := by
        have h1 : (Ls.length : ℝ) ≤ ((f.pres.card + 3 * f.runs.length : ℕ) : ℝ) := by exact_mod_cast hLlen
        push_cast at h1
        have : 4 * Kp ≤ Cθ := by rw [hCθ]; nlinarith [mul_nonneg hKp0 hR0]
        nlinarith [mul_nonneg hKp0 hlogn]
      have hC : (Ls.length : ℝ) * ((f.r0 : ℝ) * N) ≤ Cθ * (1 + Real.log n) * MF BF n := by
        have h1 : (Ls.length : ℝ) ≤ ((f.pres.card + 3 * f.runs.length : ℕ) : ℝ) := by exact_mod_cast hLlen
        push_cast at h1
        have hr0R : (f.r0 : ℝ) ≤ R0 := by exact_mod_cast hr0
        have hr0' : (0 : ℝ) ≤ f.r0 := Nat.cast_nonneg _
        have hLn : (0 : ℝ) ≤ Ls.length := Nat.cast_nonneg _
        have hN' : (N : ℝ) = MF BF n := hMFN.symm
        rw [hN']
        have h2 : (Ls.length : ℝ) * (f.r0 : ℝ) ≤ Cθ * (1 + Real.log n) := by
          have h3 : (Ls.length : ℝ) * (f.r0 : ℝ) ≤ (4 * Kp * Real.log n) * R0 := by
            apply mul_le_mul (by linarith) hr0R hr0' (by positivity)
          have : 4 * Kp * R0 ≤ Cθ := by rw [hCθ]; nlinarith [mul_nonneg hKp0 hR0]
          nlinarith [mul_nonneg hKp0 hlogn, mul_nonneg (mul_nonneg hKp0 hlogn) hR0]
        calc (Ls.length : ℝ) * ((f.r0 : ℝ) * MF BF n) = ((Ls.length : ℝ) * (f.r0 : ℝ)) * MF BF n := by ring
          _ ≤ (Cθ * (1 + Real.log n)) * MF BF n := mul_le_mul_of_nonneg_right h2 hMF0.le
      exact thetaShape_of_factors b n l f.r0 Cθ (MF BF n) ((f.r0 : ℝ) * N) (by positivity) Ls hLsc hLfreq hR hC
    · -- error
      refine herr.trans ?_
      have hKle : (((f.pres.card + 2 * f.runs.length : ℕ)) : ℝ) ≤ k1 * n := by
        push_cast
        have h1 : Kp * Real.log n ≤ Kp * n := mul_le_mul_of_nonneg_left hlognle hKp0
        rw [hk1]; nlinarith
      have hKnn : (0 : ℝ) ≤ (((f.pres.card + 2 * f.runs.length : ℕ)) : ℝ) := Nat.cast_nonneg _
      have hε0 : 0 ≤ 2 * Real.pi * δ + 2 / ((N : ℝ) * δ) := by
        have : (0 : ℝ) < N := by exact_mod_cast hN1
        positivity
      have hεb : 2 * Real.pi * δ + 2 / ((N : ℝ) * δ) ≤ e1 * a := eps_bound (MF BF n) hMF1
      have hCT'0 : 0 ≤ CT * (n : ℝ) ^ C5 := by positivity
      have hc := combine_bound n _ _ a z X Mz (CT * (n : ℝ) ^ C5) CJ ((n : ℝ) ^ C6J) k1 e1 BJ hnR
        hKnn hKle hk10 ha0.le ha1 hz0 hX0 (by positivity) hε0 hεb he10 hCT'0 hCJ.le (by positivity)
        hBJ0 (le_of_eq rfl)
      refine hc.trans ?_
      have hcoef := coeff_bound n CT C5 CJ C6J k1 e1 C6 hnR hCTpos.le hCJ.le hk10 he10
        ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
      calc _ ≤ (Cmain * (n : ℝ) ^ C6) * Tn := mul_le_mul_of_nonneg_right hcoef hTn0
        _ ≤ (Cmain + Csmall + 1) * (n : ℝ) ^ C6 * Tn := by
          have h3 : 0 ≤ (Csmall + 1) * (n : ℝ) ^ C6 * Tn := by positivity
          have e : (Cmain + Csmall + 1) * (n : ℝ) ^ C6 * Tn =
              (Cmain * (n : ℝ) ^ C6) * Tn + (Csmall + 1) * (n : ℝ) ^ C6 * Tn := by ring
          rw [e]; linarith

end D1220.B3
