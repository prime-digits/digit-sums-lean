import DigitSums.H4P.HL.UR.CubeBox.NR1RunB
import DigitSums.H4P.HL.UR.CubeBox.Q11843Bridge
import DigitSums.H4.PLUniform

/-!
# NR1Pair: Paper 4's linear `NonResPair` (saving before `P`)

**`nonResPair_linear`**: for `b ≥ 2`, `(b-1)γ ∉ ℤ`, `q ≥ 1`, there is `c₂ : ℝ → ℝ`, positive on
`u > 0`, such that every linear `P` with positive leading coefficient satisfies
`PureDigitCubeWire.NonResPair b P γ q u (c₂ u)` for every `u > 0`.

Assembly (as `PL.pair_linear_runsU`): `q₁ = ⌈2/u⌉+2`, `η = ⌊log_b X / q₁⌋`, `H = b^η`,
`J = Jη b η` on every long window (`1` on the short ones); good pairs by `run_cubeUF` and
`locCube_runs` (`locCube ≤ C_r H^{-c_r} + 4·2^q qJ/H + H/Y`), bad pairs bounded by `1` and counted by
`PL.denseC_good` (`≤ C_A K² H^{-1/1000}`). The saving is `min(c_r, 1/1000)/(2q₁)`.
The non-resonance filter is not used (the sum over all pairs is bounded).
-/

open Finset

namespace H4P.HL.UR.DC.NR1

open H4 H4.PL

local notation "cubeK" => H4.Int.claim_block_deletion_cube
local notation "EE" => H4.Int.claim_block_deletion_E

lemma rpow_neg_le_of (X H d e c : ℝ) (hX : 1 ≤ X) (hXH : X ^ e ≤ H) (hd : 0 ≤ d)
    (hc : c ≤ d * e) : H ^ (-d) ≤ X ^ (-c) := by
  have hXe : 0 < X ^ e := Real.rpow_pos_of_pos (by linarith) e
  have h1 := Real.rpow_le_rpow_of_nonpos hXe hXH (by linarith : -d ≤ 0)
  rw [← Real.rpow_mul (by linarith)] at h1
  refine h1.trans (Real.rpow_le_rpow_of_exponent_le hX ?_)
  have : e * -d = -(d * e) := by ring
  rw [this]; linarith

set_option maxHeartbeats 1000000 in
/-- **the linear pair bound, one `u`** (saving before `P`). -/
theorem pair_cube_uniform (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z)
    (q : ℕ) (hq : 1 ≤ q) (u : ℝ) (hu : 0 < u) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Polynomial ℤ, P.natDegree = 1 → 0 < P.leadingCoeff →
      PureDigitCubeWire.NonResPair b P γ q u c := by
  classical
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  set q₁ : ℕ := ⌈2 / u⌉₊ + 2 with hq₁
  have hq₁2 : 2 ≤ q₁ := by omega
  have hq₁r : (2:ℝ) ≤ q₁ := by exact_mod_cast hq₁2
  have hq₁pos : (0:ℝ) < q₁ := by linarith
  have hq₁u : 2 / (q₁:ℝ) ≤ u := by
    have h1 : 2 / u ≤ (⌈2/u⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2/u⌉₊ : ℝ) ≤ q₁ := by rw [hq₁]; push_cast; linarith
    rw [div_le_iff₀ hq₁pos]; rw [div_le_iff₀ hu] at h1; nlinarith
  obtain ⟨q₂₁, hR⟩ := run_cubeUF b hb γ hγ q' q₁ (by omega)
  set q₂ := max 1000000 q₂₁ with hq₂
  obtain ⟨cr, hcr, hcr25, hRc⟩ := hR q₂ (le_max_right _ _)
  set cA : ℝ := 1 / 1000 with hcA
  set c : ℝ := min (cr / (2 * q₁)) (cA / (2 * q₁)) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  have hcr' : c ≤ cr / (2 * q₁) := min_le_left _ _
  have hcA' : c ≤ cA / (2 * q₁) := min_le_right _ _
  have hc8 : c ≤ 1 / (8 * q₁) := by
    refine hcA'.trans ?_
    rw [hcA, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hc14 : c ≤ 1 / 4 := by
    refine hc8.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨c, hc0, fun P hd hlead => ?_⟩
  set a : ℕ := (P.coeff 1).toNat with ha_def
  have hlc : P.leadingCoeff = P.coeff 1 := by rw [Polynomial.leadingCoeff, hd]
  have ha : 1 ≤ a := by have := hlead; rw [hlc] at this; rw [ha_def]; omega
  obtain ⟨CA, hCA, hAd⟩ := denseC_good b hb q₁ q₂ (le_max_left _ _) a ha
  obtain ⟨Cr, hCr, η₀, hRb⟩ := hRc P hd hlead
  set Cg : ℝ := Cr + 4 * 2 ^ (q' + 1) * ((q' + 1 : ℕ) : ℝ) + 1 with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  refine ⟨Cg + CA, b ^ (q₁ * η₀ + 2 * q₁), ?_⟩
  intro X hX K hKl hKu A A' hAA
  -- the scale `η`
  have hb1 : 1 < b := by omega
  have hbpos : 0 < b := by omega
  have hX0 : X ≠ 0 := by
    have : 0 < b ^ (q₁ * η₀ + 2 * q₁) := by positivity
    omega
  set n := Nat.log b X with hn_def
  have hn : q₁ * η₀ + 2 * q₁ ≤ n := Nat.le_log_of_pow_le hb1 hX
  have hbn : b ^ n ≤ X := Nat.pow_log_le_self b hX0
  have hXn : X < b ^ (n + 1) := Nat.lt_pow_succ_log_self hb1 X
  set η := n / q₁ with hη
  obtain ⟨t, ht⟩ : ∃ t, t = q₁ * η := ⟨_, rfl⟩
  have htn : t ≤ n ∧ n < t + q₁ := by
    have e1 := Nat.div_add_mod n q₁
    have e2 := Nat.mod_lt n (by omega : 0 < q₁)
    rw [← hη, ← ht] at e1
    omega
  have hηη₀ : η₀ ≤ η := by
    have : q₁ * η₀ ≤ q₁ * η := by rw [← ht]; omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  set H : ℕ := b ^ η with hH
  have F1 : X ≤ H ^ (2 * q₁) := by
    rw [hH, ← pow_mul]
    have : n + 1 ≤ η * (2 * q₁) := by
      have : η * (2 * q₁) = 2 * t := by rw [ht]; ring
      omega
    exact le_trans hXn.le (Nat.pow_le_pow_right hbpos this)
  have F2 : H ^ q₁ ≤ X := by
    rw [hH, ← pow_mul]
    have : η * q₁ ≤ n := by rw [mul_comm, ← ht]; exact htn.1
    exact le_trans (Nat.pow_le_pow_right hbpos this) hbn
  have F3 : K ≤ b ^ (q₁ * (η + 1)) := by
    have : n + 1 ≤ q₁ * (η + 1) := by rw [mul_add, ← ht]; omega
    exact le_trans hKu (le_trans hXn.le (Nat.pow_le_pow_right hbpos this))
  have hXr : (1:ℝ) ≤ X := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hX0
  have hX0r : (0:ℝ) < X := by linarith
  have hHr : (H : ℝ) = Hr b η := by rw [hH, Hr]; push_cast; ring
  have hH1 : (1:ℝ) ≤ H := by rw [hHr]; exact Hr_one_le b η hb
  have hH0 : (0:ℝ) ≤ H := by linarith
  have hH1n : 1 ≤ H := by exact_mod_cast hH1
  have R1 : (X:ℝ) ^ ((1:ℝ) / (2 * q₁ : ℕ)) ≤ H :=
    rpow_inv_le_of_le_pow _ _ hX0r.le hH0 _ (by omega) (by exact_mod_cast F1)
  have R1' : (X:ℝ) ^ (1 / (2 * (q₁:ℝ))) ≤ H := by
    have : ((2 * q₁ : ℕ) : ℝ) = 2 * (q₁:ℝ) := by push_cast; ring
    rw [this] at R1; exact R1
  have R2 : (H:ℝ) ≤ (X:ℝ) ^ ((1:ℝ) / q₁) := by
    have h1 : ((H:ℝ) ^ q₁) ^ ((1:ℝ) / q₁) ≤ (X:ℝ) ^ ((1:ℝ) / q₁) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast F2) (by positivity)
    rwa [one_div, Real.pow_rpow_inv_natCast hH0 (by omega), ← one_div] at h1
  have hHK : Hr b η ^ 2 ≤ K := by
    rw [← hHr]
    have h1 : (H:ℝ) ^ 2 ≤ ((X:ℝ) ^ ((1:ℝ) / q₁)) ^ 2 := by gcongr
    rw [← Real.rpow_natCast ((X:ℝ) ^ ((1:ℝ) / q₁)), ← Real.rpow_mul hX0r.le] at h1
    refine h1.trans (le_trans ?_ hKl)
    refine Real.rpow_le_rpow_of_exponent_le hXr ?_
    have : (1:ℝ) / q₁ * ((2:ℕ):ℝ) = 2 / q₁ := by push_cast; ring
    rw [this]; exact hq₁u
  have hKX : K ≤ X := hKu
  -- `J`
  set J0 := Jη b η with hJ0
  have hJ01 : 1 ≤ J0 := Nat.one_le_pow _ _ (by omega)
  have hJ0H : J0 ≤ H := Nat.pow_le_pow_right (by omega) (by omega)
  have hJ02 : J0 ^ 2 ≤ H := by
    rw [hJ0, Jη, ← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  set Jf : ℕ → ℕ → ℕ := fun k₁ k₂ => if J0 ≤ A' k₁ k₂ - A k₁ k₂ then J0 else 1 with hJf
  refine ⟨Jf, fun k₁ k₂ hlt => ?_, ?_⟩
  · simp only [hJf]; split_ifs with h
    · exact ⟨hJ01, h⟩
    · exact ⟨le_rfl, by omega⟩
  -- the real bounds
  have hXc : (X:ℝ) ^ (1 - c) ≥ H := by
    refine (R2.trans (Real.rpow_le_rpow_of_exponent_le hXr ?_)).ge
    have : (1:ℝ) / q₁ ≤ 1 / 2 := by rw [div_le_div_iff₀ hq₁pos (by norm_num)]; linarith
    linarith
  have hHc : (H:ℝ) ^ (-cr) ≤ (X:ℝ) ^ (-c) :=
    rpow_neg_le_of X H cr (1 / (2 * q₁)) c hXr R1' hcr.le (by
      have : cr * (1 / (2 * (q₁:ℝ))) = cr / (2 * q₁) := by ring
      rw [this]; exact hcr')
  have hJH : (J0 : ℝ) / H ≤ (X:ℝ) ^ (-c) := by
    have hJs : (J0 : ℝ) ≤ (H:ℝ) ^ ((1 : ℝ) / 2) := by
      have h1' : ((J0 : ℝ) ^ 2) ^ ((1 : ℝ) / 2) ≤ (H:ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hJ02) (by norm_num)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by
        norm_num, Real.rpow_one] at h1'
    have hHpos : (0:ℝ) < H := by linarith
    have e1 : (J0 : ℝ) / H ≤ (H:ℝ) ^ ((1 : ℝ) / 2) / H := div_le_div_of_nonneg_right hJs hHpos.le
    have e2 : (H:ℝ) ^ ((1 : ℝ) / 2) / H = (H:ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_iff hHpos.ne', ← Real.rpow_add_one hHpos.ne']; norm_num
    rw [e2] at e1
    refine e1.trans (rpow_neg_le_of X H (1/2) (1 / (2 * q₁)) c hXr R1' (by norm_num) ?_)
    refine hc8.trans ?_
    have e3 : (1:ℝ) / 2 * (1 / (2 * q₁)) = 1 / (4 * q₁) := by field_simp; ring
    rw [e3]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  -- per pair
  set I := Ico K (2 * K) with hI
  set term : ℕ → ℕ → ℝ := fun k₁ k₂ =>
    if (X : ℝ) ^ (1 - c) < ((A' k₁ k₂ - A k₁ k₂ : ℕ) : ℝ) then
      PureDigitCube.locCube (q' + 1)
        (PureDigitCube.win (fun x => PureDigitCube.e
            (γ * (PureDigitCube.sb b (P.eval ((k₁ * x : ℕ) : ℤ)) : ℝ) -
              γ * (PureDigitCube.sb b (P.eval ((k₂ * x : ℕ) : ℤ)) : ℝ)))
          (A k₁ k₂) (A' k₁ k₂ - A k₁ k₂)) (A' k₁ k₂ - A k₁ k₂) (Jf k₁ k₂)
    else 0 with hterm
  have hFn : ∀ k₁ k₂ : ℕ, ∀ x, ‖(fun x => PureDigitCube.e
      (γ * (PureDigitCube.sb b (P.eval ((k₁ * x : ℕ) : ℤ)) : ℝ) -
        γ * (PureDigitCube.sb b (P.eval ((k₂ * x : ℕ) : ℤ)) : ℝ))) x‖ ≤ 1 :=
    fun _ _ _ => (PureDigitCube.norm_e _).le
  have ht0 : ∀ k₁ k₂, 0 ≤ term k₁ k₂ := by
    intro k₁ k₂; simp only [hterm]; split_ifs
    · exact locCube_nonneg _ _ _ _
    · exact le_rfl
  have ht1 : ∀ k₁ k₂, term k₁ k₂ ≤ 1 := by
    intro k₁ k₂; simp only [hterm]; split_ifs with h
    · have hY : 1 ≤ A' k₁ k₂ - A k₁ k₂ := by
        have : (0:ℝ) < ((A' k₁ k₂ - A k₁ k₂ : ℕ) : ℝ) := lt_of_le_of_lt (by positivity) h
        exact_mod_cast this
      have hJ : 1 ≤ Jf k₁ k₂ := by simp only [hJf]; split_ifs <;> omega
      exact locCube_le_one _ _ (hFn k₁ k₂) _ _ _ hY hJ
    · norm_num
  have htg : ∀ k₁ ∈ I, ∀ k₂ ∈ I, Good b a η (η / q₂) K k₁ k₂ → term k₁ k₂ ≤ Cg * (X : ℝ) ^ (-c) := by
    intro k₁ hk₁ k₂ hk₂ hg
    simp only [hterm]
    split_ifs with h
    · set Y := A' k₁ k₂ - A k₁ k₂ with hY
      have hHY : H < Y := by
        have : (H:ℝ) < Y := lt_of_le_of_lt hXc h
        exact_mod_cast this
      have hJf : Jf k₁ k₂ = J0 := by simp only [hJf]; rw [if_pos (by omega)]
      rw [hJf]
      have hloc := locCube_runs (q' + 1) _ (hFn k₁ k₂) (A k₁ k₂) Y H J0 hH1n hHY.le hJ01
        (Cr * ((b ^ η : ℕ) : ℝ) ^ (-cr)) (by positivity) (fun m _ =>
          hRb η hηη₀ X K hHK hKX F3 k₁ hk₁ k₂ hk₂ hg (A k₁ k₂ + m * H)
            (le_trans (hAA k₁ k₂).1 (Nat.le_add_right _ _)))
      refine hloc.trans ?_
      have hYr : (0:ℝ) < Y := lt_of_le_of_lt (by positivity) h
      have hHpos : (0:ℝ) < H := by linarith
      have a1 : Cr * ((b ^ η : ℕ) : ℝ) ^ (-cr) ≤ Cr * (X:ℝ) ^ (-c) := by
        have : ((b ^ η : ℕ) : ℝ) = H := rfl
        rw [this]; exact mul_le_mul_of_nonneg_left hHc hCr
      have a2 : 4 * 2 ^ (q' + 1) * (((q' + 1) * J0 : ℕ) : ℝ) / H ≤
          4 * 2 ^ (q' + 1) * ((q' + 1 : ℕ) : ℝ) * (X:ℝ) ^ (-c) := by
        have e : 4 * 2 ^ (q' + 1) * (((q' + 1) * J0 : ℕ) : ℝ) / H =
            4 * 2 ^ (q' + 1) * ((q' + 1 : ℕ) : ℝ) * ((J0 : ℝ) / H) := by push_cast; ring
        rw [e]; gcongr
      have a3 : (H : ℝ) / Y ≤ (X:ℝ) ^ (-c) := by
        rw [div_le_iff₀ hYr]
        have h3 : (X:ℝ) ^ (-c) * (X:ℝ) ^ (1 - c) ≤ (X:ℝ) ^ (-c) * Y :=
          mul_le_mul_of_nonneg_left h.le (by positivity)
        have h4 : (H:ℝ) ≤ (X:ℝ) ^ (-c) * (X:ℝ) ^ (1 - c) := by
          rw [← Real.rpow_add hX0r]
          refine R2.trans (Real.rpow_le_rpow_of_exponent_le hXr ?_)
          have : (1:ℝ) / q₁ ≤ 1 / 2 := by rw [div_le_div_iff₀ hq₁pos (by norm_num)]; linarith
          linarith
        linarith
      rw [hCg]
      have : (0:ℝ) ≤ (X:ℝ) ^ (-c) := by positivity
      nlinarith
    · positivity
  have htb : ∀ k₁ ∈ I, ∀ k₂ ∈ I, term k₁ k₂ ≤ Cg * (X : ℝ) ^ (-c) +
      (if ¬ Good b a η (η / q₂) K k₁ k₂ then 1 else 0) := by
    intro k₁ hk₁ k₂ hk₂
    by_cases hg : Good b a η (η / q₂) K k₁ k₂
    · rw [if_neg (not_not.mpr hg), add_zero]; exact htg k₁ hk₁ k₂ hk₂ hg
    · rw [if_pos hg]
      have := ht1 k₁ k₂
      have : (0:ℝ) ≤ Cg * (X : ℝ) ^ (-c) := by positivity
      linarith
  -- the sum
  have hIc : (I.card : ℝ) = K := by
    rw [hI, Nat.card_Ico]; have : 2 * K - K = K := by omega
    rw [this]
  have hbad := hAd η K hHK F3
  have hbad' : (((I ×ˢ I).filter (fun p : ℕ × ℕ => ¬ Good b a η (η / q₂) K p.1 p.2)).card : ℝ)
      ≤ CA * (K : ℝ) ^ 2 * (X:ℝ) ^ (-c) := by
    refine (le_trans (by convert hbad using 1) ?_)
    have hHrc : Hr b η ^ (-cA) ≤ (X:ℝ) ^ (-c) := by
      rw [← hHr]
      exact rpow_neg_le_of X H cA (1 / (2 * q₁)) c hXr R1' (by norm_num) (by
        have : cA * (1 / (2 * (q₁:ℝ))) = cA / (2 * q₁) := by ring
        rw [this]; exact hcA')
    exact mul_le_mul_of_nonneg_left hHrc (by positivity)
  show ∑ k₁ ∈ I, ∑ k₂ ∈ I.filter (fun k₂ => k₂ ≠ k₁ ∧ Nat.floor ((K : ℝ) ^ (1 / 3 : ℝ)) < k₁ / Nat.gcd k₁ k₂),
      term k₁ k₂ ≤ (Cg + CA) * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c)
  calc ∑ k₁ ∈ I, ∑ k₂ ∈ I.filter (fun k₂ => k₂ ≠ k₁ ∧ Nat.floor ((K : ℝ) ^ (1 / 3 : ℝ)) < k₁ / Nat.gcd k₁ k₂),
        term k₁ k₂
      ≤ ∑ k₁ ∈ I, ∑ k₂ ∈ I, term k₁ k₂ :=
        sum_le_sum (fun k₁ _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun k₂ _ _ => ht0 k₁ k₂))
    _ ≤ ∑ k₁ ∈ I, ∑ k₂ ∈ I, (Cg * (X : ℝ) ^ (-c) +
          (if ¬ Good b a η (η / q₂) K k₁ k₂ then 1 else 0)) :=
        sum_le_sum (fun k₁ hk₁ => sum_le_sum (fun k₂ hk₂ => htb k₁ hk₁ k₂ hk₂))
    _ = (I.card : ℝ) * I.card * (Cg * (X : ℝ) ^ (-c)) +
          (((I ×ˢ I).filter (fun p : ℕ × ℕ => ¬ Good b a η (η / q₂) K p.1 p.2)).card : ℝ) := by
        simp_rw [sum_add_distrib]
        congr 1
        · simp [sum_const]; ring
        · rw [← sum_boole, sum_product]
    _ ≤ (K : ℝ) * K * (Cg * (X : ℝ) ^ (-c)) + CA * (K : ℝ) ^ 2 * (X:ℝ) ^ (-c) := by
        rw [hIc]; linarith
    _ = (Cg + CA) * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c) := by ring

/-- **Paper 4's linear `NonResPair`, savings before `P`.** -/
theorem nonResPair_linear (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z)
    (q : ℕ) (hq : 1 ≤ q) :
    ∃ c₂ : ℝ → ℝ, (∀ u, 0 < u → 0 < c₂ u) ∧
      ∀ P : Polynomial ℤ, P.natDegree = 1 → 0 < P.leadingCoeff →
        ∀ u : ℝ, 0 < u → PureDigitCubeWire.NonResPair b P γ q u (c₂ u) := by
  classical
  refine ⟨fun u => if h : 0 < u then Classical.choose (pair_cube_uniform b hb γ hγ q hq u h) else 1,
    fun u hu => ?_, fun P hd hlead u hu => ?_⟩
  · simp only [dif_pos hu]; exact (Classical.choose_spec (pair_cube_uniform b hb γ hγ q hq u hu)).1
  · simp only [dif_pos hu]
    exact (Classical.choose_spec (pair_cube_uniform b hb γ hγ q hq u hu)).2 P hd hlead

end H4P.HL.UR.DC.NR1

#print axioms H4P.HL.UR.DC.NR1.pair_cube_uniform
#print axioms H4P.HL.UR.DC.NR1.nonResPair_linear
