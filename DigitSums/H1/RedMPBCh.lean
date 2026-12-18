import Mathlib
import DigitSums.H1.RedMPBCg

/-!
# `prop:both`, B-17: the choice of the parameters, and `sampleCore`
-/

open Finset
open scoped BigOperators

noncomputable section

namespace DigitSums.H1.RedM

namespace B17C

open B17 B16

lemma large (c e : ℝ) (he : 0 < e) : ∃ N1 : ℝ, 1 ≤ N1 ∧ ∀ N : ℝ, N1 ≤ N → c ≤ N ^ e := by
  refine ⟨max 1 ((max c 1) ^ e⁻¹), le_max_left _ _, fun N hN => ?_⟩
  have h1 : (max c 1) ^ e⁻¹ ≤ N := le_trans (le_max_right _ _) hN
  have h0 : 0 ≤ (max c 1) ^ e⁻¹ := Real.rpow_nonneg (by positivity) _
  calc c ≤ max c 1 := le_max_left _ _
    _ = ((max c 1) ^ e⁻¹) ^ e := (Real.rpow_inv_rpow (by positivity) he.ne').symm
    _ ≤ N ^ e := Real.rpow_le_rpow h0 h1 he.le

lemma npow_le {N x y : ℝ} (hN : 1 ≤ N) (h : x ≤ y) : N ^ x ≤ N ^ y :=
  Real.rpow_le_rpow_of_exponent_le hN h

lemma npow_mul {N : ℝ} (hN : 0 < N) (x y : ℝ) : N ^ x * N ^ y = N ^ (x + y) :=
  (Real.rpow_add hN x y).symm

lemma npow_pow {N : ℝ} (hN : 0 < N) (x : ℝ) (n : ℕ) : (N ^ x) ^ n = N ^ (x * n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]

lemma height_mono {N α T T' : ℝ} (h : T ≤ T') (hH : Spec.heightAtLeast N α T') :
    Spec.heightAtLeast N α T := fun j hj => h.trans (hH j hj)

lemma Ls_eq (N Q A : ℝ) (g : ℕ) (hg : 0 < g) (hA : 0 < A) (hN : 0 < N) :
    Ls N Q A g = A * Q ^ 2 / (N * g) := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  unfold Ls; field_simp

lemma W0s_le (N Q A : ℝ) (g : ℕ) (hg : 0 < g) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    (W0s N Q A g : ℝ) ≤ 5 * Q / Ls N Q A g := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  unfold W0s
  refine (Nat.floor_le (by positivity)).trans (le_of_eq ?_)
  unfold Ls; field_simp

lemma muA_le (A D Q : ℝ) (hA : 0 ≤ A) (hQ : 0 < Q) :
    (muA A D Q : ℝ) ≤ 4 * A * D ^ 2 / Q + 1 := by
  unfold muA
  push_cast
  have : 2 * A / (Q / (2 * D ^ 2)) = 4 * A * D ^ 2 / Q := by
    rcases eq_or_ne D 0 with h | h
    · subst h; simp
    · field_simp; ring
  rw [← this]
  gcongr
  exact Nat.floor_le (by
    rcases eq_or_ne D 0 with h | h
    · subst h; simp
    · positivity)

/-- The total constant. -/
def Ktot (C : ℝ) (J : ℕ) (Kτ Kℓ K1 : ℝ) : ℝ :=
  144 * 4 ^ (J + 1) * C + 843744 * C * Kτ ^ 5 * K1 + 900 * C * K1 ^ 2
    + 2 * (6000 * C * K1 ^ 2 * Kτ ^ 7 * Kℓ ^ 2) + 2000000000 * C * Kτ ^ 12 * Kℓ ^ 5 * K1

lemma kz_le {K Z V T : ℝ} (k : ℕ) (hk : k ≤ 21) (hK : 0 ≤ K) (hZ : 1 ≤ Z) (hV : 0 < V)
    (hT : 0 ≤ T) : K * Z ^ k / V * T ≤ K * (Z ^ 21 / V * T) := by
  have : Z ^ k ≤ Z ^ 21 := pow_le_pow_right₀ hZ hk
  calc K * Z ^ k / V * T = K * (Z ^ k / V * T) := by ring
    _ ≤ K * (Z ^ 21 / V * T) := by gcongr

set_option maxHeartbeats 4000000 in
/-- **`sbound` against `A⁴/L³`.** -/
theorem sbound_le (C : ℝ) (J : ℕ) (N Q A η : ℝ) (g J0 : ℕ) (τ0 a Xr : ℝ) (D0 : ℕ)
    (Z V Kτ Kℓ K1 : ℝ) (hC : 0 ≤ C) (hg : 0 < g) (hN : 0 < N)
    (hL : 1 ≤ Ls N Q A g) (hQ : 1 ≤ Q) (hA : 1 ≤ A) (hZ : 1 ≤ Z) (hV : 1 ≤ V) (hD : N ^ η = Z)
    (hτ1 : 1 ≤ τ0) (hτ : τ0 ≤ Kτ * Z) (hℓ1 : 1 ≤ 3 + 2 * Real.log (2 * Q))
    (hℓ : 3 + 2 * Real.log (2 * Q) ≤ Kℓ * Z) (hK1 : 1 ≤ K1)
    (hLQ : Ls N Q A g ≤ Q) (hLA : Ls N Q A g ≤ A)
    (hF1 : Ls N Q A g * V ≤ K1 * Q) (hF2 : Q * Ls N Q A g * V ≤ K1 * A ^ 2)
    (hF3 : Ls N Q A g * V ≤ K1 * A) (hF4 : Q * V ≤ K1 * A ^ 2) (hF5 : Q ^ 2 * V ≤ K1 * A ^ 3)
    (hJlo : Z * Ls N Q A g ≤ J0) (hJhi : (J0 : ℝ) ≤ 2 * Z * Ls N Q A g)
    (hZJ : Ls N Q A g ^ 4 * V ≤ Z ^ J) (hX0 : 0 ≤ Xr)
    (hX : Xr ≤ 10 * Q * (Q / g) / Ls N Q A g) (ha1 : 1 ≤ a) (haV : V ≤ a) (haA : a ^ 4 ≤ A)
    (hD01 : 1 ≤ D0) (hD0a : (D0 : ℝ) ≤ a) (hD0a' : a ≤ 2 * D0) :
    sbound C J N Q A η g J0 τ0 a Xr D0
      ≤ Ktot C J Kτ Kℓ K1 * Z ^ 21 / V * (A ^ 4 / Ls N Q A g ^ 3) := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hP : 0 < Q / g := div_pos (by linarith) hg'
  have hA0 : 0 < A := by linarith
  have hQ0 : 0 < Q := by linarith
  have hV0 : 0 < V := by linarith
  set L := Ls N Q A g with hLdef
  have hL0 : 0 < L := by linarith
  have hKτ : 0 ≤ Kτ := by by_contra h; push_neg at h; nlinarith
  have hKℓ : 0 ≤ Kℓ := by by_contra h; push_neg at h; nlinarith
  have hT : 0 ≤ A ^ 4 / L ^ 3 := by positivity
  have hμ : (muA A (N ^ η) Q : ℝ) ≤ 4 * A * Z ^ 2 / Q + 1 := by
    have := muA_le A (N ^ η) Q hA0.le hQ0
    calc (muA A (N ^ η) Q : ℝ) ≤ 4 * A * (N ^ η) ^ 2 / Q + 1 := this
      _ = 4 * A * Z ^ 2 / Q + 1 := by rw [hD]
  have hW : (W0s N Q A g : ℝ) ≤ 5 * Q / L := W0s_le N Q A g hg hA0 hN hQ0
  have hT2 : (⌊2 * τ0⌋₊ : ℝ) ≤ 2 * τ0 := Nat.floor_le (by linarith)
  have hDp : 0 < N ^ η := Real.rpow_pos_of_pos hN η
  have hDZ : (N ^ η) ^ 2 ≤ Z ^ 2 := by rw [hD]
  have e0 := t0_le C L A Z V J J0 hC hL hA hZ hV0 hJlo hZJ
  have e1 := t1_le C L (Q / g) Q A τ0 Z V Kτ K1 (muA A (N ^ η) Q) (W0s N Q A g) J0 ⌊2 * τ0⌋₊
    hC hL hP hQ hA hZ hV0 hτ1 hτ hLQ hLA hF1 hF2 hμ hW hJhi hT2
  have e2 := t2_le C L Q A Z V K1 (muA A (N ^ η) Q) hC hL hQ hA hZ hV hF1 hF3 hμ
  have e3 := t3_le C L (Q / g) Q A (N ^ η) τ0 (3 + 2 * Real.log (2 * Q)) Z V Kτ Kℓ K1
    (muA A (N ^ η) Q) (W0s N Q A g) hC hL hP hQ hA hZ hV hDp hDZ hτ1 hτ hℓ1 hℓ hK1 hF1 hF3 hF4
    hF5 hμ hW
  have e5 := t5_le C L (Q / g) Q A (N ^ η) τ0 Z V Kτ Kℓ K1 a Xr (muA A (N ^ η) Q) (W0s N Q A g) D0
    ⌊2 * τ0⌋₊ hC hL hP hQ hA hZ hV hDp hDZ hτ1 hτ hℓ1 hℓ hK1 hF4 hF5 hμ hW hX0
    (hX.trans_eq (by ring)) hT2 ha1 haV haA hD01 hD0a hD0a'
  have k0 : 144 * 4 ^ (J + 1) * C / V * (A ^ 4 / L ^ 3)
      ≤ 144 * 4 ^ (J + 1) * C * (Z ^ 21 / V * (A ^ 4 / L ^ 3)) := by
    have := kz_le 0 (by norm_num) (by positivity : (0 : ℝ) ≤ 144 * 4 ^ (J + 1) * C) hZ hV0 hT
    simpa using this
  have k1 := kz_le 10 (by norm_num) (by positivity : (0 : ℝ) ≤ 843744 * C * Kτ ^ 5 * K1) hZ hV0 hT
  have k2 := kz_le 4 (by norm_num) (by positivity : (0 : ℝ) ≤ 900 * C * K1 ^ 2) hZ hV0 hT
  have k3 := kz_le 12 (by norm_num) (by positivity : (0 : ℝ) ≤ 6000 * C * K1 ^ 2 * Kτ ^ 7 * Kℓ ^ 2)
    hZ hV0 hT
  have k5 := kz_le 21 (by norm_num)
    (by positivity : (0 : ℝ) ≤ 2000000000 * C * Kτ ^ 12 * Kℓ ^ 5 * K1) hZ hV0 hT
  have hfin : Ktot C J Kτ Kℓ K1 * Z ^ 21 / V * (A ^ 4 / L ^ 3)
      = Ktot C J Kτ Kℓ K1 * (Z ^ 21 / V * (A ^ 4 / L ^ 3)) := by ring
  rw [hfin]
  unfold sbound cs Ktot
  rw [← hLdef]
  linarith

set_option maxHeartbeats 8000000 in
/-- **The sample bound (`sampleCore`), from `WeilKloosterman`.** -/
theorem sampleCore_holds (hW : WeilKloosterman) : sampleCore := by
  intro θ σ m hθ1 hθ2 hσ hm κ hκ
  have hg1 : 0 < 1 - 2 * θ := by linarith
  set ks : ℝ := min (σ / 32) (1 / 1000) with hks
  have hks0 : 0 < ks := lt_min (by positivity) (by norm_num)
  have hks1 : ks ≤ 1 / 1000 := min_le_right _ _
  have hks2 : ks ≤ σ / 32 := min_le_left _ _
  set ν : ℝ := min (min m ((1 - 2 * θ) / 2)) ks with hν
  have hν0 : 0 < ν := lt_min (lt_min hm (by linarith)) hks0
  have hνm : ν ≤ m := (min_le_left _ _).trans (min_le_left _ _)
  have hνg : ν ≤ (1 - 2 * θ) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hνk : ν ≤ ks := min_le_right _ _
  set ε : ℝ := ν / 100 with hε
  have hε0 : 0 < ε := by positivity
  set J : ℕ := ⌈5 / ε⌉₊ with hJ
  have hεJ : 5 ≤ ε * J := by
    have := Nat.le_ceil (5 / ε)
    rw [div_le_iff₀ hε0] at this; linarith
  obtain ⟨C, A0, hC0, hSB⟩ := sample_bound hW J
  obtain ⟨Cτ, hCτ0, hCτ⟩ := P2SubpowerAux.tau_bound ε hε0
  have hCτ1 : 1 ≤ Cτ := by
    have := hCτ 1 le_rfl
    simp at this
    linarith
  set Kτ : ℝ := Cτ * (20 * κ) ^ ε with hKτ
  set Kℓ : ℝ := 3 + 2 * (2 * κ) ^ ε / ε with hKℓ
  set K1 : ℝ := κ ^ 5 with hK1
  have hK1one : 1 ≤ K1 := one_le_pow₀ hκ
  obtain ⟨N₁, -, hN₁⟩ := large κ θ (by linarith)
  obtain ⟨N₂, -, hN₂⟩ := large κ (1 / 3) (by norm_num)
  obtain ⟨N₃, -, hN₃⟩ := large κ (1 / 4) (by norm_num)
  obtain ⟨N₄, -, hN₄⟩ := large (101 * κ ^ 3) (19 / 100) (by norm_num)
  obtain ⟨N₅, -, hN₅⟩ := large A0 ks hks0
  obtain ⟨N₆, -, hN₆⟩ := large κ (1 / 5) (by norm_num)
  obtain ⟨N₇, -, hN₇⟩ := large (κ / 10) (2 / 5) (by norm_num)
  obtain ⟨N₈, -, hN₈⟩ := large K1 ν hν0
  obtain ⟨N₉, -, hN₉⟩ := large (κ ^ 12) (1 / 2) (by norm_num)
  refine ⟨(1 - 2 * θ) / 4, by linarith, ε, hε0, ν / 2, by positivity, Ktot C J Kτ Kℓ K1,
    max N₁ (max N₂ (max N₃ (max N₄ (max N₅ (max N₆ (max N₇ (max N₈ N₉))))))), ?_⟩
  intro s hs1 hs2 hs3 N Q A α hNN hN2 hQ1 hQ2 hA1 hA2 hH b hb g hg1' hgW
  simp only [max_le_iff] at hNN
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := hNN
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hκ0 : 0 < κ := by linarith
  have hs_lt : s ≤ 1 / 4 + θ / 2 := by linarith
  have hg : 0 < g := by omega
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg1'
  have hg0 : (0 : ℝ) < g := by linarith
  -- `Q`, `A`
  have hQone : 1 ≤ Q := by
    have := hN₁ N h₁
    have : κ * 1 ≤ κ * Q := by linarith
    exact le_of_mul_le_mul_left this hκ0
  have hAone : 1 ≤ A := by
    have h := hN₂ N h₂
    have : N ^ (1 / 3 : ℝ) ≤ N ^ s := npow_le hN1 hs1
    have : κ * 1 ≤ κ * A := by linarith
    exact le_of_mul_le_mul_left this hκ0
  have hQ0 : 0 < Q := by linarith
  have hA0 : 0 < A := by linarith
  -- the window for `g`
  have hgW2 : (g : ℝ) ^ 2 ≤ N ^ (4 * ε) * (A * Q ^ 2 / N) := by
    unfold gcdWindow at hgW
    have h0 : 0 ≤ (g : ℝ) := hg0.le
    calc (g : ℝ) ^ 2 ≤ (N ^ (2 * ε) * Real.sqrt (A * Q ^ 2 / N)) ^ 2 := pow_le_pow_left₀ h0 hgW 2
      _ = (N ^ (2 * ε)) ^ 2 * (Real.sqrt (A * Q ^ 2 / N)) ^ 2 := by ring
      _ = N ^ (4 * ε) * (A * Q ^ 2 / N) := by
          rw [Real.sq_sqrt (by positivity), npow_pow hN0]; push_cast; ring_nf
  have hNA : N ^ (4 * ε) * A ≤ 4 * N := by
    have h := hN₃ N h₃
    calc N ^ (4 * ε) * A ≤ N ^ (4 * ε) * (κ * N ^ s) := by gcongr
      _ ≤ N ^ (4 * ε) * (N ^ (1 / 4 : ℝ) * N ^ s) := by gcongr
      _ = N ^ (4 * ε + 1 / 4 + s) := by rw [npow_mul hN0, npow_mul hN0]; ring_nf
      _ ≤ N ^ (1 : ℝ) := npow_le hN1 (by linarith)
      _ ≤ 4 * N := by rw [Real.rpow_one]; linarith
  have hg2Q : (g : ℝ) ≤ 2 * Q := by
    have h1 : (g : ℝ) ^ 2 ≤ (2 * Q) ^ 2 := by
      calc (g : ℝ) ^ 2 ≤ N ^ (4 * ε) * (A * Q ^ 2 / N) := hgW2
        _ = (N ^ (4 * ε) * A) * Q ^ 2 / N := by ring
        _ ≤ (4 * N) * Q ^ 2 / N := by gcongr
        _ = (2 * Q) ^ 2 := by field_simp; ring
    nlinarith
  have hP : 1 / 2 ≤ Q / g := by rw [le_div_iff₀ hg0]; linarith
  -- `L`
  have hLeq := Ls_eq N Q A g hg hA0 hN0
  set L := Ls N Q A g with hLdef
  set X := A * Q ^ 2 / N with hXdef
  have hX101 : 101 * N ^ (4 * ε) ≤ X := by
    have h := hN₄ N h₄
    have hA' : N ^ s ≤ κ * A := hA1
    have hQ' : N ^ θ ≤ κ * Q := hQ1
    have hAQ : N ^ (s + 2 * θ) ≤ κ ^ 3 * (A * Q ^ 2) := by
      calc N ^ (s + 2 * θ) = N ^ s * (N ^ θ) ^ 2 := by
            rw [npow_pow hN0, npow_mul hN0]; push_cast; ring_nf
        _ ≤ (κ * A) * (κ * Q) ^ 2 := by gcongr
        _ = κ ^ 3 * (A * Q ^ 2) := by ring
    have h2 : 101 * κ ^ 3 * (N ^ (4 * ε) * N) ≤ N ^ (s + 2 * θ) := by
      calc 101 * κ ^ 3 * (N ^ (4 * ε) * N) ≤ N ^ (19 / 100 : ℝ) * (N ^ (4 * ε) * N ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; gcongr
        _ = N ^ (19 / 100 + 4 * ε + 1) := by rw [npow_mul hN0, npow_mul hN0]; ring_nf
        _ ≤ N ^ (s + 2 * θ) := npow_le hN1 (by linarith)
    rw [hXdef, le_div_iff₀ hN0]
    have hκ3 : 0 < κ ^ 3 := by positivity
    nlinarith
  have hL2 : 101 ≤ L ^ 2 := by
    have hN4 : 0 < N ^ (4 * ε) := Real.rpow_pos_of_pos hN0 _
    have hLX : L = X / g := by rw [hLeq, hXdef]; field_simp
    rw [hLX, div_pow, le_div_iff₀ (by positivity)]
    have hX0 : 0 < X := by rw [hXdef]; positivity
    calc 101 * (g : ℝ) ^ 2 ≤ 101 * (N ^ (4 * ε) * X) := by gcongr
      _ = (101 * N ^ (4 * ε)) * X := by ring
      _ ≤ X * X := by gcongr
      _ = X ^ 2 := by ring
  have hL10 : 10 < L := by
    have hL0 : 0 < L := by rw [hLeq]; positivity
    nlinarith
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLX : L ≤ X := by
    rw [hLeq, hXdef, div_le_div_iff₀ (by positivity) hN0]
    have : 0 ≤ A * Q ^ 2 * N := by positivity
    nlinarith
  -- the savings
  set V := N ^ ν with hVdef
  have hV1 : 1 ≤ V := Real.one_le_rpow hN1 hν0.le
  have hV0 : 0 < V := by linarith
  have hK1V : K1 ≤ V := hN₈ N h₈
  have hAup : A ≤ κ * N ^ s := hA2
  have hQup : Q ≤ κ * N ^ θ := hQ2
  have hAlo : N ^ s ≤ κ * A := hA1
  have hQlo : N ^ θ ≤ κ * Q := hQ1
  have hκ5 : κ ^ 2 ≤ K1 := pow_le_pow_right₀ hκ (by norm_num)
  have hF1 : L * V ≤ K1 * Q := by
    have hAQV : A * Q * V ≤ κ ^ 2 * N := by
      calc A * Q * V ≤ (κ * N ^ s) * (κ * N ^ θ) * N ^ ν := by gcongr
        _ = κ ^ 2 * (N ^ s * N ^ θ * N ^ ν) := by ring
        _ = κ ^ 2 * N ^ (s + θ + ν) := by rw [npow_mul hN0, npow_mul hN0]
        _ ≤ κ ^ 2 * N ^ (1 : ℝ) := mul_le_mul_of_nonneg_left (npow_le hN1 (by linarith)) (by positivity)
        _ = κ ^ 2 * N := by rw [Real.rpow_one]
    calc L * V ≤ X * V := by gcongr
      _ = Q * (A * Q * V) / N := by rw [hXdef]; ring
      _ ≤ Q * (κ ^ 2 * N) / N := by gcongr
      _ = κ ^ 2 * Q := by field_simp
      _ ≤ K1 * Q := by gcongr
  have hF2 : Q * L * V ≤ K1 * A ^ 2 := by
    have hQ3 : Q ^ 3 * V ≤ κ ^ 4 * (A * N) := by
      calc Q ^ 3 * V ≤ (κ * N ^ θ) ^ 3 * N ^ ν := by gcongr
        _ = κ ^ 3 * ((N ^ θ) ^ 3 * N ^ ν) := by ring
        _ = κ ^ 3 * N ^ (θ * 3 + ν) := by rw [npow_pow hN0, npow_mul hN0]; push_cast; ring_nf
        _ ≤ κ ^ 3 * N ^ (s + 1) := mul_le_mul_of_nonneg_left (npow_le hN1 (by linarith)) (by positivity)
        _ = κ ^ 3 * (N ^ s * N) := by rw [← npow_mul hN0, Real.rpow_one]
        _ ≤ κ ^ 3 * ((κ * A) * N) := by gcongr
        _ = κ ^ 4 * (A * N) := by ring
    calc Q * L * V ≤ Q * X * V := by gcongr
      _ = A * (Q ^ 3 * V) / N := by rw [hXdef]; field_simp
      _ ≤ A * (κ ^ 4 * (A * N)) / N := by gcongr
      _ = κ ^ 4 * A ^ 2 := by field_simp
      _ ≤ K1 * A ^ 2 := by gcongr; exact pow_le_pow_right₀ hκ (by norm_num)
  have hF3 : L * V ≤ K1 * A := by
    have hQ2V : Q ^ 2 * V ≤ κ ^ 2 * N := by
      calc Q ^ 2 * V ≤ (κ * N ^ θ) ^ 2 * N ^ ν := by gcongr
        _ = κ ^ 2 * ((N ^ θ) ^ 2 * N ^ ν) := by ring
        _ = κ ^ 2 * N ^ (θ * 2 + ν) := by rw [npow_pow hN0, npow_mul hN0]; push_cast; ring_nf
        _ ≤ κ ^ 2 * N ^ (1 : ℝ) := mul_le_mul_of_nonneg_left (npow_le hN1 (by linarith)) (by positivity)
        _ = κ ^ 2 * N := by rw [Real.rpow_one]
    calc L * V ≤ X * V := by gcongr
      _ = A * (Q ^ 2 * V) / N := by rw [hXdef]; ring
      _ ≤ A * (κ ^ 2 * N) / N := by gcongr
      _ = κ ^ 2 * A := by field_simp
      _ ≤ K1 * A := by gcongr
  have hF4 : Q * V ≤ K1 * A ^ 2 := by
    calc Q * V ≤ (κ * N ^ θ) * N ^ ν := by gcongr
      _ = κ * N ^ (θ + ν) := by rw [mul_assoc, npow_mul hN0]
      _ ≤ κ * N ^ (s * 2) := mul_le_mul_of_nonneg_left (npow_le hN1 (by linarith)) (by positivity)
      _ = κ * (N ^ s) ^ 2 := by rw [npow_pow hN0]; push_cast; ring_nf
      _ ≤ κ * (κ * A) ^ 2 := by gcongr
      _ = κ ^ 3 * A ^ 2 := by ring
      _ ≤ K1 * A ^ 2 := by gcongr; exact pow_le_pow_right₀ hκ (by norm_num)
  have hF5 : Q ^ 2 * V ≤ K1 * A ^ 3 := by
    calc Q ^ 2 * V ≤ (κ * N ^ θ) ^ 2 * N ^ ν := by gcongr
      _ = κ ^ 2 * ((N ^ θ) ^ 2 * N ^ ν) := by ring
      _ = κ ^ 2 * N ^ (θ * 2 + ν) := by rw [npow_pow hN0, npow_mul hN0]; push_cast; ring_nf
      _ ≤ κ ^ 2 * N ^ (s * 3) := mul_le_mul_of_nonneg_left (npow_le hN1 (by linarith)) (by positivity)
      _ = κ ^ 2 * (N ^ s) ^ 3 := by rw [npow_pow hN0]; push_cast; ring_nf
      _ ≤ κ ^ 2 * (κ * A) ^ 3 := by gcongr
      _ = K1 * A ^ 3 := by rw [hK1]; ring
  have hLQ : L ≤ Q := by
    have : L * V ≤ Q * V := hF1.trans ((mul_le_mul_of_nonneg_right hK1V (by linarith)).trans_eq (mul_comm _ _))
    exact le_of_mul_le_mul_right this hV0
  have hLA : L ≤ A := by
    have : L * V ≤ A * V := hF3.trans ((mul_le_mul_of_nonneg_right hK1V (by linarith)).trans_eq (mul_comm _ _))
    exact le_of_mul_le_mul_right this hV0
  -- `Z`
  set Z : ℝ := N ^ ε with hZdef
  have hZ1 : 1 ≤ Z := Real.one_le_rpow hN1 hε0.le
  have hZ0 : 0 < Z := by linarith
  have hZL : 1 ≤ Z * L := by nlinarith
  -- `τ₀`
  set Nτ : ℝ := 20 * κ * N with hNτ
  have hNτ1 : 1 ≤ Nτ := by rw [hNτ]; nlinarith
  set τ0 : ℝ := Cτ * Nτ ^ ε with hτ0
  have hτ1 : 1 ≤ τ0 := by
    have : 1 ≤ Nτ ^ ε := Real.one_le_rpow hNτ1 hε0.le
    rw [hτ0]; nlinarith
  have hτdiv : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ Nτ → (n.divisors.card : ℝ) ≤ τ0 := by
    intro n hn1 hn
    have h := hCτ n hn1
    have : (n : ℝ) ^ ε ≤ Nτ ^ ε := Real.rpow_le_rpow (by positivity) hn hε0.le
    calc (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ ε := by exact_mod_cast h
      _ ≤ Cτ * Nτ ^ ε := by gcongr
  have hτK : τ0 ≤ Kτ * Z := by
    rw [hτ0, hKτ, hZdef, hNτ, Real.mul_rpow (by positivity) hN0.le]; ring_nf; rfl
  have hQN : Q ≤ κ * N := by
    have : N ^ θ ≤ N := by
      calc N ^ θ ≤ N ^ (1 : ℝ) := npow_le hN1 (by linarith)
        _ = N := Real.rpow_one N
    nlinarith
  have hNτQ : 2 * Q ≤ Nτ := by rw [hNτ]; nlinarith
  -- `ℓ`
  have hℓ1 : 1 ≤ 3 + 2 * Real.log (2 * Q) := by
    have : 0 ≤ Real.log (2 * Q) := Real.log_nonneg (by linarith)
    linarith
  have hℓ : 3 + 2 * Real.log (2 * Q) ≤ Kℓ * Z := by
    have h1 : Real.log (2 * Q) ≤ Real.log (2 * κ * N) :=
      Real.log_le_log (by linarith) (by nlinarith)
    have h2 : Real.log (2 * κ * N) ≤ (2 * κ * N) ^ ε / ε :=
      Real.log_le_rpow_div (by positivity) hε0
    have h3 : (2 * κ * N) ^ ε = (2 * κ) ^ ε * Z := by
      rw [hZdef, Real.mul_rpow (by positivity) hN0.le]
    have h4 : Kℓ * Z = 3 * Z + 2 * ((2 * κ) ^ ε * Z / ε) := by rw [hKℓ]; ring
    rw [h4, ← h3]
    linarith
  -- `J₀`
  set J0 : ℕ := ⌈Z * L⌉₊ with hJ0
  have hJlo : Z * L ≤ J0 := Nat.le_ceil _
  have hJhi : (J0 : ℝ) ≤ 2 * Z * L := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ Z * L)
    rw [← hJ0] at this
    linarith
  have hJ01 : 1 ≤ J0 := by
    have : (1 : ℝ) ≤ J0 := hZL.trans hJlo
    exact_mod_cast this
  have hJW : ((J0 * W0s N Q A g : ℕ) : ℝ) ≤ Nτ := by
    push_cast
    have hW := W0s_le N Q A g hg hA0 hN0 hQ0
    rw [← hLdef] at hW
    have hW0 : (0 : ℝ) ≤ W0s N Q A g := Nat.cast_nonneg _
    have hZQ : Z * Q ≤ κ * N := by
      calc Z * Q ≤ N ^ ε * (κ * N ^ θ) := by gcongr
        _ = κ * N ^ (ε + θ) := by rw [← npow_mul hN0]; ring
        _ ≤ κ * N ^ (1 : ℝ) := mul_le_mul_of_nonneg_left (npow_le hN1 (by linarith)) (by positivity)
        _ = κ * N := by rw [Real.rpow_one]
    calc (J0 : ℝ) * W0s N Q A g ≤ (2 * Z * L) * (5 * Q / L) := by gcongr
      _ = 10 * (Z * Q) := by field_simp; ring
      _ ≤ 10 * (κ * N) := by gcongr
      _ ≤ Nτ := by rw [hNτ]; nlinarith
  -- `L⁴ V ≤ Z^J`
  have hZJ : L ^ 4 * V ≤ Z ^ J := by
    have hQh : Q ≤ κ * N ^ (1 / 2 : ℝ) := hQ2.trans (mul_le_mul_of_nonneg_left
      (npow_le hN1 (by linarith)) (by positivity))
    have hκ4 : κ ^ 4 ≤ N ^ (1 / 2 : ℝ) :=
      (pow_le_pow_right₀ hκ (by norm_num : 4 ≤ 12)).trans (hN₉ N h₉)
    have hL4 : L ^ 4 ≤ κ ^ 4 * N ^ (2 : ℝ) := by
      calc L ^ 4 ≤ Q ^ 4 := pow_le_pow_left₀ hL0.le hLQ 4
        _ ≤ (κ * N ^ (1 / 2 : ℝ)) ^ 4 := pow_le_pow_left₀ hQ0.le hQh 4
        _ = κ ^ 4 * N ^ (2 : ℝ) := by
            rw [mul_pow, npow_pow hN0]; norm_num
    calc L ^ 4 * V ≤ (κ ^ 4 * N ^ (2 : ℝ)) * N ^ (1 : ℝ) := by
          gcongr
          exact npow_le hN1 (by linarith)
      _ ≤ (N ^ (1 / 2 : ℝ) * N ^ (2 : ℝ)) * N ^ (1 : ℝ) := by gcongr
      _ = N ^ (1 / 2 + 2 + 1 : ℝ) := by rw [npow_mul hN0, npow_mul hN0]
      _ ≤ N ^ (ε * J) := npow_le hN1 (by linarith)
      _ = Z ^ J := by rw [hZdef, npow_pow hN0]
  -- `Xr`
  set Xr : ℝ := 10 * (N / A) with hXr
  have hX0 : 0 ≤ Xr := by positivity
  have hXeq : Xr ≤ 10 * Q * (Q / g) / L := by
    apply le_of_eq
    rw [hXr, hLdef]; unfold Ls; field_simp
  have hXN : Xr ≤ Nτ := by
    have : N / A ≤ N := div_le_self hN0.le hAone
    rw [hXr, hNτ]; nlinarith
  -- `a`
  set a : ℝ := N ^ ks with hadef
  have ha1 : 1 ≤ a := Real.one_le_rpow hN1 hks0.le
  have hA0a : A0 ≤ a := hN₅ N h₅
  have ha100 : a ^ 100 = N ^ (ks * 100) := by rw [hadef, npow_pow hN0]; norm_num
  have ha100' : a ^ 100 ≤ N ^ (1 / 10 : ℝ) := by rw [ha100]; exact npow_le hN1 (by linarith)
  have hH' : Spec.heightAtLeast N α (a ^ 32) := by
    refine height_mono ?_ hH
    rw [hadef, npow_pow hN0]
    exact npow_le hN1 (by push_cast; linarith)
  have hκ5' : κ ≤ N ^ (1 / 5 : ℝ) := hN₆ N h₆
  have haA100 : a ^ 100 ≤ A := by
    have h : κ * a ^ 100 ≤ κ * A := by
      calc κ * a ^ 100 ≤ N ^ (1 / 5 : ℝ) * N ^ (1 / 10 : ℝ) := by gcongr
        _ = N ^ (1 / 5 + 1 / 10 : ℝ) := npow_mul hN0 _ _
        _ ≤ N ^ s := npow_le hN1 (by linarith)
        _ ≤ κ * A := hA1
    exact le_of_mul_le_mul_left h hκ0
  have haX : a ^ 100 ≤ Xr := by
    have h : A * a ^ 100 ≤ N := by
      calc A * a ^ 100 ≤ (κ * N ^ s) * N ^ (1 / 10 : ℝ) := by gcongr
        _ ≤ (N ^ (1 / 5 : ℝ) * N ^ s) * N ^ (1 / 10 : ℝ) := by gcongr
        _ = N ^ (1 / 5 + s + 1 / 10 : ℝ) := by rw [npow_mul hN0, npow_mul hN0]
        _ ≤ N ^ (1 : ℝ) := npow_le hN1 (by linarith)
        _ = N := Real.rpow_one N
    rw [hXr, mul_div_assoc', le_div_iff₀ hA0]
    calc a ^ 100 * A = A * a ^ 100 := mul_comm _ _
      _ ≤ N := h
      _ ≤ 10 * N := by linarith
  have hNaX : N ≤ a * (A * Xr) := by
    have : A * Xr = 10 * N := by rw [hXr]; field_simp
    rw [this]
    calc N = 1 * N := (one_mul N).symm
      _ ≤ a * N := mul_le_mul_of_nonneg_right ha1 hN0.le
      _ ≤ a * (10 * N) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have haA4 : a ^ 4 ≤ A := (pow_le_pow_right₀ ha1 (by norm_num : 4 ≤ 100)).trans haA100
  have haV : V ≤ a := npow_le hN1 hνk
  -- `D₀`
  set D0 : ℕ := ⌊a⌋₊ with hD0
  have hD01 : 1 ≤ D0 := (Nat.one_le_floor_iff a).2 ha1
  have hD0a : (D0 : ℝ) ≤ a := Nat.floor_le (by linarith)
  have hD0a' : a ≤ 2 * D0 := by
    have := Nat.lt_floor_add_one a
    rw [← hD0] at this
    have : (1 : ℝ) ≤ D0 := by exact_mod_cast hD01
    linarith
  have hD05 : (D0 : ℝ) ^ 5 ≤ a ^ 5 := pow_le_pow_left₀ (by positivity) hD0a 5
  -- assemble
  have hS := hSB N Q A α ε b hb g J0 τ0 Nτ a Xr D0 hN2 hQone hAone hg hP hL10 hJ01 hτ1 hτdiv
    hNτQ hJW hXN le_rfl hA0a hH' haA100 haX hNaX hD01 hD05
  have hT := sbound_le C J N Q A ε g J0 τ0 a Xr D0 Z V Kτ Kℓ K1 hC0 hg hN0 hL1 hQone hAone hZ1
    hV1 hZdef.symm hτ1 hτK hℓ1 hℓ hK1one hLQ hLA hF1 hF2 hF3 hF4 hF5 hJlo hJhi hZJ hX0 hXeq
    ha1 haV haA4 hD01 hD0a hD0a'
  have hKt : 0 ≤ Ktot C J Kτ Kℓ K1 := by
    rw [hKτ, hKℓ]; unfold Ktot; positivity
  have hZV : Z ^ 21 / V ≤ N ^ (-(ν / 2)) := by
    rw [hZdef, hVdef, npow_pow hN0, ← Real.rpow_sub hN0]
    exact npow_le hN1 (by push_cast; linarith)
  rw [← hLeq]
  have hT0 : 0 ≤ A ^ 4 / L ^ 3 := by positivity
  calc sampleSum N Q A α ε b g ≤ Ktot C J Kτ Kℓ K1 * Z ^ 21 / V * (A ^ 4 / L ^ 3) := hS.trans hT
    _ = Ktot C J Kτ Kℓ K1 * (A ^ 4 / L ^ 3) * (Z ^ 21 / V) := by ring
    _ ≤ Ktot C J Kτ Kℓ K1 * (A ^ 4 / L ^ 3) * N ^ (-(ν / 2)) := by gcongr

end B17C

end DigitSums.H1.RedM
