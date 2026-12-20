import Mathlib
import DigitSums.H1.D1220.EBElem

/-!
# D1220.EB — prop:base-endblock from prop:base-endblock-char

`base_endblock_of_char`: `Spec_BaseEndblockChar → Spec_BaseEndblock`, given the classical
Landau-type bound `Σ_{k≤D} φ(k)⁻¹ ≤ C_L (1 + log D)` (hypothesis `LandauSum`; it is discharged
from the repo's `LandauPhi.landau_dyadic` in `EBLandau.lean` when that module is available).

Proof (paper l. 1419–1428): `progLHS ≤ (Σ_{k≤D}φ(k)⁻¹)·charLHS + Σ_q q φ(q)⁻¹ E(q)`
(`progLHS_le`), `Σ_{k≤D}φ(k)⁻¹ ≤ 2 C_L n`, `E(q) ≤ b n log q` (`nonCopMass_le`), and
`D² n² ≪ M_f n^{-A}` from `M_f ≥ b^{0.98 n - 2 - n^{0.4}}` (`Mf_ge`, `growth`), with
`κ_* := min(κ_*^{char}, 1/100)`.  Empty cylinders (`dv s ≥ b`) give `Λ f ≡ 0`.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace D1220.EB

open DigitSums.H1.EndBlock

/-- Landau-type bound `Σ_{k≤D} φ(k)⁻¹ ≤ C_L (1 + log D)`. -/
def LandauSum : Prop :=
  ∃ CL : ℝ, 0 ≤ CL ∧ ∀ D : ℕ, ∑ k ∈ Icc 1 D, ((k.totient : ℝ))⁻¹ ≤ CL * (1 + Real.log D)

lemma Dn_le (n : ℕ) : (Dn n : ℝ) ≤ Real.exp ((n : ℝ) / 160000) :=
  Nat.floor_le (Real.exp_pos _).le

lemma log_Dn_le (n : ℕ) : Real.log (Dn n) ≤ (n : ℝ) / 160000 := by
  rcases Nat.eq_zero_or_pos (Dn n) with h | h
  · rw [h]; simp; positivity
  · have := Real.log_le_log (by exact_mod_cast h) (Dn_le n)
    rwa [Real.log_exp] at this

lemma Delta_zero (N q c : ℕ) : Delta (fun _ => 0) N q c = 0 := by simp [Delta]

theorem base_endblock_of_char (hL : LandauSum) (hchar : Spec_BaseEndblockChar) :
    Spec_BaseEndblock := by
  obtain ⟨CL, hCL0, hCL⟩ := hL
  intro b hb
  obtain ⟨κs, hκs, hspec⟩ := hchar b hb
  refine ⟨min κs (1 / 100), lt_min hκs (by norm_num), ?_⟩
  intro r0 W0 hr0 hcop hW A hA
  obtain ⟨Kc, hKc⟩ := hspec r0 W0 hr0 hcop hW (A + 1) (by linarith)
  obtain ⟨Kg, hKg0, hKg⟩ := growth hb (A + 2) (by linarith)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  refine ⟨2 * CL * |Kc| + b * Kg / 160000, ?_⟩
  intro n hn κ hκ C hC c hc
  have hκ1 : κ ≤ κs := hκ.trans (min_le_left _ _)
  have hκ2 : κ ≤ 1 / 100 := hκ.trans (min_le_right _ _)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hMf0 : 0 ≤ Mf b n C := Nat.cast_nonneg _
  have hpow0 : 0 < (n : ℝ) ^ (-A) := Real.rpow_pos_of_pos hn0 _
  have hKpos : 0 ≤ 2 * CL * |Kc| + b * Kg / 160000 := by positivity
  by_cases hbad : ∃ s ∈ C.Z, b ≤ C.dv s
  · -- empty cylinder
    have hz : LamF b C = fun _ => 0 := by
      funext m; unfold LamF; rw [g_eq_zero_of_bad (by omega) C hbad m, mul_zero]
    have : progLHS b n W0 C c = 0 := by
      unfold progLHS; rw [hz]; simp [Delta_zero]
    rw [this]; positivity
  simp only [not_exists, not_and, not_le] at hbad
  have hdv : ∀ s ∈ C.Z, C.dv s < b := hbad
  have hmain := progLHS_le b n W0 C c hc
  -- Landau factor
  have hLD : ∑ k ∈ Icc 1 (Dn n), ((k.totient : ℝ))⁻¹ ≤ 2 * CL * n := by
    refine (hCL (Dn n)).trans ?_
    have := log_Dn_le n
    have : 1 + Real.log (Dn n) ≤ 2 * n := by linarith
    nlinarith
  have hLD0 : 0 ≤ ∑ k ∈ Icc 1 (Dn n), ((k.totient : ℝ))⁻¹ := sum_nonneg fun _ _ => by positivity
  -- character part
  have hch := hKc n hn κ hκ1 C hC
  have hch0 : 0 ≤ charLHS b n W0 C :=
    sum_nonneg fun d _ => mul_nonneg (by positivity) (primSum_nonneg _ _ _)
  have hpowA : (n : ℝ) * (n : ℝ) ^ (-(A + 1)) = (n : ℝ) ^ (-A) := by
    rw [show -A = 1 + (-(A + 1)) by ring, Real.rpow_add hn0, Real.rpow_one]
  have hpart1 : (∑ k ∈ Icc 1 (Dn n), ((k.totient : ℝ))⁻¹) * charLHS b n W0 C ≤
      2 * CL * |Kc| * Mf b n C * (n : ℝ) ^ (-A) := by
    calc (∑ k ∈ Icc 1 (Dn n), ((k.totient : ℝ))⁻¹) * charLHS b n W0 C
        ≤ (2 * CL * n) * (Kc * Mf b n C * (n : ℝ) ^ (-(A + 1))) :=
          mul_le_mul hLD hch hch0 (by positivity)
      _ ≤ (2 * CL * n) * (|Kc| * Mf b n C * (n : ℝ) ^ (-(A + 1))) := by
          gcongr
          exact le_abs_self Kc
      _ = 2 * CL * |Kc| * Mf b n C * ((n : ℝ) * (n : ℝ) ^ (-(A + 1))) := by ring
      _ = _ := by rw [hpowA]
  -- omitted prime powers
  set Qs := (Icc 2 (Dn n)).filter (fun q => Nat.Coprime q W0) with hQs
  have hterm : ∀ q ∈ Qs, (q : ℝ) * ((q.totient : ℝ))⁻¹ * nonCopMass (LamF b C) (b ^ n) q ≤
      (Dn n : ℝ) * ((b * n : ℝ) * ((n : ℝ) / 160000)) := by
    intro q hq
    have hqI := (mem_filter.1 hq).1
    have hq2 := (mem_Icc.1 hqI).1
    have hqD := (mem_Icc.1 hqI).2
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
    have hφ1 : (1 : ℝ) ≤ q.totient := by
      exact_mod_cast Nat.totient_pos.2 (by omega : 0 < q)
    have hφinv : ((q.totient : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hφ1
    have hE := nonCopMass_le hb C n q (by omega)
    have hE0 := nonCopMass_nonneg (LamF b C) (b ^ n) q
    have hlogq : Real.log q ≤ (n : ℝ) / 160000 :=
      (Real.log_le_log (by linarith) (by exact_mod_cast hqD)).trans (log_Dn_le n)
    have hbn : (0 : ℝ) ≤ b * n := by positivity
    calc (q : ℝ) * ((q.totient : ℝ))⁻¹ * nonCopMass (LamF b C) (b ^ n) q
        ≤ (Dn n : ℝ) * 1 * ((b * n : ℝ) * ((n : ℝ) / 160000)) := by
          have h1 : (q : ℝ) ≤ Dn n := by exact_mod_cast hqD
          have h2 : nonCopMass (LamF b C) (b ^ n) q ≤ (b * n : ℝ) * ((n : ℝ) / 160000) :=
            hE.trans (mul_le_mul_of_nonneg_left hlogq hbn)
          exact mul_le_mul (mul_le_mul h1 hφinv (by positivity) (by positivity)) h2 hE0
            (by positivity)
      _ = _ := by ring
  have hcardQ : (Qs.card : ℝ) ≤ Dn n := by
    have : Qs.card ≤ (Icc 2 (Dn n)).card := card_filter_le _ _
    have h2 : (Icc 2 (Dn n)).card ≤ Dn n := by rw [Nat.card_Icc]; omega
    exact_mod_cast this.trans h2
  have hpart2 : ∑ q ∈ Qs, (q : ℝ) * ((q.totient : ℝ))⁻¹ * nonCopMass (LamF b C) (b ^ n) q ≤
      b * Kg / 160000 * Mf b n C * (n : ℝ) ^ (-A) := by
    have h1 := sum_le_sum hterm
    rw [sum_const, nsmul_eq_mul] at h1
    have hD2 : (Dn n : ℝ) * (Dn n : ℝ) ≤ Real.exp ((n : ℝ) / 80000) := by
      have h := Dn_le n
      have h0 : (0 : ℝ) ≤ Dn n := Nat.cast_nonneg _
      calc (Dn n : ℝ) * (Dn n : ℝ) ≤ Real.exp ((n : ℝ) / 160000) * Real.exp ((n : ℝ) / 160000) :=
            mul_le_mul h h h0 (Real.exp_pos _).le
        _ = Real.exp ((n : ℝ) / 80000) := by rw [← Real.exp_add]; ring_nf
    have hg := hKg n hn1
    have hMf := Mf_ge hb hκ2 hC hdv
    -- exp(n/80000) n^{A+2} ≤ Kg Mf
    have hgM : Real.exp ((n : ℝ) / 80000) * (n : ℝ) ^ (A + 2) ≤ Kg * Mf b n C :=
      hg.trans (mul_le_mul_of_nonneg_left hMf hKg0.le)
    have hsplit : (n : ℝ) ^ (A + 2) * (n : ℝ) ^ (-A) = (n : ℝ) ^ (2 : ℝ) := by
      rw [← Real.rpow_add hn0]; ring_nf
    have hn2 : (n : ℝ) ^ (2 : ℝ) = n * n := by rw [Real.rpow_two]; ring
    calc ∑ q ∈ Qs, (q : ℝ) * ((q.totient : ℝ))⁻¹ * nonCopMass (LamF b C) (b ^ n) q
        ≤ (Qs.card : ℝ) * ((Dn n : ℝ) * ((b * n : ℝ) * ((n : ℝ) / 160000))) := h1
      _ ≤ (Dn n : ℝ) * ((Dn n : ℝ) * ((b * n : ℝ) * ((n : ℝ) / 160000))) := by
          gcongr
      _ = ((Dn n : ℝ) * (Dn n : ℝ)) * (b / 160000) * (n * n) := by ring
      _ ≤ Real.exp ((n : ℝ) / 80000) * (b / 160000) * (n * n) := by gcongr
      _ = (b / 160000) * (Real.exp ((n : ℝ) / 80000) * (n : ℝ) ^ (A + 2)) * (n : ℝ) ^ (-A) := by
          rw [show (b / 160000 : ℝ) * (Real.exp ((n : ℝ) / 80000) * (n : ℝ) ^ (A + 2)) *
              (n : ℝ) ^ (-A) = (b / 160000 : ℝ) * Real.exp ((n : ℝ) / 80000) *
              ((n : ℝ) ^ (A + 2) * (n : ℝ) ^ (-A)) by ring, hsplit, hn2]; ring
      _ ≤ (b / 160000) * (Kg * Mf b n C) * (n : ℝ) ^ (-A) := by gcongr
      _ = b * Kg / 160000 * Mf b n C * (n : ℝ) ^ (-A) := by ring
  calc progLHS b n W0 C c
      ≤ (∑ k ∈ Icc 1 (Dn n), ((k.totient : ℝ))⁻¹) * charLHS b n W0 C +
          ∑ q ∈ Qs, (q : ℝ) * ((q.totient : ℝ))⁻¹ * nonCopMass (LamF b C) (b ^ n) q := hmain
    _ ≤ 2 * CL * |Kc| * Mf b n C * (n : ℝ) ^ (-A) +
          b * Kg / 160000 * Mf b n C * (n : ℝ) ^ (-A) := add_le_add hpart1 hpart2
    _ = (2 * CL * |Kc| + b * Kg / 160000) * Mf b n C * (n : ℝ) ^ (-A) := by ring

end D1220.EB
