import Mathlib
import DigitSums.H1A.ColumnFinalBound
import DigitSums.H1A.SamplerCore

/-!
# `prop:sampler` (`ColumnFinalMain`, step G9f)

Explicit computable constants `colW`, `colK`, the verification of all parameter inequalities for
`n > M_const`, and the conclusion `prop_sampler_proved`.
-/

namespace ColumnCS

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler H1ADivisor H1AVaughan
open scoped BigOperators ComplexConjugate

noncomputable section

namespace ColSetting

variable (Q : ColSetting)

/-- The polynomial-size constant of the collected bound. -/
def Kfin (b₀ : ℕ) : ℕ :=
  10 * ((Q.Km + 4) ^ (4 * b₀ + 2) * (1 + Q.cδ) *
    ((2 ^ (Q.P.F + 1) + 12 * 4 ^ b₀ * Q.C1n) + (2 ^ (Q.P.F + 1) + 6 * 4 ^ b₀ * Q.C1n) + 1))

set_option maxHeartbeats 2000000 in
lemma bracket_le (b₀ : ℕ) (hb : Q.P.b ≤ b₀) :
    ((Q.P.n : ℝ) +
        2 * (((Q.P.n : ℝ) + 1) * (Q.P.n * Q.P.n * (2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) +
          (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1)))) +
        ((Q.P.n : ℝ) + 1) * (((Q.P.n : ℝ) + 2) ^ 3 *
          (2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) + (2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1)))) ≤
      (Q.Kfin b₀ : ℝ) * ((Q.P.n : ℝ) + 2) ^ (2 * b₀ + 5) := by
  have hn1 := Q.n_pos
  have hnR : (1 : ℝ) ≤ Q.P.n := by exact_mod_cast hn1
  set P : ℝ := (Q.P.n : ℝ) + 2 with hP
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 ≤ P := by linarith
  set A : ℝ := ((Q.Km : ℝ) + 4) ^ (4 * b₀ + 2) * (1 + Q.cδ) *
    ((2 ^ (Q.P.F + 1) + 12 * 4 ^ b₀ * Q.C1n) + (2 ^ (Q.P.F + 1) + 6 * 4 ^ b₀ * Q.C1n) + 1) with hA
  have hK : (Q.Kfin b₀ : ℝ) = 10 * A := by unfold Kfin; rw [hA]; push_cast; ring
  rw [hK]
  have hC1 : Q.C1 = (Q.C1n : ℝ) := Q.C1_eq
  have hC1n : (0 : ℝ) ≤ Q.C1n := by positivity
  have h4b : (4 : ℝ) ^ Q.P.b ≤ 4 ^ b₀ := pow_le_pow_right₀ (by norm_num) hb
  have hKm1 : (1 : ℝ) ≤ (Q.Km : ℝ) + 4 := by linarith [(Nat.cast_nonneg Q.Km : (0 : ℝ) ≤ Q.Km)]
  have hcδ : (0 : ℝ) ≤ Q.cδ := by positivity
  have hR1 : (1 : ℝ) ≤ (2 ^ (Q.P.F + 1) + 12 * 4 ^ b₀ * Q.C1n) +
      (2 ^ (Q.P.F + 1) + 6 * 4 ^ b₀ * Q.C1n) + 1 := by
    have : (0 : ℝ) ≤ (2 ^ (Q.P.F + 1) + 12 * 4 ^ b₀ * Q.C1n) +
      (2 ^ (Q.P.F + 1) + 6 * 4 ^ b₀ * Q.C1n) := by positivity
    linarith
  have hKmp : (1 : ℝ) ≤ ((Q.Km : ℝ) + 4) ^ (4 * b₀ + 2) := one_le_pow₀ hKm1
  have hA1 : 1 ≤ A := by
    rw [hA]
    have : (1 : ℝ) ≤ ((Q.Km : ℝ) + 4) ^ (4 * b₀ + 2) * (1 + Q.cδ) := by nlinarith
    nlinarith
  set Qp : ℝ := P ^ (2 * b₀ + 1) with hQp
  have hQp1 : 1 ≤ Qp := one_le_pow₀ hP1
  -- colMass
  have hCm : colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ) ≤ A * Qp := by
    have h1 := colMass_le Q.P.b Q.P.n Q.Km hn1 (by unfold Km; have := Q.hD; omega)
    have h2 : ((Q.Km : ℝ) + 4) ^ (4 * Q.P.b + 2) ≤ ((Q.Km : ℝ) + 4) ^ (4 * b₀ + 2) :=
      pow_le_pow_right₀ hKm1 (by omega)
    have h3 : (Q.P.n : ℝ) ^ (2 * Q.P.b + 1) ≤ Qp := by
      rw [hQp]
      calc (Q.P.n : ℝ) ^ (2 * Q.P.b + 1) ≤ P ^ (2 * Q.P.b + 1) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ P ^ (2 * b₀ + 1) := pow_le_pow_right₀ hP1 (by omega)
    have h4 : colMass Q.P.b Q.P.n Q.Km ≤ ((Q.Km : ℝ) + 4) ^ (4 * b₀ + 2) * Qp :=
      h1.trans (mul_le_mul h2 h3 (by positivity) (by positivity))
    calc colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ) ≤ ((Q.Km : ℝ) + 4) ^ (4 * b₀ + 2) * Qp * (1 + Q.cδ) :=
          mul_le_mul_of_nonneg_right h4 (by linarith)
      _ = ((Q.Km : ℝ) + 4) ^ (4 * b₀ + 2) * (1 + Q.cδ) * 1 * Qp := by ring
      _ ≤ A * Qp := by
          rw [hA]; apply mul_le_mul_of_nonneg_right _ (by linarith)
          apply mul_le_mul_of_nonneg_left hR1 (by positivity)
  have hCr : (2 : ℝ) ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1 ≤ A * Qp := by
    rw [hC1]
    have : (2 : ℝ) ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1n ≤
        (2 ^ (Q.P.F + 1) + 12 * 4 ^ b₀ * Q.C1n) + (2 ^ (Q.P.F + 1) + 6 * 4 ^ b₀ * Q.C1n) + 1 := by
      have : (0 : ℝ) ≤ 2 ^ (Q.P.F + 1) + 6 * 4 ^ b₀ * Q.C1n := by positivity
      nlinarith
    have hB : (2 ^ (Q.P.F + 1) + 12 * 4 ^ b₀ * Q.C1n) + (2 ^ (Q.P.F + 1) + 6 * 4 ^ b₀ * Q.C1n) +
        (1 : ℝ) ≤ A := by
      rw [hA]
      have : (1 : ℝ) ≤ ((Q.Km : ℝ) + 4) ^ (4 * b₀ + 2) * (1 + Q.cδ) := by nlinarith
      nlinarith
    nlinarith
  have hCt : (2 : ℝ) ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1 ≤ A * Qp := by
    rw [hC1]
    have : (2 : ℝ) ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1n ≤
        (2 ^ (Q.P.F + 1) + 12 * 4 ^ b₀ * Q.C1n) + (2 ^ (Q.P.F + 1) + 6 * 4 ^ b₀ * Q.C1n) + 1 := by
      have : (0 : ℝ) ≤ 2 ^ (Q.P.F + 1) + 12 * 4 ^ b₀ * Q.C1n := by positivity
      nlinarith
    have hB : (2 ^ (Q.P.F + 1) + 12 * 4 ^ b₀ * Q.C1n) + (2 ^ (Q.P.F + 1) + 6 * 4 ^ b₀ * Q.C1n) +
        (1 : ℝ) ≤ A := by
      rw [hA]
      have : (1 : ℝ) ≤ ((Q.Km : ℝ) + 4) ^ (4 * b₀ + 2) * (1 + Q.cδ) := by nlinarith
      nlinarith
    nlinarith
  have hX1 : 2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) + (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1)
      ≤ 3 * (A * Qp) := by linarith
  have hX2 : 2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) + (2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1)
      ≤ 3 * (A * Qp) := by linarith
  have hn0 : (0 : ℝ) ≤ Q.P.n := by positivity
  have hCm0 : 0 ≤ colMass Q.P.b Q.P.n Q.Km := colMass_nonneg (by unfold Km; have := Q.hD; omega)
  have hX10 : 0 ≤ 2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) +
      (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1) := by
    rw [hC1]; exact add_nonneg (by positivity) (by positivity)
  have hX20 : 0 ≤ 2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) +
      (2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1) := by
    rw [hC1]; exact add_nonneg (by positivity) (by positivity)
  have hpow : P ^ (2 * b₀ + 5) = P ^ 4 * Qp := by rw [hQp, ← pow_add]; ring_nf
  have hP4 : P ≤ P ^ 4 := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ 4 := pow_le_pow_right₀ hP1 (by norm_num)
  have hAQ : 0 ≤ A * Qp := by positivity
  have t1 : (Q.P.n : ℝ) ≤ A * (P ^ 4 * Qp) := by
    have k1 : (Q.P.n : ℝ) ≤ P := by linarith
    have k2 : P ^ 4 ≤ P ^ 4 * Qp := le_mul_of_one_le_right (by positivity) hQp1
    have k3 : P ^ 4 * Qp ≤ A * (P ^ 4 * Qp) := le_mul_of_one_le_left (by positivity) hA1
    linarith
  have t2 : 2 * (((Q.P.n : ℝ) + 1) * (Q.P.n * Q.P.n * (2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) +
      (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1)))) ≤ 6 * (A * (P ^ 4 * Qp)) := by
    have a1 : ((Q.P.n : ℝ) + 1) * (Q.P.n * Q.P.n) ≤ P ^ 4 := by
      have : ((Q.P.n : ℝ) + 1) * (Q.P.n * Q.P.n) ≤ P * (P * P) := by
        apply mul_le_mul (by linarith) (mul_le_mul (by linarith) (by linarith) hn0 (by linarith))
          (by positivity) (by linarith)
      calc ((Q.P.n : ℝ) + 1) * (Q.P.n * Q.P.n) ≤ P * (P * P) := this
        _ = P ^ 3 := by ring
        _ ≤ P ^ 4 := pow_le_pow_right₀ hP1 (by norm_num)
    have a2 := mul_le_mul a1 hX1 hX10 (pow_nonneg hP0 4)
    calc 2 * (((Q.P.n : ℝ) + 1) * (Q.P.n * Q.P.n * (2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) +
          (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1))))
        = 2 * ((((Q.P.n : ℝ) + 1) * (Q.P.n * Q.P.n)) * (2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) +
          (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1))) := by ring
      _ ≤ 2 * (P ^ 4 * (3 * (A * Qp))) := mul_le_mul_of_nonneg_left a2 (by norm_num)
      _ = 6 * (A * (P ^ 4 * Qp)) := by ring
  have t3 : ((Q.P.n : ℝ) + 1) * (((Q.P.n : ℝ) + 2) ^ 3 *
      (2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) + (2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1))) ≤
      3 * (A * (P ^ 4 * Qp)) := by
    have a1 : ((Q.P.n : ℝ) + 1) * ((Q.P.n : ℝ) + 2) ^ 3 ≤ P ^ 4 := by
      rw [← hP]
      have : ((Q.P.n : ℝ) + 1) * P ^ 3 ≤ P * P ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc ((Q.P.n : ℝ) + 1) * P ^ 3 ≤ P * P ^ 3 := this
        _ = P ^ 4 := by ring
    have a2 := mul_le_mul a1 hX2 hX20 (pow_nonneg hP0 4)
    calc ((Q.P.n : ℝ) + 1) * (((Q.P.n : ℝ) + 2) ^ 3 *
          (2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) + (2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1)))
        = (((Q.P.n : ℝ) + 1) * ((Q.P.n : ℝ) + 2) ^ 3) *
          (2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) + (2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1)) := by
          ring
      _ ≤ P ^ 4 * (3 * (A * Qp)) := a2
      _ = 3 * (A * (P ^ 4 * Qp)) := by ring
  rw [hpow]
  linarith

end ColSetting

/-! ## Explicit computable constants -/

/-- `3E + 2X + 13` for `No = 2D`. -/
def cC (D : ℕ) : ℕ := 30 * D + 95

/-- `(Γ + 2)^{No + 4}` for `No = 2D`. -/
def cG (D : ℕ) : ℕ := (12 * D + 46) ^ (2 * D + 4)

def cA1 (D : ℕ) : ℕ := cC D * cG D * (2 * D)

def cA0 (D : ℕ) : ℕ := cC D * cG D * (6 * D + 8) + (24 * D + 51)

/-- The width denominator. -/
def colWf (D mκ : ℕ) : ℕ := 2 * cA1 D * (mκ + 5)

def colC1n (D : ℕ) : ℕ := (2 * D + 4) * 2 ^ (8 * D + 19) + 3

def colKfin (D b₀ S : ℕ) : ℕ :=
  10 * ((S + 2 * D + 4) ^ (4 * b₀ + 2) * (1 + 2 * (S + 2 * D) * 2 ^ (6 * D + 20)) *
    ((2 ^ (8 * D + 17) + 12 * 4 ^ b₀ * colC1n D) + (2 ^ (8 * D + 17) + 6 * 4 ^ b₀ * colC1n D) + 1))

def colKf (D mκ b₀ S : ℕ) : ℕ :=
  colKfin D b₀ S * 3 ^ (2 * b₀ + 5) + (2 * b₀ + 5) + (colWf D mκ + 1) * 2 ^ (S + 2 * D + 2) +
    2 * cA0 D * (mκ + 5) + (S + 4 * D + 13) * (colWf D mκ + 1) + 4

/-- `W(pair D mκ)`. -/
def colW (p : ℕ) : ℕ := colWf (Nat.unpair p).1 (Nat.unpair p).2

/-- `K(pair D (pair mκ (pair b₀ S)))`. -/
def colK (p : ℕ) : ℕ :=
  colKf (Nat.unpair p).1 (Nat.unpair (Nat.unpair p).2).1
    (Nat.unpair (Nat.unpair (Nat.unpair p).2).2).1 (Nat.unpair (Nat.unpair (Nat.unpair p).2).2).2

lemma colW_pair (D mκ : ℕ) : colW (Nat.pair D mκ) = colWf D mκ := by simp [colW]

lemma colK_pair (D mκ b₀ S : ℕ) :
    colK (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) = colKf D mκ b₀ S := by simp [colK]

section Prim

open D40dSampler

variable {α : Type*} [Primcodable α]

lemma pr_add {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => f a + g a) :=
  Primrec.nat_add.comp hf hg

lemma pr_mul {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => f a * g a) :=
  Primrec.nat_mul.comp hf hg

lemma pr_pow {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => f a ^ g a) :=
  primrec_nat_pow_q.comp hf hg

lemma pr_c (c : ℕ) : Primrec (fun _ : α => c) := Primrec.const c

lemma pr_lin {f : α → ℕ} (hf : Primrec f) (c d : ℕ) : Primrec (fun a => c * f a + d) :=
  pr_add (pr_mul (pr_c c) hf) (pr_c d)

lemma pr_cC {f : α → ℕ} (hf : Primrec f) : Primrec (fun a => cC (f a)) := by
  unfold cC; exact pr_lin hf 30 95

lemma pr_cG {f : α → ℕ} (hf : Primrec f) : Primrec (fun a => cG (f a)) := by
  unfold cG; exact pr_pow (pr_lin hf 12 46) (pr_lin hf 2 4)

lemma pr_cA1 {f : α → ℕ} (hf : Primrec f) : Primrec (fun a => cA1 (f a)) := by
  unfold cA1; exact pr_mul (pr_mul (pr_cC hf) (pr_cG hf)) (pr_mul (pr_c 2) hf)

lemma pr_cA0 {f : α → ℕ} (hf : Primrec f) : Primrec (fun a => cA0 (f a)) := by
  unfold cA0; exact pr_add (pr_mul (pr_mul (pr_cC hf) (pr_cG hf)) (pr_lin hf 6 8)) (pr_lin hf 24 51)

lemma pr_colWf {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => colWf (f a) (g a)) := by
  unfold colWf; exact pr_mul (pr_mul (pr_c 2) (pr_cA1 hf)) (pr_add hg (pr_c 5))

lemma pr_colC1n {f : α → ℕ} (hf : Primrec f) : Primrec (fun a => colC1n (f a)) := by
  unfold colC1n; exact pr_add (pr_mul (pr_lin hf 2 4) (pr_pow (pr_c 2) (pr_lin hf 8 19))) (pr_c 3)

lemma pr_colKfin {f g h : α → ℕ} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a => colKfin (f a) (g a) (h a)) := by
  unfold colKfin
  have hS2D : Primrec (fun a => h a + 2 * f a) := pr_add hh (pr_mul (pr_c 2) hf)
  refine pr_mul (pr_c 10) (pr_mul (pr_mul ?_ ?_) ?_)
  · exact pr_pow (pr_add hS2D (pr_c 4)) (pr_lin hg 4 2)
  · exact pr_add (pr_c 1) (pr_mul (pr_mul (pr_c 2) hS2D) (pr_pow (pr_c 2) (pr_lin hf 6 20)))
  · refine pr_add (pr_add ?_ ?_) (pr_c 1)
    · exact pr_add (pr_pow (pr_c 2) (pr_lin hf 8 17))
        (pr_mul (pr_mul (pr_c 12) (pr_pow (pr_c 4) hg)) (pr_colC1n hf))
    · exact pr_add (pr_pow (pr_c 2) (pr_lin hf 8 17))
        (pr_mul (pr_mul (pr_c 6) (pr_pow (pr_c 4) hg)) (pr_colC1n hf))

lemma pr_colKf {f g h k : α → ℕ} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h)
    (hk : Primrec k) : Primrec (fun a => colKf (f a) (g a) (h a) (k a)) := by
  unfold colKf
  have hW := pr_add (pr_colWf hf hg) (pr_c 1)
  refine pr_add (pr_add (pr_add (pr_add (pr_add ?_ ?_) ?_) ?_) ?_) (pr_c 4)
  · exact pr_mul (pr_colKfin hf hh hk) (pr_pow (pr_c 3) (pr_lin hh 2 5))
  · exact pr_lin hh 2 5
  · exact pr_mul hW (pr_pow (pr_c 2) (pr_add (pr_add hk (pr_mul (pr_c 2) hf)) (pr_c 2)))
  · exact pr_mul (pr_mul (pr_c 2) (pr_cA0 hf)) (pr_add hg (pr_c 5))
  · exact pr_mul (pr_add (pr_add hk (pr_mul (pr_c 4) hf)) (pr_c 13)) hW

lemma computable_colW : Computable colW := by
  have h1 : Primrec (fun p : ℕ => (Nat.unpair p).1) := Primrec.fst.comp Primrec.unpair
  have h2 : Primrec (fun p : ℕ => (Nat.unpair p).2) := Primrec.snd.comp Primrec.unpair
  exact (pr_colWf h1 h2).to_comp

lemma computable_colK : Computable colK := by
  have hu1 : Primrec (fun p : ℕ => (Nat.unpair p).1) := Primrec.fst.comp Primrec.unpair
  have hu2 : Primrec (fun p : ℕ => (Nat.unpair p).2) := Primrec.snd.comp Primrec.unpair
  have a2 := hu1.comp hu2
  have r2 := hu2.comp hu2
  have a3 := hu1.comp r2
  have a4 := hu2.comp r2
  exact (pr_colKf hu1 a2 a3 a4).to_comp

end Prim

end

end ColumnCS
