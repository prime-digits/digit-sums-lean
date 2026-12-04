import Mathlib
import DigitSums.D8RowB2g
import DigitSums.D8Windows5

/-!
# D8 Row 3, continued (L002, part 1): Lemma `pviv-lem:parity_trunc` (a) and carry isolation at `α = 1/2`

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`
(md5 `4d803d324a8d7a96e925c1dcff3da829`), Subsection `pv-sec-inputv`:
* Part A: Lemma `pviv-lem:parity_trunc` (a) (`parity_trunc_a`), and the links from `V_λ` averages
  to `D8Windows4.DI (1/2)` and `D8Windows3.DII (1/2)`.
* Part B: Carry isolation at `α = 1/2` with the exact factor `1 - 2^{-7}` (since `cos(π/2) = 0`),
  giving `2 · 2^ρ (1 - 2^{-15})^{G_1}` for Type I (`sum_EI_half_le`) and
  `2 · 2^ρ · 2^K (1 - 2^{-23})^{G_2}` for Type II (`sum_EII_half_le`).
-/

set_option autoImplicit false

namespace DigitSums.D8RowB2h

open Finset DigitSums.D8Interfaces DigitSums.ClassicalIneq DigitSums.D8Analytic
  DigitSums.D8Exhaustive DigitSums.D8RowB2b DigitSums.D8RowB2c DigitSums.D8RowB2g
  DigitSums.D8Windows2 DigitSums.D8Windows3 DigitSums.D8Windows4 DigitSums.D8Windows5

/-! ## Part A: Lemma `pviv-lem:parity_trunc` (a) -/

theorem bor_mod_eq {n lam u j : ℕ} (hj : j ≤ lam) :
    bor (n % 2 ^ lam + 2 ^ lam * bor n lam u) j (u % 2 ^ lam) = bor n j u := by
  unfold bor
  have hd : 2 ^ j ∣ 2 ^ lam := pow_dvd_pow 2 hj
  obtain ⟨k, hk⟩ := hd
  have h1 : (n % 2 ^ lam + 2 ^ lam * (if n % 2 ^ lam < u % 2 ^ lam then 1 else 0)) % 2 ^ j =
      n % 2 ^ j := by
    rw [hk, mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
  have h2 : (u % 2 ^ lam) % 2 ^ j = u % 2 ^ j :=
    Nat.mod_mod_of_dvd _ (by rw [hk]; exact dvd_mul_right _ _)
  rw [h1, h2]

/-- Integer carry-sum identity modulo `2^λ`:
`s_λ(u) + s_λ(n - u) = s_λ(n) + ∑_{j=1}^{λ-1} c_j(u) + 2 c_λ(u)`. -/
theorem sQ_add_sQ_sub (n lam u : ℕ) (hlam : 1 ≤ lam) :
    D8Interfaces.sQ lam (u : ℤ) + D8Interfaces.sQ lam ((n : ℤ) - u) =
      s (n % 2 ^ lam) + (∑ j ∈ Ico 1 lam, bor n j u) + 2 * bor n lam u := by
  set P := 2 ^ lam with hPdef
  have hP : 0 < P := by positivity
  set u0 := u % P with hu0def
  set n0 := n % P with hn0def
  set c := bor n lam u with hcdef
  set N' := n0 + P * c with hN'def
  have hu0P : u0 < P := Nat.mod_lt u hP
  have hn0P : n0 < P := Nat.mod_lt n hP
  have hc1 : c ≤ 1 := by unfold c bor; split_ifs <;> omega
  have hN'lt : N' < 2 ^ (lam + 1) := by
    have hPc : P * c ≤ P := by simpa using Nat.mul_le_mul_left P hc1
    rw [hN'def, pow_succ, ← hPdef]; omega
  have hu0N' : u0 ≤ N' := by
    rw [hN'def, hcdef]; unfold bor; rw [← hPdef, ← hu0def, ← hn0def]
    split_ifs <;> omega
  -- Apply `D8RowB2c.s_add_s_sub` to `N'` and `u0`
  have hmain := s_add_s_sub N' (lam + 1) u0 hN'lt hu0N'
  -- Identify `sQ lam (u : ℤ) = s u0`
  have hs1 : D8Interfaces.sQ lam (u : ℤ) = s u0 := sQ_nat lam u
  -- Identify `sQ lam ((n : ℤ) - u) = s (N' - u0)`
  have hsub : ((n : ℤ) - u) % (P : ℤ) = ((N' - u0 : ℕ) : ℤ) := by
    have hN'u0 : N' - u0 < P := by
      rw [hN'def, hcdef]; unfold bor; rw [← hPdef, ← hu0def, ← hn0def]
      split_ifs <;> omega
    have hdivn : (n : ℤ) = (n0 : ℤ) + (P : ℤ) * (n / P : ℕ) := by
      have := Nat.mod_add_div n P; exact_mod_cast this.symm
    have hdivu : (u : ℤ) = (u0 : ℤ) + (P : ℤ) * (u / P : ℕ) := by
      have := Nat.mod_add_div u P; exact_mod_cast this.symm
    have heq : (n : ℤ) - u = ((N' - u0 : ℕ) : ℤ) +
        (P : ℤ) * ((n / P : ℕ) - (u / P : ℕ) - (c : ℤ)) := by
      have hcast : ((N' - u0 : ℕ) : ℤ) = (n0 : ℤ) + (P : ℤ) * (c : ℤ) - (u0 : ℤ) := by
        rw [Nat.cast_sub hu0N', hN'def]; push_cast; ring
      rw [hcast, hdivn, hdivu]; ring
    rw [heq, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hN'u0)
  have hs2 : D8Interfaces.sQ lam ((n : ℤ) - u) = s (N' - u0) := by
    unfold D8Interfaces.sQ
    have hP' : ((2 : ℤ) ^ lam) = (P : ℤ) := by rw [hPdef]; push_cast; rfl
    rw [hP', hsub, Int.toNat_natCast]
  -- Identify `s N' = s n0 + c`
  have hsN' : s N' = s n0 + c := by
    rw [hN'def, hPdef, D8Exhaustive.s_add_two_pow_mul lam n0 c hn0P]
    have hsc : s c = c := by
      unfold c bor; split_ifs <;> decide
    rw [hsc]
  -- Identify `Cb N' (lam + 1) u0 = ∑ j ∈ Ico 1 lam, bor n j u + c`
  have hCb : Cb N' (lam + 1) u0 = (∑ j ∈ Ico 1 lam, bor n j u) + c := by
    unfold Cb
    rw [sum_Ico_succ_top hlam]
    congr 1
    · apply sum_congr rfl; intro j hj
      exact bor_mod_eq (le_of_lt (mem_Ico.1 hj).2)
    · exact bor_mod_eq le_rfl
  rw [hs1, hs2, hmain, hsN', hCb]; ring

/-- **Paper: D8 Subsection 6.1, Lemma `pviv-lem:parity_trunc` (a)** (parity identity).
For every `n, u : ℕ` and `lam ≥ 1`:
`V_λ(u) = (-1)^{s_λ(n)} (-1)^{s_λ(u) + s_λ(n - u)}`. -/
theorem parity_trunc_a (n lam u : ℕ) (hlam : 1 ≤ lam) :
    Vl n lam u = (-1 : ℂ) ^ s (n % 2 ^ lam) *
      (-1 : ℂ) ^ (D8Interfaces.sQ lam (u : ℤ) + D8Interfaces.sQ lam ((n : ℤ) - u)) := by
  unfold Vl
  rw [sQ_add_sQ_sub n lam u hlam, pow_add, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Helper: `(-1)^(a + b) = eC ((1/2) * ((a : ℤ) - b))` for naturals `a, b`. -/
theorem neg_one_pow_add_eq_eC_half (a b : ℕ) :
    (-1 : ℂ) ^ (a + b) = eC ((1 / 2 : ℝ) * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ)) := by
  have he : ∀ k : ℤ, eC ((1 / 2 : ℝ) * (k : ℝ)) = (-1 : ℂ) ^ k := by
    intro k
    unfold eC
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ) * (k : ℝ) : ℝ) : ℂ) =
      (k : ℂ) * (Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
  rw [he ((a : ℤ) - b), zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, zpow_natCast]
  have hb : (-1 : ℂ) ^ b = ((-1 : ℂ) ^ b)⁻¹ := by
    rcases neg_one_pow_eq_or ℂ b with h | h <;> rw [h] <;> norm_num
  rw [pow_add, div_eq_mul_inv, ← hb]

theorem eC_half_neg (z : ℤ) : eC ((1 / 2 : ℝ) * (z : ℝ)) = eC (-((1 / 2 : ℝ) * (z : ℝ))) := by
  have h : (1 / 2 : ℝ) * (z : ℝ) = -((1 / 2 : ℝ) * (z : ℝ)) + (z : ℝ) := by ring
  conv_lhs => rw [h]
  rw [eC_add, eC_intCast, mul_one]

theorem Vl_eq_sign_eC_pv (n lam c Y : ℕ) (hlam : 1 ≤ lam) :
    Vl n lam (Y + c) =
      (-1 : ℂ) ^ s (n % 2 ^ lam) * eC ((1 / 2 : ℝ) * (pv lam n c 0 0 Y : ℝ)) := by
  rw [parity_trunc_a n lam (Y + c) hlam, neg_one_pow_add_eq_eC_half]
  congr 2
  unfold pv
  have h1 : ((Y + c : ℕ) : ℤ) = (Y : ℤ) + (c : ℤ) + (0 : ℕ) := by omega
  have h2 : (n : ℤ) - ((Y + c : ℕ) : ℤ) = (n : ℤ) - (Y : ℤ) - (c : ℤ) - (0 : ℕ) - (0 : ℕ) := by omega
  rw [h2, h1]

/-- Product of two `V_λ` factors equals the Type I `DI (1/2)` summand. -/
theorem Vl_pair_eq_eC_half (n lam h Y : ℕ) (hlam : 1 ≤ lam) :
    Vl n lam (Y + h) * Vl n lam Y =
      eC ((1 / 2 : ℝ) * ∑ ω : Fin 2, (sgI ω : ℝ) * (pv lam n (![0, h] ω) 0 0 Y : ℝ)) := by
  have hsq : (-1 : ℂ) ^ s (n % 2 ^ lam) * (-1 : ℂ) ^ s (n % 2 ^ lam) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [Vl_eq_sign_eC_pv n lam h Y hlam, show Y = Y + 0 from rfl, Vl_eq_sign_eC_pv n lam 0 Y hlam]
  set u0 : ℂ := (-1 : ℂ) ^ s (n % 2 ^ lam)
  calc (u0 * eC ((1 / 2 : ℝ) * (pv lam n h 0 0 Y : ℝ))) *
        (u0 * eC ((1 / 2 : ℝ) * (pv lam n 0 0 0 Y : ℝ)))
      = (u0 * u0) * (eC ((1 / 2 : ℝ) * (pv lam n h 0 0 Y : ℝ)) *
          eC ((1 / 2 : ℝ) * (pv lam n 0 0 0 Y : ℝ))) := by ring
    _ = eC ((1 / 2 : ℝ) * (pv lam n h 0 0 Y : ℝ)) *
          eC (-((1 / 2 : ℝ) * (pv lam n 0 0 0 Y : ℝ))) := by
        rw [hsq, one_mul, eC_half_neg (pv lam n 0 0 0 Y)]
    _ = _ := by
        rw [← eC_add]
        congr 1
        simp only [Fin.sum_univ_two, sgI, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Int.cast_one]
        ring

/-- Average of `V_λ(Y + h) V_λ(Y)` over `Y < 2^λ` equals `D8Windows4.DI (1/2) lam n h`. -/
theorem avg_Vl_typeI_eq_DI (n lam h : ℕ) (hlam : 1 ≤ lam) :
    ((1 / (2 ^ lam : ℕ) : ℝ) : ℂ) * ∑ Y ∈ range (2 ^ lam), Vl n lam (Y + h) * Vl n lam Y =
      DI (1 / 2) lam n h := by
  unfold DI
  congr 1
  exact sum_congr rfl (fun Y _ => Vl_pair_eq_eC_half n lam h Y hlam)

/-- Product of four `V_λ` factors equals the Type II `DII (1/2)` summand. -/
theorem Vl_quad_eq_eC_half (n lam h1 h2 e Y : ℕ) (hlam : 1 ≤ lam) :
    Vl n lam (Y + (h1 + h2 + e)) * Vl n lam (Y + h1) * Vl n lam (Y + h2) * Vl n lam Y =
      eC ((1 / 2 : ℝ) * ∑ ω : Fin 4,
        (sgII ω : ℝ) * (pv lam n (![0, h1, h2, h1 + h2 + e] ω) 0 0 Y : ℝ)) := by
  have hneg := eC_half_neg
  have hp := fun c => Vl_eq_sign_eC_pv n lam c Y hlam
  have hsq : (-1 : ℂ) ^ s (n % 2 ^ lam) * (-1 : ℂ) ^ s (n % 2 ^ lam) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hp (h1 + h2 + e), hp h1, hp h2, show Y = Y + 0 from rfl, hp 0]
  set u0 : ℂ := (-1 : ℂ) ^ s (n % 2 ^ lam)
  have hu4 : u0 * u0 * (u0 * u0) = 1 := by rw [hsq, mul_one]
  calc (u0 * eC ((1 / 2 : ℝ) * (pv lam n (h1 + h2 + e) 0 0 Y : ℝ))) *
        (u0 * eC ((1 / 2 : ℝ) * (pv lam n h1 0 0 Y : ℝ))) *
        (u0 * eC ((1 / 2 : ℝ) * (pv lam n h2 0 0 Y : ℝ))) *
        (u0 * eC ((1 / 2 : ℝ) * (pv lam n 0 0 0 Y : ℝ)))
      = (u0 * u0 * (u0 * u0)) *
        (eC ((1 / 2 : ℝ) * (pv lam n (h1 + h2 + e) 0 0 Y : ℝ)) *
         eC ((1 / 2 : ℝ) * (pv lam n h1 0 0 Y : ℝ)) *
         eC ((1 / 2 : ℝ) * (pv lam n h2 0 0 Y : ℝ)) *
         eC ((1 / 2 : ℝ) * (pv lam n 0 0 0 Y : ℝ))) := by ring
    _ = eC ((1 / 2 : ℝ) * (pv lam n (h1 + h2 + e) 0 0 Y : ℝ)) *
        eC (-((1 / 2 : ℝ) * (pv lam n h1 0 0 Y : ℝ))) *
        eC (-((1 / 2 : ℝ) * (pv lam n h2 0 0 Y : ℝ))) *
        eC ((1 / 2 : ℝ) * (pv lam n 0 0 0 Y : ℝ)) := by
        rw [hu4, one_mul, hneg (pv lam n h1 0 0 Y), hneg (pv lam n h2 0 0 Y)]
    _ = _ := by
        rw [← eC_add, ← eC_add, ← eC_add]
        congr 1
        simp only [Fin.sum_univ_four, sgII, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Int.cast_neg, Int.cast_one]
        ring

/-- Average of the Type II `V_λ` product over `Y < 2^λ` equals `D8Windows3.DII (1/2) lam n h1 h2 e`. -/
theorem avg_Vl_typeII_eq_DII (n lam h1 h2 e : ℕ) (hlam : 1 ≤ lam) :
    ((1 / (2 ^ lam : ℕ) : ℝ) : ℂ) * ∑ Y ∈ range (2 ^ lam),
        Vl n lam (Y + (h1 + h2 + e)) * Vl n lam (Y + h1) * Vl n lam (Y + h2) * Vl n lam Y =
      DII (1 / 2) lam n h1 h2 e := by
  unfold DII
  congr 1
  exact sum_congr rfl (fun Y _ => Vl_quad_eq_eC_half n lam h1 h2 e Y hlam)

/-! ## Part B: Exact `1 - 2^{-7}` carry isolation at `α = 1/2` -/

theorem cfac_half_true : cfac (1 / 2) True = 0 := by
  unfold cfac
  rw [if_pos trivial, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two, abs_zero]

/-- `δ_i = 2^{-7}` on `n`-good windows at `α = 1/2`, `0` otherwise. -/
noncomputable def dgood7 (n a o : ℕ) (i : ℕ) : ℝ :=
  if ¬ LowSixConst (winDig (a + o + 8 * i) n) then 2 ^ (-7 : ℤ) else 0

open Classical in
/-- **Carry isolation at `α = 1/2`, Type I, exact `1 - 2^{-7}` factor**:
`‖DI (1/2) lam n h‖ ≤ (1 - 2^{-7})^{#isolated n-good windows}`. -/
theorem lemma_wgW_half_I (lam n h a o M : ℕ) (hM : a + o + 8 * M ≤ lam) :
    ‖DI (1 / 2) lam n h‖ ≤
      (1 - 2 ^ (-7 : ℤ)) ^ ((range M).filter (fun i => winDig (a + o + 8 * i) h = 8 ∧
        ¬ LowSixConst (winDig (a + o + 8 * i) n))).card := by
  unfold DI
  set c : Fin 2 → ℕ := ![0, h]
  set ws : List ℕ := (a + o) :: (List.replicate M 8 ++ [lam - (a + o) - 8 * M])
  have hsum : ws.sum = lam := by
    simp only [ws, List.sum_cons, List.sum_append, List.sum_replicate, List.sum_nil, smul_eq_mul]
    omega
  have hcap : ∀ ω, capI ω ≤ 1 := by intro ω; fin_cases ω <;> simp [capI]
  have hc : ∀ ω, capI ω = 0 → c ω = 0 := by
    intro ω hω; fin_cases ω <;> simp_all [capI, c]
  have hchain := avg_eq_chain (1 / 2) sgI capI hcap ws n c (fun _ => (0, 0)) hc
    (fun ω => ⟨Nat.zero_le _, Nat.zero_le _⟩)
  simp only at hchain
  rw [← hsum, hchain]
  set bs := blocks (1 / 2) sgI capI ws n c
  have hW := (lem_wgW (1 / 2) bs (fun _ => 1) (fun _ => by simp)
    (fun b => IsWindow (1 / 2) True b) (fun _ => True) (fun b _ h => h) (fun _ => (0, 0))).1
  have hprod : ((bs.filter (fun b => IsWindow (1 / 2) True b)).map
      (fun _ => 1 - 2 ^ (-7 : ℤ) * (1 - cfac (1 / 2) True))).prod =
      (1 - 2 ^ (-7 : ℤ)) ^ (bs.filter (fun b => IsWindow (1 / 2) True b)).length := by
    rw [cfac_half_true, sub_zero, mul_one, List.map_const', List.prod_replicate]
  rw [hprod] at hW
  refine le_trans hW ?_
  apply pow_le_pow_of_le_one (by rw [zpow_neg]; norm_num) (by rw [zpow_neg]; norm_num)
  have hbs : bs = mkBlk (1 / 2) sgI capI (a + o) (n % 2 ^ (a + o)) (fun ω => c ω % 2 ^ (a + o)) ::
      ((List.range M).map (fun i => mkBlk (1 / 2) sgI capI 8 (n / 2 ^ (a + o) / 2 ^ (8 * i) % 2 ^ 8)
        (fun ω => c ω / 2 ^ (a + o) / 2 ^ (8 * i) % 2 ^ 8)) ++
       blocks (1 / 2) sgI capI [lam - (a + o) - 8 * M] (n / 2 ^ (a + o) / 2 ^ (List.replicate M 8).sum)
        (fun ω => c ω / 2 ^ (a + o) / 2 ^ (List.replicate M 8).sum)) := by
    simp only [bs, ws]
    rw [blocks, blocks_append, blocks_replicate]
  rw [hbs, List.filter_cons, List.filter_append]
  have hmid : ((range M).filter (fun i => winDig (a + o + 8 * i) h = 8 ∧
        ¬ LowSixConst (winDig (a + o + 8 * i) n))).card ≤
      (((List.range M).map (fun i => mkBlk (1 / 2) sgI capI 8 (n / 2 ^ (a + o) / 2 ^ (8 * i) % 2 ^ 8)
        (fun ω => c ω / 2 ^ (a + o) / 2 ^ (8 * i) % 2 ^ 8))).filter
        (fun b => decide (IsWindow (1 / 2) True b))).length := by
    rw [← List.countP_eq_length_filter, List.countP_map]
    have hcard : ((range M).filter (fun i => winDig (a + o + 8 * i) h = 8 ∧
        ¬ LowSixConst (winDig (a + o + 8 * i) n))).card =
        (List.range M).countP (fun i => decide (winDig (a + o + 8 * i) h = 8 ∧
          ¬ LowSixConst (winDig (a + o + 8 * i) n))) := by
      rw [List.countP_eq_length_filter, Finset.card_def, Finset.filter_val, Finset.range_val,
        Multiset.range, Multiset.filter_coe, Multiset.coe_card]
    rw [hcard]
    apply List.countP_mono_left
    intro i _ hi
    simp only [decide_eq_true_eq] at hi
    obtain ⟨hd1, hg⟩ := hi
    simp only [Function.comp, decide_eq_true_eq]
    set j := a + o + 8 * i
    have hdiv : ∀ z, z / 2 ^ (a + o) / 2 ^ (8 * i) % 2 ^ 8 = winDig j z := by
      intro z; unfold winDig
      rw [Nat.div_div_eq_div_mul, ← pow_add]; norm_num; rfl
    have hvec : (fun ω => c ω / 2 ^ (a + o) / 2 ^ (8 * i) % 2 ^ 8) = ![0, 8] := by
      funext ω; rw [hdiv]; fin_cases ω
      · simp [c, winDig]
      · simp [c, hd1]
    rw [hvec, hdiv]
    exact window_isWindow_I (1 / 2) _ (Nat.mod_lt _ (by norm_num)) hg
  split_ifs
  · simp only [List.length_cons, List.length_append]; omega
  · simp only [List.length_append]; omega

open Classical in
/-- **Carry isolation at `α = 1/2`, Type II, exact `1 - 2^{-7}` factor**:
`‖DII (1/2) lam n h1 h2 e‖ ≤ (1 - 2^{-7})^{#isolated n-good windows}`. -/
theorem lemma_wgW_half_II (lam n h1 h2 e a o M : ℕ) (hM : a + o + 8 * M ≤ lam) (he : e < 2 ^ a) :
    ‖DII (1 / 2) lam n h1 h2 e‖ ≤
      (1 - 2 ^ (-7 : ℤ)) ^ ((range M).filter (fun i => winDig (a + o + 8 * i) h1 = 8 ∧
        winDig (a + o + 8 * i) h2 = 8 ∧ ¬ LowSixConst (winDig (a + o + 8 * i) n))).card := by
  unfold DII
  set c : Fin 4 → ℕ := ![0, h1, h2, h1 + h2 + e]
  set ws : List ℕ := (a + o) :: (List.replicate M 8 ++ [lam - (a + o) - 8 * M])
  have hsum : ws.sum = lam := by
    simp only [ws, List.sum_cons, List.sum_append, List.sum_replicate, List.sum_nil, smul_eq_mul]
    omega
  have hcap : ∀ ω, capII ω ≤ 1 := by intro ω; fin_cases ω <;> simp [capII]
  have hc : ∀ ω, capII ω = 0 → c ω = 0 := by
    intro ω h; fin_cases ω <;> simp_all [capII, c]
  have hchain := avg_eq_chain (1 / 2) sgII capII hcap ws n c (fun _ => (0, 0)) hc
    (fun ω => ⟨Nat.zero_le _, Nat.zero_le _⟩)
  simp only at hchain
  rw [← hsum, hchain]
  set bs := blocks (1 / 2) sgII capII ws n c
  have hW := (lem_wgW (1 / 2) bs (fun _ => 1) (fun _ => by simp)
    (fun b => IsWindow (1 / 2) True b) (fun _ => True) (fun b _ h => h) (fun _ => (0, 0))).1
  have hprod : ((bs.filter (fun b => IsWindow (1 / 2) True b)).map
      (fun _ => 1 - 2 ^ (-7 : ℤ) * (1 - cfac (1 / 2) True))).prod =
      (1 - 2 ^ (-7 : ℤ)) ^ (bs.filter (fun b => IsWindow (1 / 2) True b)).length := by
    rw [cfac_half_true, sub_zero, mul_one, List.map_const', List.prod_replicate]
  rw [hprod] at hW
  refine le_trans hW ?_
  apply pow_le_pow_of_le_one (by rw [zpow_neg]; norm_num) (by rw [zpow_neg]; norm_num)
  have hbs : bs = mkBlk (1 / 2) sgII capII (a + o) (n % 2 ^ (a + o)) (fun ω => c ω % 2 ^ (a + o)) ::
      ((List.range M).map (fun i => mkBlk (1 / 2) sgII capII 8 (n / 2 ^ (a + o) / 2 ^ (8 * i) % 2 ^ 8)
        (fun ω => c ω / 2 ^ (a + o) / 2 ^ (8 * i) % 2 ^ 8)) ++
       blocks (1 / 2) sgII capII [lam - (a + o) - 8 * M] (n / 2 ^ (a + o) / 2 ^ (List.replicate M 8).sum)
        (fun ω => c ω / 2 ^ (a + o) / 2 ^ (List.replicate M 8).sum)) := by
    simp only [bs, ws]
    rw [blocks, blocks_append, blocks_replicate]
  rw [hbs, List.filter_cons, List.filter_append]
  have hmid : ((range M).filter (fun i => winDig (a + o + 8 * i) h1 = 8 ∧
        winDig (a + o + 8 * i) h2 = 8 ∧ ¬ LowSixConst (winDig (a + o + 8 * i) n))).card ≤
      (((List.range M).map (fun i => mkBlk (1 / 2) sgII capII 8 (n / 2 ^ (a + o) / 2 ^ (8 * i) % 2 ^ 8)
        (fun ω => c ω / 2 ^ (a + o) / 2 ^ (8 * i) % 2 ^ 8))).filter
        (fun b => decide (IsWindow (1 / 2) True b))).length := by
    rw [← List.countP_eq_length_filter, List.countP_map]
    have hcard : ((range M).filter (fun i => winDig (a + o + 8 * i) h1 = 8 ∧
        winDig (a + o + 8 * i) h2 = 8 ∧ ¬ LowSixConst (winDig (a + o + 8 * i) n))).card =
        (List.range M).countP (fun i => decide (winDig (a + o + 8 * i) h1 = 8 ∧
          winDig (a + o + 8 * i) h2 = 8 ∧ ¬ LowSixConst (winDig (a + o + 8 * i) n))) := by
      rw [List.countP_eq_length_filter, Finset.card_def, Finset.filter_val, Finset.range_val,
        Multiset.range, Multiset.filter_coe, Multiset.coe_card]
    rw [hcard]
    apply List.countP_mono_left
    intro i _ hi
    simp only [decide_eq_true_eq] at hi
    obtain ⟨hd1, hd2, hg⟩ := hi
    simp only [Function.comp, decide_eq_true_eq]
    set j := a + o + 8 * i
    have hdiv : ∀ z, z / 2 ^ (a + o) / 2 ^ (8 * i) % 2 ^ 8 = winDig j z := by
      intro z; unfold winDig
      rw [Nat.div_div_eq_div_mul, ← pow_add]; norm_num; rfl
    have hej : e < 2 ^ j := lt_of_lt_of_le he (Nat.pow_le_pow_right (by norm_num) (by omega))
    obtain ⟨h3, hk3⟩ := winDig_sum3 hd1 hd2 hej
    have hvec : (fun ω => c ω / 2 ^ (a + o) / 2 ^ (8 * i) % 2 ^ 8) =
        ![0, 8, 8, 16 + (h1 % 2 ^ j + h2 % 2 ^ j + e) / 2 ^ j] := by
      funext ω; rw [hdiv]; fin_cases ω
      · simp [c, winDig]
      · simp [c, hd1]
      · simp [c, hd2]
      · simp [c, h3]
    rw [hvec, hdiv]
    exact window_isWindow (1 / 2) _ _ (Nat.mod_lt _ (by norm_num)) hk3 hg
  split_ifs
  · simp only [List.length_cons, List.length_append]; omega
  · simp only [List.length_append]; omega

theorem prod_le_G7_I (n σ ρ o : ℕ) :
    ∏ i : Fin (ρ / 8 - 1), (1 - 2 ^ (-8 : ℤ) * dgood7 n σ o i) ≤
      (1 - (2 : ℝ)⁻¹ ^ 15) ^ Gcount n σ ρ o := by
  classical
  rw [Fin.prod_univ_eq_prod_range (fun i => 1 - 2 ^ (-8 : ℤ) * dgood7 n σ o i)]
  have hg : (1 - (2 : ℝ)⁻¹ ^ 15) ^ Gcount n σ ρ o =
      ∏ i ∈ range (ρ / 8 - 1), (if NGood n (σ + o + 8 * i) then 1 - (2 : ℝ)⁻¹ ^ 15 else 1) := by
    rw [prod_ite, prod_const_one, mul_one, prod_const]; unfold Gcount; congr 1
  rw [hg]
  apply Finset.prod_le_prod₀
  · intro i _
    have : dgood7 n σ o i ≤ 1 := by unfold dgood7; split_ifs <;> norm_num [zpow_neg]
    have : (2 : ℝ) ^ (-8 : ℤ) ≤ 1 := by norm_num [zpow_neg]
    have : 0 ≤ dgood7 n σ o i := by unfold dgood7; split_ifs <;> norm_num [zpow_neg]
    nlinarith
  · intro i _
    split_ifs with hN
    · have := ngood_not_lowSixConst n _ hN
      unfold dgood7; rw [if_pos this]; norm_num [zpow_neg]
    · have : 0 ≤ dgood7 n σ o i := by unfold dgood7; split_ifs <;> norm_num [zpow_neg]
      have : (0 : ℝ) ≤ 2 ^ (-8 : ℤ) := by positivity
      nlinarith

theorem prod_le_G7_II (n σ ρ o : ℕ) :
    ∏ i : Fin (ρ / 8 - 1), (1 - 2 ^ (-16 : ℤ) * dgood7 n σ o i) ≤
      (1 - (2 : ℝ)⁻¹ ^ 23) ^ Gcount n σ ρ o := by
  classical
  rw [Fin.prod_univ_eq_prod_range (fun i => 1 - 2 ^ (-16 : ℤ) * dgood7 n σ o i)]
  have hg : (1 - (2 : ℝ)⁻¹ ^ 23) ^ Gcount n σ ρ o =
      ∏ i ∈ range (ρ / 8 - 1), (if NGood n (σ + o + 8 * i) then 1 - (2 : ℝ)⁻¹ ^ 23 else 1) := by
    rw [prod_ite, prod_const_one, mul_one, prod_const]; unfold Gcount; congr 1
  rw [hg]
  apply Finset.prod_le_prod₀
  · intro i _
    have : dgood7 n σ o i ≤ 1 := by unfold dgood7; split_ifs <;> norm_num [zpow_neg]
    have : (2 : ℝ) ^ (-16 : ℤ) ≤ 1 := by norm_num [zpow_neg]
    have : 0 ≤ dgood7 n σ o i := by unfold dgood7; split_ifs <;> norm_num [zpow_neg]
    nlinarith
  · intro i _
    split_ifs with hN
    · have := ngood_not_lowSixConst n _ hN
      unfold dgood7; rw [if_pos this]; norm_num [zpow_neg]
    · have : 0 ≤ dgood7 n σ o i := by unfold dgood7; split_ifs <;> norm_num [zpow_neg]
      have : (0 : ℝ) ≤ 2 ^ (-16 : ℤ) := by positivity
      nlinarith

/-- **Type I carry-isolation average at `α = 1/2`** (proof of Lemma `pviv-lem:typeI`):
`Σ_{1 ≤ r < 2^ρ} |E_I(r)| ≤ 2 · 2^ρ (1 - 2^{-15})^{G_1}`. -/
theorem sum_EI_half_le (lam n' σ' ρ μ' o m : ℕ)
    (hρ : 8 ≤ ρ) (ho : o < 8) (hμ : μ' ≤ σ') (hlam : σ' + ρ ≤ lam) (hm1 : 2 ^ μ' < 2 * m)
    (hm2 : m ≤ 2 ^ μ') :
    ∑ r ∈ Ico 1 (2 ^ ρ), ‖DI (1 / 2) lam n' (m * (2 ^ (σ' - μ') * r))‖ ≤
      2 * 2 ^ ρ * (1 - (2 : ℝ)⁻¹ ^ 15) ^ Gcount n' σ' ρ o := by
  classical
  set M := ρ / 8 - 1
  have hM : o + 8 * M ≤ ρ := by omega
  set f : ℕ → ℝ := fun x => ∏ i : Fin M, (1 - dgood7 n' σ' o i *
    if D8Analytic4.blk o x i = 8 then 1 else 0)
  set τ : ℕ → ℕ := fun r => m * r / 2 ^ μ'
  have hd : ∀ i, 0 ≤ dgood7 n' σ' o i ∧ dgood7 n' σ' o i ≤ 1 := by
    intro i; unfold dgood7; split_ifs <;> constructor <;> norm_num [zpow_neg]
  have hf0 : ∀ x, 0 ≤ f x := by
    intro x; apply prod_nonneg; intro i _; have := hd i; split_ifs <;> nlinarith
  have hpt : ∀ r ∈ Ico 1 (2 ^ ρ), ‖DI (1 / 2) lam n' (m * (2 ^ (σ' - μ') * r))‖ ≤ f (τ r) := by
    intro r hr
    refine le_trans (lemma_wgW_half_I lam n' (m * (2 ^ (σ' - μ') * r)) σ' o M (by omega)) (le_of_eq ?_)
    simp only [f]
    rw [← prod_const, prod_filter, Fin.prod_univ_eq_prod_range (fun i => 1 - dgood7 n' σ' o i *
      if D8Analytic4.blk o (τ r) i = 8 then 1 else 0)]
    refine prod_congr rfl (fun i hi => ?_)
    have hi' : o + 8 * i + 8 ≤ ρ := by have := mem_range.1 hi; omega
    have e1 : winDig (σ' + o + 8 * i) (m * (2 ^ (σ' - μ') * r)) = D8Analytic4.blk o (τ r) i := by
      unfold winDig
      rw [D8TheoremNII.blk_window _ σ' ρ o i hi', ← mul_assoc,
        digits_a hμ hm2 (mem_Ico.1 hr).2]
    rw [e1]; unfold dgood7
    by_cases hb : D8Analytic4.blk o (τ r) i = 8 <;>
      by_cases hg : LowSixConst (winDig (σ' + o + 8 * i) n') <;> simp [hb, hg]
  have hR2 : 2 ≤ 2 ^ ρ := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ρ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hV : (Ico 1 (2 ^ ρ)).Nonempty := ⟨1, by simp; omega⟩
  have hcardV : ((Ico 1 (2 ^ ρ)).card : ℝ) = ((2 ^ ρ - 1 : ℕ) : ℝ) := by rw [Nat.card_Ico]
  have hVpos : (0 : ℝ) < ((2 ^ ρ - 1 : ℕ) : ℝ) := by
    have : 1 ≤ 2 ^ ρ - 1 := by omega
    exact_mod_cast this
  have h1 := D8Analytic.avg_two_to_one (Ico 1 (2 ^ ρ)) (range (2 ^ ρ)) τ
    (fun v hv => mem_range.2 (floor_mul_lt hm2 (mem_Ico.1 hv).2))
    (fun x _ => floor_mul_twoToOne hm1 x) hV f (fun x _ => hf0 x)
  rw [card_range, hcardV] at h1
  have hR : (0 : ℝ) < ((2 ^ ρ : ℕ) : ℝ) := by positivity
  have h1' : ∑ v ∈ Ico 1 (2 ^ ρ), f (τ v) ≤ 2 * ∑ x ∈ range (2 ^ ρ), f x := by
    have := mul_le_mul_of_nonneg_right h1 hVpos.le
    rw [div_mul_cancel₀ _ hVpos.ne'] at this
    refine this.trans (le_of_eq ?_); field_simp
  have hI := D8Analytic4.avg_blocks_bound ρ o M hM (fun i => dgood7 n' σ' o i) f (fun _ _ => le_rfl)
  have hI' : ∑ x ∈ range (2 ^ ρ), f x ≤ 2 ^ ρ * ∏ i : Fin M, (1 - 2 ^ (-8 : ℤ) * dgood7 n' σ' o i) := by
    have hp : (0 : ℝ) < 2 ^ ρ := by positivity
    rw [div_le_iff₀ hp] at hI; linarith
  have hG := prod_le_G7_I n' σ' ρ o
  have hp : (0 : ℝ) ≤ 2 ^ ρ := by positivity
  calc _ ≤ ∑ v ∈ Ico 1 (2 ^ ρ), f (τ v) := sum_le_sum hpt
    _ ≤ 2 * (2 ^ ρ * ∏ i : Fin M, (1 - 2 ^ (-8 : ℤ) * dgood7 n' σ' o i)) := by linarith
    _ ≤ 2 * (2 ^ ρ * (1 - (2 : ℝ)⁻¹ ^ 15) ^ Gcount n' σ' ρ o) := by
        have := mul_le_mul_of_nonneg_left hG hp; linarith
    _ = _ := by ring

/-- **Type II carry-isolation average at `α = 1/2`** (proof of Lemma `pviv-lem:typeII`, Step 5):
`Σ_{1 ≤ r < 2^ρ} Σ_{a₀ < 2^K} |D(b, a₀)| ≤ 2 · 2^ρ · 2^K (1 - 2^{-23})^{G_2}`. -/
theorem sum_EII_half_le (lam n σ2 ρ ν o b s K : ℕ)
    (hρ : 8 ≤ ρ) (ho : o < 8) (hνσ : ν ≤ σ2) (h2ρ : 2 * ρ ≤ ν) (hlam : σ2 + ρ ≤ lam)
    (hb1 : 2 ^ ν < 2 * b) (hb2 : b ≤ 2 ^ ν) (hs1 : 1 ≤ s) (hs2 : s < 2 ^ (ρ / 2))
    (hK : σ2 - (ν - 2 * ρ) + ρ ≤ K) :
    ∑ r ∈ Ico 1 (2 ^ ρ), ∑ a0 ∈ range (2 ^ K),
        ‖DII (1 / 2) lam n (b * 2 ^ (σ2 - ν) * r) (2 ^ (ν - 2 * ρ) * s * a0)
          (2 ^ (ν - 2 * ρ) * s * 2 ^ (σ2 - ν) * r)‖ ≤
      2 * 2 ^ ρ * 2 ^ K * (1 - (2 : ℝ)⁻¹ ^ 23) ^ Gcount n σ2 ρ o := by
  classical
  set M := ρ / 8 - 1
  have hM : o + 8 * M ≤ ρ := by omega
  set P7 : ℕ → ℕ → ℝ := fun x1 x2 =>
    ∏ i : Fin M, (1 - dgood7 n σ2 o i *
      if D8Analytic4.blk o x1 i = 8 ∧ D8Analytic4.blk o x2 i = 8 then 1 else 0)
  have hd : ∀ i, 0 ≤ dgood7 n σ2 o i ∧ dgood7 n σ2 o i ≤ 1 := by
    intro i; unfold dgood7; split_ifs <;> constructor <;> norm_num [zpow_neg]
  have hP0 : ∀ x1 x2, 0 ≤ P7 x1 x2 := by
    intro x1 x2; apply prod_nonneg; intro i _; have := hd i; split_ifs <;> nlinarith
  set τ : ℕ → ℕ := fun r => b * r / 2 ^ ν
  have hs0 : s ≠ 0 := by omega
  have hk : s.factorization 2 < ρ / 2 + 1 := by
    have h1 : 2 ^ s.factorization 2 ≤ s := Nat.ordProj_le 2 hs0
    have h3 : 2 ^ s.factorization 2 < 2 ^ (ρ / 2) := lt_of_le_of_lt h1 hs2
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h3
    omega
  have hpt : ∀ r ∈ Ico 1 (2 ^ ρ), ∀ a0 ∈ range (2 ^ K),
      ‖DII (1 / 2) lam n (b * 2 ^ (σ2 - ν) * r) (2 ^ (ν - 2 * ρ) * s * a0)
        (2 ^ (ν - 2 * ρ) * s * 2 ^ (σ2 - ν) * r)‖ ≤
      P7 (τ r) (2 ^ (ν - 2 * ρ) * s * a0 / 2 ^ σ2 % 2 ^ ρ) := by
    intro r hr a0 _
    have hr' := (mem_Ico.1 hr).2
    refine le_trans (lemma_wgW_half_II lam n (b * 2 ^ (σ2 - ν) * r) (2 ^ (ν - 2 * ρ) * s * a0)
      (2 ^ (ν - 2 * ρ) * s * 2 ^ (σ2 - ν) * r) σ2 o M (by omega)
      (c0_lt h2ρ hνσ hs2 hr')) (le_of_eq ?_)
    simp only [P7]
    rw [← prod_const, prod_filter, Fin.prod_univ_eq_prod_range (fun i => 1 - dgood7 n σ2 o i *
      if D8Analytic4.blk o (τ r) i = 8 ∧
        D8Analytic4.blk o (2 ^ (ν - 2 * ρ) * s * a0 / 2 ^ σ2 % 2 ^ ρ) i = 8 then 1 else 0)]
    refine prod_congr rfl (fun i hi => ?_)
    have hi' : o + 8 * i + 8 ≤ ρ := by have := mem_range.1 hi; omega
    have e1 : winDig (σ2 + o + 8 * i) (b * 2 ^ (σ2 - ν) * r) = D8Analytic4.blk o (τ r) i := by
      unfold winDig; rw [D8TheoremNII.blk_window _ σ2 ρ o i hi', digits_a hνσ hb2 hr']
    have e2 : winDig (σ2 + o + 8 * i) (2 ^ (ν - 2 * ρ) * s * a0) =
        D8Analytic4.blk o (2 ^ (ν - 2 * ρ) * s * a0 / 2 ^ σ2 % 2 ^ ρ) i := by
      unfold winDig; rw [D8TheoremNII.blk_window _ σ2 ρ o i hi']
    rw [e1, e2]; unfold dgood7
    by_cases h1 : D8Analytic4.blk o (τ r) i = 8 <;>
      by_cases h2 : D8Analytic4.blk o (2 ^ (ν - 2 * ρ) * s * a0 / 2 ^ σ2 % 2 ^ ρ) i = 8 <;>
      by_cases hg : LowSixConst (winDig (σ2 + o + 8 * i) n) <;> simp [h1, h2, hg]
  have hinner : ∀ r ∈ Ico 1 (2 ^ ρ),
      ∑ a0 ∈ range (2 ^ K), ‖DII (1 / 2) lam n (b * 2 ^ (σ2 - ν) * r) (2 ^ (ν - 2 * ρ) * s * a0)
          (2 ^ (ν - 2 * ρ) * s * 2 ^ (σ2 - ν) * r)‖ ≤
        (2 : ℝ) ^ (K - ρ) * ∑ x ∈ range (2 ^ ρ), P7 (τ r) x := by
    intro r hr
    calc _ ≤ ∑ a0 ∈ range (2 ^ K), P7 (τ r) (2 ^ (ν - 2 * ρ) * s * a0 / 2 ^ σ2 % 2 ^ ρ) :=
          sum_le_sum (fun a0 ha0 => hpt r hr a0 ha0)
      _ = _ := by
          rw [sum_digits_c (P7 (τ r)) (ν - 2 * ρ) σ2 ρ K s hs0 (by omega) hK, nsmul_eq_mul]
          push_cast; ring
  have hR2 : 2 ≤ 2 ^ ρ := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ρ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hV : (Ico 1 (2 ^ ρ)).Nonempty := ⟨1, by simp; omega⟩
  have hcardV : ((Ico 1 (2 ^ ρ)).card : ℝ) = ((2 ^ ρ - 1 : ℕ) : ℝ) := by rw [Nat.card_Ico]
  have hVpos : (0 : ℝ) < ((2 ^ ρ - 1 : ℕ) : ℝ) := by
    have : 1 ≤ 2 ^ ρ - 1 := by omega
    exact_mod_cast this
  set g : ℕ → ℝ := fun x1 => ∑ x2 ∈ range (2 ^ ρ), P7 x1 x2
  have hg0 : ∀ x1, 0 ≤ g x1 := fun x1 => sum_nonneg (fun x2 _ => hP0 x1 x2)
  have h1 := D8Analytic.avg_two_to_one (Ico 1 (2 ^ ρ)) (range (2 ^ ρ)) τ
    (fun v hv => mem_range.2 (floor_mul_lt hb2 (mem_Ico.1 hv).2))
    (fun x _ => floor_mul_twoToOne hb1 x) hV g (fun x _ => hg0 x)
  rw [card_range, hcardV] at h1
  have hR : (0 : ℝ) < ((2 ^ ρ : ℕ) : ℝ) := by positivity
  have h1' : ∑ r ∈ Ico 1 (2 ^ ρ), g (τ r) ≤ 2 * ∑ x1 ∈ range (2 ^ ρ), g x1 := by
    have := mul_le_mul_of_nonneg_right h1 hVpos.le
    rw [div_mul_cancel₀ _ hVpos.ne'] at this
    refine this.trans (le_of_eq ?_); field_simp
  have hII := D8TheoremNII.avg_blocks_bound_II ρ o M hM (fun i => dgood7 n σ2 o i) P7
    (fun _ _ _ _ => le_rfl)
  have hII' : ∑ x1 ∈ range (2 ^ ρ), g x1 ≤
      (2 ^ ρ : ℝ) * (2 ^ ρ : ℝ) * ∏ i : Fin M, (1 - 2 ^ (-16 : ℤ) * dgood7 n σ2 o i) := by
    have hp : (0 : ℝ) < (2 ^ ρ : ℝ) * (2 ^ ρ : ℝ) := by positivity
    rw [div_le_iff₀ hp] at hII
    simpa [g, mul_comm, mul_left_comm, mul_assoc] using hII
  have hG := prod_le_G7_II n σ2 ρ o
  have hKeq : (2 : ℝ) ^ (K - ρ) * ((2 : ℝ) ^ ρ * (2 : ℝ) ^ ρ) = (2 : ℝ) ^ ρ * (2 : ℝ) ^ K := by
    have hKρ : ρ ≤ K := by omega
    rw [show (2 : ℝ) ^ K = (2 : ℝ) ^ (K - ρ) * (2 : ℝ) ^ ρ by
      rw [← pow_add]; congr 1; omega]
    ring
  calc ∑ r ∈ Ico 1 (2 ^ ρ), ∑ a0 ∈ range (2 ^ K),
        ‖DII (1 / 2) lam n (b * 2 ^ (σ2 - ν) * r) (2 ^ (ν - 2 * ρ) * s * a0)
          (2 ^ (ν - 2 * ρ) * s * 2 ^ (σ2 - ν) * r)‖
      ≤ ∑ r ∈ Ico 1 (2 ^ ρ), (2 : ℝ) ^ (K - ρ) * g (τ r) := sum_le_sum hinner
    _ = (2 : ℝ) ^ (K - ρ) * ∑ r ∈ Ico 1 (2 ^ ρ), g (τ r) := by rw [← mul_sum]
    _ ≤ (2 : ℝ) ^ (K - ρ) * (2 * ((2 ^ ρ : ℝ) * (2 ^ ρ : ℝ) *
          ∏ i : Fin M, (1 - 2 ^ (-16 : ℤ) * dgood7 n σ2 o i))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    _ = 2 * ((2 : ℝ) ^ (K - ρ) * ((2 : ℝ) ^ ρ * (2 : ℝ) ^ ρ)) *
          ∏ i : Fin M, (1 - 2 ^ (-16 : ℤ) * dgood7 n σ2 o i) := by ring
    _ = 2 * ((2 : ℝ) ^ ρ * (2 : ℝ) ^ K) *
          ∏ i : Fin M, (1 - 2 ^ (-16 : ℤ) * dgood7 n σ2 o i) := by rw [hKeq]
    _ ≤ 2 * ((2 : ℝ) ^ ρ * (2 : ℝ) ^ K) * (1 - (2 : ℝ)⁻¹ ^ 23) ^ Gcount n σ2 ρ o := by
        apply mul_le_mul_of_nonneg_left hG (by positivity)
    _ = _ := by ring

end DigitSums.D8RowB2h

#print axioms DigitSums.D8RowB2h.parity_trunc_a
#print axioms DigitSums.D8RowB2h.avg_Vl_typeI_eq_DI
#print axioms DigitSums.D8RowB2h.avg_Vl_typeII_eq_DII
#print axioms DigitSums.D8RowB2h.lemma_wgW_half_I
#print axioms DigitSums.D8RowB2h.lemma_wgW_half_II
#print axioms DigitSums.D8RowB2h.sum_EI_half_le
#print axioms DigitSums.D8RowB2h.sum_EII_half_le
