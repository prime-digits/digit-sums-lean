import Mathlib
import DigitSums.H1.P1B1.TermFullTypeIStep2

/-!
# prop:term-full Step 2, Type I: the numerics down to `exp(-t)` (Duet E, thread b1poly, 20 Dec 2026)

* `explicit_le_exp`: if `c_b ν ≥ 2 log U0 + K' log(1 + log U0) + t` and `8 C_T W ≤ √U0 e^{-t}`,
  the explicit bound of `typeI_step2_digital` is at most `3 L e^{-t}`.
* `typeI_step2_exp`: hence the Type I sum is at most `3 #Z L e^{-t}`,
  `L = (1 + log AQ)^{C₀+4}`. With `t = c √n` this is the paper's `O(M_f exp(-c'' √n))`
  (`#Z = M_f`, `L ≪ n^{C₀+4}`); the two numerical conditions are what the choice
  `U0 = b^{η √n}`, `η = (c_b/(8 log b))^{1/2}` must deliver, using
  `m ≤ l (ν + nsegs) + npres` (first conjunct of `WindowClip.digital_savings_explicit`).

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.P1B1.TermFullTypeINum

open Finset
open scoped BigOperators
open DigitSums.H1.EndBlock DigitSums.H1.P1B1.DivisorMoments DigitSums.H1.P1B1.TermFullTypeIDen
open DigitSums.H1.P1B1.TermFullTypeIStep2

/-- `(1 - c)^ν ≤ e^{-cν}` for `0 ≤ c ≤ 1`. -/
lemma one_sub_pow_le_exp {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ν : ℕ) :
    (1 - c) ^ ν ≤ Real.exp (-(c * ν)) := by
  have h1 : 1 - c ≤ Real.exp (-c) := by linarith [Real.add_one_le_exp (-c)]
  calc (1 - c) ^ ν ≤ Real.exp (-c) ^ ν := pow_le_pow_left₀ (by linarith) h1 ν
    _ = Real.exp (-(c * ν)) := by rw [← Real.exp_nat_mul]; ring_nf

/-- **Numerics.** -/
theorem explicit_le_exp {cb : ℝ} (hcb0 : 0 ≤ cb) (hcb1 : cb ≤ 1) (ν : ℕ) {U0 : ℝ} (hU0 : 1 ≤ U0)
    (Kp : ℕ) {L CT W t : ℝ} (hL : 0 ≤ L)
    (hν : 2 * Real.log U0 + Kp * Real.log (1 + Real.log U0) + t ≤ cb * ν)
    (hW : 8 * CT * W ≤ Real.sqrt U0 * Real.exp (-t)) :
    (1 - cb) ^ ν * (2 * L * (U0 * (1 + Real.log U0) ^ Kp)) + 8 * CT * L * W / Real.sqrt U0 ≤
      3 * L * Real.exp (-t) := by
  have hU0pos : 0 < U0 := by linarith
  have hlog0 : 0 ≤ Real.log U0 := Real.log_nonneg hU0
  have h1l : 0 < 1 + Real.log U0 := by linarith
  have hsU : 0 < Real.sqrt U0 := Real.sqrt_pos.2 hU0pos
  -- first term
  have hA : (1 - cb) ^ ν * (U0 * (1 + Real.log U0) ^ Kp) ≤ Real.exp (-t) := by
    have hpow : (1 + Real.log U0) ^ Kp = Real.exp (Kp * Real.log (1 + Real.log U0)) := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    have hU : U0 = Real.exp (Real.log U0) := (Real.exp_log hU0pos).symm
    calc (1 - cb) ^ ν * (U0 * (1 + Real.log U0) ^ Kp)
        ≤ Real.exp (-(cb * ν)) * (U0 * (1 + Real.log U0) ^ Kp) :=
          mul_le_mul_of_nonneg_right (one_sub_pow_le_exp hcb0 hcb1 ν) (by positivity)
      _ = Real.exp (-(cb * ν) + Real.log U0 + Kp * Real.log (1 + Real.log U0)) := by
          rw [Real.exp_add, Real.exp_add, ← hpow, ← hU]; ring
      _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith)
  -- second term
  have hB : 8 * CT * L * W / Real.sqrt U0 ≤ L * Real.exp (-t) := by
    rw [div_le_iff₀ hsU]
    calc 8 * CT * L * W = L * (8 * CT * W) := by ring
      _ ≤ L * (Real.sqrt U0 * Real.exp (-t)) := mul_le_mul_of_nonneg_left hW hL
      _ = L * Real.exp (-t) * Real.sqrt U0 := by ring
  calc (1 - cb) ^ ν * (2 * L * (U0 * (1 + Real.log U0) ^ Kp)) + 8 * CT * L * W / Real.sqrt U0
      = 2 * L * ((1 - cb) ^ ν * (U0 * (1 + Real.log U0) ^ Kp)) +
          8 * CT * L * W / Real.sqrt U0 := by ring
    _ ≤ 2 * L * Real.exp (-t) + L * Real.exp (-t) :=
        add_le_add (mul_le_mul_of_nonneg_left hA (by positivity)) hB
    _ = 3 * L * Real.exp (-t) := by ring

/-- **Type I of prop:term-full Step 2, `exp(-t)` form.** -/
theorem typeI_step2_exp (C : TwCyl) {b m : ℕ} (hb : 2 ≤ b) (hZ : C.Z ⊆ range m)
    (hd : C.Disj) {l : ℕ} (hl : 1 ≤ l) (bs : List Blk) (hbs : C.TCompat b 0 bs)
    (hlen : totLen bs = m) (hcard : (cardZ b m C.Z C.dv : ℝ) ≠ 0)
    (A Q C0 B : ℕ) (α : ℕ → ℂ) (hα : ∀ u, ‖α u‖ ≤ (T C0 u : ℝ)) (a_q : ℕ → ℕ)
    (hBb : b ∣ B) (hBr : C.r0 ∣ B)
    {U0 : ℝ} (hU0 : 1 ≤ U0) (K : ℕ)
    (hlow : ∀ u : ℕ, 2 ≤ u → (u : ℝ) < U0 → Real.logb b ((u : ℝ) * (C.r0 : ℝ)) + 2 ≤ (l : ℝ))
    (htop : ((A * Q : ℕ) : ℝ) < U0 * 2 ^ K)
    (sk mk Jk : ℕ → ℕ) (hJ : ∀ k < K, 1 ≤ Jk k) (hfit : ∀ k < K, sk k + Jk k * mk k ≤ m)
    (hUm : ∀ k < K, 4 * TermFullDigital.dyU U0 k ^ 2 ≤ (b : ℝ) ^ mk k)
    {CT : ℝ} (hCT : ∀ n : ℕ, 1 ≤ n → (T (C0 + 4) n : ℝ) ≤ CT * Real.sqrt n)
    {Wmax : ℝ} (hW0 : 0 ≤ Wmax)
    (hWin : ∀ k < K, 8 * ((b : ℝ) * (3 + (mk k : ℝ) * Real.log b)) ^
        (1 + WindowClip.startsIn (sk k) (sk k + Jk k * mk k) 0 bs / Jk k) ≤ Wmax)
    {t : ℝ}
    (hν : 2 * Real.log U0 + (C0 + 4 : ℕ) * Real.log (1 + Real.log U0) + t ≤
      cb b * SegBlocks.nblocks l bs)
    (hW : 8 * CT * Wmax ≤ Real.sqrt U0 * Real.exp (-t)) :
    ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
      ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B),
        ‖α u‖ * ‖∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ x % q = a_q q % q),
            C.g b x - ((q.totient : ℂ))⁻¹ *
            ∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ Nat.Coprime x q), C.g b x‖ ≤
      3 * (cardZ b m C.Z C.dv : ℝ) * (1 + Real.log (A * Q : ℕ)) ^ (C0 + 4) * Real.exp (-t) := by
  have h := typeI_step2_digital C hb hZ hd hl bs hbs hlen hcard A Q C0 B α hα a_q hBb hBr hU0 K
    hlow htop sk mk Jk hJ hfit hUm hCT hW0 hWin
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hcb0 : 0 ≤ cb b := by
    unfold cb
    have : (0 : ℝ) ≤ (b : ℝ) - 1 := by linarith
    positivity
  have hcb1 : cb b ≤ 1 := by
    unfold cb
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg ((b : ℝ) ^ 2 - 1), sq_nonneg ((b : ℝ) - 1)]
  have hL : 0 ≤ (1 + Real.log (A * Q : ℕ)) ^ (C0 + 4) := pow_nonneg (one_add_log_nonneg _) _
  have hN := explicit_le_exp hcb0 hcb1 (SegBlocks.nblocks l bs) hU0 (C0 + 4) hL hν hW
  refine h.trans ?_
  have hZc : 0 ≤ (cardZ b m C.Z C.dv : ℝ) := Nat.cast_nonneg _
  calc _ ≤ (cardZ b m C.Z C.dv : ℝ) * (3 * (1 + Real.log (A * Q : ℕ)) ^ (C0 + 4) * Real.exp (-t)) :=
        mul_le_mul_of_nonneg_left hN hZc
    _ = _ := by ring

/-- `√(e^a) = e^{a/2}`. -/
lemma sqrt_exp (a : ℝ) : Real.sqrt (Real.exp a) = Real.exp (a / 2) := by
  rw [show Real.exp a = Real.exp (a / 2) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf]
  exact Real.sqrt_sq (Real.exp_pos _).le

/-- **The parameter choice `U0 = b^{η s}` (`s = √n`).** With block length `l ≤ 2ηs`, at least `s²/2`
free digits outside the presets and segment ends (`m - npres - l·nsegs ≥ s²/2`),
`η² ≤ c_b/(16 log b)`, and the two large-`s` conditions below, the Type I sum is at most
`3 #Z (1 + log AQ)^{C₀+4} exp(-(η log b/4) s)`. -/
theorem typeI_step2_sqrt (C : TwCyl) {b m : ℕ} (hb : 2 ≤ b) (hZ : C.Z ⊆ range m)
    (hd : C.Disj) {l : ℕ} (hl : 1 ≤ l) (bs : List Blk) (hbs : C.TCompat b 0 bs)
    (hlen : totLen bs = m) (hcard : (cardZ b m C.Z C.dv : ℝ) ≠ 0)
    (A Q C0 B : ℕ) (α : ℕ → ℂ) (hα : ∀ u, ‖α u‖ ≤ (T C0 u : ℝ)) (a_q : ℕ → ℕ)
    (hBb : b ∣ B) (hBr : C.r0 ∣ B)
    {s η : ℝ} (hs : 0 < s) (hη : 0 < η) (K : ℕ)
    (hlow : ∀ u : ℕ, 2 ≤ u → (u : ℝ) < Real.exp (η * s * Real.log b) →
      Real.logb b ((u : ℝ) * (C.r0 : ℝ)) + 2 ≤ (l : ℝ))
    (htop : ((A * Q : ℕ) : ℝ) < Real.exp (η * s * Real.log b) * 2 ^ K)
    (sk mk Jk : ℕ → ℕ) (hJ : ∀ k < K, 1 ≤ Jk k) (hfit : ∀ k < K, sk k + Jk k * mk k ≤ m)
    (hUm : ∀ k < K, 4 * TermFullDigital.dyU (Real.exp (η * s * Real.log b)) k ^ 2 ≤ (b : ℝ) ^ mk k)
    {CT : ℝ} (hCT : ∀ n : ℕ, 1 ≤ n → (T (C0 + 4) n : ℝ) ≤ CT * Real.sqrt n)
    {Wmax : ℝ} (hW0 : 0 ≤ Wmax)
    (hWin : ∀ k < K, 8 * ((b : ℝ) * (3 + (mk k : ℝ) * Real.log b)) ^
        (1 + WindowClip.startsIn (sk k) (sk k + Jk k * mk k) 0 bs / Jk k) ≤ Wmax)
    (hl2 : (l : ℝ) ≤ 2 * η * s)
    (hfree : s ^ 2 / 2 ≤ (m : ℝ) - npres bs - l * SegBlocks.nsegs bs)
    (hη2 : η ^ 2 ≤ cb b / (16 * Real.log b))
    (hlarge : ((C0 + 4 : ℕ) : ℝ) * Real.log (1 + η * s * Real.log b) ≤ cb b * s / (10 * η))
    (hWbig : 8 * CT * Wmax ≤ Real.exp (η * s * Real.log b / 4)) :
    ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
      ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B),
        ‖α u‖ * ‖∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ x % q = a_q q % q),
            C.g b x - ((q.totient : ℂ))⁻¹ *
            ∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ Nat.Coprime x q), C.g b x‖ ≤
      3 * (cardZ b m C.Z C.dv : ℝ) * (1 + Real.log (A * Q : ℕ)) ^ (C0 + 4) *
        Real.exp (-(η * Real.log b / 4 * s)) := by
  set U0 := Real.exp (η * s * Real.log b) with hU0def
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  have hU0 : 1 ≤ U0 := Real.one_le_exp (by positivity)
  have hlogU0 : Real.log U0 = η * s * Real.log b := Real.log_exp _
  set t := η * Real.log b / 4 * s with htdef
  -- the window condition
  have hW : 8 * CT * Wmax ≤ Real.sqrt U0 * Real.exp (-t) := by
    rw [hU0def, sqrt_exp, ← Real.exp_add]
    convert hWbig using 2; ring
  -- the block-count condition
  have hcb : 0 < cb b := by
    unfold cb
    have : (0 : ℝ) < (b : ℝ) - 1 := by
      have : (2 : ℝ) ≤ b := by exact_mod_cast hb
      linarith
    positivity
  have hgeo : m ≤ l * (SegBlocks.nblocks l bs + SegBlocks.nsegs bs) + npres bs := by
    have h1 := SegBlocks.freeLen_le hl bs
    have h2 := SegBlocks.freeLen_add_npres bs
    omega
  have hlpos : (0 : ℝ) < l := by exact_mod_cast hl
  have hν0 : s / (4 * η) ≤ (SegBlocks.nblocks l bs : ℝ) := by
    have hg : (m : ℝ) ≤ l * ((SegBlocks.nblocks l bs : ℝ) + SegBlocks.nsegs bs) + npres bs := by
      exact_mod_cast hgeo
    have h1 : s ^ 2 / 2 ≤ l * (SegBlocks.nblocks l bs : ℝ) := by nlinarith
    have h2 : s ^ 2 / 2 ≤ 2 * η * s * (SegBlocks.nblocks l bs : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_right hl2 (Nat.cast_nonneg _))
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hηlog : η * s * Real.log b ≤ cb b * s / (16 * η) := by
    have h := hη2
    rw [le_div_iff₀ (by positivity)] at h
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hν : 2 * Real.log U0 + (C0 + 4 : ℕ) * Real.log (1 + Real.log U0) + t ≤
      cb b * SegBlocks.nblocks l bs := by
    rw [hlogU0]
    have hcbν : cb b * (s / (4 * η)) ≤ cb b * SegBlocks.nblocks l bs :=
      mul_le_mul_of_nonneg_left hν0 hcb.le
    have hq : cb b * (s / (4 * η)) = cb b * s / (4 * η) := by ring
    have hsum : 2 * (η * s * Real.log b) + t ≤ 9 / 4 * (cb b * s / (16 * η)) := by
      rw [htdef]; nlinarith
    have hfin : 9 / 4 * (cb b * s / (16 * η)) + cb b * s / (10 * η) ≤ cb b * s / (4 * η) := by
      have : 0 ≤ cb b * s / η := by positivity
      have e1 : 9 / 4 * (cb b * s / (16 * η)) = 9 / 64 * (cb b * s / η) := by field_simp; ring
      have e2 : cb b * s / (10 * η) = 1 / 10 * (cb b * s / η) := by field_simp
      have e3 : cb b * s / (4 * η) = 1 / 4 * (cb b * s / η) := by field_simp
      rw [e1, e2, e3]; nlinarith
    linarith
  have h := typeI_step2_exp C hb hZ hd hl bs hbs hlen hcard A Q C0 B α hα a_q hBb hBr hU0 K
    hlow htop sk mk Jk hJ hfit hUm hCT hW0 hWin hν hW
  exact h

end DigitSums.H1.P1B1.TermFullTypeINum

#print axioms DigitSums.H1.P1B1.TermFullTypeINum.explicit_le_exp
#print axioms DigitSums.H1.P1B1.TermFullTypeINum.typeI_step2_exp
#print axioms DigitSums.H1.P1B1.TermFullTypeINum.typeI_step2_sqrt
