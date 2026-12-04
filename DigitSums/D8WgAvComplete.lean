/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L010 (Paper D8 `central_without_the_note.tex`, Sections 2–5 remainders):
1. Lemma `lem:wgAv` (a): non-zero residue factor `2` (`2^ρ / (2^ρ - 1) ≤ 2` for `ρ ≥ 1`)
   combined with the 8-bit block decomposition on `[0, ρ)`.
2. Lemma `lem:wgAv` (b): Type II independent uniform pairs `(h₁, h₂)` on `[a, a+ρ)` giving
   `2^{-16}` per non-straddling window, and the at-most-`2`-to-`1` map on `[1, 2^ρ)` giving
   the exact factor `4` (`2 R / (R - 1) ≤ 4` for `R = 2^ρ ≥ 2`).
3. Lemma `lem:wgW`: exact identification of the exponential sum `Γ` with the transfer-matrix
   chain `D8Analytic.chain` for ALL `λ` and `Q*`, specifically including `λ > Q*` (carry+borrow
   transducer for `i < Q*`, borrow drop at `i = Q*`, carry-only transducer for `Q* ≤ i < λ`).

Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, or `unsafe`.
-/
import Mathlib
import DigitSums.D8Analytic
import DigitSums.D8Analytic5

set_option autoImplicit false
open scoped Classical

namespace DigitSums.D8WgAvComplete

open Finset BigOperators DigitSums.ClassicalIneq DigitSums.D8Analytic DigitSums.D8Analytic5

/-! ## 1. Helper: 8-bit block extraction and uniform block-product averaging -/

/-- The 8-bit block of `h : ℕ` at bit offset `pos`: `(h / 2^pos) % 256`. -/
def block8 (h pos : ℕ) : ℕ := (h / 2 ^ pos) % 256

/-- Bit-slicing sum identity for `range (2^(a + b))`. -/
lemma sum_range_pow2_split (a b : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ range (2 ^ (a + b)), f x =
      ∑ lo ∈ range (2 ^ a), ∑ hi ∈ range (2 ^ b), f (lo + 2 ^ a * hi) := by
  have hpow : 2 ^ (a + b) = 2 ^ a * 2 ^ b := Nat.pow_add 2 a b
  rw [hpow]
  have h := D8Analytic4.sum_range_mul_split (β := ℝ) (2 ^ a) f (2 ^ b)
  rw [h, Finset.sum_comm]

/-- Iterative decomposition of `range (2^(8 * K))` into `K` independent 8-bit blocks. -/
def packBlocks8 : ∀ {K : ℕ}, (Fin K → ℕ) → ℕ
  | 0, _ => 0
  | K + 1, b => b 0 + 256 * packBlocks8 (fun i : Fin K => b i.succ)

lemma packBlocks8_lt : ∀ {K : ℕ} (b : Fin K → ℕ), (∀ i, b i < 256) → packBlocks8 b < 2 ^ (8 * K)
  | 0, _, _ => by simp [packBlocks8]
  | K + 1, b, hb => by
    simp only [packBlocks8]
    have h0 : b 0 < 256 := hb 0
    have hrest : packBlocks8 (fun i : Fin K => b i.succ) < 2 ^ (8 * K) :=
      packBlocks8_lt _ fun i => hb i.succ
    have hpow : 2 ^ (8 * (K + 1)) = 256 * 2 ^ (8 * K) := by
      rw [show 8 * (K + 1) = 8 + 8 * K by ring, Nat.pow_add, show (2 : ℕ) ^ 8 = 256 by norm_num]
    omega

lemma block8_packBlocks8 : ∀ {K : ℕ} (b : Fin K → ℕ) (_hb : ∀ i, b i < 256) (i : Fin K),
    block8 (packBlocks8 b) (8 * i.1) = b i
  | 0, _, _, i => Fin.elim0 i
  | K + 1, b, hb, i => by
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, mul_zero, block8, pow_zero, Nat.div_one, packBlocks8]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hb 0)]
    · intro j
      simp only [Fin.val_succ, block8, packBlocks8]
      have hpow : 2 ^ (8 * (j.1 + 1)) = 256 * 2 ^ (8 * j.1) := by
        rw [show 8 * (j.1 + 1) = 8 + 8 * j.1 by ring, Nat.pow_add, show (2 : ℕ) ^ 8 = 256 by norm_num]
      rw [hpow, ← Nat.div_div_eq_div_mul]
      have hdiv : (b 0 + 256 * packBlocks8 (fun k : Fin K => b k.succ)) / 256 =
          packBlocks8 (fun k : Fin K => b k.succ) := by
        rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (hb 0), zero_add]
      rw [hdiv]
      exact block8_packBlocks8 (fun k : Fin K => b k.succ) (fun k => hb k.succ) j

lemma sum_range_pow8 : ∀ (K : ℕ) (f : ℕ → ℝ),
    ∑ x ∈ range (2 ^ (8 * K)), f x =
      ∑ b ∈ Fintype.piFinset (fun _ : Fin K => range 256), f (packBlocks8 b)
  | 0, f => by
    simp only [mul_zero, pow_zero, range_one, sum_singleton]
    have hpi : Fintype.piFinset (fun _ : Fin 0 => range 256) = {Fin.elim0} := by
      ext b; simp [funext_iff]
    rw [hpi, sum_singleton]; rfl
  | K + 1, f => by
    rw [show 8 * (K + 1) = 8 + 8 * K by ring, sum_range_pow2_split 8 (8 * K) f]
    have h28 : (2 : ℕ) ^ 8 = 256 := by norm_num
    rw [h28]
    simp_rw [sum_range_pow8 K]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product, Fintype.mem_piFinset] at hp
      rw [Fintype.mem_piFinset]
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa using hp.1
      · intro j; simpa using hp.2 j
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (congr_fun heq 0) (funext fun j => congr_fun heq j.succ)
    · intro b hb
      rw [Fintype.mem_piFinset] at hb
      refine ⟨(b 0, fun j => b j.succ), ?_, ?_⟩
      · rw [Finset.mem_product, Fintype.mem_piFinset]
        exact ⟨hb 0, fun j => hb j.succ⟩
      · ext i; refine Fin.cases rfl (fun _ => rfl) i
    · intro p _
      simp [packBlocks8]

/-- Extracting `block8` after shifting by `o` bits and adding higher bits `2^(o + 8*K) * hi`. -/
lemma block8_split {o K lo hi : ℕ} {b : Fin K → ℕ}
    (hlo : lo < 2 ^ o) (hb : ∀ i, b i < 256) (i : Fin K) :
    block8 (lo + 2 ^ o * (packBlocks8 b + 2 ^ (8 * K) * hi)) (o + 8 * i.1) = b i := by
  unfold block8
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
  have hdiv1 : (lo + 2 ^ o * (packBlocks8 b + 2 ^ (8 * K) * hi)) / 2 ^ o =
      packBlocks8 b + 2 ^ (8 * K) * hi := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo, zero_add]
  rw [hdiv1]
  have hle : 8 * i.1 + 8 ≤ 8 * K := by omega
  have hpow : 2 ^ (8 * K) = 2 ^ (8 * i.1) * (256 * 2 ^ (8 * K - 8 * i.1 - 8)) := by
    rw [show 256 = 2 ^ 8 by norm_num, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (by positivity),
    mul_assoc, Nat.add_mul_mod_self_left]
  exact block8_packBlocks8 b hb i

/-! ## 2. Lemma `lem:wgAv` (a): Non-zero residue factor `2` -/

/-- **D8 Lemma `lem:wgAv` (a), non-zero residue factor `2`**:
for `ρ ≥ 1`, averaging a non-negative function over `(ℤ/2^ρ) \ {0}` costs at most factor `2`
compared to averaging over all of `ℤ/2^ρ`. -/
theorem wgAv_nonzero_factor {ρ : ℕ} (hρ : 1 ≤ ρ) (F : ℕ → ℝ)
    (hFnn : ∀ h ∈ range (2 ^ ρ), 0 ≤ F h) :
    (∑ h ∈ Ico 1 (2 ^ ρ), F h) / ((2 ^ ρ - 1 : ℕ) : ℝ) ≤
      2 * ((∑ h ∈ range (2 ^ ρ), F h) / (2 ^ ρ : ℝ)) := by
  have h2ge : 2 ≤ 2 ^ ρ := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ρ := Nat.pow_le_pow_right (by norm_num) hρ
  have hsub : Ico 1 (2 ^ ρ) ⊆ range (2 ^ ρ) := fun h hh =>
    Finset.mem_range.2 (Finset.mem_Ico.1 hh).2
  have hne : (Ico 1 (2 ^ ρ)).Nonempty := ⟨1, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩
  have h := D8Analytic.avg_subset (Ico 1 (2 ^ ρ)) (range (2 ^ ρ)) hsub hne F hFnn
  rw [Finset.card_range, Nat.card_Ico] at h
  have hratio : ((2 ^ ρ : ℕ) : ℝ) / ((2 ^ ρ - 1 : ℕ) : ℝ) ≤ 2 := by
    have hpos : (0 : ℝ) < ((2 ^ ρ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 ^ ρ - 1 by omega)
    rw [div_le_iff₀ hpos]
    have hle : 2 ^ ρ ≤ 2 * (2 ^ ρ - 1) := by omega
    exact_mod_cast hle
  have havg_nn : 0 ≤ (∑ h ∈ range (2 ^ ρ), F h) / ((2 ^ ρ : ℕ) : ℝ) :=
    div_nonneg (Finset.sum_nonneg hFnn) (by positivity)
  have hcast : ((2 ^ ρ : ℕ) : ℝ) = (2 : ℝ) ^ ρ := by push_cast; rfl
  rw [hcast] at h havg_nn hratio
  exact h.trans (mul_le_mul_of_nonneg_right hratio havg_nn)

/-- **D8 Lemma `lem:wgAv` (a), full averaged form on `(ℤ/2^ρ) \ {0}`**:
combining the 8-bit block decomposition with `D8Analytic.avg_prod_bound` and the factor `2`. -/
theorem wgAv_a_nonzero {ρ o K : ℕ} (hρ : 1 ≤ ρ) (hfit : o + 8 * K ≤ ρ)
    (δ : Fin K → ℝ) (F : ℕ → ℝ)
    (hFnn : ∀ h ∈ range (2 ^ ρ), 0 ≤ F h)
    (hF : ∀ h ∈ range (2 ^ ρ), F h ≤ ∏ i : Fin K, (1 - δ i * if block8 h (o + 8 * i.1) = 8 then 1 else 0)) :
    (∑ h ∈ Ico 1 (2 ^ ρ), F h) / ((2 ^ ρ - 1 : ℕ) : ℝ) ≤
      2 * ∏ i : Fin K, (1 - (1 / 256 : ℝ) * δ i) := by
  refine (wgAv_nonzero_factor hρ F hFnn).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  set r := ρ - (o + 8 * K)
  have hρ_eq : ρ = o + (8 * K + r) := by omega
  have hsum : ∑ h ∈ range (2 ^ ρ), F h =
      ∑ lo ∈ range (2 ^ o), ∑ hi ∈ range (2 ^ r),
        ∑ b ∈ Fintype.piFinset (fun _ : Fin K => range 256),
          F (lo + 2 ^ o * (packBlocks8 b + 2 ^ (8 * K) * hi)) := by
    rw [hρ_eq, sum_range_pow2_split o (8 * K + r) F]
    refine Finset.sum_congr rfl fun lo _ => ?_
    rw [sum_range_pow2_split (8 * K) r (fun y => F (lo + 2 ^ o * y)), Finset.sum_comm]
    refine Finset.sum_congr rfl fun hi _ => ?_
    exact sum_range_pow8 K (fun x => F (lo + 2 ^ o * (x + 2 ^ (8 * K) * hi)))
  have hinner : ∀ lo ∈ range (2 ^ o), ∀ hi ∈ range (2 ^ r),
      (∑ b ∈ Fintype.piFinset (fun _ : Fin K => range 256),
          F (lo + 2 ^ o * (packBlocks8 b + 2 ^ (8 * K) * hi))) ≤
        (256 : ℝ) ^ K * ∏ i : Fin K, (1 - (1 / 256 : ℝ) * δ i) := by
    intro lo hlo hi hhi
    rw [Finset.mem_range] at hlo hhi
    have havg := D8Analytic.avg_prod_bound (fun _ : Fin K => range 256)
      (fun _ => ⟨0, Finset.mem_range.2 (by norm_num)⟩) (fun _ x => x = 8) δ
      (fun b => F (lo + 2 ^ o * (packBlocks8 b + 2 ^ (8 * K) * hi))) ?_
    · have hprod_card : (∏ _i : Fin K, ((range 256).card : ℝ)) = (256 : ℝ) ^ K := by
        simp [Finset.prod_const]
      have hrhs : (∏ i : Fin K, (1 - δ i * (((range 256).filter (fun x => x = 8)).card : ℝ) / ((range 256).card : ℝ))) =
          ∏ i : Fin K, (1 - (1 / 256 : ℝ) * δ i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        have hmem8 : (8 : ℕ) ∈ range 256 := Finset.mem_range.2 (by norm_num)
        have hcard1 : ((range 256).filter (fun x => x = 8)).card = 1 := by
          rw [Finset.filter_eq', ite_eq_left hmem8, Finset.card_singleton]
        rw [hcard1, Finset.card_range]; push_cast; ring
      rw [hprod_card] at havg
      have hdiv := (div_le_iff₀ (by positivity : (0 : ℝ) < (256 : ℝ) ^ K)).1 havg
      have hdiv' : ∑ b ∈ Fintype.piFinset (fun _ : Fin K => range 256),
              F (lo + 2 ^ o * (packBlocks8 b + 2 ^ (8 * K) * hi)) ≤
          (∏ i : Fin K, (1 - (1 / 256 : ℝ) * δ i)) * (256 : ℝ) ^ K := by
        exact hdiv.trans_eq (congrArg (· * _) hrhs)
      calc ∑ b ∈ Fintype.piFinset (fun _ : Fin K => range 256),
              F (lo + 2 ^ o * (packBlocks8 b + 2 ^ (8 * K) * hi))
          ≤ (∏ i : Fin K, (1 - (1 / 256 : ℝ) * δ i)) * (256 : ℝ) ^ K := hdiv'
        _ = (256 : ℝ) ^ K * ∏ i : Fin K, (1 - (1 / 256 : ℝ) * δ i) := mul_comm _ _
    · intro b hb
      rw [Fintype.mem_piFinset] at hb
      have hb_lt : ∀ i, b i < 256 := fun i => Finset.mem_range.1 (hb i)
      have hval_lt : lo + 2 ^ o * (packBlocks8 b + 2 ^ (8 * K) * hi) < 2 ^ ρ := by
        have hp := packBlocks8_lt b hb_lt
        rw [hρ_eq, Nat.pow_add, Nat.pow_add]
        have h1 : packBlocks8 b + 2 ^ (8 * K) * hi < 2 ^ (8 * K) * 2 ^ r := by
          have : hi + 1 ≤ 2 ^ r := hhi
          nlinarith
        nlinarith
      have hFb := hF _ (Finset.mem_range.2 hval_lt)
      refine hFb.trans_eq (Finset.prod_congr rfl fun i _ => ?_)
      rw [block8_split hlo hb_lt i]
  rw [hsum, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ρ)]
  calc ∑ lo ∈ range (2 ^ o), ∑ hi ∈ range (2 ^ r),
          ∑ b ∈ Fintype.piFinset (fun _ : Fin K => range 256),
            F (lo + 2 ^ o * (packBlocks8 b + 2 ^ (8 * K) * hi))
      ≤ ∑ _lo ∈ range (2 ^ o), ∑ _hi ∈ range (2 ^ r),
          ((256 : ℝ) ^ K * ∏ i : Fin K, (1 - (1 / 256 : ℝ) * δ i)) :=
        Finset.sum_le_sum fun lo hlo => Finset.sum_le_sum fun hi hhi => hinner lo hlo hi hhi
    _ = (2 : ℝ) ^ o * (2 : ℝ) ^ r * ((256 : ℝ) ^ K * ∏ i : Fin K, (1 - (1 / 256 : ℝ) * δ i)) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ = (∏ i : Fin K, (1 - (1 / 256 : ℝ) * δ i)) * (2 : ℝ) ^ ρ := by
        have h256 : (256 : ℝ) ^ K = (2 : ℝ) ^ (8 * K) := by
          rw [show (256 : ℝ) = (2 : ℝ) ^ 8 by norm_num, ← pow_mul]
        rw [h256, hρ_eq, pow_add, pow_add]; ring

/-! ## 3. Lemma `lem:wgAv` (b): Type II independent `2^{-16}` and `2`-to-`1` factor `4` -/

/-- Generic-`N` pair-product averaging helper (keeps `N` abstract to avoid numeral reduction). -/
lemma avg_prod_pairs {K N : ℕ} (hN : 8 < N) (δ : Fin K → ℝ)
    (G : (Fin K → ℕ) → (Fin K → ℕ) → ℝ)
    (hG : ∀ b₁ ∈ Fintype.piFinset (fun _ : Fin K => range N),
          ∀ b₂ ∈ Fintype.piFinset (fun _ : Fin K => range N),
          G b₁ b₂ ≤ ∏ i : Fin K, (1 - δ i * if b₁ i = 8 ∧ b₂ i = 8 then 1 else 0)) :
    ∑ b₁ ∈ Fintype.piFinset (fun _ : Fin K => range N),
      ∑ b₂ ∈ Fintype.piFinset (fun _ : Fin K => range N), G b₁ b₂ ≤
      ((N : ℝ) * (N : ℝ)) ^ K * ∏ i : Fin K, (1 - (1 / ((N : ℝ) * (N : ℝ))) * δ i) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let S : Finset (ℕ × ℕ) := (range N) ×ˢ (range N)
  let D : Fin K → Finset (ℕ × ℕ) := fun _ => S
  have hbij : ∑ b₁ ∈ Fintype.piFinset (fun _ : Fin K => range N),
      ∑ b₂ ∈ Fintype.piFinset (fun _ : Fin K => range N), G b₁ b₂ =
      ∑ p ∈ Fintype.piFinset D, G (fun i => (p i).1) (fun i => (p i).2) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun q _ i => (q.1 i, q.2 i)) ?_ ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hq
      rw [Fintype.mem_piFinset]
      intro i; exact Finset.mem_product.2 ⟨hq.1 i, hq.2 i⟩
    · intro q₁ _ q₂ _ heq
      exact Prod.ext
        (funext fun i => congr_arg Prod.fst (congr_fun heq i))
        (funext fun i => congr_arg Prod.snd (congr_fun heq i))
    · intro p hp
      rw [Fintype.mem_piFinset] at hp
      refine ⟨(fun i => (p i).1, fun i => (p i).2), ?_, ?_⟩
      · rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
        exact ⟨fun i => (Finset.mem_product.1 (hp i)).1, fun i => (Finset.mem_product.1 (hp i)).2⟩
      · ext i <;> rfl
    · intro _ _; rfl
  rw [hbij]
  have hmem00 : ((0 : ℕ), (0 : ℕ)) ∈ S :=
    Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
  have hmem88 : ((8 : ℕ), (8 : ℕ)) ∈ S :=
    Finset.mem_product.2 ⟨Finset.mem_range.2 hN, Finset.mem_range.2 hN⟩
  have havg := D8Analytic.avg_prod_bound D
    (fun _ => ⟨(0, 0), hmem00⟩) (fun _ x => x = (8, 8)) δ
    (fun p => G (fun i => (p i).1) (fun i => (p i).2)) ?_
  · have hcardS : (S.card : ℝ) = (N : ℝ) * (N : ℝ) := by
      simp [S, Finset.card_product, Finset.card_range]
    have hprod_card : (∏ i : Fin K, ((D i).card : ℝ)) = ((N : ℝ) * (N : ℝ)) ^ K := by
      simp [D, hcardS, Finset.prod_const]
    have hrhs : (∏ i : Fin K, (1 - δ i * (((D i).filter (fun x => x = (8, 8))).card : ℝ) / ((D i).card : ℝ))) =
        ∏ i : Fin K, (1 - (1 / ((N : ℝ) * (N : ℝ))) * δ i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hcard1 : ((D i).filter (fun x => x = (8, 8))).card = 1 := by
        change (S.filter (fun x => x = (8, 8))).card = 1
        rw [Finset.filter_eq', ite_eq_left hmem88, Finset.card_singleton]
      rw [hcard1, show ((D i).card : ℝ) = (N : ℝ) * (N : ℝ) from hcardS]
      push_cast; ring
    rw [hprod_card] at havg
    have hdiv := (div_le_iff₀ (by positivity : (0 : ℝ) < ((N : ℝ) * (N : ℝ)) ^ K)).1 havg
    calc ∑ p ∈ Fintype.piFinset D, G (fun i => (p i).1) (fun i => (p i).2)
        ≤ (∏ i : Fin K, (1 - (1 / ((N : ℝ) * (N : ℝ))) * δ i)) * ((N : ℝ) * (N : ℝ)) ^ K := by
          exact hdiv.trans_eq (congrArg (· * _) hrhs)
      _ = ((N : ℝ) * (N : ℝ)) ^ K * ∏ i : Fin K, (1 - (1 / ((N : ℝ) * (N : ℝ))) * δ i) := mul_comm _ _
  · intro p hp
    rw [Fintype.mem_piFinset] at hp
    have hb₁ : (fun i => (p i).1) ∈ Fintype.piFinset (fun _ : Fin K => range N) :=
      Fintype.mem_piFinset.2 fun i => (Finset.mem_product.1 (hp i)).1
    have hb₂ : (fun i => (p i).2) ∈ Fintype.piFinset (fun _ : Fin K => range N) :=
      Fintype.mem_piFinset.2 fun i => (Finset.mem_product.1 (hp i)).2
    refine (hG _ hb₁ _ hb₂).trans_eq (Finset.prod_congr rfl fun i _ => ?_)
    simp [Prod.ext_iff]

/-- **D8 Lemma `lem:wgAv` (b), independent uniform Type II pairs `(h₁, h₂)`**:
for `o + 8 * K ≤ ρ`, if `F h₁ h₂ ≤ ∏ i, (1 - δ_i * 1[block8 h₁ = 8 ∧ block8 h₂ = 8])`, then
`E_{h₁, h₂ ∈ ℤ/2^ρ} F(h₁, h₂) ≤ ∏ i, (1 - 2^{-16} δ_i)`. -/
theorem wgAv_b_independent {ρ o K : ℕ} (hfit : o + 8 * K ≤ ρ)
    (δ : Fin K → ℝ) (F : ℕ → ℕ → ℝ)
    (hF : ∀ h₁ ∈ range (2 ^ ρ), ∀ h₂ ∈ range (2 ^ ρ),
      F h₁ h₂ ≤ ∏ i : Fin K, (1 - δ i *
        if block8 h₁ (o + 8 * i.1) = 8 ∧ block8 h₂ (o + 8 * i.1) = 8 then 1 else 0)) :
    (∑ h₁ ∈ range (2 ^ ρ), ∑ h₂ ∈ range (2 ^ ρ), F h₁ h₂) / ((2 : ℝ) ^ ρ * (2 : ℝ) ^ ρ) ≤
      ∏ i : Fin K, (1 - (1 / 65536 : ℝ) * δ i) := by
  set r := ρ - (o + 8 * K)
  have hρ_eq : ρ = o + (8 * K + r) := by omega
  have hsplit : ∀ g : ℕ → ℝ, ∑ h ∈ range (2 ^ ρ), g h =
      ∑ lo ∈ range (2 ^ o), ∑ hi ∈ range (2 ^ r),
        ∑ b ∈ Fintype.piFinset (fun _ : Fin K => range 256),
          g (lo + 2 ^ o * (packBlocks8 b + 2 ^ (8 * K) * hi)) := fun g => by
    rw [hρ_eq, sum_range_pow2_split o (8 * K + r) g]
    refine Finset.sum_congr rfl fun lo _ => ?_
    rw [sum_range_pow2_split (8 * K) r (fun y => g (lo + 2 ^ o * y)), Finset.sum_comm]
    refine Finset.sum_congr rfl fun hi _ => ?_
    exact sum_range_pow8 K (fun x => g (lo + 2 ^ o * (x + 2 ^ (8 * K) * hi)))
  have hinner : ∀ lo₁ ∈ range (2 ^ o), ∀ hi₁ ∈ range (2 ^ r),
      ∀ lo₂ ∈ range (2 ^ o), ∀ hi₂ ∈ range (2 ^ r),
      (∑ b₁ ∈ Fintype.piFinset (fun _ : Fin K => range 256),
        ∑ b₂ ∈ Fintype.piFinset (fun _ : Fin K => range 256),
          F (lo₁ + 2 ^ o * (packBlocks8 b₁ + 2 ^ (8 * K) * hi₁))
            (lo₂ + 2 ^ o * (packBlocks8 b₂ + 2 ^ (8 * K) * hi₂))) ≤
        (65536 : ℝ) ^ K * ∏ i : Fin K, (1 - (1 / 65536 : ℝ) * δ i) := by
    intro lo₁ hlo₁ hi₁ hhi₁ lo₂ hlo₂ hi₂ hhi₂
    rw [Finset.mem_range] at hlo₁ hhi₁ hlo₂ hhi₂
    have hcall := avg_prod_pairs (N := 256) (by norm_num) δ
      (fun b₁ b₂ => F (lo₁ + 2 ^ o * (packBlocks8 b₁ + 2 ^ (8 * K) * hi₁))
                      (lo₂ + 2 ^ o * (packBlocks8 b₂ + 2 ^ (8 * K) * hi₂))) ?_
    · norm_num at hcall; exact hcall
    · intro b₁ hb₁ b₂ hb₂
      rw [Fintype.mem_piFinset] at hb₁ hb₂
      have hltb₁ : ∀ i, b₁ i < 256 := fun i => Finset.mem_range.1 (hb₁ i)
      have hltb₂ : ∀ i, b₂ i < 256 := fun i => Finset.mem_range.1 (hb₂ i)
      have hlt₁ : lo₁ + 2 ^ o * (packBlocks8 b₁ + 2 ^ (8 * K) * hi₁) < 2 ^ ρ := by
        have hp := packBlocks8_lt _ hltb₁
        have h1 : packBlocks8 b₁ + 2 ^ (8 * K) * hi₁ < 2 ^ (8 * K) * 2 ^ r := by
          have : hi₁ + 1 ≤ 2 ^ r := hhi₁; nlinarith
        rw [hρ_eq, Nat.pow_add, Nat.pow_add]; nlinarith
      have hlt₂ : lo₂ + 2 ^ o * (packBlocks8 b₂ + 2 ^ (8 * K) * hi₂) < 2 ^ ρ := by
        have hp := packBlocks8_lt _ hltb₂
        have h1 : packBlocks8 b₂ + 2 ^ (8 * K) * hi₂ < 2 ^ (8 * K) * 2 ^ r := by
          have : hi₂ + 1 ≤ 2 ^ r := hhi₂; nlinarith
        rw [hρ_eq, Nat.pow_add, Nat.pow_add]; nlinarith
      refine (hF _ (Finset.mem_range.2 hlt₁) _ (Finset.mem_range.2 hlt₂)).trans_eq
        (Finset.prod_congr rfl fun i _ => ?_)
      rw [block8_split hlo₁ hltb₁ i, block8_split hlo₂ hltb₂ i]
  rw [hsplit]
  simp_rw [hsplit (fun h₂ => F _ h₂)]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ρ * (2 : ℝ) ^ ρ)]
  have hreord :
      ∑ lo₁ ∈ range (2 ^ o), ∑ hi₁ ∈ range (2 ^ r),
        ∑ b₁ ∈ Fintype.piFinset (fun _ : Fin K => range 256),
          ∑ lo₂ ∈ range (2 ^ o), ∑ hi₂ ∈ range (2 ^ r),
            ∑ b₂ ∈ Fintype.piFinset (fun _ : Fin K => range 256),
              F (lo₁ + 2 ^ o * (packBlocks8 b₁ + 2 ^ (8 * K) * hi₁))
                (lo₂ + 2 ^ o * (packBlocks8 b₂ + 2 ^ (8 * K) * hi₂)) =
      ∑ lo₁ ∈ range (2 ^ o), ∑ hi₁ ∈ range (2 ^ r),
        ∑ lo₂ ∈ range (2 ^ o), ∑ hi₂ ∈ range (2 ^ r),
          ∑ b₁ ∈ Fintype.piFinset (fun _ : Fin K => range 256),
            ∑ b₂ ∈ Fintype.piFinset (fun _ : Fin K => range 256),
              F (lo₁ + 2 ^ o * (packBlocks8 b₁ + 2 ^ (8 * K) * hi₁))
                (lo₂ + 2 ^ o * (packBlocks8 b₂ + 2 ^ (8 * K) * hi₂)) := by
    refine Finset.sum_congr rfl fun lo₁ _ => Finset.sum_congr rfl fun hi₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun lo₂ _ => ?_
    rw [Finset.sum_comm]
  rw [hreord]
  calc _ ≤ ∑ _lo₁ ∈ range (2 ^ o), ∑ _hi₁ ∈ range (2 ^ r),
            ∑ _lo₂ ∈ range (2 ^ o), ∑ _hi₂ ∈ range (2 ^ r),
              ((65536 : ℝ) ^ K * ∏ i : Fin K, (1 - (1 / 65536 : ℝ) * δ i)) :=
        Finset.sum_le_sum fun lo₁ hlo₁ => Finset.sum_le_sum fun hi₁ hhi₁ =>
          Finset.sum_le_sum fun lo₂ hlo₂ => Finset.sum_le_sum fun hi₂ hhi₂ =>
            hinner lo₁ hlo₁ hi₁ hhi₁ lo₂ hlo₂ hi₂ hhi₂
    _ = ((2 : ℝ) ^ o * (2 : ℝ) ^ r) ^ 2 *
          ((65536 : ℝ) ^ K * ∏ i : Fin K, (1 - (1 / 65536 : ℝ) * δ i)) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ = (∏ i : Fin K, (1 - (1 / 65536 : ℝ) * δ i)) * ((2 : ℝ) ^ ρ * (2 : ℝ) ^ ρ) := by
        have h65 : (65536 : ℝ) ^ K = (2 : ℝ) ^ (8 * K) * (2 : ℝ) ^ (8 * K) := by
          rw [show (65536 : ℝ) = (2 : ℝ) ^ 8 * (2 : ℝ) ^ 8 by norm_num, mul_pow, ← pow_mul]
        rw [h65, hρ_eq, pow_add, pow_add]; ring

/-- **D8 Lemma `lem:wgAv` (b), at-most-`2`-to-`1` map factor `4`**:
for `R = 2^ρ ≥ 2`, if `φ : [1, R) → range R` has every fibre of cardinality `≤ 2`, then
for any non-negative `F`,
`E_{r ∈ [1, R), h₂ ∈ ℤ/R} F(φ(r), h₂) ≤ 4 * E_{u, h₂ ∈ ℤ/R} F(u, h₂)`. -/
theorem wgAv_b_two_to_one {ρ : ℕ} (hρ : 1 ≤ ρ) (φ : ℕ → ℕ)
    (hφ_mem : ∀ r ∈ Ico 1 (2 ^ ρ), φ r ∈ range (2 ^ ρ))
    (hφ_2to1 : ∀ u ∈ range (2 ^ ρ), ((Ico 1 (2 ^ ρ)).filter (fun r => φ r = u)).card ≤ 2)
    (F : ℕ → ℕ → ℝ)
    (hFnn : ∀ u ∈ range (2 ^ ρ), ∀ h₂ ∈ range (2 ^ ρ), 0 ≤ F u h₂) :
    (∑ r ∈ Ico 1 (2 ^ ρ), ∑ h₂ ∈ range (2 ^ ρ), F (φ r) h₂) /
        (((2 ^ ρ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ ρ) ≤
      4 * ((∑ u ∈ range (2 ^ ρ), ∑ h₂ ∈ range (2 ^ ρ), F u h₂) / ((2 : ℝ) ^ ρ * (2 : ℝ) ^ ρ)) := by
  have h2ge : 2 ≤ 2 ^ ρ := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ρ := Nat.pow_le_pow_right (by norm_num) hρ
  have hrow : ∀ h₂ ∈ range (2 ^ ρ),
      ∑ r ∈ Ico 1 (2 ^ ρ), F (φ r) h₂ ≤ 2 * ∑ u ∈ range (2 ^ ρ), F u h₂ := by
    intro h₂ hh₂
    have hfib : ∑ r ∈ Ico 1 (2 ^ ρ), F (φ r) h₂ =
        ∑ u ∈ range (2 ^ ρ), ∑ r ∈ (Ico 1 (2 ^ ρ)).filter (fun r => φ r = u), F (φ r) h₂ :=
      (Finset.sum_fiberwise_of_maps_to hφ_mem _).symm
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have hcongr : ∑ r ∈ (Ico 1 (2 ^ ρ)).filter (fun r => φ r = u), F (φ r) h₂ =
        (((Ico 1 (2 ^ ρ)).filter (fun r => φ r = u)).card : ℝ) * F u h₂ := by
      rw [Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.1 hr).2]]
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hcongr]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hφ_2to1 u hu) (hFnn u hu h₂ hh₂)
  have hsum : ∑ r ∈ Ico 1 (2 ^ ρ), ∑ h₂ ∈ range (2 ^ ρ), F (φ r) h₂ ≤
      2 * ∑ u ∈ range (2 ^ ρ), ∑ h₂ ∈ range (2 ^ ρ), F u h₂ := by
    calc ∑ r ∈ Ico 1 (2 ^ ρ), ∑ h₂ ∈ range (2 ^ ρ), F (φ r) h₂
        = ∑ h₂ ∈ range (2 ^ ρ), ∑ r ∈ Ico 1 (2 ^ ρ), F (φ r) h₂ := Finset.sum_comm
      _ ≤ ∑ h₂ ∈ range (2 ^ ρ), (2 * ∑ u ∈ range (2 ^ ρ), F u h₂) := Finset.sum_le_sum hrow
      _ = 2 * ∑ h₂ ∈ range (2 ^ ρ), ∑ u ∈ range (2 ^ ρ), F u h₂ := (Finset.mul_sum _ _ _).symm
      _ = 2 * ∑ u ∈ range (2 ^ ρ), ∑ h₂ ∈ range (2 ^ ρ), F u h₂ := by rw [Finset.sum_comm]
  have hden1 : (0 : ℝ) < ((2 ^ ρ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 ^ ρ - 1 by omega)
  have hden2 : (0 : ℝ) < (2 : ℝ) ^ ρ := by positivity
  have hratio : 2 * (2 : ℝ) ^ ρ ≤ 4 * ((2 ^ ρ - 1 : ℕ) : ℝ) := by
    have : 2 * 2 ^ ρ ≤ 4 * (2 ^ ρ - 1) := by omega
    exact_mod_cast this
  set S : ℝ := ∑ u ∈ range (2 ^ ρ), ∑ h₂ ∈ range (2 ^ ρ), F u h₂
  have hSnn : 0 ≤ S :=
    Finset.sum_nonneg fun u hu => Finset.sum_nonneg fun h₂ hh₂ => hFnn u hu h₂ hh₂
  calc (∑ r ∈ Ico 1 (2 ^ ρ), ∑ h₂ ∈ range (2 ^ ρ), F (φ r) h₂) /
          (((2 ^ ρ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ ρ)
      ≤ (2 * S) / (((2 ^ ρ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ ρ) :=
        div_le_div_of_nonneg_right hsum (by positivity)
    _ ≤ 4 * (S / ((2 : ℝ) ^ ρ * (2 : ℝ) ^ ρ)) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right hratio (mul_nonneg hSnn hden2.le)
        nlinarith

/-- **D8 Lemma `lem:wgAv` (b), full `2`-to-`1` averaged form**:
combining `wgAv_b_two_to_one` and `wgAv_b_independent` gives `≤ 4 ∏_i (1 - 2^{-16} δ_i)`. -/
theorem wgAv_b_two_to_one_prod {ρ o K : ℕ} (hρ : 1 ≤ ρ) (hfit : o + 8 * K ≤ ρ)
    (φ : ℕ → ℕ)
    (hφ_mem : ∀ r ∈ Ico 1 (2 ^ ρ), φ r ∈ range (2 ^ ρ))
    (hφ_2to1 : ∀ u ∈ range (2 ^ ρ), ((Ico 1 (2 ^ ρ)).filter (fun r => φ r = u)).card ≤ 2)
    (δ : Fin K → ℝ) (F : ℕ → ℕ → ℝ)
    (hFnn : ∀ u ∈ range (2 ^ ρ), ∀ h₂ ∈ range (2 ^ ρ), 0 ≤ F u h₂)
    (hF : ∀ h₁ ∈ range (2 ^ ρ), ∀ h₂ ∈ range (2 ^ ρ),
      F h₁ h₂ ≤ ∏ i : Fin K, (1 - δ i *
        if block8 h₁ (o + 8 * i.1) = 8 ∧ block8 h₂ (o + 8 * i.1) = 8 then 1 else 0)) :
    (∑ r ∈ Ico 1 (2 ^ ρ), ∑ h₂ ∈ range (2 ^ ρ), F (φ r) h₂) /
        (((2 ^ ρ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ ρ) ≤
      4 * ∏ i : Fin K, (1 - (1 / 65536 : ℝ) * δ i) :=
  (wgAv_b_two_to_one hρ φ hφ_mem hφ_2to1 F hFnn).trans
    (mul_le_mul_of_nonneg_left (wgAv_b_independent hfit δ F hF) (by norm_num))

/-! ## 4. Lemma `lem:wgW`: `Γ` transfer-matrix chain identity for ALL `λ` and `Q*` (including `λ > Q*`) -/

/-- Bit `i` of a natural number `x`: `(x / 2^i) % 2`. -/
def bit (x i : ℕ) : ℕ := (x / 2 ^ i) % 2

/-- Truncated binary digit sum on the lowest `k` bits: `s_k(x) = ∑_{i < k} bit x i`. -/
def sTrunc (k x : ℕ) : ℕ := ∑ i ∈ range k, bit x i

/-- Subtraction modulo `2^k`: `(n + 2^k - x % 2^k) % 2^k`, which equals `(n - x) % 2^k`
whenever `x ≤ n`, and agrees bit-by-bit with the borrow recursion for all `i < k`. -/
def subMod2 (k n x : ℕ) : ℕ := (n + 2 ^ k - x % 2 ^ k) % 2 ^ k

/-- Single-bit addition step: bit `i` of `x + y` and outgoing carry `(x + y) / 2^(i+1)`. -/
lemma add_bit_and_carry (x y i : ℕ) :
    bit (x + y) i = (bit x i + bit y i + (x % 2 ^ i + y % 2 ^ i) / 2 ^ i) % 2 ∧
    (x % 2 ^ (i + 1) + y % 2 ^ (i + 1)) / 2 ^ (i + 1) =
      (bit x i + bit y i + (x % 2 ^ i + y % 2 ^ i) / 2 ^ i) / 2 := by
  have hx : x % 2 ^ (i + 1) = x % 2 ^ i + 2 ^ i * bit x i := by
    unfold bit
    have h1 := Nat.mod_mul_right_div_self x (2 ^ i) 2
    rw [pow_succ]
    have h2 := Nat.div_add_mod (x % (2 ^ i * 2)) (2 ^ i)
    have h3 : (x % (2 ^ i * 2)) % 2 ^ i = x % 2 ^ i := Nat.mod_mul_right_mod x (2 ^ i) 2
    rw [h1, h3] at h2
    omega
  have hy : y % 2 ^ (i + 1) = y % 2 ^ i + 2 ^ i * bit y i := by
    unfold bit
    have h1 := Nat.mod_mul_right_div_self y (2 ^ i) 2
    rw [pow_succ]
    have h2 := Nat.div_add_mod (y % (2 ^ i * 2)) (2 ^ i)
    have h3 : (y % (2 ^ i * 2)) % 2 ^ i = y % 2 ^ i := Nat.mod_mul_right_mod y (2 ^ i) 2
    rw [h1, h3] at h2
    omega
  have hsum : x % 2 ^ (i + 1) + y % 2 ^ (i + 1) =
      (x % 2 ^ i + y % 2 ^ i) % 2 ^ i +
        2 ^ i * (bit x i + bit y i + (x % 2 ^ i + y % 2 ^ i) / 2 ^ i) := by
    have hdiv := Nat.div_add_mod (x % 2 ^ i + y % 2 ^ i) (2 ^ i)
    rw [hx, hy]; nlinarith
  have hrem : (x % 2 ^ i + y % 2 ^ i) % 2 ^ i < 2 ^ i := Nat.mod_lt _ (by positivity)
  constructor
  · have hmod_eq : (x + y) / 2 ^ i % 2 = (x % 2 ^ (i + 1) + y % 2 ^ (i + 1)) / 2 ^ i % 2 := by
      have h1 : (x + y) % 2 ^ (i + 1) = (x % 2 ^ (i + 1) + y % 2 ^ (i + 1)) % 2 ^ (i + 1) :=
        Nat.add_mod x y _
      have h2 := Nat.mod_mul_right_div_self (x + y) (2 ^ i) 2
      have h3 := Nat.mod_mul_right_div_self (x % 2 ^ (i + 1) + y % 2 ^ (i + 1)) (2 ^ i) 2
      rw [← pow_succ] at h2 h3
      rw [← h2, ← h3, h1]
    show (x + y) / 2 ^ i % 2 = _
    rw [hmod_eq, hsum, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hrem, zero_add]
  · rw [hsum, pow_succ, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hrem, zero_add]

/-- Single-bit subtraction step (for `subMod2`): bit `i` of `subMod2 (i + 1) n p` and
outgoing borrow `decide (n % 2^(i+1) < p % 2^(i+1))`. -/
lemma sub_bit_and_borrow (n p i : ℕ) :
    let nb := bit n i
    let pb := bit p i
    let b := if n % 2 ^ i < p % 2 ^ i then 1 else 0
    let diff : ℤ := (nb : ℤ) - (pb : ℤ) - (b : ℤ)
    bit (subMod2 (i + 1) n p) i = (diff.emod 2).toNat ∧
    (decide (n % 2 ^ (i + 1) < p % 2 ^ (i + 1))) = decide (diff < 0) := by
  intro nb pb b diff
  set n₀ := n % 2 ^ i
  set p₀ := p % 2 ^ i
  have h2i_pos : 0 < 2 ^ i := by positivity
  have hn₀_lt : n₀ < 2 ^ i := Nat.mod_lt _ h2i_pos
  have hp₀_lt : p₀ < 2 ^ i := Nat.mod_lt _ h2i_pos
  have hn : n % 2 ^ (i + 1) = n₀ + 2 ^ i * nb := by
    have h1 := Nat.mod_mul_right_div_self n (2 ^ i) 2
    rw [pow_succ]
    have h2 := Nat.div_add_mod (n % (2 ^ i * 2)) (2 ^ i)
    have h3 : (n % (2 ^ i * 2)) % 2 ^ i = n₀ := Nat.mod_mul_right_mod n (2 ^ i) 2
    rw [h1, h3] at h2; exact h2.symm.trans (by simp [nb, bit]; ring)
  have hp : p % 2 ^ (i + 1) = p₀ + 2 ^ i * pb := by
    have h1 := Nat.mod_mul_right_div_self p (2 ^ i) 2
    rw [pow_succ]
    have h2 := Nat.div_add_mod (p % (2 ^ i * 2)) (2 ^ i)
    have h3 : (p % (2 ^ i * 2)) % 2 ^ i = p₀ := Nat.mod_mul_right_mod p (2 ^ i) 2
    rw [h1, h3] at h2; exact h2.symm.trans (by simp [pb, bit]; ring)
  have hnb : nb < 2 := Nat.mod_lt _ (by norm_num)
  have hpb : pb < 2 := Nat.mod_lt _ (by norm_num)
  have h2p : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
  have hsub_val : subMod2 (i + 1) n p =
      if n % 2 ^ (i + 1) < p % 2 ^ (i + 1) then
        2 ^ (i + 1) + n % 2 ^ (i + 1) - p % 2 ^ (i + 1)
      else n % 2 ^ (i + 1) - p % 2 ^ (i + 1) := by
    unfold subMod2
    have hlt1 : n % 2 ^ (i + 1) < 2 ^ (i + 1) := Nat.mod_lt _ (by positivity)
    have hlt2 : p % 2 ^ (i + 1) < 2 ^ (i + 1) := Nat.mod_lt _ (by positivity)
    have hmod_n : (n + 2 ^ (i + 1) - p % 2 ^ (i + 1)) % 2 ^ (i + 1) =
        (n % 2 ^ (i + 1) + 2 ^ (i + 1) - p % 2 ^ (i + 1)) % 2 ^ (i + 1) := by
      have hd := Nat.div_add_mod n (2 ^ (i + 1))
      have hrew : n + 2 ^ (i + 1) - p % 2 ^ (i + 1) =
          (n % 2 ^ (i + 1) + 2 ^ (i + 1) - p % 2 ^ (i + 1)) + 2 ^ (i + 1) * (n / 2 ^ (i + 1)) := by
        omega
      rw [hrew, Nat.add_mul_mod_self_left]
    rw [hmod_n]
    split_ifs with hlt
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have hrew : n % 2 ^ (i + 1) + 2 ^ (i + 1) - p % 2 ^ (i + 1) =
          (n % 2 ^ (i + 1) - p % 2 ^ (i + 1)) + 2 ^ (i + 1) * 1 := by omega
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hborr : (n % 2 ^ (i + 1) < p % 2 ^ (i + 1)) ↔ diff < 0 := by
    rw [hn, hp]
    simp only [diff, b]
    split_ifs with hlt <;> (interval_cases nb <;> interval_cases pb <;> omega)
  constructor
  · rw [bit, hsub_val, hn, hp]
    -- Helper: if val = rem + 2^i * q with rem < 2^i, then val / 2^i % 2 = q % 2
    have hdiv_step : ∀ rem q : ℕ, rem < 2 ^ i → (rem + 2 ^ i * q) / 2 ^ i % 2 = q % 2 := by
      intro rem q hrem
      rw [Nat.add_mul_div_left _ _ h2i_pos, Nat.div_eq_of_lt hrem, zero_add]
    by_cases hlt0 : n₀ < p₀
    · have hb1 : b = 1 := ite_eq_left hlt0
      have hrem : 2 ^ i + n₀ - p₀ < 2 ^ i := by omega
      simp only [diff, hb1]
      interval_cases nb <;> interval_cases pb
      · rw [ite_eq_left (by omega), show 2 ^ (i + 1) + (n₀ + 2 ^ i * 0) - (p₀ + 2 ^ i * 0) =
            (2 ^ i + n₀ - p₀) + 2 ^ i * 1 by omega, hdiv_step _ 1 hrem]; decide
      · rw [ite_eq_left (by omega), show 2 ^ (i + 1) + (n₀ + 2 ^ i * 0) - (p₀ + 2 ^ i * 1) =
            (2 ^ i + n₀ - p₀) + 2 ^ i * 0 by omega, hdiv_step _ 0 hrem]; decide
      · rw [ite_eq_right (by omega), show (n₀ + 2 ^ i * 1) - (p₀ + 2 ^ i * 0) =
            (2 ^ i + n₀ - p₀) + 2 ^ i * 0 by omega, hdiv_step _ 0 hrem]; decide
      · rw [ite_eq_left (by omega), show 2 ^ (i + 1) + (n₀ + 2 ^ i * 1) - (p₀ + 2 ^ i * 1) =
            (2 ^ i + n₀ - p₀) + 2 ^ i * 1 by omega, hdiv_step _ 1 hrem]; decide
    · have hb0 : b = 0 := ite_eq_right hlt0
      have hrem : n₀ - p₀ < 2 ^ i := by omega
      simp only [diff, hb0]
      interval_cases nb <;> interval_cases pb
      · rw [ite_eq_right (by omega), show (n₀ + 2 ^ i * 0) - (p₀ + 2 ^ i * 0) =
            (n₀ - p₀) + 2 ^ i * 0 by omega, hdiv_step _ 0 hrem]; decide
      · rw [ite_eq_left (by omega), show 2 ^ (i + 1) + (n₀ + 2 ^ i * 0) - (p₀ + 2 ^ i * 1) =
            (n₀ - p₀) + 2 ^ i * 1 by omega, hdiv_step _ 1 hrem]; decide
      · rw [ite_eq_right (by omega), show (n₀ + 2 ^ i * 1) - (p₀ + 2 ^ i * 0) =
            (n₀ - p₀) + 2 ^ i * 1 by omega, hdiv_step _ 1 hrem]; decide
      · rw [ite_eq_right (by omega), show (n₀ + 2 ^ i * 1) - (p₀ + 2 ^ i * 1) =
            (n₀ - p₀) + 2 ^ i * 0 by omega, hdiv_step _ 0 hrem]; decide
  · exact decide_eq_decide.2 hborr

lemma bit_subMod2_eq (k i n p : ℕ) (hik : i < k) :
    bit (subMod2 k n p) i = bit (subMod2 (i + 1) n p) i := by
  unfold bit subMod2
  have h1 : 2 ^ (i + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 hik
  obtain ⟨m, hm⟩ := h1
  have hmod : (n + 2 ^ k - p % 2 ^ k) % 2 ^ (i + 1) =
      (n + 2 ^ (i + 1) - p % 2 ^ (i + 1)) % 2 ^ (i + 1) := by
    have hpk : p % 2 ^ k = p % 2 ^ (i + 1) + 2 ^ (i + 1) * ((p % 2 ^ k) / 2 ^ (i + 1)) := by
      have := Nat.div_add_mod (p % 2 ^ k) (2 ^ (i + 1))
      have h2 : (p % 2 ^ k) % 2 ^ (i + 1) = p % 2 ^ (i + 1) := by
        rw [hm, Nat.mod_mul_right_mod]
      omega
    have hlt1 : p % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
    have hlt2 : p % 2 ^ (i + 1) < 2 ^ (i + 1) := Nat.mod_lt _ (by positivity)
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exfalso
        have hpos2 : 0 < 2 ^ k := by positivity
        rw [hm, mul_zero] at hpos2
        omega
      · exact hpos
    have hdiv_le : (p % 2 ^ k) / 2 ^ (i + 1) ≤ m - 1 := by
      have : 2 ^ (i + 1) * ((p % 2 ^ k) / 2 ^ (i + 1)) < 2 ^ (i + 1) * m := by omega
      have := Nat.lt_of_mul_lt_mul_left this
      omega
    have hrew : n + 2 ^ k - p % 2 ^ k =
        (n + 2 ^ (i + 1) - p % 2 ^ (i + 1)) +
          2 ^ (i + 1) * (m - 1 - (p % 2 ^ k) / 2 ^ (i + 1)) := by
      have hsum_m : (m - 1 - (p % 2 ^ k) / 2 ^ (i + 1)) + (p % 2 ^ k) / 2 ^ (i + 1) + 1 = m := by
        omega
      have hmul : 2 ^ (i + 1) * (m - 1 - (p % 2 ^ k) / 2 ^ (i + 1)) +
          2 ^ (i + 1) * ((p % 2 ^ k) / 2 ^ (i + 1)) + 2 ^ (i + 1) = 2 ^ k := by
        calc 2 ^ (i + 1) * (m - 1 - (p % 2 ^ k) / 2 ^ (i + 1)) +
              2 ^ (i + 1) * ((p % 2 ^ k) / 2 ^ (i + 1)) + 2 ^ (i + 1)
            = 2 ^ (i + 1) * ((m - 1 - (p % 2 ^ k) / 2 ^ (i + 1)) + (p % 2 ^ k) / 2 ^ (i + 1) + 1) := by
              ring
          _ = 2 ^ (i + 1) * m := by rw [hsum_m]
          _ = 2 ^ k := hm.symm
      omega
    rw [hrew, Nat.add_mul_mod_self_left]
  have ha := Nat.mod_mul_right_div_self ((n + 2 ^ k - p % 2 ^ k) % 2 ^ k) (2 ^ i) 2
  have hb := Nat.mod_mul_right_div_self ((n + 2 ^ (i + 1) - p % 2 ^ (i + 1)) % 2 ^ (i + 1)) (2 ^ i) 2
  rw [← pow_succ] at ha hb
  rw [← ha, ← hb]
  have hc : ((n + 2 ^ k - p % 2 ^ k) % 2 ^ k) % 2 ^ (i + 1) =
      (n + 2 ^ k - p % 2 ^ k) % 2 ^ (i + 1) := by
    rw [hm, Nat.mod_mul_right_mod]
  rw [hc, Nat.mod_mod, hmod]

/-- Transducer state at bit level `i`: `(carry, borrow)` vectors in `(Fin m → ℕ) × (Fin m → Bool)`.
Above `Q*`, the borrow component is frozen to `fun _ => false` (dropped at `i = Q*`). -/
abbrev TransState (m : ℕ) := (Fin m → ℕ) × (Fin m → Bool)

/-- Single-bit transfer block `T_i` of D8 Lemma `lem:wgW`:
- for `i < Q*`: updates both carries and borrows and emits phase `α ∑ σ_ε (p_bit_ε - q_bit_ε)`;
- for `i ≥ Q*`: drops borrows (sets them to `false`), updates carries only, and emits `α ∑ σ_ε p_bit_ε`. -/
noncomputable def wgBitBlock {m : ℕ} (α : ℝ) (H : Fin m → ℕ) (σ : Fin m → ℤ) (n Qstar i : ℕ) :
    D8Analytic.Blk (TransState m) where
  B := 2
  out := fun st y =>
    let carry' : Fin m → ℕ := fun ε => (y + bit (H ε) i + st.1 ε) / 2
    let borrow' : Fin m → Bool :=
      if i < Qstar then
        fun ε =>
          let pb := (y + bit (H ε) i + st.1 ε) % 2
          let b := if st.2 ε then 1 else 0
          decide (((bit n i : ℤ) - (pb : ℤ) - (b : ℤ)) < 0)
      else fun _ => false
    (carry', borrow')
  φ := fun st y =>
    α * ∑ ε : Fin m, (σ ε : ℝ) *
      let pb := (y + bit (H ε) i + st.1 ε) % 2
      if i < Qstar then
        let b := if st.2 ε then 1 else 0
        let qb := ((((bit n i : ℤ) - (pb : ℤ) - (b : ℤ)).emod 2).toNat : ℕ)
        ((pb : ℝ) - (qb : ℝ))
      else (pb : ℝ)

/-- List of single-bit transfer blocks for bit levels `start, start + 1, ..., start + len - 1`. -/
noncomputable def wgBlocks {m : ℕ} (α : ℝ) (H : Fin m → ℕ) (σ : Fin m → ℤ) (n Qstar : ℕ) :
    ℕ → ℕ → List (D8Analytic.Blk (TransState m))
  | _, 0 => []
  | start, len + 1 => wgBitBlock α H σ n Qstar start :: wgBlocks α H σ n Qstar (start + 1) len

lemma wgBlocks_size {m : ℕ} (α : ℝ) (H : Fin m → ℕ) (σ : Fin m → ℤ) (n Qstar : ℕ) :
    ∀ start len, D8Analytic5.size (wgBlocks α H σ n Qstar start len) = 2 ^ len
  | _, 0 => rfl
  | start, len + 1 => by
    simp [wgBlocks, D8Analytic5.size, wgBitBlock, wgBlocks_size, pow_succ, mul_comm]

lemma wgBlocks_B_ge1 {m : ℕ} (α : ℝ) (H : Fin m → ℕ) (σ : Fin m → ℤ) (n Qstar : ℕ) :
    ∀ start len b, b ∈ wgBlocks α H σ n Qstar start len → 1 ≤ b.B
  | _, 0, _, h => nomatch h
  | start, len + 1, b, h => by
    simp only [wgBlocks, List.mem_cons] at h
    rcases h with rfl | h'
    · simp [wgBitBlock]
    · exact wgBlocks_B_ge1 α H σ n Qstar (start + 1) len b h'

/-- Exact transducer state at bit level `start` for input `Y : ℕ`. -/
def stateAt {m : ℕ} (H : Fin m → ℕ) (n Qstar start Y : ℕ) : TransState m :=
  (fun ε => (Y % 2 ^ start + H ε % 2 ^ start) / 2 ^ start,
   if start ≤ Qstar then fun ε => decide (n % 2 ^ start < (Y + H ε) % 2 ^ start)
   else fun _ => false)

/-- Inductive transducer invariant: running `wgBlocks` from `start` for `len` steps on `Y / 2^start`
starting from `stateAt H n Qstar start Y` accumulates the exact phase over bits `[start, start + len)`.
Works for ALL `start, len, Qstar` — specifically including `start + len > Qstar` (`λ > Q*`). -/
lemma runPhase_wgBlocks {m : ℕ} (α : ℝ) (H : Fin m → ℕ) (σ : Fin m → ℤ) (n Qstar : ℕ) :
    ∀ len start Y,
      D8Analytic5.runPhase (wgBlocks α H σ n Qstar start len)
        (stateAt H n Qstar start Y) (Y / 2 ^ start) =
      α * ∑ ε : Fin m, (σ ε : ℝ) *
        ((∑ i ∈ Ico start (start + len), (bit (Y + H ε) i : ℝ)) -
         (∑ i ∈ Ico start (min (start + len) Qstar), (bit (subMod2 Qstar n (Y + H ε)) i : ℝ)))
  | 0, start, Y => by
    simp [wgBlocks, D8Analytic5.runPhase]
  | len + 1, start, Y => by
    simp only [wgBlocks, D8Analytic5.runPhase]
    have hB : (wgBitBlock α H σ n Qstar start).B = 2 := rfl
    rw [hB]
    have hbitY : (Y / 2 ^ start) % 2 = bit Y start := rfl
    have hdivY : (Y / 2 ^ start) / 2 = Y / 2 ^ (start + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    have hstep_out : (wgBitBlock α H σ n Qstar start).out (stateAt H n Qstar start Y) ((Y / 2 ^ start) % 2) =
        stateAt H n Qstar (start + 1) Y := by
      ext ε
      · simp only [wgBitBlock, stateAt, hbitY]
        exact (add_bit_and_carry Y (H ε) start).2.symm
      · simp only [wgBitBlock, stateAt, hbitY]
        by_cases hlt : start < Qstar
        · have hle1 : start ≤ Qstar := hlt.le
          have hle2 : start + 1 ≤ Qstar := hlt
          simp only [hlt, hle1, hle2, ↓reduceIte]
          have hpb := (add_bit_and_carry Y (H ε) start).1.symm
          have hsb := (sub_bit_and_borrow n (Y + H ε) start).2
          rw [hpb]
          simpa [decide_eq_true_iff] using hsb.symm
        · have hnot : ¬ (start + 1 ≤ Qstar) := by omega
          simp [hlt, hnot]
    rw [hstep_out, hdivY, runPhase_wgBlocks α H σ n Qstar len (start + 1) Y]
    dsimp only [wgBitBlock]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [← mul_add]
    congr 1
    have hpb := (add_bit_and_carry Y (H ε) start).1.symm
    have hIco1 : ∑ i ∈ Ico start (start + (len + 1)), (bit (Y + H ε) i : ℝ) =
        (bit (Y + H ε) start : ℝ) + ∑ i ∈ Ico (start + 1) (start + 1 + len), (bit (Y + H ε) i : ℝ) := by
      rw [show start + (len + 1) = start + 1 + len by omega,
        Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    rw [hIco1]
    simp only [stateAt, hbitY]
    by_cases hlt : start < Qstar
    · have hle1 : start ≤ Qstar := hlt.le
      simp only [hlt, hle1, ↓reduceIte]
      have hqb := (sub_bit_and_borrow n (Y + H ε) start).1
      have hsub_eq := bit_subMod2_eq Qstar start n (Y + H ε) hlt
      have hIco2 : ∑ i ∈ Ico start (min (start + (len + 1)) Qstar), (bit (subMod2 Qstar n (Y + H ε)) i : ℝ) =
          (bit (subMod2 Qstar n (Y + H ε)) start : ℝ) +
          ∑ i ∈ Ico (start + 1) (min (start + 1 + len) Qstar), (bit (subMod2 Qstar n (Y + H ε)) i : ℝ) := by
        rw [show start + (len + 1) = start + 1 + len by omega,
          Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      rw [hIco2, hsub_eq, hqb, ← hpb]
      have hdec : (if decide (n % 2 ^ start < (Y + H ε) % 2 ^ start) = true then (1 : ℤ) else 0) =
          (if n % 2 ^ start < (Y + H ε) % 2 ^ start then (1 : ℤ) else 0) := by
        simp
      rw [hdec]; ring
    · simp only [hlt, ↓reduceIte]
      have hmin1 : Ico start (min (start + (len + 1)) Qstar) = ∅ :=
        Finset.Ico_eq_empty (by omega)
      have hmin2 : Ico (start + 1) (min (start + 1 + len) Qstar) = ∅ :=
        Finset.Ico_eq_empty (by omega)
      rw [hmin1, hmin2, Finset.sum_empty, ← hpb]
      ring

/-- **D8 Lemma `lem:wgW`, full `Γ` transfer-matrix chain identity (for ALL `λ` and `Q*`,
specifically including `λ > Q*`)**:
`E_{Y < 2^λ} e(α ∑_ε σ_ε (s_λ(Y + H_ε) - s_{min(λ, Q*)}(subMod2 Q* n (Y + H_ε))))`
equals `D8Analytic.chain (wgBlocks α H σ n Q* 0 λ) (fun _ => 1) (fun _ => 0, fun _ => false)`. -/
theorem gamma_eq_chain_all_lambda {m : ℕ} (α : ℝ) (H : Fin m → ℕ) (σ : Fin m → ℤ) (n Qstar lam : ℕ) :
    ((1 / (2 ^ lam : ℕ) : ℝ) : ℂ) *
      ∑ Y ∈ range (2 ^ lam),
        eC (α * ∑ ε : Fin m, (σ ε : ℝ) *
          ((sTrunc lam (Y + H ε) : ℝ) - (sTrunc (min lam Qstar) (subMod2 Qstar n (Y + H ε)) : ℝ))) =
    D8Analytic.chain (wgBlocks α H σ n Qstar 0 lam) (fun _ => 1) (fun _ => 0, fun _ => false) := by
  have havg := D8Analytic5.chain_eq_avg (fun _ : TransState m => (1 : ℂ))
    (wgBlocks α H σ n Qstar 0 lam)
    (wgBlocks_B_ge1 α H σ n Qstar 0 lam)
    (fun _ => 0, fun _ => false)
  rw [havg, wgBlocks_size]
  congr 1
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [mul_one]
  have hst0 : stateAt H n Qstar 0 Y = (fun _ => 0, fun _ => false) := by
    ext ε <;> simp [stateAt, Nat.mod_one]
  have hph := runPhase_wgBlocks α H σ n Qstar lam 0 Y
  rw [hst0, pow_zero, Nat.div_one, zero_add] at hph
  rw [hph]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun ε _ => ?_
  congr 1
  simp only [sTrunc, Nat.Ico_zero_eq_range, Nat.cast_sum]

end DigitSums.D8WgAvComplete

#print axioms DigitSums.D8WgAvComplete.wgAv_nonzero_factor
#print axioms DigitSums.D8WgAvComplete.wgAv_a_nonzero
#print axioms DigitSums.D8WgAvComplete.wgAv_b_independent
#print axioms DigitSums.D8WgAvComplete.wgAv_b_two_to_one
#print axioms DigitSums.D8WgAvComplete.wgAv_b_two_to_one_prod
#print axioms DigitSums.D8WgAvComplete.gamma_eq_chain_all_lambda
