import Mathlib
import DigitSums.D8Windows2
import DigitSums.D8Analytic
import DigitSums.D8TheoremNII

/-!
# D8 Section 5, third part (work package D8-W3): the transfer chain for Lemma `lem:wg15-W`

Paper: `papers-staging/D8-central-without-note/central_without_the_note.tex`, Section 5,
Lemma `lem:wg15-W` (transfer bound), proof: "Read the digits of `Y` from the bottom; the states
are the carries of the points and the borrows of `n` minus the points …".

Part A (the digit recursion, Lean-checked): for points `Y + c_ω` (`c_ω ∈ ℕ`) with signs `σ_ω`,
the average over `Y ∈ [0, 2^λ)` of
`e(α Σ_ω σ_ω [s_λ(Y + c_ω) - s_λ(n - Y - c_ω)])` equals the transfer chain `D8Analytic.chain`
of blocks of any widths `w₁, w₂, … (Σ w_i = λ)`, the state being the carries of the points and the
borrows of `n` minus the points (`avg_eq_chain`). This is the identification of `Γ` with the
transfer-matrix chain that was missing (D8 Formal-verification paragraph: "the identification of
`Γ` with the transfer-matrix chain have not been formalized").

Part B–D (Lean-checked): `blocks_append`, `blocks_replicate` (the blocks of a tiling);
`window_isWindow` (an isolated `n`-good 8-bit window block of type II is an `IsWindow` block, via
the exhaustive Lemma P model `D8Analytic.isWindow_typeII`); `lemma_wg15_W_II` (**Lemma
`lem:wg15-W`, type II, one configuration**: `|E_Y Π| ≤ (1-2^{-8})^{#isolated n-good windows}` for
`‖α - ½‖ ≤ 0.04`).

Part E (Lean-checked): `DII_le_prod` (the same in product form) and `lemma_wg15_W_avg`
(**Lemma `lem:wg15-W` averaged as in Lemma `lem:wgAv`(b)**, Step 6 of Proposition W:
`E_v E_r |D| ≤ 4 Π_i (1 - 2^{-16} δ_i)` when the window digits of `h₁` are an at most 2-to-1
image of `v ∈ [1, 2^ρ)` and those of `h₂` run over `[0, 2^ρ)`), from
`D8TheoremNII.avg_blocks_bound_II_twoToOne`.

Here `G_λ(y) = e(α[s_λ(y) - s_λ(n-y)])`, i.e. `λ ≤ L` (Proposition W uses `λ = σ+2ρ+2 < L`).

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D8Windows3

open Finset DigitSums.D8Interfaces DigitSums.ClassicalIneq DigitSums.D8Analytic

/-! ## Part A.1: splitting `s_λ` -/

theorem sQ_split (w m' z0 : ℕ) (hz0 : z0 < 2 ^ w) (z1 : ℤ) :
    sQ (w + m') ((z0 : ℤ) + 2 ^ w * z1) = s z0 + sQ m' z1 := by
  unfold sQ
  have hm : (0 : ℤ) < 2 ^ m' := by positivity
  obtain ⟨qn, hq⟩ : ∃ qn : ℕ, z1 % (2 ^ m' : ℤ) = qn :=
    Int.eq_ofNat_of_zero_le (Int.emod_nonneg _ hm.ne')
  have hqlt : (qn : ℤ) < 2 ^ m' := by rw [← hq]; exact Int.emod_lt_of_pos _ hm
  have hqlt' : qn < 2 ^ m' := by exact_mod_cast hqlt
  have hdecomp : z1 = qn + 2 ^ m' * (z1 / 2 ^ m') := by
    have := Int.mul_ediv_add_emod z1 (2 ^ m'); rw [← hq]; linarith
  have hlt : z0 + 2 ^ w * qn < 2 ^ (w + m') := by
    rw [pow_add]
    calc z0 + 2 ^ w * qn < 2 ^ w + 2 ^ w * qn := by omega
      _ = 2 ^ w * (qn + 1) := by ring
      _ ≤ 2 ^ w * 2 ^ m' := Nat.mul_le_mul_left _ (by omega)
  have h1 : ((z0 : ℤ) + 2 ^ w * z1) % (2 ^ (w + m') : ℤ) = ((z0 + 2 ^ w * qn : ℕ) : ℤ) := by
    have e : (z0 : ℤ) + 2 ^ w * z1 = ((z0 + 2 ^ w * qn : ℕ) : ℤ) +
        2 ^ (w + m') * (z1 / 2 ^ m') := by
      conv_lhs => rw [hdecomp]
      push_cast; ring
    rw [e, Int.add_mul_emod_self_left]
    apply Int.emod_eq_of_lt (by positivity)
    exact_mod_cast hlt
  rw [h1, hq, Int.toNat_natCast, Int.toNat_natCast]
  exact DigitSums.D8Exhaustive.s_add_two_pow_mul w z0 qn hz0

/-! ## Part A.2: one block of width `w` -/

/-- One point's phase on the lowest `m` digits: `s_m(Y + c + κ) - s_m(n - Y - c - κ - β)`. -/
def pv (m n c κ β Y : ℕ) : ℤ :=
  (sQ m ((Y : ℤ) + c + κ) : ℤ) - sQ m ((n : ℤ) - Y - c - κ - β)

/-- Digits of the point on the block: `P₀ = (x + c₀ + κ) mod 2^w`. -/
def bP (w c0 κ x : ℕ) : ℕ := (x + c0 + κ) % 2 ^ w
/-- Outgoing carry. -/
def bK (w c0 κ x : ℕ) : ℕ := (x + c0 + κ) / 2 ^ w
/-- Outgoing borrow of `n - P` on the block. -/
def bB (w n0 c0 κ β x : ℕ) : ℕ := if n0 < bP w c0 κ x + β then 1 else 0
/-- Digits of `n - P` on the block. -/
def bR (w n0 c0 κ β x : ℕ) : ℕ := n0 + 2 ^ w * bB w n0 c0 κ β x - bP w c0 κ x - β
/-- The block phase of one point: `s(P₀) - s(R₀)`. -/
def bPh (w n0 c0 κ β x : ℕ) : ℤ := (s (bP w c0 κ x) : ℤ) - s (bR w n0 c0 κ β x)

theorem bR_spec {w n0 c0 κ β x : ℕ} (hn0 : n0 < 2 ^ w) (hβ : β ≤ 1) :
    bR w n0 c0 κ β x + bP w c0 κ x + β = n0 + 2 ^ w * bB w n0 c0 κ β x ∧
      bR w n0 c0 κ β x < 2 ^ w := by
  have hP : bP w c0 κ x < 2 ^ w := Nat.mod_lt _ (by positivity)
  unfold bR bB
  split_ifs with h <;> omega

theorem bK_le {w c0 κ x : ℕ} (hc0 : c0 < 2 ^ w) (hx : x < 2 ^ w) (hκ : κ ≤ 1) :
    bK w c0 κ x ≤ 1 := by
  unfold bK
  have hw : 0 < 2 ^ w := by positivity
  rw [Nat.div_le_iff_le_mul_add_pred hw]; omega

theorem bB_le (w n0 c0 κ β x : ℕ) : bB w n0 c0 κ β x ≤ 1 := by
  unfold bB; split_ifs <;> omega

/-- **The split of one point's phase** at a block of width `w`. -/
theorem pv_split (w m' n0 n1 c0 c1 κ β y0 Y1 : ℕ) (hn0 : n0 < 2 ^ w) (hβ : β ≤ 1) :
    pv (w + m') (n0 + 2 ^ w * n1) (c0 + 2 ^ w * c1) κ β (y0 + 2 ^ w * Y1) =
      bPh w n0 c0 κ β y0 + pv m' n1 c1 (bK w c0 κ y0) (bB w n0 c0 κ β y0) Y1 := by
  obtain ⟨hR, hRlt⟩ := bR_spec (c0 := c0) (κ := κ) (x := y0) hn0 hβ
  have hP : bP w c0 κ y0 < 2 ^ w := Nat.mod_lt _ (by positivity)
  have hT : bP w c0 κ y0 + 2 ^ w * bK w c0 κ y0 = y0 + c0 + κ := by
    unfold bP bK; exact Nat.mod_add_div _ _
  set P := bP w c0 κ y0
  set K := bK w c0 κ y0
  set Bo := bB w n0 c0 κ β y0
  set R := bR w n0 c0 κ β y0
  have e1 : ((y0 + 2 ^ w * Y1 : ℕ) : ℤ) + ((c0 + 2 ^ w * c1 : ℕ) : ℤ) + κ =
      (P : ℤ) + 2 ^ w * ((Y1 : ℤ) + c1 + K) := by
    have : ((P + 2 ^ w * K : ℕ) : ℤ) = ((y0 + c0 + κ : ℕ) : ℤ) := by rw [hT]
    push_cast at this ⊢; linear_combination (-1 : ℤ) * this
  have e2 : ((n0 + 2 ^ w * n1 : ℕ) : ℤ) - ((y0 + 2 ^ w * Y1 : ℕ) : ℤ) -
      ((c0 + 2 ^ w * c1 : ℕ) : ℤ) - κ - β =
      (R : ℤ) + 2 ^ w * ((n1 : ℤ) - Y1 - c1 - K - Bo) := by
    have h1 : ((R + P + β : ℕ) : ℤ) = ((n0 + 2 ^ w * Bo : ℕ) : ℤ) := by rw [hR]
    have h2 : ((P + 2 ^ w * K : ℕ) : ℤ) = ((y0 + c0 + κ : ℕ) : ℤ) := by rw [hT]
    push_cast at h1 h2 ⊢; linear_combination (-1 : ℤ) * h1 + h2
  unfold pv bPh
  rw [e1, e2, sQ_split w m' P hP, sQ_split w m' R hRlt]
  have e3 : (Y1 : ℤ) + c1 + K = ((Y1 : ℕ) : ℤ) + (c1 : ℕ) + (K : ℕ) := rfl
  push_cast
  ring

/-! ## Part A.3: the chain -/

variable {k : ℕ}

/-- The state: (carry, borrow) of each point. -/
abbrev St (k : ℕ) := Fin k → ℕ × ℕ

/-- The block of width `w` with the digits `n₀` of `n` and `c₀ ω` of the shifts on it, signs
`sg`, frequency `α`, and the carry caps `cap` (incoming carries and borrows are clamped to
`min · cap` and `min · 1`; on the states that occur this changes nothing). -/
noncomputable def mkBlk (α : ℝ) (sg : Fin k → ℤ) (cap : Fin k → ℕ) (w n0 : ℕ) (c0 : Fin k → ℕ) :
    Blk (St k) where
  B := 2 ^ w
  out := fun st x ω => (bK w (c0 ω) (min (st ω).1 (cap ω)) x,
    bB w n0 (c0 ω) (min (st ω).1 (cap ω)) (min (st ω).2 1) x)
  φ := fun st x => α * ∑ ω, (sg ω : ℝ) *
    (bPh w n0 (c0 ω) (min (st ω).1 (cap ω)) (min (st ω).2 1) x : ℝ)

/-- The blocks of widths `ws` for `n` and shifts `c`. -/
noncomputable def blocks (α : ℝ) (sg : Fin k → ℤ) (cap : Fin k → ℕ) :
    List ℕ → ℕ → (Fin k → ℕ) → List (Blk (St k))
  | [], _, _ => []
  | w :: ws, n, c => mkBlk α sg cap w (n % 2 ^ w) (fun ω => c ω % 2 ^ w) ::
      blocks α sg cap ws (n / 2 ^ w) (fun ω => c ω / 2 ^ w)

/-- `Σ_{Y < a b} f(Y) = Σ_{y₀ < a} Σ_{Y₁ < b} f(y₀ + a Y₁)`. -/
theorem sum_range_mul_split {M : Type} [AddCommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∑ Y ∈ range (a * b), f Y = ∑ y0 ∈ range a, ∑ Y1 ∈ range b, f (y0 + a * Y1) := by
  rw [sum_comm]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ, ← ih, show a * (b + 1) = a * b + a by ring, sum_range_add]
    refine congrArg _ (sum_congr rfl (fun y _ => by rw [add_comm]))

theorem pv_zero (n c κ β Y : ℕ) : pv 0 n c κ β Y = 0 := by
  unfold pv sQ; simp

/-- **The average equals the chain.** For widths `ws` with `Σ ws = λ`, every `n`, shifts `c`,
and a state `st` with carries `≤ cap` and borrows `≤ 1`, where `cap ω ≤ 1` and `cap ω = 0` only
for points with `c ω = 0`:
`2^{-λ} Σ_{Y<2^λ} e(α Σ_ω σ_ω [s_λ(Y + c_ω + κ_ω) - s_λ(n - Y - c_ω - κ_ω - β_ω)])
  = chain (blocks ws n c) 1 st`. -/
theorem avg_eq_chain (α : ℝ) (sg : Fin k → ℤ) (cap : Fin k → ℕ) (hcap : ∀ ω, cap ω ≤ 1) :
    ∀ (ws : List ℕ) (n : ℕ) (c : Fin k → ℕ) (st : St k),
      (∀ ω, cap ω = 0 → c ω = 0) → (∀ ω, (st ω).1 ≤ cap ω ∧ (st ω).2 ≤ 1) →
      ((1 / (2 ^ ws.sum : ℕ) : ℝ) : ℂ) * ∑ Y ∈ range (2 ^ ws.sum),
        eC (α * ∑ ω, (sg ω : ℝ) * (pv ws.sum n (c ω) (st ω).1 (st ω).2 Y : ℝ)) =
      chain (blocks α sg cap ws n c) (fun _ => 1) st
  | [], n, c, st, _, _ => by
    simp [blocks, chain, pv_zero, eC_zero]
  | w :: ws, n, c, st, hc, hst => by
    have hw : 0 < 2 ^ w := by positivity
    have hsum : (w :: ws).sum = w + ws.sum := rfl
    rw [hsum]
    simp only [blocks, chain, mkBlk]
    rw [pow_add, sum_range_mul_split (M := ℂ)]
    -- rewrite each summand with the split
    have hsplit : ∀ y0 ∈ range (2 ^ w), ∀ Y1 ∈ range (2 ^ ws.sum),
        eC (α * ∑ ω, (sg ω : ℝ) * (pv (w + ws.sum) n (c ω) (st ω).1 (st ω).2
          (y0 + 2 ^ w * Y1) : ℝ)) =
        eC (α * ∑ ω, (sg ω : ℝ) * (bPh w (n % 2 ^ w) (c ω % 2 ^ w)
            (min (st ω).1 (cap ω)) (min (st ω).2 1) y0 : ℝ)) *
        eC (α * ∑ ω, (sg ω : ℝ) * (pv ws.sum (n / 2 ^ w) (c ω / 2 ^ w)
          (bK w (c ω % 2 ^ w) (min (st ω).1 (cap ω)) y0)
          (bB w (n % 2 ^ w) (c ω % 2 ^ w) (min (st ω).1 (cap ω)) (min (st ω).2 1) y0) Y1 : ℝ)) := by
      intro y0 hy0 Y1 _
      rw [← eC_add]
      congr 1
      rw [← mul_add, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl (fun ω _ => ?_)
      have hm1 : min (st ω).1 (cap ω) = (st ω).1 := min_eq_left (hst ω).1
      have hm2 : min (st ω).2 1 = (st ω).2 := min_eq_left (hst ω).2
      rw [hm1, hm2]
      have h := pv_split w ws.sum (n % 2 ^ w) (n / 2 ^ w) (c ω % 2 ^ w) (c ω / 2 ^ w)
        (st ω).1 (st ω).2 y0 Y1 (Nat.mod_lt _ hw) (hst ω).2
      rw [Nat.mod_add_div, Nat.mod_add_div] at h
      rw [h]; push_cast; ring
    rw [sum_congr rfl (fun y0 hy0 => sum_congr rfl (hsplit y0 hy0))]
    have key : ∀ y0 ∈ range (2 ^ w), ∑ Y1 ∈ range (2 ^ ws.sum),
        eC (α * ∑ ω, (sg ω : ℝ) * (bPh w (n % 2 ^ w) (c ω % 2 ^ w)
            (min (st ω).1 (cap ω)) (min (st ω).2 1) y0 : ℝ)) *
        eC (α * ∑ ω, (sg ω : ℝ) * (pv ws.sum (n / 2 ^ w) (c ω / 2 ^ w)
          (bK w (c ω % 2 ^ w) (min (st ω).1 (cap ω)) y0)
          (bB w (n % 2 ^ w) (c ω % 2 ^ w) (min (st ω).1 (cap ω)) (min (st ω).2 1) y0) Y1 : ℝ)) =
        eC (α * ∑ ω, (sg ω : ℝ) * (bPh w (n % 2 ^ w) (c ω % 2 ^ w)
            (min (st ω).1 (cap ω)) (min (st ω).2 1) y0 : ℝ)) *
        (((2 ^ ws.sum : ℕ) : ℂ) * chain (blocks α sg cap ws (n / 2 ^ w) (fun ω => c ω / 2 ^ w))
          (fun _ => 1) (fun ω => (bK w (c ω % 2 ^ w) (min (st ω).1 (cap ω)) y0,
            bB w (n % 2 ^ w) (c ω % 2 ^ w) (min (st ω).1 (cap ω)) (min (st ω).2 1) y0))) := by
      intro y0 hy0
      have ih := avg_eq_chain α sg cap hcap ws (n / 2 ^ w) (fun ω => c ω / 2 ^ w)
        (fun ω => (bK w (c ω % 2 ^ w) (min (st ω).1 (cap ω)) y0,
          bB w (n % 2 ^ w) (c ω % 2 ^ w) (min (st ω).1 (cap ω)) (min (st ω).2 1) y0))
        (fun ω h0 => by simp [hc ω h0])
        (fun ω => by
          refine ⟨?_, bB_le _ _ _ _ _ _⟩
          rcases Nat.eq_zero_or_pos (cap ω) with h0 | h0
          · have hc0 := hc ω h0
            have hs0 : (st ω).1 = 0 := by have := (hst ω).1; omega
            simp only [h0, hc0, Nat.zero_mod, hs0, min_self, bK, add_zero]
            rw [Nat.div_eq_of_lt (mem_range.1 hy0)]
          · have := bK_le (κ := min (st ω).1 (cap ω)) (Nat.mod_lt (c ω) hw) (mem_range.1 hy0)
              (le_trans (min_le_right _ _) (hcap ω))
            simp only
            omega)
      rw [← mul_sum, ← ih]
      have hp2 : ((2 ^ ws.sum : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
      congr 1
      push_cast
      field_simp
    rw [sum_congr rfl key, mul_sum, mul_sum]
    refine sum_congr rfl (fun y0 _ => ?_)
    have hp : ((2 ^ w : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
    have hp2 : ((2 ^ ws.sum : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
    push_cast
    field_simp

/-! ## Part B: blocks of a tiling -/

theorem blocks_append (α : ℝ) (sg : Fin k → ℤ) (cap : Fin k → ℕ) :
    ∀ (ws1 ws2 : List ℕ) (n : ℕ) (c : Fin k → ℕ),
      blocks α sg cap (ws1 ++ ws2) n c = blocks α sg cap ws1 n c ++
        blocks α sg cap ws2 (n / 2 ^ ws1.sum) (fun ω => c ω / 2 ^ ws1.sum)
  | [], ws2, n, c => by simp [blocks]
  | w :: ws, ws2, n, c => by
    simp only [List.cons_append, blocks, List.sum_cons]
    rw [blocks_append α sg cap ws ws2]
    simp only [Nat.div_div_eq_div_mul, ← pow_add]

theorem blocks_replicate (α : ℝ) (sg : Fin k → ℤ) (cap : Fin k → ℕ) :
    ∀ (M n : ℕ) (c : Fin k → ℕ),
      blocks α sg cap (List.replicate M 8) n c = (List.range M).map (fun i =>
        mkBlk α sg cap 8 (n / 2 ^ (8 * i) % 2 ^ 8) (fun ω => c ω / 2 ^ (8 * i) % 2 ^ 8))
  | 0, n, c => by simp [blocks]
  | M + 1, n, c => by
    rw [List.replicate_succ, blocks, blocks_replicate α sg cap M, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, mul_zero, pow_zero, Nat.div_one]
    congr 1
    apply List.map_congr_left
    intro i _
    have e : 2 ^ 8 * 2 ^ (8 * i) = 2 ^ (8 * Nat.succ i) := by
      rw [← pow_add]; congr 1; omega
    simp only [Function.comp, Nat.div_div_eq_div_mul, e]

/-! ## Part C: an isolated `n`-good window is an `IsWindow` block (type II) -/

/-- Signs of type II: `σ = (1, -1, -1, 1)`. -/
def sgII : Fin 4 → ℤ := ![1, -1, -1, 1]
/-- Carry caps of type II: the point `Y` itself never carries. -/
def capII : Fin 4 → ℕ := ![0, 1, 1, 1]

open DigitSums.D8Exhaustive

theorem bK_eq {c0 κ A c x : ℕ} (h : c0 + κ = A + c) : bK 8 c0 κ x = outC A c x := by
  unfold bK outC; rw [show x + c0 + κ = x + A + c by omega]; norm_num

theorem bP_eq {c0 κ A c x : ℕ} (h : c0 + κ = A + c) : bP 8 c0 κ x = winP A c x := by
  unfold bP winP; rw [show x + c0 + κ = x + A + c by omega]; norm_num

theorem bB_eq {nI c0 κ β A c x : ℕ} (h : c0 + κ = A + c) :
    bB 8 nI c0 κ β x = outB nI β (winP A c x) := by
  unfold bB outB; rw [bP_eq h]

theorem bPh_eq {nI c0 κ β A c x : ℕ} (hn : nI < 256) (hβ : β ≤ 1) (h : c0 + κ = A + c) :
    bPh 8 nI c0 κ β x = ph nI A c β x := by
  have hR := (bR_spec (c0 := c0) (κ := κ) (x := x) (show nI < 2 ^ 8 by norm_num; exact hn) hβ).2
  have hP : bP 8 c0 κ x < 2 ^ 8 := Nat.mod_lt _ (by positivity)
  unfold bPh ph
  rw [s8_eq, s8_eq]
  have e1 : winP A c x = bP 8 c0 κ x := (bP_eq h).symm
  have e2 : winN nI β (bP 8 c0 κ x) = bR 8 nI c0 κ β x := by
    unfold winN bR
    rw [show outB nI β (bP 8 c0 κ x) = bB 8 nI c0 κ β x by rw [bB_eq h, e1]]; norm_num
  rw [e1, e2, Nat.mod_eq_of_lt (by simpa using hP), Nat.mod_eq_of_lt (by simpa using hR)]

theorem window_isWindow (α : ℝ) (nI k3 : ℕ) (hn : nI < 256) (hk3 : k3 ≤ 2)
    (hgood : ¬ LowSixConst nI) :
    IsWindow α True (mkBlk α sgII capII 8 nI ![0, 8, 8, 16 + k3]) := by
  have h := isWindow_typeII α nI hn (mkBlk α sgII capII 8 nI ![0, 8, 8, 16 + k3])
    (by simp [mkBlk])
    (fun s => min (s 1).1 1) (fun s => min (s 2).1 1) (fun s => k3 + min (s 3).1 1)
    (fun s => min (s 0).2 1) (fun s => min (s 1).2 1) (fun s => min (s 2).2 1)
    (fun s => min (s 3).2 1)
    (fun s => ⟨min_le_right _ _, min_le_right _ _, by have := min_le_right (s 3).1 1; omega,
      min_le_right _ _, min_le_right _ _, min_le_right _ _, min_le_right _ _⟩)
    (fun s x1 x2 hx => by
      simp only [stII, st, List.cons.injEq, Prod.mk.injEq, and_true] at hx
      obtain ⟨⟨h01, h02⟩, ⟨h11, h12⟩, ⟨h21, h22⟩, ⟨h31, h32⟩⟩ := hx
      funext ω
      fin_cases ω
      · simp only [mkBlk, capII, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [bK_eq (A := 0) (c := 0) (by simp), bK_eq (A := 0) (c := 0) (by simp),
          bB_eq (A := 0) (c := 0) (by simp), bB_eq (A := 0) (c := 0) (by simp), h01, h02]
      · simp only [mkBlk, capII, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [bK_eq (A := 8) (c := min (s 1).1 1) (by ring), bK_eq (A := 8) (c := min (s 1).1 1) (by ring),
          bB_eq (A := 8) (c := min (s 1).1 1) (by ring), bB_eq (A := 8) (c := min (s 1).1 1) (by ring),
          h11, h12]
      · simp only [mkBlk, capII, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
        rw [bK_eq (A := 8) (c := min (s 2).1 1) (by ring), bK_eq (A := 8) (c := min (s 2).1 1) (by ring),
          bB_eq (A := 8) (c := min (s 2).1 1) (by ring), bB_eq (A := 8) (c := min (s 2).1 1) (by ring),
          h21, h22]
      · simp only [mkBlk, capII, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
        rw [bK_eq (A := 16) (c := k3 + min (s 3).1 1) (by ring),
          bK_eq (A := 16) (c := k3 + min (s 3).1 1) (by ring),
          bB_eq (A := 16) (c := k3 + min (s 3).1 1) (by ring),
          bB_eq (A := 16) (c := k3 + min (s 3).1 1) (by ring), h31, h32])
    (fun _ => 0)
    (fun s x => by
      simp only [mkBlk, Fin.sum_univ_four, sgII, capII, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, phII, add_zero]
      rw [bPh_eq (A := 0) (c := 0) hn (min_le_right _ _) (by simp),
        bPh_eq (A := 8) (c := min (s 1).1 1) hn (min_le_right _ _) (by ring),
        bPh_eq (A := 8) (c := min (s 2).1 1) hn (min_le_right _ _) (by ring),
        bPh_eq (A := 16) (c := k3 + min (s 3).1 1) hn (min_le_right _ _) (by ring)]
      push_cast; ring)
  rwa [eq_true hgood] at h

/-! ## Part D: Lemma `lem:wg15-W`, type II, one configuration -/

/-- Window digits of `h₁ + h₂ + e` on an isolated window: `16 + k₃` with `k₃ ≤ 2`. -/
theorem winDig_sum3 {j h1 h2 e : ℕ} (h1d : winDig j h1 = 8) (h2d : winDig j h2 = 8)
    (he : e < 2 ^ j) :
    winDig j (h1 + h2 + e) = 16 + (h1 % 2 ^ j + h2 % 2 ^ j + e) / 2 ^ j ∧
      (h1 % 2 ^ j + h2 % 2 ^ j + e) / 2 ^ j ≤ 2 := by
  set q := 2 ^ j with hq
  have hq0 : 0 < q := by positivity
  have t1 := three_parts q h1
  have t2 := three_parts q h2
  unfold winDig at h1d h2d ⊢
  rw [← hq] at h1d h2d ⊢
  rw [h1d] at t1; rw [h2d] at t2
  set T := h1 % q + h2 % q + e
  have hT : T < 3 * q := by
    have := Nat.mod_lt h1 hq0; have := Nat.mod_lt h2 hq0; omega
  have hk : T / q ≤ 2 := by
    have : T / q < 3 := by rw [Nat.div_lt_iff_lt_mul hq0]; omega
    omega
  have hsum : h1 + h2 + e = T + q * (16 + 256 * (h1 / (q * 256) + h2 / (q * 256))) := by
    simp only [T]; nlinarith [t1, t2]
  rw [hsum, Nat.add_mul_div_left _ _ hq0]
  refine ⟨?_, hk⟩
  generalize T / q = t at hk ⊢
  omega

open Classical in
/-- **Lemma `lem:wg15-W` (transfer bound), type II, one configuration.** Paper: "For a type II
configuration `(Y, Y+h₁, Y+h₂, Y+h₁+h₂+e)`, `Y` uniform on `ℤ/2^λ`, and disjoint isolated
windows `W_i ⊂ [0, λ)`, `|E_Y Π_ε 𝒞^{|ε|} G_λ(Y + ε·h)| ≤ Π_i (1 - κ_i)`, with `κ_i ≥ 2^{-8}` on
`n`-good windows when `|δ| ≤ 0.04`." Here the windows are those of the tiling
`[a+o+8i, a+o+8i+8)`, `i < M`, inside `[0, λ)`; a window is isolated when the digits of `h₁` and
of `h₂` on it are `00001000` and `e < 2^a`; `n`-good means the lowest six digits of `n` on it
are not all equal. The product is `e(α Σ_ω σ_ω [s_λ(Y + c_ω) - s_λ(n - Y - c_ω)])` with
`c = (0, h₁, h₂, h₁+h₂+e)`, `σ = (1, -1, -1, 1)` (`G_λ` with `λ ≤ L`). Fully proved: the
identification with the transfer chain (`avg_eq_chain`), the window blocks (`window_isWindow`,
from the exhaustive Lemma P), and the column-norm bound `lem_wgW`. -/
theorem lemma_wg15_W_II (α : ℝ) (hα : dn (α - 1 / 2) ≤ 0.04) (lam n h1 h2 e a o M : ℕ)
    (hM : a + o + 8 * M ≤ lam) (he : e < 2 ^ a) :
    ‖((1 / (2 ^ lam : ℕ) : ℝ) : ℂ) * ∑ Y ∈ range (2 ^ lam),
        eC (α * ∑ ω, (sgII ω : ℝ) * (pv lam n (![0, h1, h2, h1 + h2 + e] ω) 0 0 Y : ℝ))‖ ≤
      (1 - 2 ^ (-8 : ℤ)) ^ ((range M).filter (fun i => winDig (a + o + 8 * i) h1 = 8 ∧
        winDig (a + o + 8 * i) h2 = 8 ∧ ¬ LowSixConst (winDig (a + o + 8 * i) n))).card := by
  set c : Fin 4 → ℕ := ![0, h1, h2, h1 + h2 + e]
  set ws : List ℕ := (a + o) :: (List.replicate M 8 ++ [lam - (a + o) - 8 * M])
  have hsum : ws.sum = lam := by
    simp only [ws, List.sum_cons, List.sum_append, List.sum_replicate, 
      List.sum_nil, smul_eq_mul]
    omega
  have hcap : ∀ ω, capII ω ≤ 1 := by intro ω; fin_cases ω <;> simp [capII]
  have hc : ∀ ω, capII ω = 0 → c ω = 0 := by
    intro ω h; fin_cases ω <;> simp_all [capII, c]
  have hchain := avg_eq_chain α sgII capII hcap ws n c (fun _ => (0, 0)) hc
    (fun ω => ⟨Nat.zero_le _, Nat.zero_le _⟩)
  simp only at hchain
  rw [← hsum, hchain]
  -- the bound of Lemma wgW
  set bs := blocks α sgII capII ws n c
  have hW := (lem_wgW α bs (fun _ => 1) (fun _ => by simp) (fun b => IsWindow α True b)
    (fun _ => True) (fun b _ h => h) (fun _ => (0, 0))).2.2 hα
  refine le_trans hW ?_
  apply pow_le_pow_of_le_one (by rw [zpow_neg]; norm_num) (by rw [zpow_neg]; norm_num)
  -- counting the isolated n-good windows among the blocks
  have hbs : bs = mkBlk α sgII capII (a + o) (n % 2 ^ (a + o)) (fun ω => c ω % 2 ^ (a + o)) ::
      ((List.range M).map (fun i => mkBlk α sgII capII 8 (n / 2 ^ (a + o) / 2 ^ (8 * i) % 2 ^ 8)
        (fun ω => c ω / 2 ^ (a + o) / 2 ^ (8 * i) % 2 ^ 8)) ++
       blocks α sgII capII [lam - (a + o) - 8 * M] (n / 2 ^ (a + o) / 2 ^ (List.replicate M 8).sum)
        (fun ω => c ω / 2 ^ (a + o) / 2 ^ (List.replicate M 8).sum)) := by
    simp only [bs, ws]
    rw [blocks, blocks_append, blocks_replicate]
  rw [hbs, List.filter_cons, List.filter_append]
  have hmid : ((range M).filter (fun i => winDig (a + o + 8 * i) h1 = 8 ∧
        winDig (a + o + 8 * i) h2 = 8 ∧ ¬ LowSixConst (winDig (a + o + 8 * i) n))).card ≤
      (((List.range M).map (fun i => mkBlk α sgII capII 8 (n / 2 ^ (a + o) / 2 ^ (8 * i) % 2 ^ 8)
        (fun ω => c ω / 2 ^ (a + o) / 2 ^ (8 * i) % 2 ^ 8))).filter
        (fun b => decide (IsWindow α True b ∧ True))).length := by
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
    simp only [Function.comp, decide_eq_true_eq, and_true]
    set j := a + o + 8 * i
    have hdiv : ∀ z, z / 2 ^ (a + o) / 2 ^ (8 * i) % 2 ^ 8 = winDig j z := by
      intro z; unfold winDig
      rw [Nat.div_div_eq_div_mul, ← pow_add]; norm_num; rfl
    have hej : e < 2 ^ j := lt_of_lt_of_le he (Nat.pow_le_pow_right (by norm_num) (by omega))
    obtain ⟨h3, hk3⟩ := winDig_sum3 hd1 hd2 hej
    have hvec : (fun ω => c ω / 2 ^ (a + o) / 2 ^ (8 * i) % 2 ^ 8) =
        ![0, 8, 8, 16 + (h1 % 2 ^ j + h2 % 2 ^ j + e) / 2 ^ j] := by
      funext ω
      rw [hdiv]
      fin_cases ω
      · simp [c, winDig]
      · simp [c, hd1]
      · simp [c, hd2]
      · simp [c, h3]
    rw [hvec, hdiv]
    exact window_isWindow α _ _ (Nat.mod_lt _ (by norm_num)) hk3 hg
  split_ifs
  · simp only [List.length_cons, List.length_append]; omega
  · simp only [List.length_append]; omega

/-! ## Part E: Lemma `lem:wg15-W` averaged as in Lemma `lem:wgAv`(b) -/

/-- The type II average `D = E_Y Π_ε 𝒞^{|ε|} G_λ(Y + ε·h)` for `h = (h₁, h₂)` and `e`. -/
noncomputable def DII (α : ℝ) (lam n h1 h2 e : ℕ) : ℂ :=
  ((1 / (2 ^ lam : ℕ) : ℝ) : ℂ) * ∑ Y ∈ range (2 ^ lam),
    eC (α * ∑ ω, (sgII ω : ℝ) * (pv lam n (![0, h1, h2, h1 + h2 + e] ω) 0 0 Y : ℝ))

/-- `δ_i = 2^{-8}` on `n`-good windows of the tiling, `0` otherwise. -/
noncomputable def dgood (n a o : ℕ) (i : ℕ) : ℝ :=
  if ¬ LowSixConst (winDig (a + o + 8 * i) n) then 2 ^ (-8 : ℤ) else 0

open Classical in
/-- The pointwise bound in product form: `|D| ≤ Π_{i<M} (1 - δ_i 1_i)`, `1_i` the indicator that
the digits of `h₁` and of `h₂` on window `i` are `00001000`. -/
theorem DII_le_prod (α : ℝ) (hα : dn (α - 1 / 2) ≤ 0.04) (lam n h1 h2 e a o M : ℕ)
    (hM : a + o + 8 * M ≤ lam) (he : e < 2 ^ a) :
    ‖DII α lam n h1 h2 e‖ ≤ ∏ i ∈ range M, (1 - dgood n a o i *
      if winDig (a + o + 8 * i) h1 = 8 ∧ winDig (a + o + 8 * i) h2 = 8 then 1 else 0) := by
  refine le_trans (lemma_wg15_W_II α hα lam n h1 h2 e a o M hM he) (le_of_eq ?_)
  rw [← prod_const, prod_filter]
  refine prod_congr rfl (fun i _ => ?_)
  unfold dgood
  by_cases h1d : winDig (a + o + 8 * i) h1 = 8 <;> by_cases h2d : winDig (a + o + 8 * i) h2 = 8 <;>
    by_cases hg : LowSixConst (winDig (a + o + 8 * i) n) <;> simp [h1d, h2d, hg]

/-- **Lemma `lem:wg15-W` averaged as in Lemma `lem:wgAv`(b)** (Step 6 of the proof of
Proposition `prop:wg15-W`): if the digits of `h₁` on `[a, a+ρ)` are `τ(v)` for `v` uniform on
`[1, 2^ρ)` with `τ` at most `2`-to-`1`, and those of `h₂` run uniformly over `[0, 2^ρ)`, with
`e < 2^a`, then for the tiling of `[a, a+ρ)` with offset `o` (`o + 8M ≤ ρ`)
`E_v E_r |D| ≤ 4 Π_{i<M} (1 - 2^{-16} δ_i)`, `δ_i = 2^{-8}` on `n`-good windows.
Fully proved, from `lemma_wg15_W_II` and `D8TheoremNII.avg_blocks_bound_II_twoToOne`. -/
theorem lemma_wg15_W_avg (α : ℝ) (hα : dn (α - 1 / 2) ≤ 0.04) (lam n a o M ρ : ℕ) (hρ : 1 ≤ ρ)
    (hM : o + 8 * M ≤ ρ) (hlam : a + ρ ≤ lam) (τ : ℕ → ℕ)
    (hτ : ∀ v ∈ Ico 1 (2 ^ ρ), τ v < 2 ^ ρ)
    (h2 : ∀ x ∈ range (2 ^ ρ), ((Ico 1 (2 ^ ρ)).filter (fun v => τ v = x)).card ≤ 2)
    (H1 H2 : ℕ → ℕ) (E : ℕ → ℕ → ℕ) (hH1 : ∀ v ∈ Ico 1 (2 ^ ρ), H1 v / 2 ^ a % 2 ^ ρ = τ v)
    (hH2 : ∀ r < 2 ^ ρ, H2 r / 2 ^ a % 2 ^ ρ = r) (hE : ∀ v r, E v r < 2 ^ a) :
    (∑ v ∈ Ico 1 (2 ^ ρ), ∑ r ∈ range (2 ^ ρ), ‖DII α lam n (H1 v) (H2 r) (E v r)‖) /
        (((2 ^ ρ - 1 : ℕ) : ℝ) * 2 ^ ρ) ≤
      4 * ∏ i : Fin M, (1 - 2 ^ (-16 : ℤ) * dgood n a o i) := by
  classical
  set F : ℕ → ℕ → ℝ := fun r1 r2 => ∏ i : Fin M, (1 - dgood n a o i *
    if D8Analytic4.blk o r1 i = 8 ∧ D8Analytic4.blk o r2 i = 8 then 1 else 0)
  have hd : ∀ i, 0 ≤ dgood n a o i ∧ dgood n a o i ≤ 1 := by
    intro i; unfold dgood; split_ifs <;> constructor <;> norm_num [zpow_neg]
  have hF0 : ∀ r1 r2, 0 ≤ F r1 r2 := by
    intro r1 r2
    apply prod_nonneg; intro i _
    have := hd i
    split_ifs <;> nlinarith
  have hmain := D8TheoremNII.avg_blocks_bound_II_twoToOne ρ o M hρ hM (fun i => dgood n a o i) F τ
    hτ h2 hF0 (fun _ _ _ _ => le_rfl)
  refine le_trans ?_ hmain
  have hden : (0 : ℝ) < ((2 ^ ρ - 1 : ℕ) : ℝ) * 2 ^ ρ := by
    have : 1 ≤ 2 ^ ρ - 1 := by
      have : 2 ≤ 2 ^ ρ := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ ρ := Nat.pow_le_pow_right (by norm_num) hρ
      omega
    have : (1 : ℝ) ≤ ((2 ^ ρ - 1 : ℕ) : ℝ) := by exact_mod_cast this
    positivity
  apply div_le_div_of_nonneg_right _ hden.le
  apply sum_le_sum; intro v hv; apply sum_le_sum; intro r hr
  have hMl : a + o + 8 * M ≤ lam := by omega
  refine le_trans (DII_le_prod α hα lam n (H1 v) (H2 r) (E v r) a o M hMl (hE v r)) (le_of_eq ?_)
  simp only [F]
  rw [Fin.prod_univ_eq_prod_range (fun i => 1 - dgood n a o i *
    if D8Analytic4.blk o (τ v) i = 8 ∧ D8Analytic4.blk o r i = 8 then 1 else 0)]
  refine prod_congr rfl (fun i hi => ?_)
  have hi' : o + 8 * i + 8 ≤ ρ := by have := mem_range.1 hi; omega
  have e1 : winDig (a + o + 8 * i) (H1 v) = D8Analytic4.blk o (τ v) i := by
    unfold winDig; rw [D8TheoremNII.blk_window (H1 v) a ρ o i hi', hH1 v hv]
  have e2 : winDig (a + o + 8 * i) (H2 r) = D8Analytic4.blk o r i := by
    unfold winDig; rw [D8TheoremNII.blk_window (H2 r) a ρ o i hi', hH2 r (mem_range.1 hr)]
  rw [e1, e2]

end DigitSums.D8Windows3

#print axioms DigitSums.D8Windows3.lemma_wg15_W_avg

#print axioms DigitSums.D8Windows3.window_isWindow
#print axioms DigitSums.D8Windows3.lemma_wg15_W_II

#print axioms DigitSums.D8Windows3.sQ_split
#print axioms DigitSums.D8Windows3.pv_split
#print axioms DigitSums.D8Windows3.avg_eq_chain
