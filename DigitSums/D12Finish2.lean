import Mathlib
import DigitSums.D12Finish

/-!
# D12: finishing pieces, second batch (work package W7d-2)

Paper: `papers/D12-block-functions/block_functions.tex`.

Imports `DigitSums.D12Finish` (not edited), hence `DigitSums.D12Blocks` and
`DigitSums.D12Criterion`.

* Part 1 (§8, Lemma `lem:coupled_block`, the finite block step): the statement `BlockStep k`
  for every `k`, with the paper's `r_k`, `h*`, `L`, `B_k`; `block_step_one` proves it for
  `k = 1` (`B_1 = 10`) by a kernel `decide` over all `N_I < 2^{10}` and all admissible incoming
  carries/borrows, the witnesses `Y_1, Y_2` being searched among the paper's candidates
  `Y(t) = Y_lo + 2^L t`, `t ∈ T_0`. The popcount used in the computation is proved equal to `s_2`.
  `k ≥ 2` is NOT proved.
* Part 2 (Proposition `prop:bad`): `bad_c_proportion`, `bad_d_proportion`, `bad_e_proportion`
  take the explicit counts `prop_bad_c/d/e` (D12Blocks) to the stated powers of `X`, under the
  facts stated at the start of the paper's proof (hypotheses). Parts (a) and (b) are NOT done.
* Part 3 (Theorem `thm:criterion`): `periodic_expand` (finite Fourier expansion of a periodic
  sequence), `noCorr_of_not_criterion`, and `criterion_iff`: `e(αΦ_r)` does not correlate with
  periodic sequences (Definition `def:hyp`) iff (eq:criterion) has no solution.
-/

namespace DigitSums
namespace D12Finish2

open Finset D12 D12Finish D12Crit

/-! ## Part 1: Lemma `lem:coupled_block` -/

section BlockStep

/-- `|ω| = ω_1 + ⋯ + ω_k` for `ω ∈ {0,1}^k`. -/
def absOm {k : ℕ} (ω : Fin k → Bool) : ℕ := (univ.filter (fun i => ω i = true)).card

/-- `r_k = ⌈log_2(k+2)⌉`. -/
def rk (k : ℕ) : ℕ := Nat.clog 2 (k + 2)
/-- `h* = 2^{r_k}`. -/
def hstar (k : ℕ) : ℕ := 2 ^ rk k
/-- `L = ⌈log_2(2kh* + 2k + 3)⌉`. -/
def Lk (k : ℕ) : ℕ := Nat.clog 2 (2 * k * hstar k + 2 * k + 3)
/-- `B_k = L + 6`. -/
def Bk (k : ℕ) : ℕ := Lk k + 6

/-- `u_ω(Y) = Y + |ω|h* + c_ω`. -/
def uOm (k : ℕ) (c : (Fin k → Bool) → ℕ) (Y : ℕ) (ω : Fin k → Bool) : ℤ :=
  (Y : ℤ) + absOm ω * hstar k + c ω

/-- `n_ω(Y) = N_I - Y - |ω|h* - d_ω` (an integer, possibly negative). -/
def nOm (k NI : ℕ) (d : (Fin k → Bool) → ℕ) (Y : ℕ) (ω : Fin k → Bool) : ℤ :=
  (NI : ℤ) - Y - absOm ω * hstar k - d ω

/-- `Ψ(Y) = Σ_ω (-1)^{|ω|} (s(u_ω(Y) mod 2^B) - s(n_ω(Y) mod 2^B))`. -/
def Psi (k NI : ℕ) (c d : (Fin k → Bool) → ℕ) (Y : ℕ) : ℤ :=
  ∑ ω : Fin k → Bool, (-1 : ℤ) ^ absOm ω *
    (s2 ((uOm k c Y ω) % (2 ^ Bk k : ℤ)).toNat - s2 ((nOm k NI d Y ω) % (2 ^ Bk k : ℤ)).toNat)

/-- **Lemma `lem:coupled_block`** (D12 §8, label `lem:coupled_block`) for a given `k`: for every
`N_I ∈ [0, 2^B)` and integers `0 ≤ c_ω ≤ |ω|`, `0 ≤ d_ω ≤ |ω| + 1`, there are `Y_1 ≠ Y_2` in
`[0, 2^B)` with the same outgoing carries `⌊u_ω/2^B⌋` and borrows `⌊n_ω/2^B⌋` for every `ω`,
and `|Ψ(Y_2) - Ψ(Y_1)| ∈ {1, 2}`. -/
def BlockStep (k : ℕ) : Prop :=
  ∀ NI : ℕ, NI < 2 ^ Bk k → ∀ c d : (Fin k → Bool) → ℕ,
    (∀ ω, c ω ≤ absOm ω) → (∀ ω, d ω ≤ absOm ω + 1) →
    ∃ Y₁ Y₂ : ℕ, Y₁ < 2 ^ Bk k ∧ Y₂ < 2 ^ Bk k ∧ Y₁ ≠ Y₂ ∧
      (∀ ω, uOm k c Y₁ ω / (2 ^ Bk k : ℤ) = uOm k c Y₂ ω / (2 ^ Bk k : ℤ)) ∧
      (∀ ω, nOm k NI d Y₁ ω / (2 ^ Bk k : ℤ) = nOm k NI d Y₂ ω / (2 ^ Bk k : ℤ)) ∧
      ((Psi k NI c d Y₂ - Psi k NI c d Y₁).natAbs = 1 ∨
        (Psi k NI c d Y₂ - Psi k NI c d Y₁).natAbs = 2)

theorem hstar_one : hstar 1 = 4 := by decide
theorem Bk_one : Bk 1 = 10 := by decide
theorem hstar_two : hstar 2 = 4 := by decide
theorem Bk_two : Bk 2 = 11 := by decide

/-! ### The computation for `k = 1` -/

/-- Popcount with fuel: `pc f n = Σ_{i<f} ε_i(n)` (binary). -/
def pc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => n % 2 + pc f (n / 2)

theorem pc_eq_sum (f : ℕ) : ∀ n, pc f n = ∑ i ∈ range f, dig 2 n i := by
  induction f with
  | zero => intro n; rfl
  | succ f ih =>
    intro n
    rw [pc, ih, sum_range_succ']
    simp only [dig_succ, dig_zero]
    ring

/-- The popcount is the binary digit sum `s_2` on `[0, 2^f)`. -/
theorem pc_eq_s2 (f n : ℕ) (hn : n < 2 ^ f) : (pc f n : ℤ) = s2 n := by
  rw [s2, Phi_eq_sum_range _ (by simp) le_rfl hn, pc_eq_sum]
  push_cast
  rfl

/-- `Ψ` for `k = 1` in natural-number form (`n_ω` is shifted by `3·2^{10}`). -/
def PsiN (NI c0 c1 d0 d1 Y : ℕ) : ℤ :=
  ((pc 10 ((Y + c0) % 1024) : ℤ) - pc 10 ((NI + 3072 - (Y + d0)) % 1024)) -
  ((pc 10 ((Y + 4 + c1) % 1024) : ℤ) - pc 10 ((NI + 3072 - (Y + 4 + d1)) % 1024))

/-- The conclusion of the lemma for `k = 1`, in natural-number form. -/
def okP (NI c0 c1 d0 d1 Y1 Y2 : ℕ) : Prop :=
  Y1 < 1024 ∧ Y2 < 1024 ∧ Y1 ≠ Y2 ∧
  (Y1 + c0) / 1024 = (Y2 + c0) / 1024 ∧ (Y1 + 4 + c1) / 1024 = (Y2 + 4 + c1) / 1024 ∧
  (NI + 3072 - (Y1 + d0)) / 1024 = (NI + 3072 - (Y2 + d0)) / 1024 ∧
  (NI + 3072 - (Y1 + 4 + d1)) / 1024 = (NI + 3072 - (Y2 + 4 + d1)) / 1024 ∧
  ((PsiN NI c0 c1 d0 d1 Y2 - PsiN NI c0 c1 d0 d1 Y1).natAbs = 1 ∨
   (PsiN NI c0 c1 d0 d1 Y2 - PsiN NI c0 c1 d0 d1 Y1).natAbs = 2)

instance (NI c0 c1 d0 d1 Y1 Y2 : ℕ) : Decidable (okP NI c0 c1 d0 d1 Y1 Y2) := by
  unfold okP; infer_instance

/-- The paper's `Y_lo` for `k = 1` (`2^L = 16`, `h* = 4`): case A (`N_lo < 14`):
`max(2^L - kh* - c_1, N_lo + 1)`; case B: `N_lo - kh* - d_1 + 1`. -/
def Ylo (NI c1 d1 : ℕ) : ℕ :=
  if NI % 16 < 14 then max (16 - 4 - c1) (NI % 16 + 1) else NI % 16 - 4 - d1 + 1

/-- The paper's `t_0` (`32` if `N_hi < 30`, else `0`). -/
def t0 (NI : ℕ) : ℕ := if NI / 16 < 30 then 32 else 0

/-- Search for `t_1, t_2 ∈ T_0 = {t_0, …, t_0 + 15}` with `Y(t_i) = Y_lo + 16 t_i` a witness. -/
def check (NI c0 c1 d0 d1 : ℕ) : Bool :=
  (List.range 16).any fun a => (List.range 16).any fun b =>
    decide (okP NI c0 c1 d0 d1 (Ylo NI c1 d1 + 16 * (t0 NI + a)) (Ylo NI c1 d1 + 16 * (t0 NI + b)))

/-- All `N_I < 1024` and all admissible `(c_0, c_1, d_0, d_1)` (`c_0 = 0`, `c_1 ≤ 1`, `d_0 ≤ 1`,
`d_1 ≤ 2`). -/
def allCheck : Bool :=
  (List.range 1024).all fun NI => (List.range 2).all fun c1 => (List.range 2).all fun d0 =>
    (List.range 3).all fun d1 => check NI 0 c1 d0 d1

/-- The exhaustive check, by kernel reduction (about 25 s). -/
theorem allCheck_true : allCheck = true := by decide +kernel

/-! ### From the check to the lemma -/

/-- The two points of `{0,1}^1`. -/
def om0 : Fin 1 → Bool := fun _ => false
def om1 : Fin 1 → Bool := fun _ => true

theorem om_cases (ω : Fin 1 → Bool) : ω = om0 ∨ ω = om1 := by
  rcases h : ω 0 with _ | _
  · left; funext i; rw [Fin.fin_one_eq_zero i, h]; rfl
  · right; funext i; rw [Fin.fin_one_eq_zero i, h]; rfl

theorem absOm0 : absOm om0 = 0 := by decide
theorem absOm1 : absOm om1 = 1 := by decide

theorem sum_fin1 {M : Type*} [AddCommMonoid M] (F : (Fin 1 → Bool) → M) :
    ∑ ω : Fin 1 → Bool, F ω = F om0 + F om1 := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
  rfl

theorem s2_toNat_mod (x : ℤ) (y : ℕ) (hxy : x % 1024 = (y % 1024 : ℕ)) :
    s2 (x % 1024).toNat = (pc 10 (y % 1024) : ℤ) := by
  rw [hxy, Int.toNat_natCast]
  exact (pc_eq_s2 10 _ (by have := Nat.mod_lt y (show 1024 > 0 by norm_num); norm_num; omega)).symm

theorem Psi_one (NI : ℕ) (c d : (Fin 1 → Bool) → ℕ) (Y : ℕ) (_hc1 : c om1 ≤ 1)
    (hd0 : d om0 ≤ 1) (hd1 : d om1 ≤ 2) (hY : Y < 1024) :
    Psi 1 NI c d Y = PsiN NI (c om0) (c om1) (d om0) (d om1) Y := by
  unfold Psi PsiN
  rw [sum_fin1, Bk_one, absOm0, absOm1]
  simp only [uOm, nOm, absOm0, absOm1, hstar_one]
  rw [show (2 : ℤ) ^ 10 = 1024 by norm_num]
  rw [s2_toNat_mod _ (Y + c om0) (by push_cast; omega),
    s2_toNat_mod _ (NI + 3072 - (Y + d om0)) (by omega),
    s2_toNat_mod _ (Y + 4 + c om1) (by push_cast; omega),
    s2_toNat_mod _ (NI + 3072 - (Y + 4 + d om1)) (by omega)]
  norm_num
  ring

/-- **Lemma `lem:coupled_block` for `k = 1`** (D12 §8, label `lem:coupled_block`; `r_1 = 2`,
`h* = 4`, `L = 4`, `B_1 = 10`). Covered: the full statement for `k = 1`, every `N_I` and every
admissible incoming state. Not covered: `k ≥ 2`. -/
theorem block_step_one : BlockStep 1 := by
  intro NI hNI c d hc hd
  rw [Bk_one] at hNI ⊢
  have hc0 : c om0 = 0 := by have := hc om0; rw [absOm0] at this; omega
  have hc1 : c om1 ≤ 1 := by have := hc om1; rwa [absOm1] at this
  have hd0 : d om0 ≤ 1 := by have := hd om0; rwa [absOm0] at this
  have hd1 : d om1 ≤ 2 := by have := hd om1; rwa [absOm1] at this
  have hall := allCheck_true
  simp only [allCheck, List.all_eq_true, List.mem_range] at hall
  have hchk := hall NI (by norm_num at hNI ⊢; omega) (c om1) (by omega) (d om0) (by omega)
    (d om1) (by omega)
  simp only [check, List.any_eq_true, List.mem_range, decide_eq_true_eq] at hchk
  obtain ⟨a, _, b, _, hok⟩ := hchk
  set Y₁ := Ylo NI (c om1) (d om1) + 16 * (t0 NI + a)
  set Y₂ := Ylo NI (c om1) (d om1) + 16 * (t0 NI + b)
  rw [← hc0] at hok
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hok
  refine ⟨Y₁, Y₂, by norm_num; exact h1, by norm_num; exact h2, h3, ?_, ?_, ?_⟩
  · intro ω
    rcases om_cases ω with rfl | rfl <;>
      simp only [uOm, absOm0, absOm1, hstar_one] <;> norm_num <;> omega
  · intro ω
    rcases om_cases ω with rfl | rfl <;>
      simp only [nOm, absOm0, absOm1, hstar_one] <;> norm_num <;> omega
  · rw [Psi_one NI c d Y₁ hc1 hd0 hd1 h1, Psi_one NI c d Y₂ hc1 hd0 hd1 h2]
    exact h8

end BlockStep

/-! ## Part 2: Proposition `prop:bad`, from the explicit counts to the stated powers

Notation as in `D12Finish` Part 3: `G = g`, `x = δL`, `X^{cδ} = G^{cx}`, `len = |I'|`. The facts
used are those stated at the start of the paper's proof and in §4.1, taken as hypotheses in the
form the proof uses them: `|I'| ≥ X^{19δ}`, `g^B/|I'| ≤ 2S g^{r+2+1.25ρ+ρ₁}`, `g^B ≥ X^{19δ}`,
`ρ ≤ 0.02x`, `ρ₁ ≤ 0.0005x`, `W ≤ x`, `S ≤ X^{0.005δ}`, `H_cut = g^{2ρ}`. -/

section BadProportion

variable {g : ℕ}

theorem natpow_le_rpow (hg : 2 ≤ g) {n : ℕ} {y : ℝ} (h : (n : ℝ) ≤ y) :
    ((g ^ n : ℕ) : ℝ) ≤ (g : ℝ) ^ y := by
  push_cast; rw [← Real.rpow_natCast]; exact rpow_mono hg h

theorem rpow_le_natpow (hg : 2 ≤ g) {n : ℕ} {y : ℝ} (h : y ≤ (n : ℝ)) :
    (g : ℝ) ^ y ≤ ((g ^ n : ℕ) : ℝ) := by
  push_cast; rw [← Real.rpow_natCast]; exact rpow_mono hg h

theorem rpow_add' (hg : 2 ≤ g) (a b : ℝ) : (g : ℝ) ^ a * (g : ℝ) ^ b = (g : ℝ) ^ (a + b) :=
  (Real.rpow_add (by exact_mod_cast (by omega : 0 < g)) a b).symm

theorem rpow_pos' (hg : 2 ≤ g) (a : ℝ) : 0 < (g : ℝ) ^ a :=
  Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < g)) a

open Classical in
/-- **Proposition `prop:bad`(c)** (D12 §4, label `prop:bad`), from the explicit count
`prop_bad_c` (D12Blocks) to the stated power: the number of `d' ∈ I'` with `d = Sd'` `0`-bad is
`≤ (4g + 4 + 8g^{r+3}) X^{-0.12δ} |I'|`. Hypotheses: the facts listed in the section header. -/
theorem bad_c_proportion (hg : 2 ≤ g) (r ρ ρ₁ W B S : ℕ) (hS1 : 1 ≤ S) (A : ℤ) (len : ℕ)
    (x : ℝ) (hx : 0 ≤ x) (hS : (S : ℝ) ≤ (g : ℝ) ^ (0.005 * x)) (hρ : (ρ : ℝ) ≤ 0.02 * x)
    (hρ₁ : (ρ₁ : ℝ) ≤ 0.0005 * x) (hW : (W : ℝ) ≤ x)
    (hlen : (g : ℝ) ^ (19 * x) ≤ len) (hB : (g : ℝ) ^ (19 * x) ≤ ((g ^ B : ℕ) : ℝ))
    (hBlen : ((g ^ B : ℕ) : ℝ) ≤ 2 * S * (g : ℝ) ^ (r + 2) * (g : ℝ) ^ (1.25 * ρ + ρ₁ : ℝ) * len) :
    (({d' ∈ Ico A (A + len) | ∃ h ∈ hset (g ^ (2 * ρ)),
        nz (((h * (g : ℤ) ^ (9 * W) : ℤ) : ℝ) * S * d' / (g ^ B : ℕ))
          ((g : ℝ) ^ (-(⌊0.2 * x⌋ : ℝ)))} : Finset ℤ).card : ℝ)
      ≤ (4 * g + 4 + 8 * (g : ℝ) ^ (r + 3)) * (g : ℝ) ^ (-0.12 * x) * len := by
  set τ := (g : ℝ) ^ (-(⌊0.2 * x⌋ : ℝ))
  have hτ0 : 0 ≤ τ := (rpow_pos' hg _).le
  have hτ := tau_le hg x
  refine (prop_bad_c g B W (g ^ (2 * ρ)) S hg hS1 A len τ hτ0).trans ?_
  set H : ℝ := ((g ^ (2 * ρ) : ℕ) : ℝ)
  set Q : ℝ := ((g ^ B : ℕ) : ℝ)
  set L : ℝ := (len : ℝ)
  set E := (g : ℝ) ^ (-0.12 * x)
  have hH : H ≤ (g : ℝ) ^ (0.04 * x) := natpow_le_rpow hg (by push_cast; linarith)
  have hH0 : 0 ≤ H := by positivity
  have hQ0 : 0 < Q := by positivity
  have hL0 : 0 < L := lt_of_lt_of_le (rpow_pos' hg _) hlen
  have hG9 : ((g ^ (9 * W) : ℕ) : ℝ) ≤ (g : ℝ) ^ (9 * x) := natpow_le_rpow hg (by push_cast; linarith)
  have hS0 : (0 : ℝ) ≤ S := by positivity
  have hE0 : 0 ≤ E := (rpow_pos' hg _).le
  -- term 1: 4Hτ ≤ 4g E
  have t1 : 4 * H * τ ≤ 4 * g * E := by
    have : H * τ ≤ (g : ℝ) ^ (0.04 * x) * (g : ℝ) ^ (1 - 0.2 * x) := mul_le_mul hH hτ hτ0 (by positivity)
    rw [rpow_add' hg] at this
    have h2 : (g : ℝ) ^ (0.04 * x + (1 - 0.2 * x)) ≤ (g : ℝ) * E := by
      rw [show (g : ℝ) * E = (g : ℝ) ^ ((1 : ℝ) + -0.12 * x) by
        rw [← rpow_add' hg, Real.rpow_one]]
      exact rpow_mono hg (by linarith)
    nlinarith
  -- term 2: 2H·(H g^{9W} S)/g^B ≤ 2E
  have t2 : 2 * H * (H * ((g ^ (9 * W) : ℕ) : ℝ) * S) / Q ≤ 2 * E := by
    rw [div_le_iff₀ hQ0]
    have : H * (H * ((g ^ (9 * W) : ℕ) : ℝ) * S) ≤
        (g : ℝ) ^ (0.04 * x) * ((g : ℝ) ^ (0.04 * x) * (g : ℝ) ^ (9 * x) * (g : ℝ) ^ (0.005 * x)) := by
      gcongr
    have h3 : (g : ℝ) ^ (0.04 * x) * ((g : ℝ) ^ (0.04 * x) * (g : ℝ) ^ (9 * x) * (g : ℝ) ^ (0.005 * x))
        ≤ E * (g : ℝ) ^ (19 * x) := by
      simp only [E, rpow_add' hg]; exact rpow_mono hg (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hB hE0]
  -- term 3: 2H·2τ Q ≤ 8 g^{r+3} E L
  have t3 : 2 * H * (2 * τ * Q) ≤ 8 * (g : ℝ) ^ (r + 3) * E * L := by
    have hc := (bad_c_exponent hg r ρ ρ₁ x S hx hS0 hS hρ hρ₁).1
    have hHe : H = (g : ℝ) ^ (2 * ρ : ℝ) := by
      simp only [H]; push_cast; rw [← Real.rpow_natCast]; push_cast; ring_nf
    have e : (g : ℝ) ^ (2 * ρ : ℝ) * (g : ℝ) ^ (1.25 * ρ + ρ₁ : ℝ) =
        (g : ℝ) ^ (3.25 * ρ + ρ₁ : ℝ) := by rw [rpow_add' hg]; ring_nf
    calc 2 * H * (2 * τ * Q) ≤ 2 * H * (2 * τ * (2 * S * (g : ℝ) ^ (r + 2) *
          (g : ℝ) ^ (1.25 * ρ + ρ₁ : ℝ) * L)) := by gcongr
      _ = 8 * ((S * τ * ((g : ℝ) ^ (2 * ρ : ℝ) * (g : ℝ) ^ (1.25 * ρ + ρ₁ : ℝ))) *
          (g : ℝ) ^ (r + 2)) * L := by rw [hHe]; ring
      _ ≤ 8 * ((g : ℝ) ^ (r + 3) * E) * L := by rw [e]; gcongr
      _ = _ := by ring
  -- term 4: 2H ≤ 2 E L
  have t4 : 2 * H ≤ 2 * E * L := by
    have : (g : ℝ) ^ (0.04 * x) ≤ E * (g : ℝ) ^ (19 * x) := by
      simp only [E, rpow_add' hg]; exact rpow_mono hg (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hlen hE0]
  have expand : 2 * H * (2 * τ * L + L * (H * ((g ^ (9 * W) : ℕ) : ℝ) * S) / Q + 2 * τ * Q + 1) =
      4 * H * τ * L + (2 * H * (H * ((g ^ (9 * W) : ℕ) : ℝ) * S) / Q) * L + 2 * H * (2 * τ * Q)
        + 2 * H := by field_simp; ring
  have hcast : ((g ^ (2 * ρ) : ℕ) : ℝ) * ((g : ℝ) ^ (9 * W)) = H * ((g ^ (9 * W) : ℕ) : ℝ) := by
    simp [H]
  rw [show ((((g ^ (2 * ρ) : ℕ) : ℝ) * (g : ℝ) ^ (9 * W)) * (S : ℝ)) =
    H * ((g ^ (9 * W) : ℕ) : ℝ) * S by rw [hcast]]
  rw [expand]
  nlinarith [mul_le_mul_of_nonneg_right t1 hL0.le, mul_le_mul_of_nonneg_right t2 hL0.le]

open Classical in
/-- **Proposition `prop:bad`(d)**, from `prop_bad_d` to the stated power: with `τ' = X^{-19δ}`,
the number of equidistribution-bad `d' ∈ I'` is `≤ (8 + 8g^{r+2}) X^{-18.9δ} |I'|`. -/
theorem bad_d_proportion (hg : 2 ≤ g) (r ρ ρ₁ B S : ℕ) (hS1 : 1 ≤ S) (A : ℤ) (len : ℕ)
    (x : ℝ) (hx : 0 ≤ x) (hS : (S : ℝ) ≤ (g : ℝ) ^ (0.005 * x)) (hρ : (ρ : ℝ) ≤ 0.02 * x)
    (hρ₁ : (ρ₁ : ℝ) ≤ 0.0005 * x)
    (hlen : (g : ℝ) ^ (19 * x) ≤ len) (hB : (g : ℝ) ^ (19 * x) ≤ ((g ^ B : ℕ) : ℝ))
    (hBlen : ((g ^ B : ℕ) : ℝ) ≤ 2 * S * (g : ℝ) ^ (r + 2) * (g : ℝ) ^ (1.25 * ρ + ρ₁ : ℝ) * len) :
    (({d' ∈ Ico A (A + len) | ∃ h ∈ hset (g ^ (2 * ρ)),
        nz ((h : ℝ) * S * d' / (g ^ B : ℕ)) ((g : ℝ) ^ (-19 * x))} : Finset ℤ).card : ℝ)
      ≤ (8 + 8 * (g : ℝ) ^ (r + 2)) * (g : ℝ) ^ (-18.9 * x) * len := by
  set τ := (g : ℝ) ^ (-19 * x)
  have hτ0 : 0 ≤ τ := (rpow_pos' hg _).le
  refine (prop_bad_d g B (g ^ (2 * ρ)) S hg hS1 A len τ hτ0).trans ?_
  set H : ℝ := ((g ^ (2 * ρ) : ℕ) : ℝ)
  set Q : ℝ := ((g ^ B : ℕ) : ℝ)
  set L : ℝ := (len : ℝ)
  set E := (g : ℝ) ^ (-18.9 * x)
  have hH : H ≤ (g : ℝ) ^ (0.04 * x) := natpow_le_rpow hg (by push_cast; linarith)
  have hH0 : 0 ≤ H := by positivity
  have hQ0 : 0 < Q := by positivity
  have hL0 : 0 < L := lt_of_lt_of_le (rpow_pos' hg _) hlen
  have hS0 : (0 : ℝ) ≤ S := by positivity
  have hE0 : 0 ≤ E := (rpow_pos' hg _).le
  have t1 : 4 * H * τ ≤ 4 * E := by
    have : H * τ ≤ (g : ℝ) ^ (0.04 * x) * τ := mul_le_mul_of_nonneg_right hH hτ0
    have h2 : (g : ℝ) ^ (0.04 * x) * τ ≤ E := by
      simp only [τ, E, rpow_add' hg]; exact rpow_mono hg (by linarith)
    nlinarith
  have t2 : 2 * H * (H * S) / Q ≤ 2 * E := by
    rw [div_le_iff₀ hQ0]
    have : H * (H * S) ≤ (g : ℝ) ^ (0.04 * x) * ((g : ℝ) ^ (0.04 * x) * (g : ℝ) ^ (0.005 * x)) := by
      gcongr
    have h3 : (g : ℝ) ^ (0.04 * x) * ((g : ℝ) ^ (0.04 * x) * (g : ℝ) ^ (0.005 * x))
        ≤ E * (g : ℝ) ^ (19 * x) := by
      simp only [E, rpow_add' hg]; exact rpow_mono hg (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hB hE0]
  have t3 : 2 * H * (2 * τ * Q) ≤ 8 * (g : ℝ) ^ (r + 2) * E * L := by
    have hk : H * τ * S * (g : ℝ) ^ (1.25 * ρ + ρ₁ : ℝ) ≤ E := by
      calc H * τ * S * (g : ℝ) ^ (1.25 * ρ + ρ₁ : ℝ) ≤ (g : ℝ) ^ (0.04 * x) * τ *
            (g : ℝ) ^ (0.005 * x) * (g : ℝ) ^ (1.25 * ρ + ρ₁ : ℝ) := by gcongr
        _ = (g : ℝ) ^ (0.04 * x + -19 * x + 0.005 * x + (1.25 * ρ + ρ₁)) := by
          simp only [τ, rpow_add' hg]
        _ ≤ E := rpow_mono hg (by linarith)
    calc 2 * H * (2 * τ * Q) ≤ 2 * H * (2 * τ * (2 * S * (g : ℝ) ^ (r + 2) *
          (g : ℝ) ^ (1.25 * ρ + ρ₁ : ℝ) * L)) := by gcongr
      _ = 8 * (g : ℝ) ^ (r + 2) * (H * τ * S * (g : ℝ) ^ (1.25 * ρ + ρ₁ : ℝ)) * L := by ring
      _ ≤ 8 * (g : ℝ) ^ (r + 2) * E * L := by gcongr
  have t4 : 2 * H ≤ 2 * E * L := by
    have : (g : ℝ) ^ (0.04 * x) ≤ E * (g : ℝ) ^ (19 * x) := by
      simp only [E, rpow_add' hg]; exact rpow_mono hg (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hlen hE0]
  have expand : 2 * H * (2 * τ * L + L * (H * S) / Q + 2 * τ * Q + 1) =
      4 * H * τ * L + (2 * H * (H * S) / Q) * L + 2 * H * (2 * τ * Q) + 2 * H := by
    field_simp; ring
  rw [expand]
  nlinarith [mul_le_mul_of_nonneg_right t1 hL0.le, mul_le_mul_of_nonneg_right t2 hL0.le]

open Classical in
/-- **Proposition `prop:bad`(e)**, from `prop_bad_e` to the stated power: with `τ' = X^{-19.8δ}`,
`H_co ≤ X^{0.2δ}`, and for each `2 ≤ j ≤ s`: `X^{8.5δ}g^{-8.5} ≤ g^{b'_j} ≤ |I'|` (from
`b'_j ≥ 8.5W`, `W ≥ δL - 1`, and the paper's `g^{b'_j} ≤ |I'|`), the number of carry-bad
`d' ∈ I'` is `≤ s (5 + g^{8.5}) X^{-7.7δ} |I'|`. -/
theorem bad_e_proportion (hg : 2 ≤ g) (Hco S s : ℕ) (b' : ℕ → ℕ) (hS1 : 1 ≤ S) (A : ℤ)
    (len : ℕ) (x : ℝ) (hx : 0 ≤ x) (hS : (S : ℝ) ≤ (g : ℝ) ^ (0.005 * x))
    (hH : (Hco : ℝ) ≤ (g : ℝ) ^ (0.2 * x)) (hlen : (g : ℝ) ^ (19 * x) ≤ len)
    (hbl : ∀ j ∈ Icc 2 s, ((g ^ b' j : ℕ) : ℝ) ≤ len)
    (hbg : ∀ j ∈ Icc 2 s, (g : ℝ) ^ (8.5 * x - 8.5) ≤ ((g ^ b' j : ℕ) : ℝ)) :
    (({d' ∈ Ico A (A + len) | ∃ j ∈ Icc 2 s, ∃ h ∈ Icc (1 : ℤ) Hco,
        nz ((h : ℝ) * S * d' / (g ^ b' j : ℕ)) ((g : ℝ) ^ (-19.8 * x))} : Finset ℤ).card : ℝ)
      ≤ s * ((5 + (g : ℝ) ^ (8.5 : ℝ)) * (g : ℝ) ^ (-7.7 * x) * len) := by
  set τ := (g : ℝ) ^ (-19.8 * x)
  have hτ0 : 0 ≤ τ := (rpow_pos' hg _).le
  refine (prop_bad_e g Hco S s b' hg hS1 A len τ hτ0).trans ?_
  set L : ℝ := (len : ℝ)
  set E := (g : ℝ) ^ (-7.7 * x)
  set K := (5 + (g : ℝ) ^ (8.5 : ℝ)) * E * L
  have hL0 : 0 < L := lt_of_lt_of_le (rpow_pos' hg _) hlen
  have hS0 : (0 : ℝ) ≤ S := by positivity
  have hE0 : 0 ≤ E := (rpow_pos' hg _).le
  have hH0 : (0 : ℝ) ≤ Hco := by positivity
  have hper : ∀ j ∈ Icc 2 s, (Hco : ℝ) * (2 * τ * L + L * (Hco * S) / ((g ^ b' j : ℕ) : ℝ)
      + 2 * τ * ((g ^ b' j : ℕ) : ℝ) + 1) ≤ K := by
    intro j hj
    set Q := ((g ^ b' j : ℕ) : ℝ)
    have hQ0 : 0 < Q := by positivity
    have hQL := hbl j hj
    have hQg := hbg j hj
    have t1 : (Hco : ℝ) * τ ≤ E := by
      calc (Hco : ℝ) * τ ≤ (g : ℝ) ^ (0.2 * x) * τ := mul_le_mul_of_nonneg_right hH hτ0
        _ ≤ E := by simp only [τ, E, rpow_add' hg]; exact rpow_mono hg (by linarith)
    have t2 : (Hco : ℝ) * (Hco * S) / Q ≤ (g : ℝ) ^ (8.5 : ℝ) * E := by
      rw [div_le_iff₀ hQ0]
      have a : (Hco : ℝ) * (Hco * S) ≤ (g : ℝ) ^ (0.2 * x) * ((g : ℝ) ^ (0.2 * x) *
          (g : ℝ) ^ (0.005 * x)) := by gcongr
      have b : (g : ℝ) ^ (0.2 * x) * ((g : ℝ) ^ (0.2 * x) * (g : ℝ) ^ (0.005 * x)) ≤
          (g : ℝ) ^ (8.5 : ℝ) * E * (g : ℝ) ^ (8.5 * x - 8.5) := by
        simp only [E, rpow_add' hg]; exact rpow_mono hg (by linarith)
      have c : 0 ≤ (g : ℝ) ^ (8.5 : ℝ) * E := mul_nonneg (rpow_pos' hg _).le hE0
      nlinarith [mul_le_mul_of_nonneg_left hQg c]
    have t4 : (Hco : ℝ) ≤ E * L := by
      have : (g : ℝ) ^ (0.2 * x) ≤ E * (g : ℝ) ^ (19 * x) := by
        simp only [E, rpow_add' hg]; exact rpow_mono hg (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hlen hE0]
    have expand : (Hco : ℝ) * (2 * τ * L + L * (Hco * S) / Q + 2 * τ * Q + 1) =
        2 * (Hco * τ) * L + ((Hco : ℝ) * (Hco * S) / Q) * L + 2 * (Hco * τ) * Q + Hco := by
      ring
    rw [expand]
    simp only [K]
    have hHt : 0 ≤ (Hco : ℝ) * τ := mul_nonneg hH0 hτ0
    nlinarith [mul_le_mul_of_nonneg_right t1 hL0.le, mul_le_mul_of_nonneg_right t2 hL0.le,
      mul_le_mul_of_nonneg_left hQL hHt]
  refine (sum_le_sum hper).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hK0 : 0 ≤ K := by positivity
  have hc : ((Icc 2 s).card : ℝ) ≤ s := by
    have : (Icc 2 s).card ≤ s := by simp
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_right hc hK0

end BadProportion

/-! ## Part 3: Theorem `thm:criterion` in the form of Definition `def:hyp` -/

section CriterionIff

open Filter Topology

/-- Definition `def:hyp` (D12 §1): `f` does not correlate with periodic sequences:
`(1/N) Σ_{n<N} f(n) \overline{p(n)} → 0` for every periodic `p : ℕ → ℂ`. -/
def NoCorr (f : ℕ → ℂ) : Prop :=
  ∀ p : ℕ → ℂ, (∃ Q : ℕ, 1 ≤ Q ∧ Function.Periodic p Q) →
    Tendsto (fun N : ℕ => (1 / (N : ℂ)) * ∑ n ∈ range N, f n * (starRingEnd ℂ) (p n)) atTop (𝓝 0)

theorem eC_natMul (c : ℕ) (y : ℝ) : eC (c * y) = eC y ^ c := by
  unfold eC; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring

/-- Orthogonality: `Σ_{c<Q} e(ca/Q) = Q` if `Q ∣ a`, and `0` otherwise. -/
theorem sum_eC_orth (Q : ℕ) (hQ : 1 ≤ Q) (a : ℤ) :
    ∑ c ∈ range Q, eC (c * ((a : ℝ) / Q)) = if (Q : ℤ) ∣ a then (Q : ℂ) else 0 := by
  have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  simp only [eC_natMul]
  split_ifs with h
  · obtain ⟨t, rfl⟩ := h
    have h0 : eC ((t : ℤ) : ℝ) = 1 := by
      have := eC_sub_int ((t : ℤ) : ℝ) t
      rw [sub_self] at this; rw [← this]; simp [eC]
    have : eC ((((Q : ℤ) * t : ℤ) : ℝ) / Q) = 1 := by
      push_cast; rw [mul_div_cancel_left₀ _ hQR]; exact h0
    rw [this]; simp
  · set z := eC ((a : ℝ) / Q)
    have hz1 : z ≠ 1 := by
      intro hz
      simp only [z, eC] at hz
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hz
      apply h
      refine ⟨n, ?_⟩
      have h2 : (2 * Real.pi : ℂ) * ((a : ℝ) / Q : ℝ) = (2 * Real.pi : ℂ) * n := by
        rw [mul_comm (n : ℂ)] at hn
        have : (2 * Real.pi : ℂ) * Complex.I * (((a : ℝ) / Q : ℝ) : ℂ) =
            (2 * Real.pi : ℂ) * n * Complex.I := by rw [hn]; ring
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        apply mul_right_cancel₀ hI; rw [← this]; ring
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
        have := Real.pi_pos; exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
      have h3 := mul_left_cancel₀ hpi h2
      have h4 : ((a : ℝ) / Q) = (n : ℝ) := by exact_mod_cast h3
      field_simp at h4
      exact_mod_cast (show (a : ℝ) = Q * n by linarith)
    have hzQ : z ^ Q = 1 := by
      rw [← eC_natMul, show (Q : ℝ) * ((a : ℝ) / Q) = (0 : ℝ) - ((-a : ℤ) : ℝ) by
        push_cast; field_simp; ring, eC_sub_int]; simp [eC]
    rw [geom_sum_eq hz1, hzQ, sub_self, zero_div]

/-- The finite Fourier expansion of a periodic sequence, in the form used:
`Q \overline{p(n)} = Σ_{m<Q} \overline{p(m)} Σ_{c<Q} e(c(n - m)/Q)`. -/
theorem periodic_expand (p : ℕ → ℂ) (Q : ℕ) (hQ : 1 ≤ Q) (hp : Function.Periodic p Q) (n : ℕ) :
    (Q : ℂ) * (starRingEnd ℂ) (p n) = ∑ m ∈ range Q, (starRingEnd ℂ) (p m) *
      ∑ c ∈ range Q, eC (c * (((n : ℤ) - m : ℤ) : ℝ) / Q) := by
  have key : ∀ m ∈ range Q, (starRingEnd ℂ) (p m) *
      ∑ c ∈ range Q, eC (c * (((n : ℤ) - m : ℤ) : ℝ) / Q) =
      if m = n % Q then (Q : ℂ) * (starRingEnd ℂ) (p n) else 0 := by
    intro m hm
    have hm' := mem_range.1 hm
    have e1 : ∀ c : ℕ, eC (c * (((n : ℤ) - m : ℤ) : ℝ) / Q) =
        eC (c * ((((n : ℤ) - m : ℤ) : ℝ) / Q)) := fun c => by rw [mul_div_assoc]
    simp only [e1]
    rw [sum_eC_orth Q hQ]
    have hiff : (Q : ℤ) ∣ (n : ℤ) - m ↔ m = n % Q := by
      rw [← Nat.modEq_iff_dvd]
      constructor
      · intro h; rw [Nat.ModEq, Nat.mod_eq_of_lt hm'] at h; exact h
      · intro h; rw [Nat.ModEq, Nat.mod_eq_of_lt hm', h]
    by_cases h : m = n % Q
    · rw [ite_cond_eq_true _ _ (eq_true (hiff.2 h)), ite_cond_eq_true _ _ (eq_true h), h, hp.map_mod_nat]; ring
    · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h, mul_zero]
  rw [sum_congr rfl key, sum_ite_eq' (range Q) (n % Q)]
  rw [if_pos (mem_range.2 (Nat.mod_lt _ (by omega)))]

variable {g k : ℕ} [NeZero g]

/-- **Theorem `thm:criterion`, the "if" direction in the form of Definition `def:hyp`**: if
(eq:criterion) has no solution, `f = e(αΦ_r)` does not correlate with periodic sequences. -/
theorem noCorr_of_not_criterion (hg : 2 ≤ g) (α : ℝ) (φ : (Fin (k + 1) → ℕ) → ℤ) (hφ : φ 0 = 0)
    (hcrit : ¬ Criterion g k α φ) : NoCorr (fun n => eC (α * Phi g (k + 1) φ n)) := by
  intro p ⟨Q, hQ, hp⟩
  obtain ⟨δ, hδ0, _, C, hC⟩ := criterion_saving hg α φ hφ hcrit Q hQ
  have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  set Mp := ∑ m ∈ range Q, ‖p m‖
  -- the bound `‖(1/N) Σ‖ ≤ Mp · max C 0 · N^{-δ}`
  have hbound : ∀ N : ℕ, 1 ≤ N → ‖(1 / (N : ℂ)) * ∑ n ∈ range N,
      eC (α * Phi g (k + 1) φ n) * (starRingEnd ℂ) (p n)‖ ≤ Mp * max C 0 * (N : ℝ) ^ (-δ) := by
    intro N hN
    have hsum : ∑ n ∈ range N, eC (α * Phi g (k + 1) φ n) * (starRingEnd ℂ) (p n) =
        (1 / (Q : ℂ)) * ∑ m ∈ range Q, (starRingEnd ℂ) (p m) * ∑ c ∈ range Q,
          eC (-(c * (m : ℝ)) / Q) * ∑ n ∈ range N,
            eC (α * Phi g (k + 1) φ n - (((-(c : ℤ)) : ℤ) : ℝ) * (n : ℝ) / Q) := by
      have : ∀ n ∈ range N, eC (α * Phi g (k + 1) φ n) * (starRingEnd ℂ) (p n) =
          (1 / (Q : ℂ)) * ∑ m ∈ range Q, (starRingEnd ℂ) (p m) * ∑ c ∈ range Q,
            eC (-(c * (m : ℝ)) / Q) *
              eC (α * Phi g (k + 1) φ n - (((-(c : ℤ)) : ℤ) : ℝ) * (n : ℝ) / Q) := by
        intro n _
        have h := periodic_expand p Q hQ hp n
        have h' : (starRingEnd ℂ) (p n) = (1 / (Q : ℂ)) * ∑ m ∈ range Q, (starRingEnd ℂ) (p m) *
            ∑ c ∈ range Q, eC (c * (((n : ℤ) - m : ℤ) : ℝ) / Q) := by
          rw [← h]; field_simp
        rw [h']
        simp only [mul_sum]
        refine sum_congr rfl (fun m _ => sum_congr rfl (fun c _ => ?_))
        rw [show eC (-(c * (m : ℝ)) / Q) * eC (α * Phi g (k + 1) φ n -
            (((-(c : ℤ)) : ℤ) : ℝ) * (n : ℝ) / Q) =
            eC (α * Phi g (k + 1) φ n) * eC (c * (((n : ℤ) - m : ℤ) : ℝ) / Q) by
          rw [← eC_add, ← eC_add]; congr 1; push_cast; ring]
        ring
      rw [sum_congr rfl this, ← mul_sum, sum_comm]
      congr 1
      refine sum_congr rfl (fun m _ => ?_)
      rw [← mul_sum, sum_comm]
      congr 1
      refine sum_congr rfl (fun c _ => ?_)
      rw [mul_sum]
    rw [hsum]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hNd : (N : ℝ) ^ (1 - δ) = N * (N : ℝ) ^ (-δ) := by
      rw [Real.rpow_sub hN0, Real.rpow_one, Real.rpow_neg hN0.le]; field_simp
    have hin : ∀ m ∈ range Q, ‖(starRingEnd ℂ) (p m) * ∑ c ∈ range Q, eC (-(c * (m : ℝ)) / Q) *
        ∑ n ∈ range N, eC (α * Phi g (k + 1) φ n - (((-(c : ℤ)) : ℤ) : ℝ) * (n : ℝ) / Q)‖ ≤
        ‖p m‖ * (Q * (max C 0 * (N : ℝ) ^ (1 - δ))) := by
      intro m _
      rw [norm_mul, Complex.norm_conj]
      gcongr
      refine (norm_sum_le _ _).trans ?_
      have : ∀ c ∈ range Q, ‖eC (-(c * (m : ℝ)) / Q) *
          ∑ n ∈ range N, eC (α * Phi g (k + 1) φ n - (((-(c : ℤ)) : ℤ) : ℝ) * (n : ℝ) / Q)‖ ≤
          max C 0 * (N : ℝ) ^ (1 - δ) := by
        intro c _
        rw [norm_mul, norm_eC, one_mul]
        exact (hC (-(c : ℤ)) N hN).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (by positivity))
      refine (sum_le_sum this).trans ?_
      simp
    rw [norm_mul, norm_mul]
    calc ‖1 / (N : ℂ)‖ * (‖1 / (Q : ℂ)‖ * ‖∑ m ∈ range Q, (starRingEnd ℂ) (p m) *
          ∑ c ∈ range Q, eC (-(c * (m : ℝ)) / Q) * ∑ n ∈ range N,
            eC (α * Phi g (k + 1) φ n - (((-(c : ℤ)) : ℤ) : ℝ) * (n : ℝ) / Q)‖)
        ≤ ‖1 / (N : ℂ)‖ * (‖1 / (Q : ℂ)‖ *
          ∑ m ∈ range Q, ‖p m‖ * (Q * (max C 0 * (N : ℝ) ^ (1 - δ)))) := by
          gcongr; exact (norm_sum_le _ _).trans (sum_le_sum hin)
      _ = Mp * max C 0 * (N : ℝ) ^ (-δ) := by
          rw [← sum_mul, hNd]
          simp only [norm_div, norm_one, Complex.norm_natCast]
          have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
          field_simp
          ring
  -- `N^{-δ} → 0`
  have hlim : Tendsto (fun N : ℕ => Mp * max C 0 * (N : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-δ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hδ0).comp tendsto_natCast_atTop_atTop
    simpa using h1.const_mul (Mp * max C 0)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact hbound N hN

/-- **Theorem `thm:criterion`** (D12 §6, label `thm:criterion`), first sentence, in full:
`f = e(αΦ_r)` does not correlate with periodic sequences (Definition `def:hyp`) if and only if
(eq:criterion) has no solution `ψ` (with `ψ(0) = 0`), `β` (with `(g - 1)β ∈ ℤ`).
Not covered: the last sentence (`α = t/b`, via Proposition `prop:equiv`, external input). -/
theorem criterion_iff (hg : 2 ≤ g) (α : ℝ) (φ : (Fin (k + 1) → ℕ) → ℤ) (hφ : φ 0 = 0) :
    NoCorr (fun n => eC (α * Phi g (k + 1) φ n)) ↔ ¬ Criterion g k α φ := by
  refine ⟨fun hnc hcrit => ?_, noCorr_of_not_criterion hg α φ hφ⟩
  obtain ⟨_, hper, hone⟩ := criterion_periodic hg α φ hφ hcrit
  have hQ : 1 ≤ (g - 1) * g ^ k := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  have h0 := hnc (fun n => eC (α * Phi g (k + 1) φ n)) ⟨_, hQ, hper⟩
  have h1 : Tendsto (fun N : ℕ => (1 / (N : ℂ)) * ∑ n ∈ range N,
      eC (α * Phi g (k + 1) φ n) * (starRingEnd ℂ) (eC (α * Phi g (k + 1) φ n))) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (hone N hN).symm
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

end CriterionIff

end D12Finish2
end DigitSums

#print axioms DigitSums.D12Finish2.pc_eq_s2
#print axioms DigitSums.D12Finish2.block_step_one
#print axioms DigitSums.D12Finish2.bad_c_proportion
#print axioms DigitSums.D12Finish2.bad_d_proportion
#print axioms DigitSums.D12Finish2.bad_e_proportion
#print axioms DigitSums.D12Finish2.periodic_expand
#print axioms DigitSums.D12Finish2.noCorr_of_not_criterion
#print axioms DigitSums.D12Finish2.criterion_iff
