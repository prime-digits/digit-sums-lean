import Mathlib
import DigitSums.D12Finish2
import DigitSums.D12Gowers

/-!
# D12: finishing pieces, third batch (work package S2)

Paper: `papers/D12-block-functions/block_functions.tex`.

Imports `DigitSums.D12Finish2` (not edited), hence `D12Finish`, `D12Blocks`, `D12Criterion`.

Imports `DigitSums.D12Gowers` (for `gowersInt`, `lemma_U2`).

* Part 1 (§8, Lemma `lem:coupled_block`): `block_step : ∀ k ≥ 1, BlockStep k`, following the
  paper's symbolic proof (reduction to the top six digits, cases A and B); the final "jump"
  step, which only involves the six top digits, is a kernel `decide` over all `N_hi < 64` and the
  four carry/borrow patterns (`jumpCheck_true`), in place of the paper's `v_2` case list.
* Part 2 (Proposition `prop:bad`): `bad_a_proportion` and `bad_b_proportion` take the explicit
  counts `D12.prop_bad_a`, `D12.prop_bad_b` to the stated powers of `X` (all four terms of (b),
  harmonic sum included), from the facts stated in the paper's proof and §4.1 (hypotheses).
* Part 3 (Theorem `thm:criterion`, last sentence, with Proposition `prop:equiv`):
  `criterion_last`. Proved: (ii) ⇒ (i) from Lemma `lem:U2` and (iii) ⇒ (i). Hypotheses (named
  `Prop`s): [BKM2023, Theorem A] for `f_t` (`BKMTheoremA`) and the paper's Theorem `thm:A`
  (`MainTheoremA`).
-/

namespace DigitSums
namespace D12Finish3

open Finset D12 D12Finish D12Crit D12Finish2

/-! ## Part 1: Lemma `lem:coupled_block` for every `k ≥ 1` -/

section BlockStepGeneral

/-- (eq:coupled_F12), first half: `h* ≥ k + 2`. -/
theorem hstar_ge (k : ℕ) : k + 2 ≤ hstar k := Nat.le_pow_clog (by norm_num) _

/-- (eq:coupled_F12), second half: `2^L ≥ 2kh* + 2k + 3`. -/
theorem powL_ge (k : ℕ) : 2 * k * hstar k + 2 * k + 3 ≤ 2 ^ Lk k :=
  Nat.le_pow_clog (by norm_num) _

/-- Splitting the popcount at position `L`. -/
theorem pc_add (f : ℕ) : ∀ (L n m : ℕ), n < 2 ^ L →
    pc (L + f) (n + 2 ^ L * m) = pc L n + pc f m := by
  intro L
  induction L with
  | zero =>
    intro n m hn
    have : n = 0 := by simpa using hn
    subst this
    simp [pc]
  | succ L ih =>
    intro n m hn
    rw [show L + 1 + f = (L + f) + 1 by omega, pc, pc]
    have e : n + 2 ^ (L + 1) * m = n + 2 * (2 ^ L * m) := by ring
    rw [e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2),
      ih (n / 2) m (by rw [pow_succ] at hn; omega)]
    ring

/-- The block split: for `0 ≤ a < 2^L`, the number `a + 2^L m` has floor `⌊m/64⌋` at `2^{L+6}`,
and its residue mod `2^{L+6}` has digit sum `s(a) + s(m mod 64)`. -/
theorem blockSplit (L : ℕ) (a m : ℤ) (ha0 : 0 ≤ a) (ha : a < 2 ^ L) :
    (a + 2 ^ L * m) / (2 ^ L * 64) = m / 64 ∧
    s2 ((a + 2 ^ L * m) % (2 ^ L * 64)).toNat = (pc L a.toNat : ℤ) + pc 6 (m % 64).toNat := by
  have hP : (0 : ℤ) < 2 ^ L := by positivity
  have hr0 : 0 ≤ m % 64 := Int.emod_nonneg _ (by norm_num)
  have hr1 : m % 64 < 64 := Int.emod_lt_of_pos _ (by norm_num)
  have hdm := Int.emod_add_mul_ediv m 64
  have hdecomp : a + 2 ^ L * m = (a + 2 ^ L * (m % 64)) + (2 ^ L * 64) * (m / 64) := by
    linear_combination (2 : ℤ) ^ L * hdm.symm
  have hlo0 : 0 ≤ a + 2 ^ L * (m % 64) := by positivity
  have hlo1 : a + 2 ^ L * (m % 64) < 2 ^ L * 64 := by nlinarith
  constructor
  · rw [hdecomp, Int.add_mul_ediv_left _ _ (by positivity), Int.ediv_eq_zero_of_lt hlo0 hlo1,
      zero_add]
  · rw [hdecomp, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hlo0 hlo1]
    obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le ha0
    obtain ⟨r', hr'⟩ := Int.eq_ofNat_of_zero_le hr0
    rw [hr']
    have e : ((a' : ℤ) + 2 ^ L * (r' : ℤ)) = ((a' + 2 ^ L * r' : ℕ) : ℤ) := by push_cast; ring
    have ha' : a' < 2 ^ L := by exact_mod_cast ha
    have hr'' : r' < 64 := by omega
    rw [e, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast,
      ← pc_eq_s2 (L + 6) _ ?_, pc_add 6 L a' r' ha']
    · push_cast; ring
    · have : 2 ^ (L + 6) = 2 ^ L * 64 := by rw [pow_add]; norm_num
      rw [this]; nlinarith

/-- The all-ones vertex `𝟏`. -/
def one (k : ℕ) : Fin k → Bool := fun _ => true

theorem absOm_one (k : ℕ) : absOm (one k) = k := by simp [absOm, one]

theorem absOm_le {k : ℕ} (ω : Fin k → Bool) : absOm ω ≤ k :=
  (card_filter_le _ _).trans (by simp)

theorem absOm_lt {k : ℕ} (ω : Fin k → Bool) (h : ω ≠ one k) : absOm ω < k := by
  have : ∃ i, ¬ ω i = true := by
    by_contra hc; push Not at hc; exact h (funext hc)
  obtain ⟨i, hi⟩ := this
  have := Finset.card_lt_card ((Finset.filter_ssubset (p := fun i => ω i = true)).2 ⟨i, mem_univ i, hi⟩)
  simpa [absOm] using this

theorem neg_one_pow_absOm {k : ℕ} (ω : Fin k → Bool) :
    (-1 : ℤ) ^ absOm ω = ∏ i, (if ω i = true then (-1 : ℤ) else 1) := by
  rw [Finset.prod_ite, prod_const, prod_const_one, mul_one]; rfl

/-- `Σ_ω (-1)^{|ω|} = 0` for `k ≥ 1`. -/
theorem sum_sign {k : ℕ} (hk : 1 ≤ k) : ∑ ω : Fin k → Bool, (-1 : ℤ) ^ absOm ω = 0 := by
  simp_rw [neg_one_pow_absOm]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (b : Bool) => if b = true then (-1 : ℤ) else 1)]
  apply Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩)
  simp

/-- If a function on `{0,1}^k` takes one value off `𝟏`, its alternating sum is
`(-1)^k (F(𝟏) - F(other))`. -/
theorem sum_sign_ite {k : ℕ} (hk : 1 ≤ k) (F : (Fin k → Bool) → ℤ) (x0 x1 : ℤ)
    (hF : ∀ ω, F ω = if ω = one k then x1 else x0) :
    ∑ ω, (-1 : ℤ) ^ absOm ω * F ω = (-1) ^ k * (x1 - x0) := by
  have : ∀ ω, (-1 : ℤ) ^ absOm ω * F ω = x0 * (-1) ^ absOm ω +
      (if ω = one k then (-1 : ℤ) ^ absOm ω * (x1 - x0) else 0) := by
    intro ω; rw [hF]; split_ifs <;> ring
  simp_rw [this]
  rw [sum_add_distrib, ← mul_sum, sum_sign hk]
  simp [absOm_one]

/-! ### The jump on the top six digits (finite check) -/

/-- `S(x) = s(x mod 64)`. -/
def S6 (x : ℤ) : ℤ := (pc 6 (x % 64).toNat : ℤ)

/-- The change of one vertex's top-six-digit contribution between `t_1` and `t_2`. -/
def Dv (N t1 t2 γ μ : ℤ) : ℤ := S6 (t2 + γ) - S6 (t1 + γ) - (S6 (N - t2 - μ) - S6 (N - t1 - μ))

/-- The jump condition for `(t_1, t_2)`: distinct, same outgoing carries `⌊(t+γ)/64⌋` and
borrows `⌊(N_hi-t-μ)/64⌋` for both vertex types, jump of size 1 or 2. -/
def okJ (N γ0 γ1 μ0 μ1 t1 t2 : ℕ) : Bool :=
  decide (t1 ≠ t2) &&
  decide (((t1 : ℤ) + γ0) / 64 = ((t2 : ℤ) + γ0) / 64) &&
  decide (((t1 : ℤ) + γ1) / 64 = ((t2 : ℤ) + γ1) / 64) &&
  decide (((N : ℤ) - t1 - μ0) / 64 = ((N : ℤ) - t2 - μ0) / 64) &&
  decide (((N : ℤ) - t1 - μ1) / 64 = ((N : ℤ) - t2 - μ1) / 64) &&
  (decide ((Dv N t1 t2 γ1 μ1 - Dv N t1 t2 γ0 μ0).natAbs = 1) ||
    decide ((Dv N t1 t2 γ1 μ1 - Dv N t1 t2 γ0 μ0).natAbs = 2))

/-- The patterns `(γ_0, γ_1, μ_0, μ_1)` of the paper's cases A (`μ_𝟏 ∈ {1,2}`) and B
(`γ_𝟏 ∈ {0,1}`): `γ_0, μ_0` are the common values off `𝟏`. -/
def combos : List (ℕ × ℕ × ℕ × ℕ) := [(0, 1, 1, 1), (0, 1, 1, 2), (0, 0, 0, 1), (0, 1, 0, 1)]

/-- The paper's `t_0`. -/
def tz (N : ℕ) : ℕ := if N < 30 then 32 else 0

def jumpCheck : Bool :=
  (List.range 64).all fun N => combos.all fun p =>
    (List.range 16).any fun a => (List.range 16).any fun b =>
      okJ N p.1 p.2.1 p.2.2.1 p.2.2.2 (tz N + a) (tz N + b)

/-- Kernel check of the jump step for all `N_hi < 64` and all four patterns. -/
theorem jumpCheck_true : jumpCheck = true := by decide +kernel


/-! ### Choice of `Y_lo` (cases A and B) -/

theorem ediv_eq_of_bounds {v P q : ℤ} (hP : 0 < P) (h1 : P * q ≤ v) (h2 : v < P * q + P) :
    v / P = q := by
  have e := Int.emod_add_mul_ediv v P
  have r0 := Int.emod_nonneg v hP.ne'
  have r1 := Int.emod_lt_of_pos v hP
  have a : v / P < q + 1 := by
    by_contra h; push Not at h; nlinarith
  have b : q - 1 < v / P := by
    by_contra h; push Not at h; nlinarith
  omega

/-- The paper's choice of `Y_lo` (case A: `max(2^L - kh* - c_𝟏, N_lo + 1)`; case B:
`N_lo - kh* - d_𝟏 + 1`) and the resulting carries `γ_ω = ⌊(Y_lo + |ω|h* + c_ω)/2^L⌋` and borrows
`μ_ω = -⌊(N_lo - Y_lo - |ω|h* - d_ω)/2^L⌋`: they take one value `(γ_0, μ_0)` off `𝟏`, and
`(γ_0, γ_1, μ_0, μ_1)` is one of the four patterns of `combos`. -/
theorem exists_Ylo (k : ℕ) (hk : 1 ≤ k) (Nlo : ℕ) (hNlo : Nlo < 2 ^ Lk k)
    (c d : (Fin k → Bool) → ℕ) (hc : ∀ ω, c ω ≤ absOm ω) (hd : ∀ ω, d ω ≤ absOm ω + 1) :
    ∃ Ylo : ℕ, Ylo < 2 ^ Lk k ∧ ∃ p ∈ combos,
      (∀ ω, ((Ylo : ℤ) + absOm ω * hstar k + c ω) / 2 ^ Lk k =
        ((if ω = one k then p.2.1 else p.1 : ℕ) : ℤ)) ∧
      (∀ ω, -(((Nlo : ℤ) - Ylo - absOm ω * hstar k - d ω) / 2 ^ Lk k) =
        ((if ω = one k then p.2.2.2 else p.2.2.1 : ℕ) : ℤ)) := by
  have hH := hstar_ge k
  have hL := powL_ge k
  have hc1 : c (one k) ≤ k := by simpa [absOm_one] using hc (one k)
  have hd1 : d (one k) ≤ k + 1 := by simpa [absOm_one] using hd (one k)
  have hJ : ∀ ω, absOm ω * hstar k ≤ k * hstar k := fun ω => Nat.mul_le_mul_right _ (absOm_le ω)
  have hJ' : ∀ ω, ω ≠ one k → absOm ω * hstar k + hstar k ≤ k * hstar k := fun ω h => by
    have := Nat.mul_le_mul_right (hstar k) (absOm_lt ω h : absOm ω + 1 ≤ k)
    rwa [Nat.succ_mul] at this
  have hJ1 : absOm (one k) * hstar k = k * hstar k := by rw [absOm_one]
  have hcω : ∀ ω, ω ≠ one k → c ω + 1 ≤ k := fun ω h => (hc ω).trans_lt (absOm_lt ω h)
  have hdω : ∀ ω, ω ≠ one k → d ω ≤ k := fun ω h => by
    have := hd ω; have := absOm_lt ω h; omega
  have hKH : 2 * k * hstar k = 2 * (k * hstar k) := by ring
  have hHK : hstar k ≤ k * hstar k := Nat.le_mul_of_pos_left _ hk
  have ecast : ∀ ω : Fin k → Bool, ((absOm ω : ℤ) * (hstar k : ℤ)) = ((absOm ω * hstar k : ℕ) : ℤ) :=
    fun ω => by push_cast; ring
  simp_rw [ecast]
  rw [show (2 : ℤ) ^ Lk k = ((2 ^ Lk k : ℕ) : ℤ) by push_cast; rfl]
  have hP0 : 0 < 2 ^ Lk k := by positivity
  generalize 2 ^ Lk k = P at *
  generalize k * hstar k = KH at *
  have hPz : (0 : ℤ) < P := by exact_mod_cast hP0
  by_cases hA : Nlo + KH + k + 1 < P + hstar k
  · -- Case A
    set Ylo := max (P - KH - c (one k)) (Nlo + 1) with hYlo
    refine ⟨Ylo, by omega, (0, 1, 1, if Ylo + KH + d (one k) ≤ Nlo + P then 1 else 2), ?_, ?_, ?_⟩
    · split_ifs <;> simp [combos]
    · intro ω
      by_cases hω : ω = one k
      · subst hω; rw [if_pos rfl, hJ1]
        apply ediv_eq_of_bounds hPz <;> push_cast <;> omega
      · rw [if_neg hω]
        have := hJ' ω hω; have := hcω ω hω
        apply ediv_eq_of_bounds hPz <;> push_cast <;> omega
    · intro ω
      by_cases hω : ω = one k
      · subst hω; rw [if_pos rfl, hJ1]
        split_ifs with h
        · rw [neg_eq_iff_eq_neg]; apply ediv_eq_of_bounds hPz <;> push_cast <;> omega
        · rw [neg_eq_iff_eq_neg]; apply ediv_eq_of_bounds hPz <;> push_cast <;> omega
      · rw [if_neg hω]
        have := hJ' ω hω; have := hdω ω hω
        rw [neg_eq_iff_eq_neg]; apply ediv_eq_of_bounds hPz <;> push_cast <;> omega
  · -- Case B
    set Ylo := Nlo - KH - d (one k) + 1 with hYlo
    refine ⟨Ylo, by omega, (0, if Ylo + KH + c (one k) < P then 0 else 1, 0, 1), ?_, ?_, ?_⟩
    · split_ifs <;> simp [combos]
    · intro ω
      by_cases hω : ω = one k
      · subst hω; rw [if_pos rfl, hJ1]
        split_ifs with h
        · apply ediv_eq_of_bounds hPz <;> push_cast <;> omega
        · apply ediv_eq_of_bounds hPz <;> push_cast <;> omega
      · rw [if_neg hω]
        have := hJ' ω hω; have := hcω ω hω
        apply ediv_eq_of_bounds hPz <;> push_cast <;> omega
    · intro ω
      by_cases hω : ω = one k
      · subst hω; rw [if_pos rfl, hJ1]
        rw [neg_eq_iff_eq_neg]; apply ediv_eq_of_bounds hPz <;> push_cast <;> omega
      · rw [if_neg hω]
        have := hJ' ω hω; have := hdω ω hω
        rw [neg_eq_iff_eq_neg]; apply ediv_eq_of_bounds hPz <;> push_cast <;> omega

/-! ### Reduction to the top six digits -/

theorem two_pow_Bk (k : ℕ) : (2 : ℤ) ^ Bk k = 2 ^ Lk k * 64 := by
  rw [Bk, pow_add]; norm_num

/-- `u_ω(Y_lo + 2^L t) = a_ω + 2^L (t + γ_ω)` with `a_ω = (Y_lo + |ω|h* + c_ω) mod 2^L`: outgoing
carry `⌊(t + γ_ω)/64⌋` and digit sum `s(a_ω) + S(t + γ_ω)`. -/
theorem u_split (k : ℕ) (c : (Fin k → Bool) → ℕ) (Ylo t : ℕ) (ω : Fin k → Bool) :
    uOm k c (Ylo + 2 ^ Lk k * t) ω / 2 ^ Bk k =
      ((t : ℤ) + ((Ylo : ℤ) + absOm ω * hstar k + c ω) / 2 ^ Lk k) / 64 ∧
    s2 ((uOm k c (Ylo + 2 ^ Lk k * t) ω) % 2 ^ Bk k).toNat =
      (pc (Lk k) ((((Ylo : ℤ) + absOm ω * hstar k + c ω) % 2 ^ Lk k).toNat) : ℤ) +
      S6 ((t : ℤ) + ((Ylo : ℤ) + absOm ω * hstar k + c ω) / 2 ^ Lk k) := by
  have e := Int.emod_add_mul_ediv ((Ylo : ℤ) + absOm ω * hstar k + c ω) (2 ^ Lk k)
  have hu : uOm k c (Ylo + 2 ^ Lk k * t) ω =
      ((Ylo : ℤ) + absOm ω * hstar k + c ω) % 2 ^ Lk k +
        2 ^ Lk k * ((t : ℤ) + ((Ylo : ℤ) + absOm ω * hstar k + c ω) / 2 ^ Lk k) := by
    unfold uOm; push_cast; linear_combination -e
  rw [hu, two_pow_Bk]
  exact blockSplit (Lk k) _ _ (Int.emod_nonneg _ (by positivity))
    (Int.emod_lt_of_pos _ (by positivity))

/-- `n_ω(Y_lo + 2^L t) = a'_ω + 2^L (N_hi - t - μ_ω)` with
`μ_ω = -⌊(N_lo - Y_lo - |ω|h* - d_ω)/2^L⌋`. -/
theorem n_split (k NI Nlo Nhi : ℕ) (hN : NI = Nlo + 2 ^ Lk k * Nhi) (d : (Fin k → Bool) → ℕ)
    (Ylo t : ℕ) (ω : Fin k → Bool) :
    nOm k NI d (Ylo + 2 ^ Lk k * t) ω / 2 ^ Bk k =
      ((Nhi : ℤ) - t - -(((Nlo : ℤ) - Ylo - absOm ω * hstar k - d ω) / 2 ^ Lk k)) / 64 ∧
    s2 ((nOm k NI d (Ylo + 2 ^ Lk k * t) ω) % 2 ^ Bk k).toNat =
      (pc (Lk k) ((((Nlo : ℤ) - Ylo - absOm ω * hstar k - d ω) % 2 ^ Lk k).toNat) : ℤ) +
      S6 ((Nhi : ℤ) - t - -(((Nlo : ℤ) - Ylo - absOm ω * hstar k - d ω) / 2 ^ Lk k)) := by
  have e := Int.emod_add_mul_ediv ((Nlo : ℤ) - Ylo - absOm ω * hstar k - d ω) (2 ^ Lk k)
  have hn : nOm k NI d (Ylo + 2 ^ Lk k * t) ω =
      ((Nlo : ℤ) - Ylo - absOm ω * hstar k - d ω) % 2 ^ Lk k +
        2 ^ Lk k * ((Nhi : ℤ) - t - -(((Nlo : ℤ) - Ylo - absOm ω * hstar k - d ω) / 2 ^ Lk k)) := by
    unfold nOm; rw [hN]; push_cast; linear_combination -e
  rw [hn, two_pow_Bk]
  exact blockSplit (Lk k) _ _ (Int.emod_nonneg _ (by positivity))
    (Int.emod_lt_of_pos _ (by positivity))

/-- **Lemma `lem:coupled_block`** (D12 §8, Lemma 8.5, label `lem:coupled_block`) for every
`k ≥ 1`, with the paper's `r_k`, `h*`, `L`, `B_k = L + 6` (statement `D12Finish2.BlockStep`).
The proof follows the paper: `Y_i = Y_lo + 2^L t_i` with the paper's `Y_lo` (cases A and B,
`exists_Ylo`), reduction of every vertex to its top six digits (`u_split`, `n_split`), the
alternating sum over `{0,1}^k` leaving `(-1)^k` times the difference between the vertex `𝟏` and the
others (`sum_sign_ite`); the remaining six-digit jump is a kernel check over `N_hi < 64`
(`jumpCheck_true`, in place of the paper's `v_2` case list). Covered: every `k ≥ 1`. -/
theorem block_step (k : ℕ) (hk : 1 ≤ k) : BlockStep k := by
  intro NI hNI c d hc hd
  have hBk : (2 : ℕ) ^ Bk k = 2 ^ Lk k * 64 := by exact_mod_cast two_pow_Bk k
  have hPpos : 0 < 2 ^ Lk k := by positivity
  have hNhi : NI / 2 ^ Lk k < 64 := by
    rw [Nat.div_lt_iff_lt_mul hPpos]; rw [hBk] at hNI; linarith
  have hNI_eq : NI = NI % 2 ^ Lk k + 2 ^ Lk k * (NI / 2 ^ Lk k) := (Nat.mod_add_div NI _).symm
  obtain ⟨Ylo, hYlo, p, hp, hγ, hμ⟩ :=
    exists_Ylo k hk (NI % 2 ^ Lk k) (Nat.mod_lt _ hPpos) c d hc hd
  have hall := jumpCheck_true
  simp only [jumpCheck, List.all_eq_true, List.mem_range, List.any_eq_true] at hall
  obtain ⟨a, ha, b, hb, hok⟩ := hall (NI / 2 ^ Lk k) hNhi p hp
  simp only [okJ, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hne, f1⟩, f2⟩, f3⟩, f4⟩, hjump⟩ := hok
  set Nhi := NI / 2 ^ Lk k with hNhidef
  set Nlo := NI % 2 ^ Lk k with hNlodef
  set t1 := tz Nhi + a with ht1
  set t2 := tz Nhi + b with ht2
  have ht1le : t1 ≤ 47 := by simp only [ht1, tz]; split_ifs <;> omega
  have ht2le : t2 ≤ 47 := by simp only [ht2, tz]; split_ifs <;> omega
  have hYlt : ∀ t, t ≤ 47 → Ylo + 2 ^ Lk k * t < 2 ^ Bk k := by
    intro t ht; rw [hBk]; nlinarith
  refine ⟨Ylo + 2 ^ Lk k * t1, Ylo + 2 ^ Lk k * t2, hYlt t1 ht1le, hYlt t2 ht2le, ?_, ?_, ?_, ?_⟩
  · intro h
    exact hne (Nat.eq_of_mul_eq_mul_left hPpos (Nat.add_left_cancel h))
  · intro ω
    rw [(u_split k c Ylo t1 ω).1, (u_split k c Ylo t2 ω).1, hγ ω]
    split_ifs <;> omega
  · intro ω
    rw [(n_split k NI Nlo Nhi hNI_eq d Ylo t1 ω).1, (n_split k NI Nlo Nhi hNI_eq d Ylo t2 ω).1,
      hμ ω]
    split_ifs <;> omega
  · have hdiff : Psi k NI c d (Ylo + 2 ^ Lk k * t2) - Psi k NI c d (Ylo + 2 ^ Lk k * t1) =
        ∑ ω, (-1 : ℤ) ^ absOm ω *
          Dv Nhi t1 t2 ((if ω = one k then p.2.1 else p.1 : ℕ) : ℤ)
            ((if ω = one k then p.2.2.2 else p.2.2.1 : ℕ) : ℤ) := by
      unfold Psi
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun ω _ => ?_
      rw [(u_split k c Ylo t1 ω).2, (u_split k c Ylo t2 ω).2,
        (n_split k NI Nlo Nhi hNI_eq d Ylo t1 ω).2, (n_split k NI Nlo Nhi hNI_eq d Ylo t2 ω).2,
        hγ ω, hμ ω]
      unfold Dv
      ring
    rw [hdiff, sum_sign_ite hk _ (Dv Nhi t1 t2 p.1 p.2.2.1) (Dv Nhi t1 t2 p.2.1 p.2.2.2)
      (fun ω => by split_ifs <;> rfl)]
    rw [Int.natAbs_mul, Int.natAbs_pow]
    simpa using hjump

end BlockStepGeneral

/-! ## Part 2: Proposition `prop:bad` (a) and (b), from the explicit counts to powers of `X`

Notation as in `D12Finish2` Part 2: `x = δL`, so `X^{cδ} = g^{cx}`; `len = |I'|`. -/

section BadAB

variable {g : ℕ}

/-- The real-number core of `prop:bad`(a): with `a = g^W`, `h = H_cut = g^{2ρ}`, `η = h/a`,
`P = g^{e_j}`, `b = g^{b_j}`, `Q = g^B = Pb`, `G' = g^{r+2+1.25ρ+ρ₁}`, the explicit count of
`D12.prop_bad_a` is at most `90 |I'| τ S G' h²`. Uses `h ≤ a` (`2ρ ≤ W`), `a^9 ≤ b`
(`b_j ≥ 9W`), `Pτ ≥ 1` (`g^{-e_j} ≤ τ`) and `Q ≤ 2SG'|I'|`. -/
theorem bad_a_real (len τ a h b P Q S G' : ℝ) (hlen : 0 ≤ len) (hτ : 0 ≤ τ) (ha : 1 ≤ a)
    (hh : 1 ≤ h) (hha : h ≤ a) (hb : a ^ 9 ≤ b) (hP : 0 < P) (hQ : Q = P * b)
    (hPτ : 1 ≤ P * τ) (hS : 1 ≤ S) (hG' : 1 ≤ G') (hQlen : Q ≤ 2 * S * G' * len) :
    2 * h * a * (len * (2 * (h / a) * (2 * P * τ + 2 * (h / a) + 1) / P)
        + len * (2 * P * τ + 2 * (h / a) + 1) * ((a * h) * S) / Q
        + Q * (2 * (h / a) * (2 * P * τ + 2 * (h / a) + 1) / P)
        + (2 * P * τ + 2 * (h / a) + 1)) ≤ 90 * len * τ * S * G' * h ^ 2 := by
  have ha0 : 0 < a := by linarith
  set η := h / a with hη
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 := by rw [hη, div_le_one ha0]; exact hha
  set J := 2 * P * τ + 2 * η + 1 with hJ
  have hJ5 : J ≤ 5 * (P * τ) := by linarith
  have hJ0 : 0 ≤ J := by positivity
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have ha2 : a ^ 2 ≤ b := le_trans (pow_le_pow_right₀ ha (by norm_num)) hb
  have ha1b : a ≤ b * h := by
    have : a ≤ a ^ 9 := by
      calc a = a ^ 1 := (pow_one a).symm
        _ ≤ a ^ 9 := pow_le_pow_right₀ ha (by norm_num)
    nlinarith
  -- the four terms
  have T1 : len * (2 * η * J / P) ≤ 10 * len * η * τ := by
    have : 2 * η * J / P ≤ 10 * η * τ := by
      rw [div_le_iff₀ hP]; nlinarith
    nlinarith
  have T2 : len * J * ((a * h) * S) / Q ≤ 5 * len * τ * S * η := by
    rw [hQ, div_le_iff₀ (by positivity), hη]
    have e : 5 * len * τ * S * (h / a) * (P * b) = 5 * len * τ * S * h * P * b / a := by ring
    rw [e, le_div_iff₀ ha0]
    have h1 : len * J * (a * h * S) * a ≤ len * (5 * (P * τ)) * (a * h * S) * a := by
      have : 0 ≤ len * (a * h * S) * a := by positivity
      nlinarith
    have h2 : len * (5 * (P * τ)) * (a * h * S) * a ≤ 5 * len * τ * S * h * P * b := by
      have : 0 ≤ 5 * len * τ * S * h * P := by positivity
      have := mul_le_mul_of_nonneg_left ha2 this
      nlinarith
    linarith
  have T3 : Q * (2 * η * J / P) ≤ 10 * Q * η * τ := by
    have : 2 * η * J / P ≤ 10 * η * τ := by
      rw [div_le_iff₀ hP]; nlinarith
    have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
    nlinarith
  have T4 : J ≤ 5 * Q * η * τ := by
    have hPQ : P ≤ Q * η := by
      rw [hQ, hη]
      have : P * b * (h / a) = P * (b * h) / a := by ring
      rw [this, le_div_iff₀ ha0]; nlinarith
    nlinarith
  have hQη : Q * η * τ ≤ 2 * S * G' * len * η * τ := by
    have : 0 ≤ η * τ := by positivity
    nlinarith
  have hSG : 1 ≤ S * G' := by nlinarith
  have hsum : len * (2 * η * J / P) + len * J * ((a * h) * S) / Q + Q * (2 * η * J / P) + J
      ≤ 45 * len * τ * η * S * G' := by
    have e1 : 10 * len * η * τ ≤ 10 * len * τ * η * S * G' := by
      have : 0 ≤ len * η * τ := by positivity
      nlinarith
    have e2 : 5 * len * τ * S * η ≤ 5 * len * τ * η * S * G' := by
      have : 0 ≤ len * τ * S * η := by positivity
      nlinarith
    nlinarith
  have hfinal : 2 * h * a * (45 * len * τ * η * S * G') = 90 * len * τ * S * G' * h ^ 2 := by
    rw [hη]; field_simp; ring
  calc _ ≤ 2 * h * a * (45 * len * τ * η * S * G') := by
        apply mul_le_mul_of_nonneg_left hsum; positivity
    _ = _ := hfinal

open Classical in
/-- **Proposition `prop:bad`(a)** (D12 §4, label `prop:bad`), for one `j`, from the explicit count
`D12.prop_bad_a` to the stated power: with `H_cut = g^{2ρ}`, `τ = g^{-⌊0.2δL⌋}`, the number of
`d' ∈ I'` with `d = Sd'` `j`-bad is `≤ 90 g^{r+3} X^{-0.089δ} |I'|`. Summing over the `≤ s`
values of `j` gives the paper's `≪_{g,r} s X^{-0.089δ}`.
Hypotheses (the facts stated in the paper's proof and in §4.1): `S ≤ Y_0 = X^{0.005δ}`,
`ρ ≤ 0.02δL`, `ρ₁ ≤ 0.0005δL`, `2ρ ≤ W` (from `ρ ≤ 0.02δL`, `W = ⌊δL⌋`), `b_j ≥ 9W`, `b_j ≤ B`,
`⌊0.2δL⌋ ≤ e_j = B - b_j` (the paper's `g^{-e_j} ≤ τ`), and `g^B ≤ 2Sg^{r+2+1.25ρ+ρ₁}|I'|`. -/
theorem bad_a_proportion (hg : 2 ≤ g) (r ρ ρ₁ W B bj S : ℕ) (hS1 : 1 ≤ S) (A : ℤ) (len : ℕ)
    (x : ℝ) (hS : (S : ℝ) ≤ (g : ℝ) ^ (0.005 * x)) (hρ : (ρ : ℝ) ≤ 0.02 * x)
    (hρ₁ : (ρ₁ : ℝ) ≤ 0.0005 * x) (hρW : 2 * ρ ≤ W) (hbj : 9 * W ≤ bj) (hB : bj ≤ B)
    (hτe : ⌊0.2 * x⌋ ≤ ((B - bj : ℕ) : ℤ))
    (hlenB : ((g ^ B : ℕ) : ℝ) ≤
      2 * S * ((g : ℝ) ^ (r + 2) * (g : ℝ) ^ (1.25 * ρ + ρ₁ : ℝ)) * len) :
    (({d' ∈ Ico A (A + len) | ∃ K ∈ Icc (1 : ℤ) (g ^ W),
        nz ((K : ℝ) * S * d' / (g ^ bj : ℕ)) (1 / (g ^ W : ℕ)) ∧
        ∃ h ∈ hset (g ^ (2 * ρ)), nz (((h * K : ℤ) : ℝ) * S * d' / (g ^ B : ℕ))
          ((g : ℝ) ^ (-(⌊0.2 * x⌋ : ℝ)))} : Finset ℤ).card : ℝ)
      ≤ 90 * (g : ℝ) ^ (r + 3) * (g : ℝ) ^ (-0.089 * x) * len := by
  set τ : ℝ := (g : ℝ) ^ (-(⌊0.2 * x⌋ : ℝ)) with hτdef
  have hG : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hG1 : (1 : ℝ) ≤ g := by exact_mod_cast (by omega : 1 ≤ g)
  have hτ0 : 0 ≤ τ := (Real.rpow_pos_of_pos hG _).le
  have hc := prop_bad_a g B bj W (g ^ (2 * ρ)) S hg hS1 hB A len τ hτ0
  set G' : ℝ := (g : ℝ) ^ (r + 2) * (g : ℝ) ^ (1.25 * ρ + ρ₁ : ℝ) with hG'def
  have hx : 0 ≤ x := by
    by_contra h; push Not at h; have := Nat.cast_nonneg (α := ℝ) ρ; linarith
  have hG'1 : 1 ≤ G' := by
    have h1 : (1 : ℝ) ≤ (g : ℝ) ^ (r + 2) := one_le_pow₀ hG1
    have h2 : (1 : ℝ) ≤ (g : ℝ) ^ (1.25 * ρ + ρ₁ : ℝ) := Real.one_le_rpow hG1 (by positivity)
    nlinarith
  have hPτ : 1 ≤ ((g ^ (B - bj) : ℕ) : ℝ) * τ := by
    rw [hτdef]; push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_add hG]
    apply Real.one_le_rpow hG1
    have : ((⌊0.2 * x⌋ : ℤ) : ℝ) ≤ ((B - bj : ℕ) : ℝ) := by exact_mod_cast hτe
    linarith
  have hcore := bad_a_real len τ ((g ^ W : ℕ) : ℝ) ((g ^ (2 * ρ) : ℕ) : ℝ) ((g ^ bj : ℕ) : ℝ)
    ((g ^ (B - bj) : ℕ) : ℝ) ((g ^ B : ℕ) : ℝ) S G' (Nat.cast_nonneg _) hτ0
    (by exact_mod_cast Nat.one_le_pow _ _ (by omega))
    (by exact_mod_cast Nat.one_le_pow _ _ (by omega))
    (by exact_mod_cast Nat.pow_le_pow_right (by omega) hρW)
    (by rw [← Nat.cast_pow, ← pow_mul]; exact_mod_cast Nat.pow_le_pow_right (by omega)
          (by omega))
    (by exact_mod_cast Nat.pow_pos (by omega : 0 < g))
    (by rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hB])
    hPτ (by exact_mod_cast hS1) hG'1 hlenB
  have hstep := hc.trans hcore
  -- `90 |I'| τ S G' h² = (90/64) |I'| (64 g^{r+2} S τ g^{5.25ρ+ρ₁})`
  have hh2 : (((g ^ (2 * ρ) : ℕ) : ℝ)) ^ 2 * (g : ℝ) ^ (1.25 * ρ + ρ₁ : ℝ) =
      (g : ℝ) ^ (5.25 * ρ + ρ₁ : ℝ) := by
    push_cast
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add hG]
    congr 1; push_cast; ring
  have hexp := D12Finish.bad_a_exponent hg r ρ ρ₁ x S (Nat.cast_nonneg _) hS hρ hρ₁
  have e : 90 * (len : ℝ) * τ * S * G' * (((g ^ (2 * ρ) : ℕ) : ℝ)) ^ 2 =
      (90 / 64) * len * (64 * (g : ℝ) ^ (r + 2) * S * τ * (g : ℝ) ^ (5.25 * ρ + ρ₁ : ℝ)) := by
    rw [← hh2, hG'def]; ring
  rw [e] at hstep
  refine hstep.trans ?_
  have hl : (0 : ℝ) ≤ 90 / 64 * len := by positivity
  calc (90 / 64) * (len : ℝ) * (64 * (g : ℝ) ^ (r + 2) * S * τ * (g : ℝ) ^ (5.25 * ρ + ρ₁ : ℝ))
      ≤ (90 / 64) * len * (64 * (g : ℝ) ^ (r + 3) * (g : ℝ) ^ (-0.089 * x)) :=
        mul_le_mul_of_nonneg_left hexp hl
    _ = _ := by ring

/-- The harmonic sum `Σ_{K=1}^n 1/K ≤ 1 + log n` (used in `prop:bad`(b)). -/
theorem harmonic_Icc_le (n : ℕ) : ∑ i ∈ Icc 1 n, (1 / (i : ℝ)) ≤ 1 + Real.log n := by
  have := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at this
  push_cast at this
  simpa [one_div] using this

/-- `1 + W log g ≤ 11 g^{0.0945x}` for `0 ≤ W ≤ x`. -/
theorem log_factor (hg : 2 ≤ g) (W x : ℝ) (hW0 : 0 ≤ W) (hW : W ≤ x) :
    1 + W * Real.log g ≤ 11 * (g : ℝ) ^ (0.0945 * x) := by
  have hG : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hl : 0 ≤ Real.log g := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ g))
  rw [Real.rpow_def_of_pos hG]
  have := Real.add_one_le_exp (Real.log g * (0.0945 * x))
  have hx : 0 ≤ x := le_trans hW0 hW
  have : W * Real.log g ≤ x * Real.log g := mul_le_mul_of_nonneg_right hW hl
  nlinarith [mul_nonneg hx hl]

set_option maxHeartbeats 2000000 in
-- a long real-arithmetic proof (four separate estimates); no kernel computation
/-- The count of `prop:bad`(b) for one prime `p ∣ g`, summed over `K ≤ g^W` (including the
harmonic sum), divided by `|I'|`: with `P0 = p^{e_p t} ≥ 2^t`, `M = P0 g^{b_2}`,
`Δ = g^{b_2 - W}`, the sum is `≤ (8·2^{-t} + (6g + 44g^4) X^{-0.9δ}) |I'|`. The four terms are the
paper's `8p^{-e_pt}`, `4Sg^{2W-b_2}`, `4(1 + W log g)g^{b_2-W}/D'`, `2Sg^W/D'`. -/
theorem bad_b_perp (hg : 2 ≤ g) (W b2 t S ρ ρ₁ : ℕ) (hS1 : 1 ≤ S) (D' x lD len P0 : ℝ)
    (hP0 : (2 : ℝ) ^ t ≤ P0) (hlen : D' ≤ 2 * S * len) (hD : D' = (g : ℝ) ^ lD)
    (hlD : 20 * x - 1 ≤ lD) (hb2lo : lD ≤ b2) (hb2hi : (b2 : ℝ) ≤ lD + 3 + 0.25 * ρ + ρ₁)
    (hx : 0 ≤ x) (hW : (W : ℝ) ≤ x) (hW' : x - 1 ≤ W) (hρ : (ρ : ℝ) ≤ 0.02 * x)
    (hρ₁ : (ρ₁ : ℝ) ≤ 0.0005 * x) (hS : (S : ℝ) ≤ (g : ℝ) ^ (0.005 * x)) :
    ∑ K ∈ Icc 1 (g ^ W), (2 * K * D' / (P0 * (g : ℝ) ^ b2) + 1)
        * (2 * ((g : ℝ) ^ b2 / (g : ℝ) ^ W) / (K * S) + 1)
      ≤ (8 * ((2 : ℝ) ^ t)⁻¹ + (6 * g + 44 * (g : ℝ) ^ 4) * (g : ℝ) ^ (-0.9 * x)) * len := by
  have hG : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hG1 : (1 : ℝ) ≤ g := by exact_mod_cast (by omega : 1 ≤ g)
  have hS0 : (1 : ℝ) ≤ S := by exact_mod_cast hS1
  have h2t : (0 : ℝ) < 2 ^ t := by positivity
  have hP0pos : 0 < P0 := lt_of_lt_of_le h2t hP0
  have hP01 : 1 ≤ P0 := le_trans (one_le_pow₀ (by norm_num)) hP0
  have hD0 : 0 < D' := by rw [hD]; exact Real.rpow_pos_of_pos hG _
  have hlen0 : 0 ≤ len := by
    have : 0 < 2 * (S : ℝ) * len := lt_of_lt_of_le hD0 hlen
    by_contra h; push Not at h; nlinarith
  set gb := (g : ℝ) ^ b2 with hgb
  set gW := (g : ℝ) ^ W with hgW
  have hgb0 : 0 < gb := by positivity
  have hgW0 : 0 < gW := by positivity
  have hgbR : gb = (g : ℝ) ^ (b2 : ℝ) := (Real.rpow_natCast _ _).symm
  have hgWR : gW = (g : ℝ) ^ (W : ℝ) := (Real.rpow_natCast _ _).symm
  set m := (-0.9 * x) with hm
  have hgm0 : 0 < (g : ℝ) ^ m := Real.rpow_pos_of_pos hG _
  -- termwise identity
  have hterm : ∀ K ∈ Icc 1 (g ^ W), (2 * (K : ℝ) * D' / (P0 * gb) + 1)
        * (2 * (gb / gW) / (K * S) + 1)
      = 4 * D' * (gb / gW) / (P0 * gb * S) + (2 * D' / (P0 * gb)) * K
        + (2 * (gb / gW) / S) * (1 / (K : ℝ)) + 1 := by
    intro K hK
    rw [mem_Icc] at hK
    have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    field_simp
    ring
  rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const,
    sum_const, ← mul_sum, ← mul_sum, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul,
    nsmul_eq_mul, mul_one]
  have hn : ((g ^ W : ℕ) : ℝ) = gW := by push_cast; rfl
  rw [hn]
  -- (i)
  have T1 : gW * (4 * D' * (gb / gW) / (P0 * gb * S)) ≤ 8 * ((2 : ℝ) ^ t)⁻¹ * len := by
    have e : gW * (4 * D' * (gb / gW) / (P0 * gb * S)) = 4 * D' / (P0 * S) := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have : 4 * D' ≤ 8 * len * S := by linarith
    have h3 : 8 * len * S ≤ 8 * ((2 : ℝ) ^ t)⁻¹ * len * (P0 * S) := by
      have : 1 ≤ ((2 : ℝ) ^ t)⁻¹ * P0 := by
        rw [inv_mul_eq_div, le_div_iff₀ h2t]; linarith
      have hls : 0 ≤ 8 * len * S := by positivity
      nlinarith
    linarith
  -- (ii)
  have hsumK : ∑ K ∈ Icc 1 (g ^ W), (K : ℝ) ≤ gW * gW := by
    calc ∑ K ∈ Icc 1 (g ^ W), (K : ℝ) ≤ ∑ K ∈ Icc 1 (g ^ W), gW :=
          sum_le_sum fun K hK => by
            rw [mem_Icc] at hK; rw [← hn]; exact_mod_cast hK.2
      _ = gW * gW := by rw [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, hn]
  have hbt := D12Finish.bad_b_terms hg x W b2 lD S hx hW (by linarith) hS (by linarith)
  have hSx : (S : ℝ) * (g : ℝ) ^ (-18 * x) ≤ (g : ℝ) ^ m := by
    calc (S : ℝ) * (g : ℝ) ^ (-18 * x) ≤ (g : ℝ) ^ (0.005 * x) * (g : ℝ) ^ (-18 * x) := by
          gcongr
      _ = (g : ℝ) ^ (0.005 * x + -18 * x) := (Real.rpow_add hG _ _).symm
      _ ≤ (g : ℝ) ^ m := Real.rpow_le_rpow_of_exponent_le hG1 (by rw [hm]; linarith)
  have T2 : 2 * D' / (P0 * gb) * ∑ K ∈ Icc 1 (g ^ W), (K : ℝ) ≤ 4 * g * (g : ℝ) ^ m * len := by
    have hc0 : 0 ≤ 2 * D' / (P0 * gb) := by positivity
    have e1 : 2 * D' / (P0 * gb) * (gW * gW) ≤ 4 * S * len * (gW * gW / gb) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : 2 * D' * (gW * gW) ≤ 4 * S * len * (gW * gW) := by
        have : 0 ≤ gW * gW := by positivity
        nlinarith
      have e : 4 * S * len * (gW * gW / gb) * (P0 * gb) = 4 * S * len * (gW * gW) * P0 := by
        field_simp
      rw [e]
      have : 0 ≤ 4 * S * len * (gW * gW) := by positivity
      nlinarith
    have e2 : gW * gW / gb = (g : ℝ) ^ (2 * (W : ℝ) - b2) := by
      rw [hgWR, hgbR, ← Real.rpow_add hG, ← Real.rpow_sub hG]; ring_nf
    have e3 : 4 * S * len * (gW * gW / gb) ≤ 4 * g * (g : ℝ) ^ m * len := by
      rw [e2]
      have := hbt.1
      have : (S : ℝ) * (g : ℝ) ^ (2 * (W : ℝ) - b2) ≤ g * (g : ℝ) ^ m := by
        calc (S : ℝ) * (g : ℝ) ^ (2 * (W : ℝ) - b2) ≤ S * (g * (g : ℝ) ^ (-18 * x)) := by gcongr
          _ = g * (S * (g : ℝ) ^ (-18 * x)) := by ring
          _ ≤ g * (g : ℝ) ^ m := by gcongr
      nlinarith
    calc 2 * D' / (P0 * gb) * ∑ K ∈ Icc 1 (g ^ W), (K : ℝ) ≤ 2 * D' / (P0 * gb) * (gW * gW) :=
          mul_le_mul_of_nonneg_left hsumK hc0
      _ ≤ _ := e1.trans e3
  -- (iii)
  have hH := harmonic_Icc_le (g ^ W)
  rw [hn, hgWR, Real.log_rpow hG] at hH
  have hlog := log_factor hg W x (Nat.cast_nonneg _) hW
  have hΔD : gb / gW / D' ≤ (g : ℝ) ^ (4 + -0.9945 * x) := by
    rw [hgbR, hgWR, hD, ← Real.rpow_sub hG, ← Real.rpow_sub hG]
    exact Real.rpow_le_rpow_of_exponent_le hG1 (by linarith)
  have T3 : 2 * (gb / gW) / S * ∑ K ∈ Icc 1 (g ^ W), (1 / (K : ℝ))
      ≤ 44 * (g : ℝ) ^ 4 * (g : ℝ) ^ m * len := by
    have hc0 : 0 ≤ 2 * (gb / gW) / S := by positivity
    have e1 : 2 * (gb / gW) / S ≤ 4 * len * (gb / gW / D') := by
      rw [div_le_iff₀ (by positivity)]
      have e : 4 * len * (gb / gW / D') * S = (gb / gW) * (4 * len * S / D') := by
        field_simp
      rw [e]
      have h2 : 2 ≤ 4 * len * S / D' := by rw [le_div_iff₀ hD0]; linarith
      have h0 : 0 ≤ gb / gW := by positivity
      have := mul_le_mul_of_nonneg_left h2 h0
      linarith
    have hH' : ∑ K ∈ Icc 1 (g ^ W), (1 / (K : ℝ)) ≤ 11 * (g : ℝ) ^ (0.0945 * x) := by
      linarith
    have hprod : (gb / gW / D') * (11 * (g : ℝ) ^ (0.0945 * x)) ≤ 11 * (g : ℝ) ^ 4 * (g : ℝ) ^ m := by
      calc (gb / gW / D') * (11 * (g : ℝ) ^ (0.0945 * x))
          ≤ (g : ℝ) ^ (4 + -0.9945 * x) * (11 * (g : ℝ) ^ (0.0945 * x)) := by
            gcongr
        _ = 11 * (g : ℝ) ^ ((4 : ℝ) + m) := by
            rw [mul_left_comm, ← Real.rpow_add hG, hm]; ring_nf
        _ = 11 * (g : ℝ) ^ 4 * (g : ℝ) ^ m := by
            rw [Real.rpow_add hG]; norm_num; ring
    have hsum0 : 0 ≤ ∑ K ∈ Icc 1 (g ^ W), (1 / (K : ℝ)) := sum_nonneg fun K _ => by positivity
    calc 2 * (gb / gW) / S * ∑ K ∈ Icc 1 (g ^ W), (1 / (K : ℝ))
        ≤ 4 * len * (gb / gW / D') * ∑ K ∈ Icc 1 (g ^ W), (1 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_right e1 hsum0
      _ ≤ 4 * len * (gb / gW / D') * (11 * (g : ℝ) ^ (0.0945 * x)) := by
          apply mul_le_mul_of_nonneg_left hH'; positivity
      _ = 4 * len * ((gb / gW / D') * (11 * (g : ℝ) ^ (0.0945 * x))) := by ring
      _ ≤ 4 * len * (11 * (g : ℝ) ^ 4 * (g : ℝ) ^ m) := by
          apply mul_le_mul_of_nonneg_left hprod; positivity
      _ = _ := by ring
  -- (iv)
  have T4 : gW ≤ 2 * g * (g : ℝ) ^ m * len := by
    have h2 := hbt.2
    rw [← hgWR, ← hD] at h2
    have e1 : gW ≤ 2 * len * (gW * S / D') := by
      rw [show 2 * len * (gW * S / D') = gW * (2 * S * len / D') by field_simp]
      have : 1 ≤ 2 * S * len / D' := by rw [le_div_iff₀ hD0]; linarith
      nlinarith
    have : gW * S / D' ≤ g * (g : ℝ) ^ m := by
      calc gW * S / D' ≤ g * (g : ℝ) ^ (-18 * x) := h2
        _ ≤ g * (g : ℝ) ^ m := by
          gcongr
          rw [hm]; linarith
    have h0 : 0 ≤ 2 * len := by positivity
    have := mul_le_mul_of_nonneg_left this h0
    linarith
  linarith

open Classical in
/-- **Proposition `prop:bad`(b)** (D12 §4, label `prop:bad`), from the explicit count
`D12.prop_bad_b` to the stated form: the proportion of `d' ∈ I'` with `d = Sd'` `2`-bad is
`≤ 8ω(g)2^{-t} + ω(g)(6g + 44g^4) X^{-0.9δ}`, i.e. `8ω(g)2^{-t} + O_g(X^{-0.9δ})`, with all four
terms of the paper's bound (the harmonic sum included).
Hypotheses (the facts used in the paper's proof and §4.1): `D' < Sd' ≤ 2D'` on `I'` (`U`),
`g^{b_2-W} < D'` (as in `D12.prop_bad_b`), `|I'| ≥ D'/(2S)`, `D' = g^{lD}` with
`lD = log_g D' ≥ 20δL - 1`, `lD ≤ b_2 ≤ lD + 3 + 0.25ρ + ρ₁`, `δL - 1 ≤ W ≤ δL`,
`ρ ≤ 0.02δL`, `ρ₁ ≤ 0.0005δL`, `S ≤ X^{0.005δ}`. -/
theorem bad_b_proportion (hg : 2 ≤ g) (W b2 t S ρ ρ₁ : ℕ) (hS1 : 1 ≤ S) (D' x lD : ℝ)
    (U : Finset ℤ) (hU : ∀ d' ∈ U, D' < S * d' ∧ (S * d' : ℝ) ≤ 2 * D')
    (hΔD : (g : ℝ) ^ b2 / (g : ℝ) ^ W < D') (hlen : D' ≤ 2 * S * U.card)
    (hD : D' = (g : ℝ) ^ lD) (hlD : 20 * x - 1 ≤ lD) (hb2lo : lD ≤ b2)
    (hb2hi : (b2 : ℝ) ≤ lD + 3 + 0.25 * ρ + ρ₁) (hx : 0 ≤ x) (hW : (W : ℝ) ≤ x)
    (hW' : x - 1 ≤ W) (hρ : (ρ : ℝ) ≤ 0.02 * x) (hρ₁ : (ρ₁ : ℝ) ≤ 0.0005 * x)
    (hS : (S : ℝ) ≤ (g : ℝ) ^ (0.005 * x)) :
    (({d' ∈ U | ∃ p ∈ g.primeFactors, ∃ K ∈ Icc 1 (g ^ W), ∃ n : ℤ,
        |(K * (S * d') : ℝ) - n * ((p : ℝ) ^ (g.factorization p * t) * (g : ℝ) ^ b2)|
          ≤ (g : ℝ) ^ b2 / (g : ℝ) ^ W} : Finset ℤ).card : ℝ)
      ≤ (8 * (g.primeFactors.card : ℝ) * ((2 : ℝ) ^ t)⁻¹
          + (g.primeFactors.card : ℝ) * (6 * g + 44 * (g : ℝ) ^ 4) * (g : ℝ) ^ (-0.9 * x))
        * U.card := by
  refine (prop_bad_b g W b2 t S hg hS1 D' U hU hΔD).trans ?_
  calc _ ≤ ∑ p ∈ g.primeFactors,
        (8 * ((2 : ℝ) ^ t)⁻¹ + (6 * g + 44 * (g : ℝ) ^ 4) * (g : ℝ) ^ (-0.9 * x)) * U.card := by
        refine sum_le_sum fun p hp => ?_
        have h2 := prime_pow_factorization_ge g t p hp
        exact bad_b_perp hg W b2 t S ρ ρ₁ hS1 D' x lD U.card _ (by exact_mod_cast h2) hlen hD
          hlD hb2lo hb2hi hx hW hW' hρ hρ₁ hS
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end BadAB

/-! ## Part 3: Theorem `thm:criterion`, last sentence (`α = t/b`, via Proposition `prop:equiv`) -/

section CriterionLast

open Filter Topology

/-- `f : ℕ → ℂ` read on `ℤ` (zero on negatives); `D12Gowers.gowersInt k N (lift f)` is the interval
Gowers norm `‖f‖_{U^k[N]}` of the paper (`D12Gowers.gowersInt`; it only uses `f` on `[0, N)`). -/
def lift (f : ℕ → ℂ) : ℤ → ℂ := fun n => if 0 ≤ n then f n.toNat else 0

/-- Definition `def:hyp`, first half: `f` is Gowers uniform with power saving: for every `k ≥ 2`
there are `κ_k > 0` and `C` with `‖f‖_{U^k[N]} ≤ C N^{-κ_k}` for all `N ≥ 1`. -/
def GowersUPS (f : ℕ → ℂ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
    D12Gowers.gowersInt k N (lift f) ≤ C * (N : ℝ) ^ (-κ)

/-- The conclusion (eq:thmA) of Theorem `thm:A`: for every `ε ∈ (0, 10^{-3})` there are
`η₁ > 0` and `C` with `Σ_{d ≤ X^{1-ε}} max_{y ≤ X} max_{a ∈ ℤ} |Σ_{0 ≤ n < y, n ≡ a (d)} f(n)| ≤
C X^{1-η₁}` for `X ≥ 2`. The maxima are written as "for every choice `d ↦ (y_d, a_d)`" (the
maxima are attained, so this is equivalent); a real `y ≤ X` gives the same `n`-range as the
natural number `⌈y⌉`, which is exactly a natural `y_d < X + 1`. -/
def ThmAConcl (f : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 1000 → ∃ η₁ : ℝ, 0 < η₁ ∧ ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X →
    ∀ (y : ℕ → ℕ) (a : ℕ → ℤ), (∀ d, (y d : ℝ) < X + 1) →
      ∑ d ∈ Icc 1 ⌊X ^ (1 - ε)⌋₊,
        ‖∑ n ∈ (range (y d)).filter (fun n : ℕ => (n : ℤ) ≡ a d [ZMOD (d : ℤ)]), f n‖
        ≤ C * X ^ (1 - η₁)

/-- **External input (Byszewski–Konieczny–Müllner 2023, Theorem A)**, for one sequence `f`:
"an automatic sequence which does not correlate with periodic sequences is Gowers uniform with
power saving" ([BKM2023, Theorem A]; D12 §1 before Proposition `prop:equiv`). D12 applies it to
`f_t = e((t/b)Φ_r)`, which is `g`-automatic (D12 §1: an automaton reading the digits from the least
significant end, remembering the last `r - 1` digits and the partial sum of `φ` mod `b`). Taken as a
hypothesis, not proved. -/
def BKMTheoremA (f : ℕ → ℂ) : Prop := NoCorr f → GowersUPS f

/-- **The paper's Theorem `thm:A`** ("more generally" clause), for one `f = e(αΦ_r)`: Gowers
uniformity with power saving implies (eq:thmA). This is D12's main theorem, which rests on
Toumi's theorem, the companion paper on level `1/2` and the sieve; it is not formalized here and
enters as a hypothesis. -/
def MainTheoremA (f : ℕ → ℂ) : Prop := GowersUPS f → ThmAConcl f

theorem sum_Ico_int_eq (N : ℕ) (u : ℤ → ℂ) :
    ∑ n ∈ Ico (0 : ℤ) N, u n = ∑ n ∈ range N, u n := by
  have : Ico (0 : ℤ) N = (range N).map ⟨(Nat.cast : ℕ → ℤ), Nat.cast_injective⟩ := by
    ext z
    simp only [mem_Ico, Finset.mem_map, mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h0, h1⟩; exact ⟨z.toNat, by omega, by omega⟩
    · rintro ⟨n, hn, rfl⟩; exact ⟨by positivity, by exact_mod_cast hn⟩
  rw [this, sum_map]; rfl

/-- If `Σ_{n<N} f(n)e(θn) ≤ C N^{1-δ}` uniformly in `θ`, then `f` does not correlate with
periodic sequences (via the finite Fourier expansion `D12Finish2.periodic_expand`). -/
theorem noCorr_of_unif (f : ℕ → ℂ) (δ C : ℝ) (hδ : 0 < δ)
    (hC : ∀ θ : ℝ, ∀ N : ℕ, 1 ≤ N → ‖∑ n ∈ range N, f n * eC (θ * n)‖ ≤ C * (N : ℝ) ^ (1 - δ)) :
    NoCorr f := by
  intro p ⟨Q, hQ, hp⟩
  have hQR : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  set Mp := ∑ m ∈ range Q, ‖p m‖
  have hbound : ∀ N : ℕ, 1 ≤ N → ‖(1 / (N : ℂ)) * ∑ n ∈ range N, f n * (starRingEnd ℂ) (p n)‖
      ≤ Mp * max C 0 * (N : ℝ) ^ (-δ) := by
    intro N hN
    have hsum : ∑ n ∈ range N, f n * (starRingEnd ℂ) (p n) =
        (1 / (Q : ℂ)) * ∑ m ∈ range Q, (starRingEnd ℂ) (p m) * ∑ c ∈ range Q,
          eC (-(c * (m : ℝ)) / Q) * ∑ n ∈ range N, f n * eC ((c / Q : ℝ) * n) := by
      have : ∀ n ∈ range N, f n * (starRingEnd ℂ) (p n) =
          (1 / (Q : ℂ)) * ∑ m ∈ range Q, (starRingEnd ℂ) (p m) * ∑ c ∈ range Q,
            eC (-(c * (m : ℝ)) / Q) * (f n * eC ((c / Q : ℝ) * n)) := by
        intro n _
        have h := periodic_expand p Q hQ hp n
        have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
        have h' : (starRingEnd ℂ) (p n) = (1 / (Q : ℂ)) * ∑ m ∈ range Q, (starRingEnd ℂ) (p m) *
            ∑ c ∈ range Q, eC (c * (((n : ℤ) - m : ℤ) : ℝ) / Q) := by
          rw [← h]; field_simp
        rw [h']
        simp only [mul_sum]
        refine sum_congr rfl (fun m _ => sum_congr rfl (fun c _ => ?_))
        rw [show eC (-(c * (m : ℝ)) / Q) * (f n * eC ((c / Q : ℝ) * n)) =
            f n * eC (c * (((n : ℤ) - m : ℤ) : ℝ) / Q) by
          rw [mul_left_comm, ← eC_add]; congr 2; push_cast; ring]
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
        ∑ n ∈ range N, f n * eC ((c / Q : ℝ) * n)‖ ≤
        ‖p m‖ * (Q * (max C 0 * (N : ℝ) ^ (1 - δ))) := by
      intro m _
      rw [norm_mul, Complex.norm_conj]
      gcongr
      refine (norm_sum_le _ _).trans ?_
      have : ∀ c ∈ range Q, ‖eC (-(c * (m : ℝ)) / Q) *
          ∑ n ∈ range N, f n * eC ((c / Q : ℝ) * n)‖ ≤ max C 0 * (N : ℝ) ^ (1 - δ) := by
        intro c _
        rw [norm_mul, D12Finish.norm_eC, one_mul]
        exact (hC _ N hN).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      refine (sum_le_sum this).trans ?_
      simp
    rw [norm_mul, norm_mul]
    calc ‖1 / (N : ℂ)‖ * (‖1 / (Q : ℂ)‖ * ‖∑ m ∈ range Q, (starRingEnd ℂ) (p m) *
          ∑ c ∈ range Q, eC (-(c * (m : ℝ)) / Q) * ∑ n ∈ range N, f n * eC ((c / Q : ℝ) * n)‖)
        ≤ ‖1 / (N : ℂ)‖ * (‖1 / (Q : ℂ)‖ *
          ∑ m ∈ range Q, ‖p m‖ * (Q * (max C 0 * (N : ℝ) ^ (1 - δ)))) := by
          gcongr; exact (norm_sum_le _ _).trans (sum_le_sum hin)
      _ = Mp * max C 0 * (N : ℝ) ^ (-δ) := by
          rw [← sum_mul, hNd]
          simp only [norm_div, norm_one, Complex.norm_natCast]
          field_simp
          ring
  have hlim : Tendsto (fun N : ℕ => Mp * max C 0 * (N : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-δ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
    simpa using h1.const_mul (Mp * max C 0)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact hbound N hN

/-- **Proposition `prop:equiv`, (ii) ⇒ (i)**, directly from Lemma `lem:U2` (the paper's remark
after Proposition `prop:equiv`): Gowers uniformity with power saving implies no correlation with
periodic sequences. Proved for every `f : ℕ → ℂ`. -/
theorem noCorr_of_gowersUPS (f : ℕ → ℂ) (hf : GowersUPS f) : NoCorr f := by
  obtain ⟨κ, hκ, C, hC⟩ := hf 2 le_rfl
  refine noCorr_of_unif f κ ((8 : ℝ) ^ ((1 : ℝ) / 4) * C) hκ fun θ N hN => ?_
  have hU := (D12Gowers.lemma_U2 N hN (lift f) θ).2
  rw [sum_Ico_int_eq] at hU
  have e : ∑ n ∈ range N, lift f n * D12Gowers.e (θ * ((n : ℤ) : ℝ)) = ∑ n ∈ range N, f n * eC (θ * n) := by
    refine sum_congr rfl fun n _ => ?_
    simp only [lift, Nat.cast_nonneg, if_true, Int.toNat_natCast, Int.cast_natCast]
    rfl
  rw [e] at hU
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  calc _ ≤ (8 : ℝ) ^ ((1 : ℝ) / 4) * N * D12Gowers.gowersInt 2 N (lift f) := hU
    _ ≤ (8 : ℝ) ^ ((1 : ℝ) / 4) * N * (C * (N : ℝ) ^ (-κ)) := by
        apply mul_le_mul_of_nonneg_left (hC N hN); positivity
    _ = (8 : ℝ) ^ ((1 : ℝ) / 4) * C * (N : ℝ) ^ (1 - κ) := by
        rw [Real.rpow_sub hN0, Real.rpow_one, Real.rpow_neg hN0.le]; field_simp

/-- **Proposition `prop:equiv`, (iii) ⇒ (i)** (the paper's proof: the single term `d = q` of
(eq:thmA)): if (eq:thmA) holds for `f`, then `f` does not correlate with periodic sequences.
Proved for every `f : ℕ → ℂ`. -/
theorem noCorr_of_thmA (f : ℕ → ℂ) (hA : ThmAConcl f) : NoCorr f := by
  intro p ⟨Q, hQ, hp⟩
  obtain ⟨η, hη, C, hC⟩ := hA (1 / 2000) (by norm_num) (by norm_num)
  set Mp := ∑ a ∈ range Q, ‖p a‖
  -- decomposition by residue classes
  have hdec : ∀ N : ℕ, ∑ n ∈ range N, f n * (starRingEnd ℂ) (p n) =
      ∑ a ∈ range Q, (starRingEnd ℂ) (p a) *
        ∑ n ∈ (range N).filter (fun n : ℕ => (n : ℤ) ≡ (a : ℤ) [ZMOD (Q : ℤ)]), f n := by
    intro N
    rw [← sum_fiberwise_of_maps_to (s := range N) (t := range Q) (g := fun n => n % Q)
      (fun n _ => mem_range.2 (Nat.mod_lt _ (by omega)))]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_range] at ha
    rw [mul_sum]
    have hfil : (range N).filter (fun n : ℕ => n % Q = a) =
        (range N).filter (fun n : ℕ => (n : ℤ) ≡ (a : ℤ) [ZMOD (Q : ℤ)]) := by
      refine filter_congr fun n _ => ?_
      rw [Int.ModEq, ← Int.natCast_mod, ← Int.natCast_mod, Nat.cast_inj, Nat.mod_eq_of_lt ha]
    rw [← hfil]
    refine sum_congr rfl fun n hn => ?_
    rw [mem_filter] at hn
    rw [← hn.2, hp.map_mod_nat n]
    ring
  -- eventually `N ≥ 2` and `Q ≤ N^{1-ε}`
  have hev : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ (Q : ℝ) ≤ (N : ℝ) ^ (1 - 1 / 2000 : ℝ) := by
    have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - 1 / 2000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact (eventually_ge_atTop 2).and (ht.eventually_ge_atTop (Q : ℝ))
  have hbound : ∀ᶠ N : ℕ in atTop, ‖(1 / (N : ℂ)) * ∑ n ∈ range N, f n * (starRingEnd ℂ) (p n)‖
      ≤ Mp * max C 0 * (N : ℝ) ^ (-η) := by
    filter_upwards [hev] with N ⟨hN2, hNQ⟩
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hres : ∀ a ∈ range Q, ‖∑ n ∈ (range N).filter
        (fun n : ℕ => (n : ℤ) ≡ (a : ℤ) [ZMOD (Q : ℤ)]), f n‖ ≤ max C 0 * (N : ℝ) ^ (1 - η) := by
      intro a _
      have h := hC N (by exact_mod_cast hN2) (fun _ => N) (fun _ => a) (fun _ => by simp)
      have hQmem : Q ∈ Icc 1 ⌊(N : ℝ) ^ (1 - 1 / 2000 : ℝ)⌋₊ :=
        mem_Icc.2 ⟨hQ, Nat.le_floor hNQ⟩
      beta_reduce at h
      refine le_trans (le_trans ?_ h)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      exact single_le_sum (f := fun d : ℕ => ‖∑ n ∈ (range N).filter
        (fun n : ℕ => (n : ℤ) ≡ (a : ℤ) [ZMOD (d : ℤ)]), f n‖)
        (fun d _ => norm_nonneg _) hQmem
    rw [hdec N, norm_mul]
    have hNd : (N : ℝ) ^ (1 - η) = N * (N : ℝ) ^ (-η) := by
      rw [Real.rpow_sub hN0, Real.rpow_one, Real.rpow_neg hN0.le]; field_simp
    calc ‖1 / (N : ℂ)‖ * ‖∑ a ∈ range Q, (starRingEnd ℂ) (p a) * ∑ n ∈ (range N).filter
          (fun n : ℕ => (n : ℤ) ≡ (a : ℤ) [ZMOD (Q : ℤ)]), f n‖
        ≤ ‖1 / (N : ℂ)‖ * ∑ a ∈ range Q, ‖p a‖ * (max C 0 * (N : ℝ) ^ (1 - η)) := by
          gcongr
          refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
          rw [norm_mul, Complex.norm_conj]
          gcongr
          exact hres a ha
      _ = Mp * max C 0 * (N : ℝ) ^ (-η) := by
          rw [← sum_mul, hNd]
          simp only [norm_div, norm_one, Complex.norm_natCast]
          field_simp
          ring
  have hlim : Tendsto (fun N : ℕ => Mp * max C 0 * (N : ℝ) ^ (-η)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-η)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop
    simpa using h1.const_mul (Mp * max C 0)
  exact squeeze_zero_norm' hbound hlim

variable {g k : ℕ} [NeZero g]

/-- **Theorem `thm:criterion`, last sentence** (D12 §6, label `thm:criterion`; with Proposition
`prop:equiv`): for `α = t/b`, `1 ≤ t ≤ b - 1`, `f_t = e((t/b)Φ_r)`, (eq:criterion) has no solution
iff `f_t` does not correlate with periodic sequences (proved, `D12Finish2.criterion_iff`), iff `f_t`
is Gowers uniform with power saving, iff `f_t` satisfies (eq:thmA).
Proved here: (ii) ⇒ (i) (`noCorr_of_gowersUPS`, from Lemma `lem:U2`) and (iii) ⇒ (i)
(`noCorr_of_thmA`). Hypotheses: (i) ⇒ (ii) is [BKM2023, Theorem A] for the automatic sequence
`f_t` (`BKMTheoremA`), and (ii) ⇒ (iii) is the paper's Theorem `thm:A` (`MainTheoremA`), which is
not formalized. The conditions `b ≥ 2`, `1 ≤ t ≤ b - 1` are the paper's and are not used by the
deduction itself. -/
theorem criterion_last (hg : 2 ≤ g) (b t : ℕ) (_hb : 2 ≤ b) (_ht : 1 ≤ t) (_htb : t ≤ b - 1)
    (φ : (Fin (k + 1) → ℕ) → ℤ) (hφ : φ 0 = 0)
    (hBKM : BKMTheoremA (fun n => eC ((t / b : ℝ) * Phi g (k + 1) φ n)))
    (hThmA : MainTheoremA (fun n => eC ((t / b : ℝ) * Phi g (k + 1) φ n))) :
    (¬ Criterion g k (t / b : ℝ) φ ↔ NoCorr (fun n => eC ((t / b : ℝ) * Phi g (k + 1) φ n))) ∧
    (¬ Criterion g k (t / b : ℝ) φ ↔ GowersUPS (fun n => eC ((t / b : ℝ) * Phi g (k + 1) φ n))) ∧
    (¬ Criterion g k (t / b : ℝ) φ ↔ ThmAConcl (fun n => eC ((t / b : ℝ) * Phi g (k + 1) φ n))) := by
  have h1 := (criterion_iff hg (t / b : ℝ) φ hφ).symm
  refine ⟨h1, ⟨fun h => hBKM (h1.1 h), fun h => h1.2 (noCorr_of_gowersUPS _ h)⟩,
    ⟨fun h => hThmA (hBKM (h1.1 h)), fun h => h1.2 (noCorr_of_thmA _ h)⟩⟩

end CriterionLast

end D12Finish3
end DigitSums

#print axioms DigitSums.D12Finish3.jumpCheck_true
#print axioms DigitSums.D12Finish3.block_step
#print axioms DigitSums.D12Finish3.bad_a_proportion
#print axioms DigitSums.D12Finish3.bad_b_perp
#print axioms DigitSums.D12Finish3.bad_b_proportion
#print axioms DigitSums.D12Finish3.noCorr_of_gowersUPS
#print axioms DigitSums.D12Finish3.noCorr_of_thmA
#print axioms DigitSums.D12Finish3.criterion_last
