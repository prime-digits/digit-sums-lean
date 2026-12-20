/-
  ReadB/Main.lean — paper §9: thm:main from thm:density (BP half) and lem:mark, and the
  resulting chain  thm:rect ∧ lem:mark ⟹ thm:main ∧ cor:readb.
-/
import ReadB.MainBound
import ReadB.Corollary

open Polynomial Finset

namespace ReadB

theorem pow_bound : ∀ m : ℕ, 8 ≤ m → 24 * (m + 1) ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    have : 24 ≤ 2 ^ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm)
    omega

/-- `⌈log₂(N+1)⌉ ≤ N/24` for `N ≥ 192`. -/
theorem clog_le (N : ℕ) (hN : 192 ≤ N) : Nat.clog 2 (N + 1) ≤ N / 24 := by
  apply Nat.clog_le_of_le_pow
  have := pow_bound (N / 24) (by omega)
  omega

/-- **thm:density (BP) ∧ lem:mark ⟹ thm:main** for the explicit language `InP`. -/
theorem main_of_density_mark (hdens : DensityStatementBP) (hmark : MarkStatement) :
    MainStatement InP := by
  classical
  intro C hC
  obtain ⟨ε, hε, n₁, hd⟩ := hdens (3 * C) (by linarith)
  set lam : ℝ := ε / (8 * (1 + ε)) with hlam
  have hlam0 : 0 < lam := by positivity
  have hlamε : lam ≤ ε / 8 := by
    rw [hlam, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hlam1 : lam < 1 := by
    rw [hlam, div_lt_one (by positivity)]; nlinarith
  set D : ℕ := ⌈8 / lam⌉₊ + 1 with hDdef
  have hD8 : 8 / lam < D := by
    have := Nat.le_ceil (8 / lam); push_cast [hDdef]; linarith
  have hD2 : 2 ≤ D := by
    have : 0 < 8 / lam := by positivity
    have : 1 ≤ ⌈8 / lam⌉₊ := Nat.one_le_iff_ne_zero.2 (by
      intro h; rw [Nat.ceil_eq_zero] at h; linarith)
    omega
  obtain ⟨n₂, hm⟩ := hmark lam hlam0 hlam1 D hD8
  set s : ℕ := D ^ 2 + 1 with hs
  have hs1 : (1 : ℝ) ≤ s := by have : 1 ≤ s := by omega
                               exact_mod_cast this
  set M : ℕ := n₁ + n₂ + ⌈1 / lam⌉₊ + ⌈Real.log D / ε⌉₊ + ⌈2 * Real.log (2 * s) / ε⌉₊ + 1
    with hM
  refine ⟨ε / (3 * s), by positivity, 192 + 4 * s * M + 8 * s + D, ?_⟩
  intro N hN B hacc hshort
  set ℓ := Nat.clog 2 (N + 1) with hℓ
  set n := (N - 2 * ℓ) / (2 * (D ^ 2 + 1)) with hn
  have hℓN : ℓ ≤ N / 24 := clog_le N (by omega)
  have hpow : N + 1 ≤ 2 ^ ℓ := Nat.le_pow_clog (by norm_num) _
  -- n ≥ M
  have hnM : M ≤ n := by
    rw [hn, Nat.le_div_iff_mul_le (by positivity)]
    have : 4 * s * M ≤ N := by omega
    have e : M * (2 * (D ^ 2 + 1)) = 2 * (s * M) := by rw [hs]; ring
    rw [e]
    have : 4 * (s * M) ≤ N := by rw [← mul_assoc]; exact this
    omega
  -- N ≤ 3 s n
  have hN3 : (N : ℝ) ≤ 3 * (D ^ 2 + 1) * n := by
    have h1 := Nat.lt_div_mul_add (a := N - 2 * ℓ) (show 0 < 2 * (D ^ 2 + 1) by positivity)
    rw [← hn] at h1
    have h2 : 8 * s ≤ N := by omega
    have e : n * (2 * (D ^ 2 + 1)) + 2 * (D ^ 2 + 1) = 2 * (s * n) + 2 * s := by rw [hs]; ring
    rw [e] at h1
    have h3 : N ≤ 3 * (s * n) := by omega
    have h4 : (N : ℝ) ≤ 3 * ((s : ℝ) * n) := by exact_mod_cast h3
    rw [hs] at h4; push_cast at h4; linarith
  -- consequences of n ≥ M
  have hn₁ : n₁ ≤ n := by omega
  have hn₂ : n₂ ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have c1 : ⌈1 / lam⌉₊ ≤ n := by omega
  have c2 : ⌈Real.log D / ε⌉₊ ≤ n := by omega
  have c3 : ⌈2 * Real.log (2 * s) / ε⌉₊ ≤ n := by omega
  have hceil : ∀ x : ℝ, ⌈x⌉₊ ≤ n → x ≤ n := fun x hx =>
    (Nat.le_ceil x).trans (by exact_mod_cast hx)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlamn : 1 ≤ lam * n := by
    have := hceil _ c1
    rw [div_le_iff₀ hlam0] at this; linarith
  have hlogD : Real.log D ≤ ε * n := by
    have := hceil _ c2
    rw [div_le_iff₀ hε] at this; linarith
  have hlog2s : 2 * Real.log (2 * s) ≤ ε * n := by
    have := hceil _ c3
    rw [div_le_iff₀ hε] at this; linarith
  set β := ⌊lam * n⌋₊ with hβ
  have hβ1 : 1 ≤ β := Nat.le_floor (by exact_mod_cast hlamn)
  have hβr : (β : ℝ) ≤ lam * n := Nat.floor_le (by positivity)
  have hβn : β ≤ n := by
    have : (β : ℝ) ≤ n := hβr.trans (by nlinarith)
    exact_mod_cast this
  have hnN : n ≤ N := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hβℓ : β < 2 ^ ℓ := by omega
  have hDℓ : D < 2 ^ ℓ := by omega
  have hN2ℓ : 2 * ℓ ≤ N := by omega
  obtain ⟨gb, ab, hmk1, hmk2⟩ := hm n hn₂
  by_contra hsmall
  push Not at hsmall
  have hsize : (B.size : ℝ) ≤ Real.exp (ε * n) := by
    refine hsmall.le.trans (Real.exp_le_exp.2 ?_)
    have hs0 : (0 : ℝ) < s := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : (s : ℝ) = D ^ 2 + 1 := by rw [hs]; push_cast; ring
    rw [this]
    nlinarith
  have core := core_bound gb ab hℓ hn hD2 hDℓ hβℓ hN2ℓ hn1 hβ1 hβn hmk1 hmk2
    (fun f hf B' hs' hsz => hd n hn₁ D hD2 hlogD f hf B' hs' hsz) B hacc hshort hsize hN3
    (by linarith)
  -- but (D²+1) e^{-εn} ≤ 2^{-(β+1)} for these n
  have hsR : ((D : ℝ) ^ 2 + 1) = s := by rw [hs]; push_cast; ring
  rw [hsR] at core
  have h2β : (2 : ℝ) ^ β ≤ Real.exp (ε * n / 8) := by
    have e : (2 : ℝ) ^ β = Real.exp (β * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [e]
    apply Real.exp_le_exp.2
    have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hβ0 : (0 : ℝ) ≤ β := by positivity
    calc (β : ℝ) * Real.log 2 ≤ β := by nlinarith
      _ ≤ lam * n := hβr
      _ ≤ ε / 8 * n := mul_le_mul_of_nonneg_right hlamε hnpos.le
      _ = ε * n / 8 := by ring
  have h2s : 2 * (s : ℝ) ≤ Real.exp (7 * (ε * n) / 8) := by
    have hpos : (0 : ℝ) < 2 * s := by linarith
    have hl : 0 ≤ Real.log (2 * s) := Real.log_nonneg (by linarith)
    calc 2 * (s : ℝ) = Real.exp (Real.log (2 * s)) := (Real.exp_log hpos).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have hfin : (s : ℝ) * Real.exp (-(ε * n)) ≤ 1 / 2 ^ (β + 1) := by
    rw [le_div_iff₀ (by positivity), pow_succ]
    have e1 : Real.exp (-(ε * n)) * Real.exp (ε * n / 8) * Real.exp (7 * (ε * n) / 8) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf; simp
    have hA : 0 < Real.exp (-(ε * n)) := Real.exp_pos _
    have hB : 0 < Real.exp (ε * n / 8) := Real.exp_pos _
    calc (s : ℝ) * Real.exp (-(ε * n)) * (2 ^ β * 2)
        ≤ (s : ℝ) * Real.exp (-(ε * n)) * (Real.exp (ε * n / 8) * 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      _ = (2 * s) * (Real.exp (-(ε * n)) * Real.exp (ε * n / 8)) := by ring
      _ ≤ Real.exp (7 * (ε * n) / 8) * (Real.exp (-(ε * n)) * Real.exp (ε * n / 8)) :=
          mul_le_mul_of_nonneg_right h2s (by positivity)
      _ = 1 := by rw [← e1]; ring
  linarith

/-- **The chain in Lean:** thm:rect and lem:mark imply thm:main and cor:readb for `InP`. -/
theorem main_and_readb_of_rect_mark (hR : RectStatement) (hmark : MarkStatement) :
    MainStatement InP ∧ ReadBStatement InP :=
  have h := main_of_density_mark (density_of_rect hR) hmark
  ⟨h, readb_of_main h⟩

end ReadB
