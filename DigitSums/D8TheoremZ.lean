import Mathlib
import DigitSums.D8Interfaces
import DigitSums.D5TheoremG


/-!
# D8 §3 "Peak 0 pointwise": Corollary Z from Theorem Z, and the structure of the odd sum

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`,
Subsection `sec:wgZ`, Theorem `thm:wgZ` (`D8Interfaces.ThmZ`) and Corollary `cor:wgZ`
(`D8Interfaces.CorZ`), both used verbatim.

* `Hs_repr`: for `n < 2^B`, `H_n(α) = Σ_{u+v=n} e(α(s(u) - s(v)))` is `Σ_{k ∈ M} (e(α)+e(-α))^k`
  for a multiset `M` of exponents `≤ B` — a polynomial with non-negative integer coefficients
  in `2 cos 2πα`. Proof by the binary recursion `H_{2k+1} = (e(α)+e(-α)) H_k`,
  `H_{2k+2} = H_{k+1} + H_k` (`Hs_odd`, `Hs_even`), which replaces the chain of carries of
  Lemma III.lem:chain used in the paper ("given the carries the other stuck digits are i.i.d.").
* `OddSum_odd`, `OddSum_even`, `oddSum_lower`: `Σ_{1≤m<n, m odd} e(α D(m))` is `e(α) H_k(α)`
  minus one unimodular term (n = 2k+1) or `H_k(α)` (n = 2k+2); hence for `cos 2πα ≥ 0`,
  `Re(2 Σ) ≥ 2 cos(2πα) P_M(2 cos 2πα) - 2` with `P_M(2) ≥ n/2` and `M ⊆ [0, L]`.
  This is the paper's `N_o e(α n₀) Ψ(α)`, `Ψ = E[cos(2πα)^{N'}] ≥ 0`, `N' ≤ L`.
* `corZ_of_thmZ : ThmZ → CorZ` (the paper's proof of Corollary Z, with `A = 1`); the integral
  bound is `∫_{-η}^{η} ≥ ∫_{-h}^{h}`, `h = 1/(2π√L)`, where the integrand is `≥ (7/16) n - 2`.

Theorem Z itself (Steps 1–4: Taylor split, MTW Proposition 4.6 at `w₀`, the fundamental lemma,
the Siegel term) and Lemma `lem:wgWP` are not formalized here. Corollary Z is also proved without
Theorem Z, from input P2, in `D8CorZ.lean` (`corZ_of_Vinogradov`).

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D8TheoremZ

open Finset DigitSums.D8Coverage DigitSums.D8Interfaces

/-- `H_n(α) = Σ_{u+v=n} e(α (s(u) - s(v)))`. -/
noncomputable def Hs (n : ℕ) (α : ℝ) : ℂ :=
  ∑ u ∈ range (n + 1), e (α * ((s u : ℝ) - s (n - u)))

lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ u ∈ range (2 * m), f u = ∑ i ∈ range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

lemma e_add (a b : ℝ) : e (a + b) = e a * e b := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma e_zero : e 0 = 1 := by simp [e]

lemma Hs_zero (α : ℝ) : Hs 0 α = 1 := by simp [Hs, e_zero]

lemma Hs_odd (k : ℕ) (α : ℝ) : Hs (2 * k + 1) α = (e α + e (-α)) * Hs k α := by
  rw [show e α + e (-α) = e (-α) + e α from add_comm _ _]
  unfold Hs
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, sum_range_two_mul, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi : i ≤ k := by simp at hi; omega
  rw [show 2 * k + 1 - 2 * i = 2 * (k - i) + 1 by omega,
    show 2 * k + 1 - (2 * i + 1) = 2 * (k - i) by omega,
    s_two_mul, s_two_mul_add_one, s_two_mul, s_two_mul_add_one, add_mul, ← e_add, ← e_add]
  congr 2 <;> push_cast <;> ring

lemma Hs_even (k : ℕ) (α : ℝ) : Hs (2 * k + 2) α = Hs (k + 1) α + Hs k α := by
  unfold Hs
  rw [show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by ring, sum_range_succ, sum_range_two_mul,
    sum_add_distrib, sum_range_succ (n := k + 1)]
  have h1 : ∑ i ∈ range (k + 1), e (α * ((s (2 * i) : ℝ) - s (2 * k + 2 - 2 * i))) =
      ∑ i ∈ range (k + 1), e (α * ((s i : ℝ) - s (k + 1 - i))) := by
    refine sum_congr rfl fun i hi => ?_
    have hi : i ≤ k := by simp at hi; omega
    rw [show 2 * k + 2 - 2 * i = 2 * (k + 1 - i) by omega, s_two_mul, s_two_mul]
  have h2 : ∑ i ∈ range (k + 1), e (α * ((s (2 * i + 1) : ℝ) - s (2 * k + 2 - (2 * i + 1)))) =
      ∑ i ∈ range (k + 1), e (α * ((s i : ℝ) - s (k - i))) := by
    refine sum_congr rfl fun i hi => ?_
    have hi : i ≤ k := by simp at hi; omega
    rw [show 2 * k + 2 - (2 * i + 1) = 2 * (k - i) + 1 by omega, s_two_mul_add_one,
      s_two_mul_add_one]
    congr 2; push_cast; ring
  rw [h1, h2, show 2 * (k + 1) = 2 * k + 2 by ring, show 2 * k + 2 - (2 * k + 2) = 0 by omega,
    show k + 1 - (k + 1) = 0 by omega, show 2 * k + 2 = 2 * (k + 1) by ring, s_two_mul]
  ring

/-- `H_n` is a polynomial with non-negative integer coefficients in `w = e(α) + e(-α)`,
of degree at most `B` whenever `n < 2^B`. -/
theorem Hs_repr (n : ℕ) : ∀ B : ℕ, n < 2 ^ B → ∃ M : Multiset ℕ, (∀ k ∈ M, k ≤ B) ∧
    ∀ α : ℝ, Hs n α = (M.map fun k => (e α + e (-α)) ^ k).sum := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B hB
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases k with _ | k
      · exact ⟨{0}, by simp, fun α => by simp [Hs_zero]⟩
      · obtain ⟨M1, hM1, h1⟩ := ih (k + 1) (by omega) B (by omega)
        obtain ⟨M2, hM2, h2⟩ := ih k (by omega) B (by omega)
        refine ⟨M1 + M2, fun j hj => ?_, fun α => ?_⟩
        · rcases Multiset.mem_add.1 hj with h | h
          · exact hM1 j h
          · exact hM2 j h
        · rw [show 2 * (k + 1) = 2 * k + 2 by ring, Hs_even, h1, h2, Multiset.map_add,
            Multiset.sum_add]
    · have hB1 : 1 ≤ B := by
        rcases B with _ | B
        · simp at hB
        · omega
      have hk : k < 2 ^ (B - 1) := by
        have : 2 ^ B = 2 * 2 ^ (B - 1) := by
          rw [← pow_succ']; congr 1; omega
        omega
      obtain ⟨M, hM, h⟩ := ih k (by omega) (B - 1) hk
      refine ⟨M.map (· + 1), fun j hj => ?_, fun α => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hj
        have := hM i hi; omega
      · rw [Hs_odd, h, Multiset.map_map, ← Multiset.sum_map_mul_left]
        congr 1; apply Multiset.map_congr rfl; intro i _; simp [pow_succ, mul_comm]


/-- `P_M(r) = Σ_{k ∈ M} r^k`. -/
noncomputable def P (M : Multiset ℕ) (r : ℝ) : ℝ := (M.map fun k => r ^ k).sum

lemma e_eq (t : ℝ) : e t = Complex.exp (↑(2 * Real.pi * t) * Complex.I) := by
  unfold e; congr 1; push_cast; ring

lemma e_re (t : ℝ) : (e t).re = Real.cos (2 * Real.pi * t) := by
  rw [e_eq, Complex.exp_ofReal_mul_I_re]

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  rw [e_eq, Complex.norm_exp_ofReal_mul_I]

lemma e_add_e_neg (α : ℝ) : e α + e (-α) = ((2 * Real.cos (2 * Real.pi * α) : ℝ) : ℂ) := by
  rw [e_eq, e_eq, Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [show 2 * (Real.pi : ℂ) * -↑α = -(2 * ↑Real.pi * ↑α) by ring, Complex.cos_neg,
    Complex.sin_neg]
  ring

lemma Hs_at_zero (k : ℕ) : Hs k 0 = (k : ℂ) + 1 := by
  simp [Hs, e_zero]

theorem Hs_repr_real (k B : ℕ) (h : k < 2 ^ B) : ∃ M : Multiset ℕ, (∀ j ∈ M, j ≤ B) ∧
    P M 2 = (k : ℝ) + 1 ∧ ∀ α : ℝ, Hs k α = ((P M (2 * Real.cos (2 * Real.pi * α)) : ℝ) : ℂ) := by
  obtain ⟨M, hM, hrep⟩ := Hs_repr k B h
  have hc : ∀ α : ℝ, Hs k α = ((P M (2 * Real.cos (2 * Real.pi * α)) : ℝ) : ℂ) := by
    intro α
    rw [hrep, e_add_e_neg, P]
    have h := map_multiset_sum Complex.ofRealHom
      (M.map fun k => (2 * Real.cos (2 * Real.pi * α)) ^ k)
    rw [Complex.ofRealHom_eq_coe] at h
    rw [h, Multiset.map_map]
    congr 1; apply Multiset.map_congr rfl; intro j _; simp
  refine ⟨M, hM, ?_, hc⟩
  have h0 := hc 0
  rw [Hs_at_zero] at h0
  simp only [mul_zero, Real.cos_zero, mul_one] at h0
  exact_mod_cast h0.symm

/-- The odd part of the main term of Theorem Z: `Σ_{1 ≤ m < n, m odd} e(α D(m))`. -/
noncomputable def OddSum (n : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ (Ico 1 n).filter Odd, e (α * Dn n m)

/-- `i ↦ 2i + 1`. -/
def oddEmb : ℕ ↪ ℕ := ⟨fun i => 2 * i + 1, fun a b h => by simp only at h; omega⟩

@[simp] lemma oddEmb_apply (i : ℕ) : oddEmb i = 2 * i + 1 := rfl

lemma odd_filter_eq (k : ℕ) : (Ico 1 (2 * k + 1)).filter Odd =
    (range k).map oddEmb := by
  ext m
  simp only [mem_filter, mem_Ico, mem_map, mem_range, oddEmb_apply]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨i, rfl⟩⟩; exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨⟨by omega, by omega⟩, ⟨i, rfl⟩⟩

lemma odd_filter_eq' (k : ℕ) : (Ico 1 (2 * k + 2)).filter Odd =
    (range (k + 1)).map oddEmb := by
  ext m
  simp only [mem_filter, mem_Ico, mem_map, mem_range, oddEmb_apply]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨i, rfl⟩⟩; exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨⟨by omega, by omega⟩, ⟨i, rfl⟩⟩

lemma OddSum_odd (k : ℕ) (α : ℝ) :
    OddSum (2 * k + 1) α = e α * Hs k α - e α * e (α * s k) := by
  unfold OddSum Hs
  rw [odd_filter_eq, sum_map, sum_range_succ, mul_add, add_sub_assoc, Nat.sub_self, s_zero,
    mul_sum]
  simp only [CharP.cast_eq_zero, sub_zero, sub_self, add_zero, oddEmb_apply]
  refine sum_congr rfl fun i hi => ?_
  have hi : i < k := by simpa using hi
  unfold Dn
  rw [show 2 * k + 1 - (2 * i + 1) = 2 * (k - i) by omega, s_two_mul, s_two_mul_add_one,
    ← e_add]
  congr 1; push_cast; ring

lemma OddSum_even (k : ℕ) (α : ℝ) : OddSum (2 * k + 2) α = Hs k α := by
  unfold OddSum Hs
  rw [odd_filter_eq', sum_map]
  refine sum_congr rfl fun i hi => ?_
  have hi : i < k + 1 := by simpa using hi
  unfold Dn
  simp only [oddEmb_apply]
  rw [show 2 * k + 2 - (2 * i + 1) = 2 * (k - i) + 1 by omega, s_two_mul_add_one,
    s_two_mul_add_one]
  congr 1; push_cast; ring

lemma re_two_mul (z : ℂ) : (2 * z).re = 2 * z.re := by simp [Complex.mul_re]

lemma P_nonneg (M : Multiset ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ P M r :=
  Multiset.sum_nonneg fun x hx => by
    obtain ⟨k, _, rfl⟩ := Multiset.mem_map.1 hx; exact pow_nonneg hr k

lemma re_e_mul_ofReal (α r : ℝ) : (e α * (r : ℂ)).re = Real.cos (2 * Real.pi * α) * r := by
  rw [Complex.re_mul_ofReal, e_re]

/-- The structure of the odd sum used in the proof of Corollary Z: for `1 ≤ n < 2^L` there is a
multiset `M` of exponents `≤ L` with `Σ_{k∈M} 2^k ≥ n/2` and, whenever `cos 2πα ≥ 0`,
`Re(2 Σ_{odd m} e(α D(m))) ≥ 2 cos(2πα) Σ_{k∈M} (2 cos 2πα)^k - 2`. -/
theorem oddSum_lower (n L : ℕ) (hn : 1 ≤ n) (hL : n < 2 ^ L) : ∃ M : Multiset ℕ,
    (∀ k ∈ M, k ≤ L) ∧ (n : ℝ) / 2 ≤ P M 2 ∧ ∀ α : ℝ, 0 ≤ Real.cos (2 * Real.pi * α) →
      2 * Real.cos (2 * Real.pi * α) * P M (2 * Real.cos (2 * Real.pi * α)) - 2 ≤
        (2 * OddSum n α).re := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rcases k with _ | k
    · omega
    obtain ⟨M, hM, h2, hrep⟩ := Hs_repr_real k L (by omega)
    refine ⟨M, hM, by rw [h2]; push_cast; linarith, fun α hc => ?_⟩
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, OddSum_even, hrep]
    have hc1 := Real.cos_le_one (2 * Real.pi * α)
    have hP := P_nonneg M (by linarith : (0 : ℝ) ≤ 2 * Real.cos (2 * Real.pi * α))
    rw [re_two_mul, Complex.ofReal_re]
    nlinarith
  · obtain ⟨M, hM, h2, hrep⟩ := Hs_repr_real k L (by omega)
    refine ⟨M, hM, by rw [h2]; push_cast; linarith, fun α hc => ?_⟩
    rw [OddSum_odd, hrep]
    have hb : (e α * e (α * s k)).re ≤ 1 := by
      have := Complex.abs_re_le_norm (e α * e (α * s k))
      rw [norm_mul, norm_e, norm_e] at this
      have := le_abs_self (e α * e (α * s k)).re
      linarith
    rw [mul_sub, Complex.sub_re, re_two_mul, re_two_mul, re_e_mul_ofReal]
    nlinarith


lemma cos_pow_ge {x : ℝ} {L k : ℕ} (hL : 1 ≤ L) (hk : k ≤ L) (hx : x ^ 2 * L ≤ 1) :
    1 / 2 ≤ Real.cos x ^ k := by
  have hc := Real.one_sub_sq_div_two_le_cos (x := x)
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hkx : (k : ℝ) * x ^ 2 ≤ 1 := by
    have : (k : ℝ) ≤ L := by exact_mod_cast hk
    nlinarith [sq_nonneg x]
  have ha : 0 ≤ 1 - x ^ 2 / 2 := by nlinarith [sq_nonneg x]
  have hb := one_add_mul_le_pow (a := -(x ^ 2 / 2)) (by nlinarith [sq_nonneg x]) k
  calc (1 : ℝ) / 2 ≤ 1 + k * -(x ^ 2 / 2) := by nlinarith
    _ ≤ (1 + -(x ^ 2 / 2)) ^ k := hb
    _ = (1 - x ^ 2 / 2) ^ k := by ring
    _ ≤ Real.cos x ^ k := pow_le_pow_left₀ ha hc k

lemma integrand_ge (M : Multiset ℕ) {L : ℕ} (hL : 1 ≤ L) (hM : ∀ k ∈ M, k ≤ L) {x : ℝ}
    (hx : x ^ 2 * L ≤ 1) (hx' : x ^ 2 ≤ 1 / 4) :
    7 / 8 * P M 2 ≤ 2 * Real.cos x * P M (2 * Real.cos x) := by
  have hc : 7 / 8 ≤ Real.cos x := by
    have := Real.one_sub_sq_div_two_le_cos (x := x); linarith
  have hP : P M 2 / 2 ≤ P M (2 * Real.cos x) := by
    unfold P
    rw [div_eq_mul_inv, ← Multiset.sum_map_mul_right]
    apply Multiset.sum_map_le_sum_map
    intro k hk
    rw [mul_pow]
    have := cos_pow_ge hL (hM k hk) hx
    have h2 : (0 : ℝ) ≤ 2 ^ k := by positivity
    nlinarith
  have hP0 : 0 ≤ P M 2 := P_nonneg M (by norm_num)
  nlinarith

-- the proof carries many hypotheses; its `linarith` steps need more than the default budget
set_option maxHeartbeats 1000000 in
/-- **Corollary Z from Theorem Z.** Paper: D8 §3 (`sec:wgZ`), Corollary `cor:wgZ` (label
cor:wgZ), as the paper proves it: Theorem Z with `A = 1`, then the odd sum
`Σ_{1≤m<n odd} e(α D(m))`, which is `e(α n₀)` times a non-negative combination of
`(2 cos 2πα)^k`, `k ≤ L` (`oddSum_lower`, through the binary recursion `Hs_odd`, `Hs_even` in
place of the paper's chain of carries), integrated over `[-η, η]`. Statements
`D8Interfaces.ThmZ` and `D8Interfaces.CorZ` verbatim. -/
theorem corZ_of_thmZ (hZ : ThmZ) : CorZ := by
  intro K hK
  obtain ⟨C, L₀', hC⟩ := hZ K 1 hK one_pos
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set ε := min (1 / 8 : ℝ) (0.005 / (C' + 1)) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hδ : 0 < ε ^ 2 / K ^ 2 := by positivity
  set T := 1 / (4 * Real.pi ^ 2 * K ^ 2) with hT
  have ev : ∀ᶠ L : ℕ in Filter.atTop, L₀' ≤ L ∧ 160000 ≤ L ∧ ⌈Real.exp T⌉₊ ≤ L ∧
      Real.log L ^ 1 / L < ε ^ 2 / K ^ 2 :=
    (Filter.eventually_ge_atTop L₀').and ((Filter.eventually_ge_atTop 160000).and
      ((Filter.eventually_ge_atTop _).and (D5TheoremG.eventually_log_pow_div 1 hδ)))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨L₀, fun L hL n hn => ?_⟩
  obtain ⟨h1, hbig, hexpT, hlogL⟩ := hL₀ L hL
  obtain ⟨hn1, hn2⟩ := hn
  have hLr : (160000 : ℝ) ≤ L := by exact_mod_cast hbig
  have hLpos : (0 : ℝ) < L := by linarith
  have hLof : Lof n = L := by
    unfold Lof
    rw [Nat.log_eq_of_pow_le_of_lt_pow hn1 (by rwa [show L - 1 + 1 = L by omega])]
    omega
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hlogT : T ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hexpT)
  set η := K * Real.sqrt (Real.log L / L) with hηdef
  have hη0 : 0 ≤ η := by positivity
  have hηε : η ≤ ε := by
    have hsq : η ^ 2 = K ^ 2 * (Real.log L / L) := by
      rw [hηdef, mul_pow, Real.sq_sqrt (by positivity)]
    rw [pow_one, lt_div_iff₀ (by positivity)] at hlogL
    have : η ^ 2 ≤ ε ^ 2 := by
      rw [hsq]
      have := div_mul_cancel₀ (ε ^ 2) (by positivity : K ^ 2 ≠ 0)
      nlinarith
    nlinarith
  have hη8 : η ≤ 1 / 8 := hηε.trans (min_le_left _ _)
  have hηC : 2 * η * C' ≤ 0.01 := by
    have : η ≤ 0.005 / (C' + 1) := hηε.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hsqL2 := Real.sq_sqrt hLpos.le
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  set h := 1 / (2 * Real.pi * Real.sqrt L) with hhdef
  have hh0 : 0 < h := by positivity
  have hhη : h ≤ η := by
    -- `1 ≤ 2πK√(log L)` from `log L ≥ 1/(4π²K²)`
    have hlogL' : 1 ≤ 4 * Real.pi ^ 2 * K ^ 2 * Real.log L := by
      rw [hT, div_le_iff₀ (by positivity)] at hlogT; linarith
    have hs : Real.sqrt (Real.log L / L) = Real.sqrt (Real.log L) / Real.sqrt L :=
      Real.sqrt_div' _ hLpos.le
    have hsl := Real.sq_sqrt hlog0
    have hsl0 := Real.sqrt_nonneg (Real.log L)
    have : 1 ≤ 2 * Real.pi * K * Real.sqrt (Real.log L) := by
      have h2 : (2 * Real.pi * K * Real.sqrt (Real.log L)) ^ 2 = 4 * Real.pi ^ 2 * K ^ 2 *
          Real.log L := by rw [mul_pow, hsl]; ring
      have hy0 : 0 ≤ 2 * Real.pi * K * Real.sqrt (Real.log L) := by positivity
      by_contra hlt; rw [not_le] at hlt
      nlinarith [mul_le_mul_of_nonneg_left hlt.le hy0]
    rw [hhdef, hηdef, hs, div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  -- the structure of the odd sum
  obtain ⟨M, hM, hMn, hMlow⟩ := oddSum_lower n L (by
    have : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow; omega) hn2
  set f : ℝ → ℝ := fun α => (D8Coverage.Sn n α).re with hf
  set g : ℝ → ℝ := fun α => (2 * OddSum n α).re with hg
  have hcont_e : ∀ c : ℝ, Continuous fun α : ℝ => e (α * c) := fun c => by unfold e; fun_prop
  have hfc : Continuous f := by
    refine Complex.continuous_re.comp ?_
    unfold D8Coverage.Sn; fun_prop
  have hgc : Continuous g := by
    refine Complex.continuous_re.comp (continuous_const.mul ?_)
    unfold OddSum
    exact continuous_finsetSum _ fun m _ => hcont_e _
  -- `|f - g| ≤ C' n / L` on `[-η, η]`
  set c0 := C' * n / L with hc0
  have hfg : ∀ α ∈ Set.Icc (-η) η, g α - c0 ≤ f α := by
    intro α hα
    have hαη : |α| ≤ η := abs_le.mpr hα
    have hb := hC n (by rw [hLof]; exact h1) α (by rw [hLof]; exact hαη)
    rw [hLof, Real.rpow_neg_one] at hb
    have hre := Complex.abs_re_le_norm (D8Coverage.Sn n α - 2 * ∑ m ∈ (Ico 1 n).filter Odd, e (α * Dn n m))
    have hle : C * n * (L : ℝ)⁻¹ ≤ c0 := by
      rw [hc0, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Nat.cast_nonneg _)) (by positivity)
    simp only [hf, hg, OddSum]
    rw [Complex.sub_re] at hre
    have := neg_abs_le ((D8Coverage.Sn n α).re - (2 * ∑ m ∈ (Ico 1 n).filter Odd, e (α * Dn n m)).re)
    linarith
  have hI1 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (f := fun α => g α - c0) (g := f) (by linarith : -η ≤ η)
    ((hgc.sub continuous_const).intervalIntegrable (-η) η) (hfc.intervalIntegrable (-η) η) hfg
  rw [intervalIntegral.integral_sub (hgc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hI1
  -- cosine facts on `[-η, η]`
  have hcos0 : ∀ α ∈ Set.Icc (-η) η, 0 ≤ Real.cos (2 * Real.pi * α) := by
    intro α hα
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> nlinarith [hα.1, hα.2]
  have hg2 : ∀ α ∈ Set.Icc (-η) η, 0 ≤ g α + 2 := by
    intro α hα
    have hc := hcos0 α hα
    have := hMlow α hc
    have hP := P_nonneg M (by linarith : (0 : ℝ) ≤ 2 * Real.cos (2 * Real.pi * α))
    have : 0 ≤ 2 * Real.cos (2 * Real.pi * α) * P M (2 * Real.cos (2 * Real.pi * α)) := by
      positivity
    simp only [hg]; linarith
  have hgh : ∀ α ∈ Set.Icc (-h) h, 7 / 16 * (n : ℝ) ≤ g α + 2 := by
    intro α hα
    have hαη : α ∈ Set.Icc (-η) η := ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have hc := hcos0 α hαη
    have hlow := hMlow α hc
    have hx2 : (2 * Real.pi * α) ^ 2 ≤ 1 / L := by
      have : |α| ≤ h := abs_le.mpr hα
      have h2 : (2 * Real.pi * α) ^ 2 = (2 * Real.pi) ^ 2 * |α| ^ 2 := by rw [sq_abs]; ring
      have hh1 : 2 * Real.pi * h = 1 / Real.sqrt L := by rw [hhdef]; field_simp
      have h3 : (2 * Real.pi) ^ 2 * h ^ 2 = 1 / (L : ℝ) := by
        calc (2 * Real.pi) ^ 2 * h ^ 2 = (2 * Real.pi * h) ^ 2 := by ring
          _ = 1 / (L : ℝ) := by rw [hh1, div_pow, hsqL2, one_pow]
      rw [h2, ← h3]
      have := abs_nonneg α
      gcongr
    have hx : (2 * Real.pi * α) ^ 2 * L ≤ 1 := by
      rw [le_div_iff₀ hLpos] at hx2; linarith
    have hx' : (2 * Real.pi * α) ^ 2 ≤ 1 / 4 := by
      have : 1 / (L : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith
      linarith
    have := integrand_ge M (by omega) hM hx hx'
    simp only [hg]; linarith
  have hI2 := intervalIntegral.integral_mono_interval (μ := MeasureTheory.volume)
    (f := fun α => g α + 2) (by linarith : -η ≤ -h) (by linarith : -h ≤ h) hhη
    (by
      rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun α hα => hg2 α ⟨hα.1.le, hα.2⟩)
    ((hgc.add continuous_const).intervalIntegrable _ _)
  have hI3 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (f := fun _ => 7 / 16 * (n : ℝ)) (g := fun α => g α + 2) (by linarith : -h ≤ h)
    (continuous_const.intervalIntegrable (-h) h) ((hgc.add continuous_const).intervalIntegrable _ _)
    hgh
  rw [intervalIntegral.integral_const, smul_eq_mul] at hI3
  rw [intervalIntegral.integral_add (hgc.intervalIntegrable (-η) η) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hI2
  -- the CorZ integral
  have hint : (∫ α in (-η)..η, D8Coverage.Sn n α).re = ∫ α in (-η)..η, f α := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _
      ((by unfold D8Coverage.Sn; fun_prop : Continuous fun α => D8Coverage.Sn n α).intervalIntegrable _ _)]
    rfl
  rw [hint]
  -- arithmetic
  have hnL : (L : ℝ) ≤ n := by
    have : L - 1 < 2 ^ (L - 1) := Nat.lt_two_pow_self
    have : L ≤ n := by omega
    exact_mod_cast this
  have hsqle : Real.sqrt L ≤ L / 400 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hsq1 : 1 ≤ Real.sqrt L := by rw [Real.one_le_sqrt]; linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  -- `∫ f ≥ 7 n h / 8 - 4η - 2η c0`
  have hmain : 7 / 16 * n * (2 * h) - 4 * η - 2 * η * c0 ≤ ∫ α in (-η)..η, f α := by
    have e1 : (h - -h) * (7 / 16 * (n : ℝ)) = 7 / 16 * n * (2 * h) := by ring
    have e2 : (η - -η) * 2 = 4 * η := by ring
    have e3 : (η - -η) * c0 = 2 * η * c0 := by ring
    linarith
  refine le_trans ?_ hmain
  have hhv : 7 / 16 * n * (2 * h) = 7 * n / (16 * Real.pi * Real.sqrt L) := by
    rw [hhdef]; field_simp
  have hc0v : 2 * η * c0 ≤ 0.01 * n / Real.sqrt L := by
    rw [hc0]
    have : 2 * η * (C' * n / L) = (2 * η * C') * (n / L) := by ring
    rw [this]
    have hnl : (n : ℝ) / L ≤ n / Real.sqrt L := by
      exact div_le_div_of_nonneg_left hn0 hsqL (by linarith)
    calc (2 * η * C') * (n / L) ≤ 0.01 * (n / L) :=
          mul_le_mul_of_nonneg_right hηC (by positivity)
      _ ≤ 0.01 * (n / Real.sqrt L) := mul_le_mul_of_nonneg_left hnl (by norm_num)
      _ = 0.01 * n / Real.sqrt L := by ring
  have h4η : 4 * η ≤ 0.01 * n / Real.sqrt L := by
    rw [le_div_iff₀ hsqL]
    have := mul_le_mul_of_nonneg_right hη8 hsqL.le
    linarith
  have h7 : 0.13 * (n : ℝ) / Real.sqrt L ≤ 7 * n / (16 * Real.pi * Real.sqrt L) := by
    rw [div_le_div_iff₀ hsqL (by positivity)]
    have hp := mul_nonneg (mul_nonneg hn0 hsqL.le) (by linarith : (0 : ℝ) ≤ 7 - 2.08 * Real.pi)
    have key : 7 * (n : ℝ) * Real.sqrt L - 0.13 * n * (16 * Real.pi * Real.sqrt L) =
        n * Real.sqrt L * (7 - 2.08 * Real.pi) := by ring
    linarith
  have : 0.11 * (n : ℝ) / Real.sqrt L = 0.13 * n / Real.sqrt L - 0.01 * n / Real.sqrt L -
      0.01 * n / Real.sqrt L := by ring
  rw [hhv]; linarith

end DigitSums.D8TheoremZ

#print axioms DigitSums.D8TheoremZ.Hs_repr
#print axioms DigitSums.D8TheoremZ.oddSum_lower
#print axioms DigitSums.D8TheoremZ.corZ_of_thmZ
