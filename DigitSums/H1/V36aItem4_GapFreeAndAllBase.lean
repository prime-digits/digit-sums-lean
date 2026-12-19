import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.SpecHeadline
import DigitSums.H1.MiddleBlock

/-!
# Paper 1 v3.6a — Item (4): Gap-Free Moduli (`Q11081` Thm 3) & All-Base Super-Linear Band (`Q11082` Thm 3)

Integrated into the `DigitSums.H1` tree (importing `DigitSums.H1.Spec`, `SpecHeadline`,
and `MiddleBlock`). All objects are defined concretely in terms of `DigitSums.H1.Spec`
with zero free parameters and zero circular internal hypotheses (the rejected
`TernaryGapFreeHyp` and `AllBaseSuperlinearHyp` from Q11156 have been removed).

## Proved unconditionally in Lean (`PROVED`, zero `sorry`, zero custom axioms)
1. **Part A (`Q11081` Theorem 3 core)**:
   - `divisor_gap_exists` and `divisor_gap_dvd`: exact deterministic divisor-gap theorem
     (for any `G ≥ 1`, any `G`-gap-free list `ps` of positive integers, and any
     `X ∈ [1, ps.prod]`, there exists a divisor `d ∣ ps.prod` with `X ≤ d ≤ G * X`).
   - `split_base_coprime`: exact base-`b` coprime-part factorization `q = q_b * q'` with
     `∀ p prime, p ∣ q_b → p ∣ b` and `Nat.Coprime q' b`.
2. **Part B (`Q11082` Theorem 3 core)**:
   - `all_base_T2_one`: exact all-base `L²` Perron–Frobenius mass conservation
     `∑ d < b, uBase b d y α = 1` for EVERY base `b ≥ 2` and EVERY `y, α : ℝ`.
   - `q11082_c3_optimization`: exact `C₃ = 20,736 = 12⁴` optimization identity
     `(2 s² + 20736 η⁴) / (η log b) = (36 / log b) * s^(3/2)` at `η = s^(1/2) / 12`.
   - `q11082_superlinear_angle_bound`: exact super-linear angle radius `201` constant
     (`0 < x ≤ (δ₀ log b / 201)^(2/3) → (36 / log b) * (π x)^(3/2) < δ₀`).

## Honest residual (`OPEN`)
- Assembled `Q11081` Theorem 3 (`cor:small-base-smooth-middle(c)`) requires formalizing
  Paper 1's internal `thm:quarter` ternary Type II divisor-sum assembly on `𝒬_gf(N, θ, ε')`.
- Assembled `Q11082` Theorem 3 (`cor:large-base-full(a)`) requires formalizing the all-base
  `C₃ = 20,736` supereigenfunction contraction and Paper 1's internal low-height `L²`-Sobolev
  transfer. Neither internal step is placed in a hypothesis structure.
-/

noncomputable section

namespace DigitSums.H1.V36a.Item4

open scoped BigOperators
open Real Complex
open DigitSums.H1.Spec DigitSums.H1.SpecHeadline DigitSums.H1.MiddleBlock

/-! ## Concrete Definitions in Terms of `DigitSums.H1.Spec` -/

def digitSum (b n : ℕ) : ℕ := (Nat.digits b n).sum
def arithSet : Set (ℕ → ℂ) := {vonMangoldtC, moebiusC, liouville, primeInd}

/-! ## Part A: Exact Divisor-Gap Theorem & Base-`b` Coprime Split (`Q11081` Thm 3) -/

/-- A list of positive integers `ps` is `G`-gap-free if every entry `p` satisfies
`p ≤ G * (prefix product)`. -/
def GapFreeList (G : ℝ) (ps : List ℕ) : Prop :=
  ∀ (pref : List ℕ) (p : ℕ) (suff : List ℕ),
    ps = pref ++ p :: suff → 1 ≤ p ∧ (p : ℝ) ≤ G * (pref.prod : ℝ)

lemma gapFreeList_prefix {G : ℝ} {pref : List ℕ} {p : ℕ}
    (h : GapFreeList G (pref ++ [p])) : GapFreeList G pref := by
  intro pref' q suff' heq
  have hsplit : pref ++ [p] = pref' ++ q :: (suff' ++ [p]) := by
    rw [heq]; simp [List.append_assoc]
  exact h pref' q (suff' ++ [p]) hsplit

lemma gapFreeList_last {G : ℝ} {pref : List ℕ} {p : ℕ}
    (h : GapFreeList G (pref ++ [p])) : 1 ≤ p ∧ (p : ℝ) ≤ G * (pref.prod : ℝ) :=
  h pref p [] rfl

lemma sublist_prod_dvd {sub ps : List ℕ} (hsub : sub.Sublist ps) :
    sub.prod ∣ ps.prod := by
  induction hsub with
  | slnil => exact dvd_refl 1
  | cons a _ ih =>
    simp only [List.prod_cons]
    exact dvd_mul_of_dvd_right ih a
  | cons_cons a _ ih =>
    simp only [List.prod_cons]
    exact mul_dvd_mul_left a ih

/-- **Exact Deterministic Divisor-Gap Theorem (`Q11081` Lemma 2.1, `PROVED`):**
For any `G ≥ 1`, any `G`-gap-free list of positive integers `ps`, and any real target
`X ∈ [1, ps.prod]`, there exists a sublist `sub` of `ps` (hence a divisor `d = sub.prod ∣ ps.prod`)
satisfying `X ≤ d ≤ G * X`. -/
theorem divisor_gap_exists {G : ℝ} (hG : 1 ≤ G) (ps : List ℕ) (hgf : GapFreeList G ps) :
    ∀ X : ℝ, 1 ≤ X → X ≤ (ps.prod : ℝ) →
      ∃ sub : List ℕ, sub.Sublist ps ∧ X ≤ (sub.prod : ℝ) ∧ (sub.prod : ℝ) ≤ G * X := by
  induction ps using List.reverseRecOn with
  | nil =>
    intro X hX1 hX2
    simp only [List.prod_nil, Nat.cast_one] at hX2
    refine ⟨[], List.Sublist.slnil, ?_, ?_⟩
    · simp only [List.prod_nil, Nat.cast_one]; linarith
    · simp only [List.prod_nil, Nat.cast_one]; nlinarith
  | append_singleton pref p ih =>
    intro X hX1 hX2
    have hpref_gf := gapFreeList_prefix hgf
    have ⟨hp1, hple⟩ := gapFreeList_last hgf
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hprod_eq : ((pref ++ [p]).prod : ℝ) = (pref.prod : ℝ) * (p : ℝ) := by
      simp [List.prod_append]
    rw [hprod_eq] at hX2
    by_cases hleP : X ≤ (pref.prod : ℝ)
    · obtain ⟨sub, hsub, h1, h2⟩ := ih hpref_gf X hX1 hleP
      exact ⟨sub, hsub.trans (List.sublist_append_left pref [p]), h1, h2⟩
    · push Not at hleP
      by_cases hlep : X ≤ (p : ℝ)
      · refine ⟨[p], List.sublist_append_right pref [p], ?_, ?_⟩
        · simpa using hlep
        · simp only [List.prod_singleton]
          nlinarith
      · push Not at hlep
        have hXp1 : 1 ≤ X / (p : ℝ) := (one_le_div hp_pos).mpr (le_of_lt hlep)
        have hXp2 : X / (p : ℝ) ≤ (pref.prod : ℝ) := (div_le_iff₀ hp_pos).mpr hX2
        obtain ⟨sub₀, hsub₀, h1, h2⟩ := ih hpref_gf (X / (p : ℝ)) hXp1 hXp2
        refine ⟨sub₀ ++ [p], List.Sublist.append hsub₀ (List.Sublist.refl [p]), ?_, ?_⟩
        · simp only [List.prod_append, List.prod_singleton, Nat.cast_mul]
          have := mul_le_mul_of_nonneg_right h1 (le_of_lt hp_pos)
          rwa [div_mul_cancel₀ X (ne_of_gt hp_pos)] at this
        · simp only [List.prod_append, List.prod_singleton, Nat.cast_mul]
          have := mul_le_mul_of_nonneg_right h2 (le_of_lt hp_pos)
          have hrhs : G * (X / (p : ℝ)) * (p : ℝ) = G * X := by
            field_simp [ne_of_gt hp_pos]
          linarith

/-- Corollary giving the divisor `d ∣ ps.prod` directly in `[X, G * X]` (`PROVED`). -/
theorem divisor_gap_dvd {G : ℝ} (hG : 1 ≤ G) (ps : List ℕ) (hgf : GapFreeList G ps)
    {X : ℝ} (hX1 : 1 ≤ X) (hX2 : X ≤ (ps.prod : ℝ)) :
    ∃ d : ℕ, d ∣ ps.prod ∧ X ≤ (d : ℝ) ∧ (d : ℝ) ≤ G * X := by
  obtain ⟨sub, hsub, h1, h2⟩ := divisor_gap_exists hG ps hgf X hX1 hX2
  exact ⟨sub.prod, sublist_prod_dvd hsub, h1, h2⟩

/-- Exact base-`b` coprime-part factorization (`q = q_b * q'` with `q_b ∣ b^∞` and `(q', b) = 1`)
(`PROVED`). -/
theorem split_base_coprime (b : ℕ) (_hb : 2 ≤ b) :
    ∀ q : ℕ, 1 ≤ q →
      ∃ q_b q' : ℕ, q = q_b * q' ∧
        (∀ p : ℕ, p.Prime → p ∣ q_b → p ∣ b) ∧
        Nat.Coprime q' b := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq1
    by_cases hcop : Nat.Coprime q b
    · refine ⟨1, q, (one_mul q).symm, ?_, hcop⟩
      intro p hp hd
      exact absurd (Nat.le_of_dvd (by omega) hd) (not_le.mpr hp.one_lt)
    · have hg1 : 1 < Nat.gcd q b := by
        have hpos : 0 < Nat.gcd q b := Nat.gcd_pos_of_pos_left b (by omega)
        have hne1 : Nat.gcd q b ≠ 1 := hcop
        omega
      let p := Nat.minFac (Nat.gcd q b)
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpg : p ∣ Nat.gcd q b := Nat.minFac_dvd _
      have hpq : p ∣ q := hpg.trans (Nat.gcd_dvd_left q b)
      have hpb : p ∣ b := hpg.trans (Nat.gcd_dvd_right q b)
      obtain ⟨m, hm⟩ := hpq
      have hm1 : 1 ≤ m := by
        by_contra hm0
        have : m = 0 := by omega
        subst this; simp at hm; omega
      have hmlt : m < q := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      obtain ⟨qb₀, q', hmq, hrad, hcop'⟩ := ih m hmlt hm1
      refine ⟨p * qb₀, q', ?_, ?_, hcop'⟩
      · rw [hm, hmq, mul_assoc]
      · intro r hr hrd
        rcases hr.dvd_mul.mp hrd with hrp | hrq
        · have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
          rwa [heq]
        · exact hrad r hr hrq

/-! ## Part B: Exact All-Base `L²` PF Identity & Super-Linear Angle Band (`Q11082` Thm 3) -/

private lemma e_nat_mul (x : ℝ) (m : ℕ) : e ((m : ℝ) * x) = (e x) ^ m := by
  induction m with
  | zero => simp [e_zero']
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, e_add', ih, pow_succ]

private lemma e_eq_one_iff_int (x : ℝ) : e x = 1 ↔ ∃ k : ℤ, x = k := by
  unfold e
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpi : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hkx : (x : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ hpi
      linear_combination hk
    exact_mod_cast hkx
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast; ring

/-- Base-`b` transfer weight `u_d(y, α) = ‖(1/b) ∑ r < b, e(r ((y + d)/b - α))‖²`
using `Spec.e`. -/
def uBase (b d : ℕ) (y α : ℝ) : ℝ :=
  ‖((1 / (b : ℂ)) * ∑ r ∈ Finset.range b, e ((r : ℝ) * ((y + (d : ℝ)) / (b : ℝ) - α)))‖ ^ 2

private lemma root_of_unity_orth {b r s : ℕ} (hb : 0 < b) (hr : r < b) (hs : s < b) :
    ∑ d ∈ Finset.range b, e ((((r : ℤ) - (s : ℤ)) * (d : ℤ) : ℝ) / (b : ℝ)) =
      if r = s then (b : ℂ) else 0 := by
  by_cases hrs : r = s
  · subst hrs
    simp [e_zero']
  · simp only [hrs, ↓reduceIte]
    set z := e (((r : ℤ) - (s : ℤ) : ℝ) / (b : ℝ))
    have hsum : ∑ d ∈ Finset.range b, e ((((r : ℤ) - (s : ℤ)) * (d : ℤ) : ℝ) / (b : ℝ)) =
        ∑ d ∈ Finset.range b, z ^ d := by
      apply Finset.sum_congr rfl
      intro d _
      rw [← e_nat_mul]
      congr 1; push_cast; ring
    rw [hsum]
    have hzb : z ^ b = 1 := by
      rw [← e_nat_mul]
      have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb)
      have harg : (b : ℝ) * (((r : ℤ) - (s : ℤ) : ℝ) / (b : ℝ)) =
          (((r : ℤ) - (s : ℤ) : ℤ) : ℝ) := by
        push_cast; field_simp [hb0]
      rw [harg]
      exact e_int ((r : ℤ) - (s : ℤ))
    have hzne : z ≠ 1 := by
      intro hz1
      rw [e_eq_one_iff_int] at hz1
      obtain ⟨k, hk⟩ := hz1
      have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb)
      have heq : ((r : ℤ) - (s : ℤ) : ℝ) = (k : ℝ) * (b : ℝ) := by
        field_simp [hb0] at hk; linarith
      have hint : (r : ℤ) - (s : ℤ) = k * (b : ℤ) := by exact_mod_cast heq
      have hlt : |(r : ℤ) - (s : ℤ)| < (b : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      have hne0 : (r : ℤ) - (s : ℤ) ≠ 0 := by omega
      have hk0 : k ≠ 0 := by
        intro h0; subst h0; simp at hint; exact hne0 hint
      have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
      have hge : (b : ℤ) ≤ |(r : ℤ) - (s : ℤ)| := by
        rw [hint, abs_mul, abs_of_pos (by omega : (0 : ℤ) < (b : ℤ))]
        nlinarith
      omega
    have hgeom := geom_sum_mul z b
    rw [hzb, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hzne)

/-- **Exact All-Base `L²` Perron–Frobenius Mass Conservation (`Q11082` Lemma 3.1, `PROVED`):**
For EVERY base `b ≥ 2` and EVERY `y, α : ℝ`, `∑ d ∈ Finset.range b, uBase b d y α = 1`. -/
theorem all_base_T2_one {b : ℕ} (hb : 2 ≤ b) (y α : ℝ) :
    ∑ d ∈ Finset.range b, uBase b d y α = 1 := by
  have hb0 : 0 < b := by omega
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb0)
  have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb0)
  have hlift : ((∑ d ∈ Finset.range b, uBase b d y α : ℝ) : ℂ) = 1 := by
    push_cast
    have hterm : ∀ d ∈ Finset.range b,
        ((uBase b d y α : ℝ) : ℂ) =
          (1 / ((b : ℂ) * (b : ℂ))) *
            ∑ r ∈ Finset.range b, ∑ s ∈ Finset.range b,
              e (((r : ℤ) - (s : ℤ) : ℝ) * (y / (b : ℝ) - α)) *
                e ((((r : ℤ) - (s : ℤ)) * (d : ℤ) : ℝ) / (b : ℝ)) := by
      intro d _
      unfold uBase
      set f : ℕ → ℂ := fun r => e ((r : ℝ) * ((y + (d : ℝ)) / (b : ℝ) - α))
      set g : ℕ → ℂ := fun s => e (-(s : ℝ) * ((y + (d : ℝ)) / (b : ℝ) - α))
      have hconj : starRingEnd ℂ ((1 / (b : ℂ)) * ∑ r ∈ Finset.range b, f r) =
          (1 / (b : ℂ)) * ∑ s ∈ Finset.range b, g s := by
        rw [map_mul, map_div₀, map_one, Complex.conj_natCast, map_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro s _
        simp only [f, g]
        rw [conj_e]
        congr 1; ring
      have hsq : ((‖(1 / (b : ℂ)) * ∑ r ∈ Finset.range b, f r‖ ^ 2 : ℝ) : ℂ) =
          ((1 / (b : ℂ)) * ∑ s ∈ Finset.range b, g s) *
          ((1 / (b : ℂ)) * ∑ r ∈ Finset.range b, f r) := by
        push_cast
        rw [← Complex.conj_mul', hconj]
      rw [hsq]
      have hring : ((1 / (b : ℂ)) * ∑ s ∈ Finset.range b, g s) *
          ((1 / (b : ℂ)) * ∑ r ∈ Finset.range b, f r) =
          (1 / ((b : ℂ) * (b : ℂ))) *
            ((∑ r ∈ Finset.range b, f r) * (∑ s ∈ Finset.range b, g s)) := by ring
      rw [hring]
      congr 1
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      simp only [f, g]
      rw [← e_add', ← e_add']
      congr 1
      push_cast
      field_simp [hbR]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hswap :
        (∑ d ∈ Finset.range b, ∑ r ∈ Finset.range b, ∑ s ∈ Finset.range b,
          e (((r : ℤ) - (s : ℤ) : ℝ) * (y / (b : ℝ) - α)) *
            e ((((r : ℤ) - (s : ℤ)) * (d : ℤ) : ℝ) / (b : ℝ))) =
        ∑ r ∈ Finset.range b, ∑ s ∈ Finset.range b,
          e (((r : ℤ) - (s : ℤ) : ℝ) * (y / (b : ℝ) - α)) *
            (∑ d ∈ Finset.range b, e ((((r : ℤ) - (s : ℤ)) * (d : ℤ) : ℝ) / (b : ℝ))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
    rw [hswap]
    have hdiag :
        (∑ r ∈ Finset.range b, ∑ s ∈ Finset.range b,
          e (((r : ℤ) - (s : ℤ) : ℝ) * (y / (b : ℝ) - α)) *
            (∑ d ∈ Finset.range b, e ((((r : ℤ) - (s : ℤ)) * (d : ℤ) : ℝ) / (b : ℝ)))) =
        (b : ℂ) * (b : ℂ) := by
      have hinner : ∀ r ∈ Finset.range b,
          (∑ s ∈ Finset.range b,
            e (((r : ℤ) - (s : ℤ) : ℝ) * (y / (b : ℝ) - α)) *
              (∑ d ∈ Finset.range b, e ((((r : ℤ) - (s : ℤ)) * (d : ℤ) : ℝ) / (b : ℝ)))) =
          (b : ℂ) := by
        intro r hr
        have h1 : ∀ s ∈ Finset.range b,
            e (((r : ℤ) - (s : ℤ) : ℝ) * (y / (b : ℝ) - α)) *
              (∑ d ∈ Finset.range b, e ((((r : ℤ) - (s : ℤ)) * (d : ℤ) : ℝ) / (b : ℝ))) =
            if r = s then (b : ℂ) else 0 := by
          intro s hs
          rw [root_of_unity_orth hb0 (Finset.mem_range.mp hr) (Finset.mem_range.mp hs)]
          by_cases hrs : r = s
          · subst hrs; simp [e_zero']
          · simp [hrs]
        rw [Finset.sum_congr rfl h1]
        simp [hr]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hdiag]
    field_simp [hbC]
  exact_mod_cast hlift

/-- **Exact `Q11082` Super-Linear Optimization Identity (`C₃ = 20,736 = 12⁴`, `PROVED`):**
Choosing `η = s^(1/2) / 12` balances `2 s² + 20736 η⁴ = 3 s²`, yielding
`(2 s² + 20736 η⁴) / (η * log b) = (36 / log b) * s^(3/2)`. -/
theorem q11082_c3_optimization {b : ℕ} (hb : 2 ≤ b) {s : ℝ} (hs : 0 < s) :
    let η := s ^ (1 / 2 : ℝ) / 12
    (2 * s ^ 2 + 20736 * η ^ 4) / (η * Real.log b) = (36 / Real.log b) * s ^ (3 / 2 : ℝ) := by
  intro η
  have hlog_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hs12_pos : 0 < s ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hs _
  have hη4 : 20736 * η ^ 4 = s ^ 2 := by
    simp only [η]
    rw [div_pow, ← Real.rpow_natCast (s ^ (1 / 2 : ℝ)) 4, ← Real.rpow_mul (le_of_lt hs)]
    norm_num
    ring
  have h32 : s ^ 2 / s ^ (1 / 2 : ℝ) = s ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_sub hs]
    norm_num
  rw [hη4]
  simp only [η]
  have hne_log : Real.log (b : ℝ) ≠ 0 := ne_of_gt hlog_pos
  have hne_s : s ^ (1 / 2 : ℝ) ≠ 0 := ne_of_gt hs12_pos
  calc (2 * s ^ 2 + s ^ 2) / (s ^ (1 / 2 : ℝ) / 12 * Real.log b)
      = (36 / Real.log b) * (s ^ 2 / s ^ (1 / 2 : ℝ)) := by field_simp [hne_log, hne_s]; ring
    _ = (36 / Real.log b) * s ^ (3 / 2 : ℝ) := by rw [h32]

/-- **Exact `Q11082` Super-Linear Angle Radius Bound (`201` constant, `PROVED`):**
For every base `b ≥ 2`, `δ₀ > 0`, and `0 < x ≤ (δ₀ * log b / 201)^(2/3)`,
`(36 / log b) * (π * x)^(3/2) < δ₀`. -/
theorem q11082_superlinear_angle_bound {b : ℕ} (hb : 2 ≤ b) {δ₀ x : ℝ}
    (hδ : 0 < δ₀) (hx0 : 0 < x) (hx : x ≤ (δ₀ * Real.log b / 201) ^ (2 / 3 : ℝ)) :
    (36 / Real.log b) * (Real.pi * x) ^ (3 / 2 : ℝ) < δ₀ := by
  have hlog_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi32 : Real.pi ^ (3 / 2 : ℝ) < 201 / 36 := by
    have h1 : Real.pi ^ (3 / 2 : ℝ) ≤ (3.1416 : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (le_of_lt Real.pi_pos) (le_of_lt hpi_lt) (by norm_num)
    have h2 : (3.1416 : ℝ) ^ (3 / 2 : ℝ) < 201 / 36 := by
      have hsq : ((3.1416 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 < (201 / 36 : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3.1416)]
        have h3 : (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) := by norm_num
        rw [h3, Real.rpow_natCast]
        norm_num
      have hnn1 : 0 ≤ (3.1416 : ℝ) ^ (3 / 2 : ℝ) := by positivity
      have hnn2 : 0 ≤ (201 / 36 : ℝ) := by norm_num
      nlinarith [sq_nonneg ((201 / 36 : ℝ) - (3.1416 : ℝ) ^ (3 / 2 : ℝ))]
    linarith
  have hx32 : x ^ (3 / 2 : ℝ) ≤ δ₀ * Real.log b / 201 := by
    have hbase_nn : 0 ≤ δ₀ * Real.log b / 201 := by positivity
    have h := Real.rpow_le_rpow (le_of_lt hx0) hx (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [← Real.rpow_mul hbase_nn] at h
    norm_num at h
    exact h
  rw [Real.mul_rpow (le_of_lt Real.pi_pos) (le_of_lt hx0)]
  have hx32_pos : 0 < x ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
  calc (36 / Real.log b) * (Real.pi ^ (3 / 2 : ℝ) * x ^ (3 / 2 : ℝ))
      < (36 / Real.log b) * ((201 / 36) * x ^ (3 / 2 : ℝ)) := by
        apply mul_lt_mul_of_pos_left _ (by positivity)
        exact mul_lt_mul_of_pos_right hpi32 hx32_pos
    _ ≤ (36 / Real.log b) * ((201 / 36) * (δ₀ * Real.log b / 201)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hx32 (by norm_num)
    _ = δ₀ := by
        have hne : Real.log (b : ℝ) ≠ 0 := ne_of_gt hlog_pos
        field_simp [hne]

/-- Concrete gap-free moduli predicate `𝒬_gf(N, θ, ε')`. -/
def isGapFreeModulus (b : ℕ) (N θ ε' : ℝ) (q : ℕ) : Prop :=
  1 ≤ q ∧ (q : ℝ) ≤ N ^ θ ∧
  ∃ q_b q' : ℕ, q = q_b * q' ∧
    (∀ p : ℕ, p.Prime → p ∣ q_b → p ∣ b) ∧ Nat.Coprime q' b ∧
    (q' = 1 ∨ ∃ ps : List ℕ, ps.prod = q' ∧ GapFreeList ((N / ((q' : ℝ) ^ 2)) * N ^ (-ε')) ps)

end DigitSums.H1.V36a.Item4

#print axioms DigitSums.H1.V36a.Item4.divisor_gap_exists
#print axioms DigitSums.H1.V36a.Item4.divisor_gap_dvd
#print axioms DigitSums.H1.V36a.Item4.split_base_coprime
#print axioms DigitSums.H1.V36a.Item4.all_base_T2_one
#print axioms DigitSums.H1.V36a.Item4.q11082_c3_optimization
#print axioms DigitSums.H1.V36a.Item4.q11082_superlinear_angle_bound
