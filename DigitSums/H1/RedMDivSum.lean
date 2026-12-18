import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.P2Subpower

/-!
# Divisor sums for `prop:both`: `Σ_{x ≢ x'} (x - x', q) ≺ A²` and `τ_k(n) ≪ n^η`

Source: `/tmp/final/P1.tex`, proof of `prop:both`.
* l. 2133: "The sum of `d` on nonzero differences is `≺ A²` by divisor summation";
  l. 2165 (proof of (B4)): "there are `≪ A²/d` pairs since `d ∣ x' - x ≠ 0`".
  `sum_gcd_le`: `Σ_{0<h≤H} (h, q) ≤ H τ(q)`; `pair_gcd_sum`: for a finite set `X` of integers
  inside an interval of length `H`,
  `Σ_{x, x' ∈ X, x ≢ x' (q)} ((x - x') mod q, q) ≤ 2 |X| H τ(q)`, exactly the divisor sum that
  `b4_nonzero` (RedMB4) leaves on its right-hand side.
* l. 2106: "trivial divisor bound per integer", and "divisor-bounded coefficients":
  `tauK_le_pow`: `τ_k(n) ≤ τ(n)^k`; `tauK_le_rpow`: `τ_k(n) ≤ C n^η` for every `η > 0`.

Rigor: proved in Lean (standard axioms).
-/

open Finset
open scoped BigOperators

noncomputable section

namespace DigitSums.H1.RedM

/-- `Σ_{0<h≤H} (h, q) ≤ H τ(q)` for `q ≥ 1` (`prop:both`, l. 2133).
Rigor: proved in Lean (standard axioms). -/
theorem sum_gcd_le (q H : ℕ) (hq : 0 < q) :
    ∑ h ∈ Ioc 0 H, Nat.gcd h q ≤ H * q.divisors.card := by
  classical
  have h1 : ∀ h ∈ Ioc 0 H, Nat.gcd h q ≤ ∑ d ∈ q.divisors, (if d ∣ h then d else 0) := by
    intro h _
    have hmem : Nat.gcd h q ∈ q.divisors :=
      Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right h q, hq.ne'⟩
    have := Finset.single_le_sum (f := fun d => if d ∣ h then d else 0)
      (fun _ _ => Nat.zero_le _) hmem
    simpa [Nat.gcd_dvd_left h q] using this
  calc ∑ h ∈ Ioc 0 H, Nat.gcd h q
      ≤ ∑ h ∈ Ioc 0 H, ∑ d ∈ q.divisors, (if d ∣ h then d else 0) := Finset.sum_le_sum h1
    _ = ∑ d ∈ q.divisors, ∑ h ∈ Ioc 0 H, (if d ∣ h then d else 0) := Finset.sum_comm
    _ = ∑ d ∈ q.divisors, d * (H / d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div, smul_eq_mul,
          mul_comm]
    _ ≤ ∑ _d ∈ q.divisors, H := Finset.sum_le_sum fun d _ => Nat.mul_div_le H d
    _ = H * q.divisors.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- The gcd of a residue difference with `q`, as an integer gcd. -/
lemma gcd_val_intCast (q : ℕ) [NeZero q] (t : ℤ) :
    Nat.gcd ((t : ZMod q).val) q = Int.gcd t q := by
  rw [← Int.gcd_natCast_natCast, ZMod.val_intCast]
  exact Int.gcd_emod t q

/-- Sum of `g'(φ s)` over `S` with `φ` injective into `(0, H]`. -/
lemma sum_inj_le (S : Finset ℤ) (φ : ℤ → ℕ) (H : ℕ) (hφ : Set.InjOn φ S)
    (hS : ∀ s ∈ S, φ s ∈ Ioc 0 H) (f : ℕ → ℝ) (hf : ∀ h, 0 ≤ f h) :
    ∑ s ∈ S, f (φ s) ≤ ∑ h ∈ Ioc 0 H, f h := by
  classical
  rw [← Finset.sum_image hφ]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hf _)
  intro h hh
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hh
  exact hS s hs

/-- **Divisor sum over pairs** (`prop:both`, l. 2133). For `X ⊆ [a, a + H]`:
`Σ_{x, x' ∈ X, x ≢ x' (q)} ((x - x') mod q, q) ≤ 2 |X| H τ(q)`. This is the sum on the
right-hand side of `b4_nonzero`.
Rigor: proved in Lean (standard axioms). -/
theorem pair_gcd_sum (q : ℕ) [NeZero q] (X : Finset ℤ) (a : ℤ) (H : ℕ)
    (hX : ∀ x ∈ X, a ≤ x ∧ x ≤ a + H) :
    ∑ x ∈ X, ∑ x' ∈ X,
        (if (x : ZMod q) = x' then (0 : ℝ) else (Nat.gcd ((x : ZMod q) - x').val q : ℝ))
      ≤ 2 * X.card * H * q.divisors.card := by
  classical
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  set f : ℕ → ℝ := fun h => (Nat.gcd h q : ℝ) with hfdef
  have hf : ∀ h, 0 ≤ f h := fun h => Nat.cast_nonneg _
  have hsum : ∑ h ∈ Ioc 0 H, f h ≤ (H : ℝ) * q.divisors.card := by
    have := sum_gcd_le q H hq
    simp only [hfdef]
    exact_mod_cast this
  have hx : ∀ x ∈ X, ∑ x' ∈ X,
      (if (x : ZMod q) = x' then (0 : ℝ) else (Nat.gcd ((x : ZMod q) - x').val q : ℝ))
      ≤ 2 * ((H : ℝ) * q.divisors.card) := by
    intro x hxX
    have hterm : ∀ x' ∈ X,
        (if (x : ZMod q) = x' then (0 : ℝ) else (Nat.gcd ((x : ZMod q) - x').val q : ℝ))
        ≤ (if x < x' then f (x' - x).toNat else 0) + (if x' < x then f (x - x').toNat else 0) := by
      intro x' _
      by_cases he : (x : ZMod q) = x'
      · rw [if_pos he]
        have h1 : 0 ≤ (if x < x' then f (x' - x).toNat else 0) := by split_ifs <;> simp [hf]
        have h2 : 0 ≤ (if x' < x then f (x - x').toNat else 0) := by split_ifs <;> simp [hf]
        linarith
      · rw [if_neg he]
        have hc : ((x : ZMod q) - x') = ((x - x' : ℤ) : ZMod q) := by push_cast; ring
        rw [hc, gcd_val_intCast]
        rcases lt_trichotomy x x' with hlt | heq | hgt
        · rw [if_pos hlt, if_neg (not_lt.2 hlt.le), add_zero, hfdef]
          simp only
          have : Int.gcd (x - x') q = Nat.gcd (x' - x).toNat q := by
            rw [show x - x' = -(x' - x) by ring, Int.neg_gcd, ← Int.gcd_natCast_natCast,
              Int.toNat_of_nonneg (by linarith)]
          rw [this]
        · exact absurd (by rw [heq]) he
        · rw [if_neg (not_lt.2 hgt.le), if_pos hgt, zero_add, hfdef]
          simp only
          have : Int.gcd (x - x') q = Nat.gcd (x - x').toNat q := by
            rw [← Int.gcd_natCast_natCast, Int.toNat_of_nonneg (by linarith)]
          rw [this]
    have hA := hX x hxX
    calc _ ≤ ∑ x' ∈ X, ((if x < x' then f (x' - x).toNat else 0)
            + (if x' < x then f (x - x').toNat else 0)) := Finset.sum_le_sum hterm
      _ = (∑ x' ∈ X.filter (fun x' => x < x'), f (x' - x).toNat)
          + ∑ x' ∈ X.filter (fun x' => x' < x), f (x - x').toNat := by
          rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
      _ ≤ (∑ h ∈ Ioc 0 H, f h) + ∑ h ∈ Ioc 0 H, f h := by
          refine add_le_add (sum_inj_le _ _ H ?_ ?_ f hf) (sum_inj_le _ _ H ?_ ?_ f hf)
          · intro s hs t ht hst
            simp only [coe_filter, Set.mem_setOf_eq] at hs ht
            have := congrArg (fun n : ℕ => (n : ℤ)) hst
            simp only at this
            rw [Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by linarith)] at this
            linarith
          · intro s hs
            rw [Finset.mem_filter] at hs
            have hb := hX s hs.1
            rw [Finset.mem_Ioc]
            constructor <;> omega
          · intro s hs t ht hst
            simp only [coe_filter, Set.mem_setOf_eq] at hs ht
            have := congrArg (fun n : ℕ => (n : ℤ)) hst
            simp only at this
            rw [Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by linarith)] at this
            linarith
          · intro s hs
            rw [Finset.mem_filter] at hs
            have hb := hX s hs.1
            rw [Finset.mem_Ioc]
            constructor <;> omega
      _ ≤ 2 * ((H : ℝ) * q.divisors.card) := by linarith
  calc _ ≤ ∑ _x ∈ X, 2 * ((H : ℝ) * q.divisors.card) := Finset.sum_le_sum hx
    _ = 2 * X.card * H * q.divisors.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- `τ_k(n) ≤ τ(n)^k` for `n ≥ 1` (`prop:both`, l. 2106, "divisor-bounded coefficients").
Rigor: proved in Lean (standard axioms). -/
theorem tauK_le_pow (k n : ℕ) (hn : 1 ≤ n) :
    Spec.tauK k n ≤ ((n.divisors.card : ℕ) : ℝ) ^ k := by
  unfold Spec.tauK
  have key : ∀ k : ℕ, ∀ n : ℕ, 1 ≤ n →
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) n ≤ n.divisors.card ^ k := by
    intro k
    induction k with
    | zero =>
      intro n _
      rw [pow_zero, pow_zero, ArithmeticFunction.one_apply]
      split_ifs <;> simp
    | succ k ih =>
      intro n hn
      rw [pow_succ]
      have hz := @ArithmeticFunction.coe_mul_zeta_apply ℕ _
        ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) n
      rw [ArithmeticFunction.natCoe_nat] at hz
      rw [hz]
      calc ∑ i ∈ n.divisors, ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) i
          ≤ ∑ _i ∈ n.divisors, n.divisors.card ^ k := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' := Nat.mem_divisors.1 hi
            have hi1 : 1 ≤ i := Nat.pos_of_dvd_of_pos hi'.1 (by omega)
            refine (ih i hi1).trans (Nat.pow_le_pow_left ?_ k)
            exact Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hi'.1)
        _ = n.divisors.card ^ (k + 1) := by
            rw [Finset.sum_const, smul_eq_mul, pow_succ, mul_comm]
  exact_mod_cast key k n hn

/-- **Divisor bound for `τ_k`**: for every `η > 0` there is `C` with `τ_k(n) ≤ C n^η`
(`prop:both`, l. 2106). Rigor: proved in Lean (standard axioms). -/
theorem tauK_le_rpow (k : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → Spec.tauK k n ≤ C * (n : ℝ) ^ η := by
  obtain ⟨C, hC, hτ⟩ := DigitSums.H1.P2SubpowerAux.tau_bound (η / (k + 1)) (by positivity)
  refine ⟨C ^ k, by positivity, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc Spec.tauK k n ≤ ((n.divisors.card : ℕ) : ℝ) ^ k := tauK_le_pow k n hn
    _ ≤ (C * (n : ℝ) ^ (η / (k + 1))) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ n hn) k
    _ = C ^ k * (n : ℝ) ^ (η / (k + 1) * k) := by rw [mul_pow, ← Real.rpow_mul_natCast hn0]
    _ ≤ C ^ k * (n : ℝ) ^ η := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 ?_) (by positivity)
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

end DigitSums.H1.RedM
