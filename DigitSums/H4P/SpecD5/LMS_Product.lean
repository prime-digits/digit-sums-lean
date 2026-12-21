import DigitSums.H4P.SpecD5.LMS_Carry

/-!
# H4P.SpecD5.LMS_Product — `lem:product` and Step 2 of `app:lms` (Paper 4 v8, l.1192–1199, l.1316)

Plan: `d1220-docs/p4v8/LMS-PLAN.md`, node **N3.2**.

* `product_formula` (PROVED): `g_L(n) = e(γ s_b(n mod b^L)) = ∑_{h < b^L} ĉ_L(h/b^L) e(hn/b^L)`
  (the first claim of `lem:product`, with the frozen `chat`).
* `coefT_expand` (PROVED, Step 2): `ã^θ_n = ∑_{h<Q} ĉ_L(h/Q) Λ(n) e(n(θ + h/Q))`, hence
  `Gw_expand`: `W_U[ã^θ](m) = ∑_{h<Q} ĉ_L(h/Q) W_U[a^{(θ+h/Q)}](m)`.

Numerical falsification: `d1220-scripts/lms_product_check.py`.
-/

open Finset

namespace H4P.SpecD5.LMS

open H4P.SpecHL H4P.SpecD5

lemma e_add' (x y : ℝ) : e (x + y) = e x * e y := DigitSums.H4P.HL.C.e_add x y

lemma e_intCast (z : ℤ) : e (z : ℝ) = 1 := H4P.HL.UR.DC.IntMCQD2.Q12275.e_int z

lemma e_add_int (x : ℝ) (z : ℤ) : e (x + z) = e x := by rw [e_add', e_intCast, mul_one]

lemma phiB_add_int (b : ℕ) (t : ℝ) (z : ℤ) : phiB b (t + z) = phiB b t := by
  unfold phiB; congr 1; refine sum_congr rfl (fun a _ => ?_)
  rw [mul_add, show (a : ℝ) * (z : ℝ) = ((a * z : ℤ) : ℝ) by push_cast; ring, e_add_int]

lemma chat_add_int (b : ℕ) (γ : ℝ) (k : ℕ) (x : ℝ) (z : ℤ) :
    chat b γ k (x + z) = chat b γ k x := by
  unfold chat; refine prod_congr rfl (fun i _ => ?_)
  rw [show γ - (b : ℝ) ^ i * (x + z) = (γ - (b : ℝ) ^ i * x) + ((-(b ^ i * z) : ℤ) : ℝ) by
    push_cast; ring, phiB_add_int]

lemma chat_succ (b : ℕ) (γ : ℝ) (L : ℕ) (x : ℝ) :
    chat b γ (L + 1) x = phiB b (γ - x) * chat b γ L (b * x) := by
  simp only [chat, prod_range_succ', pow_zero, one_mul]
  rw [mul_comm]
  refine congrArg (phiB b (γ - x) * ·) ?_
  exact prod_congr rfl (fun i _ => by rw [pow_succ, mul_assoc])

/-- Bridge to the tree: `s_b(n) = n mod b + s_b(⌊n/b⌋)`. -/
lemma sb_nat_div_mod (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    sb b (n : ℤ) = n % b + sb b ((n / b : ℕ) : ℤ) := by
  have h := H4P.HL.UR.DC.IntMCQD2.Q12275.sb_div_mod b n hb
  simp only [H4P.HL.UR.DC.IntMCQD2.Q12275.sb, Int.natAbs_natCast] at h
  simp only [sb, Int.toNat_natCast]
  exact h

/-- Orthogonality: `∑_{t<b} e(t(n-a)/b) = b · 1_{n ≡ a (b)}` for `a < b`. -/
lemma orth (b : ℕ) (hb : 1 ≤ b) (a n : ℕ) (ha : a < b) :
    ∑ t ∈ range b, e ((t : ℝ) * ((n : ℝ) - a) / b) = if n % b = a then (b : ℂ) else 0 := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : (n : ℝ) = b * ((n / b : ℕ) : ℝ) + ((n % b : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod n b).symm
  have hterm : ∀ t : ℕ, e ((t : ℝ) * ((n : ℝ) - a) / b) =
      e ((((n % b : ℕ) : ℤ) - (a : ℤ) : ℤ) * (t : ℝ) / b) := by
    intro t
    have hc1 : ((((n % b : ℕ) : ℤ) - (a : ℤ) : ℤ) : ℝ) = ((n % b : ℕ) : ℝ) - a := by
      simp only [Int.cast_sub, Int.cast_natCast]
    have hc2 : (((t * (n / b) : ℕ) : ℤ) : ℝ) = (t : ℝ) * ((n / b : ℕ) : ℝ) := by
      rw [Int.cast_natCast, Nat.cast_mul]
    rw [show (t : ℝ) * ((n : ℝ) - a) / b =
        ((((n % b : ℕ) : ℤ) - (a : ℤ) : ℤ) : ℝ) * (t : ℝ) / b + ((t * (n / b) : ℕ) : ℤ) by
      rw [hc1, hc2, hn]; field_simp; ring, e_add_int]
  simp_rw [hterm]
  split_ifs with h
  · simp [h, e]
  · have hmod : n % b < b := Nat.mod_lt _ (by omega)
    have := H4P.HL.UR.DC.IntMCQD2.Q12275.sum_e_div_eq_zero b hb (((n % b : ℕ) : ℤ) - (a : ℤ))
      (by omega) (by rw [abs_lt]; constructor <;> omega)
    exact this

/-- The inner sum over the top digit `t`. -/
lemma inner_t (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L k n : ℕ) :
    ∑ t ∈ range b, phiB b (γ - ((k + t * b ^ L : ℕ) : ℝ) / (b : ℝ) ^ (L + 1)) *
        e (((k + t * b ^ L : ℕ) : ℝ) * n / (b : ℝ) ^ (L + 1)) =
      e (γ * ((n % b : ℕ) : ℝ)) * e ((k : ℝ) * ((n / b : ℕ) : ℝ) / (b : ℝ) ^ L) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hbne : (b : ℂ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  unfold phiB
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  have hsplit : ∀ a t : ℕ, (1 / (b : ℂ)) * e ((a : ℝ) * (γ - ((k + t * b ^ L : ℕ) : ℝ) /
      (b : ℝ) ^ (L + 1))) * e (((k + t * b ^ L : ℕ) : ℝ) * n / (b : ℝ) ^ (L + 1)) =
      (1 / (b : ℂ)) * (e (a * γ) * e ((k : ℝ) * ((n : ℝ) - a) / (b : ℝ) ^ (L + 1))) *
        e ((t : ℝ) * ((n : ℝ) - a) / b) := by
    intro a t
    rw [mul_assoc, mul_assoc, mul_assoc, ← e_add', ← e_add', ← e_add']
    congr 2; push_cast; field_simp; ring

  simp_rw [hsplit]
  rw [sum_congr rfl (fun a ha => by rw [← mul_sum, orth b (by omega) a n (mem_range.mp ha)])]
  simp only [mul_ite, mul_zero]
  rw [sum_ite_eq, ite_eq_left_of_eq_true _ _ (eq_true (mem_range.mpr (Nat.mod_lt _ (by omega))))]
  have hn : (n : ℝ) - ((n % b : ℕ) : ℝ) = b * ((n / b : ℕ) : ℝ) := by
    have := Nat.div_add_mod n b
    have h2 : (n : ℝ) = b * ((n / b : ℕ) : ℝ) + ((n % b : ℕ) : ℝ) := by exact_mod_cast this.symm
    linarith
  rw [hn, mul_comm (((n % b : ℕ) : ℝ)) γ]
  have : (k : ℝ) * (b * ((n / b : ℕ) : ℝ)) / (b : ℝ) ^ (L + 1) =
      (k : ℝ) * ((n / b : ℕ) : ℝ) / (b : ℝ) ^ L := by
    rw [pow_succ]; field_simp
  rw [this]
  field_simp

/-- **`lem:product`, first claim.** `e(γ s_b(n mod b^L)) = ∑_{h<b^L} ĉ_L(h/b^L) e(hn/b^L)`. -/
theorem product_formula (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) : ∀ L n : ℕ,
    e (γ * (sb b ((n % b ^ L : ℕ) : ℤ) : ℝ)) =
      ∑ h ∈ range (b ^ L), chat b γ L ((h : ℝ) / (b : ℝ) ^ L) * e ((h : ℝ) * n / (b : ℝ) ^ L)
  | 0, n => by
      simp only [pow_zero, Nat.mod_one, range_one, sum_singleton, chat, prod_range_zero,
        Nat.cast_zero, zero_mul, zero_div, one_mul]
      simp [sb, e]
  | L + 1, n => by
      have hm := sb_nat_div_mod b hb (n % b ^ (L + 1))
      have h1 : n % b ^ (L + 1) % b = n % b :=
        Nat.mod_mod_of_dvd n (dvd_pow_self b (Nat.succ_ne_zero L))
      have h2 : n % b ^ (L + 1) / b = n / b % b ^ L := by
        rw [pow_succ', Nat.mod_mul_right_div_self]
      rw [hm, h1, h2, Nat.cast_add, mul_add, e_add', product_formula b hb γ L (n / b)]
      rw [show b ^ (L + 1) = b ^ L * b from pow_succ b L,
        H4P.HL.UR.DC.IntMCQD2.Q12275.sum_range_mul_split (b ^ L) _ b, mul_sum]
      refine sum_congr rfl (fun k _ => ?_)
      have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
      have hc : ∀ t : ℕ, chat b γ (L + 1) (((k + t * b ^ L : ℕ) : ℝ) / (b : ℝ) ^ (L + 1)) =
          phiB b (γ - ((k + t * b ^ L : ℕ) : ℝ) / (b : ℝ) ^ (L + 1)) *
            chat b γ L ((k : ℝ) / (b : ℝ) ^ L) := by
        intro t
        rw [chat_succ]
        refine congrArg (phiB b (γ - ((k + t * b ^ L : ℕ) : ℝ) / (b : ℝ) ^ (L + 1)) * ·) ?_
        have : (b : ℝ) * (((k + t * b ^ L : ℕ) : ℝ) / (b : ℝ) ^ (L + 1)) =
            (k : ℝ) / (b : ℝ) ^ L + ((t : ℤ) : ℝ) := by
          push_cast; field_simp; ring
        rw [this, chat_add_int]
      simp_rw [hc]
      have hre : ∑ t ∈ range b, phiB b (γ - ((k + t * b ^ L : ℕ) : ℝ) / (b : ℝ) ^ (L + 1)) *
            chat b γ L ((k : ℝ) / (b : ℝ) ^ L) *
            e (((k + t * b ^ L : ℕ) : ℝ) * n / (b : ℝ) ^ (L + 1)) =
          chat b γ L ((k : ℝ) / (b : ℝ) ^ L) *
            ∑ t ∈ range b, phiB b (γ - ((k + t * b ^ L : ℕ) : ℝ) / (b : ℝ) ^ (L + 1)) *
              e (((k + t * b ^ L : ℕ) : ℝ) * n / (b : ℝ) ^ (L + 1)) := by
        rw [mul_sum]; exact sum_congr rfl (fun t _ => by ring)
      rw [hre, inner_t b hb γ L k n]
      ring

/-- `a^{(α)}_n = Λ(n) e(nα)` (the paper's `a^{(α)}`, without the indicator, which `lmsSet` carries). -/
noncomputable def coefA (α : ℝ) (n : ℕ) : ℂ := (vM n : ℂ) * e (n * α)

/-- **Step 2, coefficientwise.** `ã^θ_n = ∑_{h<Q} ĉ_L(h/Q) a^{(θ+h/Q)}_n`. -/
theorem coefT_expand (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L : ℕ) (θ : ℝ) (n : ℕ) :
    coefT b γ L θ n = ∑ h ∈ range (b ^ L),
      chat b γ L ((h : ℝ) / (b : ℝ) ^ L) * coefA (θ + (h : ℝ) / (b : ℝ) ^ L) n := by
  unfold coefT coefA
  rw [product_formula b hb γ L n, mul_sum, sum_mul]
  refine sum_congr rfl (fun h _ => ?_)
  rw [mul_add, e_add', show (n : ℝ) * ((h : ℝ) / (b : ℝ) ^ L) = (h : ℝ) * n / (b : ℝ) ^ L by ring]
  ring

/-- **Step 2 (`W_U[ã^θ] = ∑_h ĉ(h) W_h`).** -/
theorem Gw_expand (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L : ℕ) (θ : ℝ) (s : Finset ℕ) (U m : ℕ) :
    H4P.HL.D.G10.Gw s (coefT b γ L θ) U m = ∑ h ∈ range (b ^ L),
      chat b γ L ((h : ℝ) / (b : ℝ) ^ L) *
        H4P.HL.D.G10.Gw s (coefA (θ + (h : ℝ) / (b : ℝ) ^ L)) U m := by
  unfold H4P.HL.D.G10.Gw
  simp_rw [coefT_expand b hb γ L θ, mul_sum]
  exact sum_comm

end H4P.SpecD5.LMS

#print axioms H4P.SpecD5.LMS.product_formula
#print axioms H4P.SpecD5.LMS.coefT_expand
#print axioms H4P.SpecD5.LMS.Gw_expand
