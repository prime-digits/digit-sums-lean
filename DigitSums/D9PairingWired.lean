/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L028 Target 6 (Paper D9 `carries_every_base.tex`, Section 4):
1. **Lemma `lem:bgr-3step-add`, second claim** (`lem_bgr_3step_add_Hbot`):
   wires `D9Contraction.three_step_prod_contraction` directly to the paper's carry-parity
   character sum
   `H_bot(w) = (-1)^{∑_{j=1}^{t-1} c_j(w)}` averaged over the multiplicative group
   `(ℤ/g^t ℤ)^×`, proving
   `‖E_{w ∈ (ℤ/g^t ℤ)^×} H_bot(w) e(θ w)‖ ≤ (1 - 1 / (16 π² g⁹))^((N₀ - 1) / 3)`
   for every `g ≥ 3`, `t ≥ 4`, `n : ℕ`, `θ ∈ ℝ`, where `N₀ = countNonFlat g (digit g n) 1 (t - 2)`.
2. **Lemma `lem:bgr-pairing` (full coset contraction, parts (i) and (ii))**:
   wires `D9Finish5.pairing_core`, `D9Finish5.pairing_nonflat`, and `D9Contraction`
   (`one_sub_abs_cos_ge_half_dist_sq`, `norm_one_add_ee`) to the actual coset average
   `E_{Y ∈ y₀ + g^{σ₀} ℤ / g^λ ℤ} e(α [Δ_{h;e₁} s_λ(Y) - Δ_{-h;-e₁} s_{min(λ,Q)}(N - Y)])`
   across `K` disjoint 5-digit blocks `I_ℓ = [j_ℓ, j_ℓ + 5) ⊂ [σ₀, λ)` (none straddling `Q`),
   proving both the universal bound `(1 - g⁻⁵ ‖2(g-1)α‖²)^K` and the interior/non-flat bound
   `(1 - 2 g⁻⁵ (1 - |cos(π(g-1)α)|))^{K_good}` (`lem_bgr_pairing_coset`), with zero unproved bridges.

Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, or `unsafe`.
-/
import DigitSums.D9Contraction
import DigitSums.D9Finish5

set_option autoImplicit false
open scoped Classical

namespace DigitSums.D9PairingWired

open Finset BigOperators DigitSums.D9Finish5 DigitSums.D9Contraction

/-! ## Part 1: Lemma `lem:bgr-3step-add`, second claim (`H_bot` on `(ℤ/g^t ℤ)^×`) -/

/-- The `j`-th base-`g` digit of `x`. -/
def digit (g x j : ℕ) : ℕ := x / g ^ j % g

theorem digit_lt {g : ℕ} (hg : 1 ≤ g) (x j : ℕ) : digit g x j < g :=
  Nat.mod_lt _ (by omega)

/-- Single-step borrow transition `c_{j+1} = 1[w_j + c_j > n_j]` (`Fin 2` valued). -/
def stepBorrow (nj wj : ℕ) (c : Fin 2) : Fin 2 :=
  if nj < wj + c.val then 1 else 0

/-- Iterated borrow sequence starting from `c₀` at position `a` for digit sequence `v`. -/
def borrowAt (g n v a : ℕ) (c₀ : Fin 2) : ℕ → Fin 2
  | 0 => c₀
  | k + 1 => stepBorrow (digit g n (a + k)) (digit g v k) (borrowAt g n v a c₀ k)

/-- The paper's carry/borrow parity character `H_bot(w) = (-1)^{∑_{j=1}^{t-1} c_j(w)}`
on `w ∈ [0, g^t)` where `c_0 = 0` and `c_{j+1} = 1[w_j + c_j > n_j]`. -/
def Hbot (g n t w : ℕ) : ℤ :=
  (-1) ^ (∑ j ∈ Finset.Ico 1 t, (borrowAt g n w 0 0 j).val)

/-- Multiplicative unit group `(ℤ/g^t ℤ)^×` represented in `Finset.range (g^t)`. -/
def unitGroup (g t : ℕ) : Finset ℕ :=
  (Finset.range (g ^ t)).filter (fun w => Nat.Coprime w (g ^ t))

/-- Tail average over `v ∈ [0, g^len)` starting at digit position `a` with incoming borrow `c₀`:
`(1 / g^len) ∑_{v < g^len} (-1)^{∑_{k=0}^{len-1} c_{k+1}} e(g^a θ v)`. -/
noncomputable def avgTail (g n : ℕ) (θ : ℝ) (a len : ℕ) (c₀ : Fin 2) : ℂ :=
  (1 / ((g ^ len : ℕ) : ℂ)) *
    ∑ v ∈ Finset.range (g ^ len),
      ((-1 : ℂ) ^ (∑ k ∈ Finset.range len, (borrowAt g n v a c₀ (k + 1)).val)) *
        ee ((g : ℝ) ^ a * θ * (v : ℝ))

private theorem borrowAt_div_g {g n u v a : ℕ} (_hg : 1 ≤ g) (hu : u < g) (c₀ : Fin 2) (k : ℕ) :
    borrowAt g n (u + g * v) a c₀ (k + 1) =
      borrowAt g n v (a + 1) (stepBorrow (digit g n a) u c₀) k := by
  induction k with
  | zero =>
    simp only [borrowAt, add_zero, digit, pow_zero, Nat.div_one]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  | succ m ih =>
    change stepBorrow (digit g n (a + (m + 1))) (digit g (u + g * v) (m + 1))
      (borrowAt g n (u + g * v) a c₀ (m + 1)) =
      stepBorrow (digit g n (a + 1 + m)) (digit g v m)
        (borrowAt g n v (a + 1) (stepBorrow (digit g n a) u c₀) m)
    rw [ih]
    congr 1
    · congr 1; omega
    · unfold digit
      rw [pow_succ', ← Nat.div_div_eq_div_mul, (divmod_digit hu).1]

private theorem sum_range_mul_split {α : Type*} [AddCommMonoid α] (A B : ℕ) (hA : 0 < A)
    (f : ℕ → α) :
    ∑ x ∈ Finset.range (A * B), f x =
      ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B, f (a + A * b) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x % A, x / A⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_range] at hx
    exact Finset.mem_sigma.2 ⟨Finset.mem_range.2 (Nat.mod_lt x hA),
      Finset.mem_range.2 ((Nat.div_lt_iff_lt_mul hA).2 (by rw [mul_comm]; exact hx))⟩
  · intro x₁ _ x₂ _ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    have h1 := Nat.mod_add_div x₁ A
    have h2 := Nat.mod_add_div x₂ A
    have hq : A * (x₁ / A) = A * (x₂ / A) := congrArg (A * ·) heq.2
    omega
  · intro ⟨a, b⟩ hab
    rcases Finset.mem_sigma.1 hab with ⟨ha, hb⟩
    rw [Finset.mem_range] at ha hb
    refine ⟨a + A * b, Finset.mem_range.2 ?_, ?_⟩
    · have h1 : A * (b + 1) ≤ A * B := Nat.mul_le_mul_left A hb
      have h2 : a + A * b < A * (b + 1) := by rw [mul_add, mul_one]; linarith
      omega
    · ext
      · exact by dsimp; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      · exact by dsimp; rw [Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt ha, zero_add]
  · intro x _; dsimp; rw [Nat.mod_add_div]

private theorem fin2_cases (c : Fin 2) : c = 0 ∨ c = 1 := by
  rcases (by omega : c.val = 0 ∨ c.val = 1) with h | h
  · left; exact Fin.ext h
  · right; exact Fin.ext h

/-- Exact transfer-matrix identity:
`avgTail g n θ a len c₀ = (matProd g (digit g n) θ a len) c₀ 0 + (matProd g (digit g n) θ a len) c₀ 1`. -/
theorem avgTail_eq_matProd {g n : ℕ} (hg : 3 ≤ g) (θ : ℝ) (len a : ℕ) (c₀ : Fin 2) :
    avgTail g n θ a len c₀ =
      (matProd g (digit g n) θ a len) c₀ 0 + (matProd g (digit g n) θ a len) c₀ 1 := by
  have hg_ne : (g : ℂ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  induction len generalizing a c₀ with
  | zero =>
    simp only [avgTail, matProd, pow_zero, Nat.cast_one, div_one, Finset.range_one, Finset.sum_singleton,
      Finset.range_zero, Finset.sum_empty, Nat.cast_zero, mul_zero, ee]
    rcases fin2_cases c₀ with rfl | rfl <;> simp
  | succ m ih =>
    unfold avgTail
    rw [pow_succ', sum_range_mul_split g (g ^ m) (by omega)]
    have hinner : ∀ u ∈ Finset.range g,
        ∑ v' ∈ Finset.range (g ^ m),
          ((-1 : ℂ) ^ (∑ k ∈ Finset.range (m + 1), (borrowAt g n (u + g * v') a c₀ (k + 1)).val)) *
            ee ((g : ℝ) ^ a * θ * ((u + g * v' : ℕ) : ℝ)) =
        ((-1 : ℂ) ^ (stepBorrow (digit g n a) u c₀).val * (ee ((g : ℝ) ^ a * θ)) ^ u) *
          (((g ^ m : ℕ) : ℂ) * avgTail g n θ (a + 1) m (stepBorrow (digit g n a) u c₀)) := by
      intro u hu
      have hu_lt : u < g := Finset.mem_range.1 hu
      unfold avgTail
      have hgm_ne : ((g ^ m : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast (pow_ne_zero m (show g ≠ 0 by omega))
      have hcancel : ((g ^ m : ℕ) : ℂ) * ((1 / ((g ^ m : ℕ) : ℂ)) *
          ∑ v ∈ Finset.range (g ^ m),
            ((-1 : ℂ) ^ (∑ k ∈ Finset.range m, (borrowAt g n v (a + 1) (stepBorrow (digit g n a) u c₀) (k + 1)).val)) *
              ee ((g : ℝ) ^ (a + 1) * θ * (v : ℝ))) =
          ∑ v ∈ Finset.range (g ^ m),
            ((-1 : ℂ) ^ (∑ k ∈ Finset.range m, (borrowAt g n v (a + 1) (stepBorrow (digit g n a) u c₀) (k + 1)).val)) *
              ee ((g : ℝ) ^ (a + 1) * θ * (v : ℝ)) := by
        rw [← mul_assoc, mul_one_div_cancel hgm_ne, one_mul]
      rw [hcancel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v' _ => ?_
      have hsum_exp : ∑ k ∈ Finset.range (m + 1), (borrowAt g n (u + g * v') a c₀ (k + 1)).val =
          (stepBorrow (digit g n a) u c₀).val +
            ∑ k ∈ Finset.range m,
              (borrowAt g n v' (a + 1) (stepBorrow (digit g n a) u c₀) (k + 1)).val := by
        rw [Finset.sum_range_succ']
        have h0 : borrowAt g n (u + g * v') a c₀ 1 = stepBorrow (digit g n a) u c₀ :=
          borrowAt_div_g (by omega) hu_lt c₀ 0
        rw [h0, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [borrowAt_div_g (by omega) hu_lt c₀ (k + 1)]
      rw [hsum_exp, pow_add]
      have hee_split : ee ((g : ℝ) ^ a * θ * ((u + g * v' : ℕ) : ℝ)) =
          (ee ((g : ℝ) ^ a * θ)) ^ u * ee ((g : ℝ) ^ (a + 1) * θ * (v' : ℝ)) := by
        rw [ee_pow_nat, ← ee_add]
        congr 1; push_cast; ring
      rw [hee_split]; ring
    rw [Finset.sum_congr rfl hinner]
    set b := digit g n a
    have hb : b < g := digit_lt (by omega) n a
    set w : ℂ := ee ((g : ℝ) ^ a * θ)
    set T0 : ℂ := avgTail g n θ (a + 1) m 0
    set T1 : ℂ := avgTail g n θ (a + 1) m 1
    have hsplit_u : ∑ u ∈ Finset.range g,
          ((-1 : ℂ) ^ (stepBorrow b u c₀).val * w ^ u) *
            (((g ^ m : ℕ) : ℂ) * avgTail g n θ (a + 1) m (stepBorrow b u c₀)) =
        ((g ^ m : ℕ) : ℂ) * ((g : ℂ) * (matM g b w c₀ 0 * T0 + matM g b w c₀ 1 * T1)) := by
      have hcut : ∀ k ≤ g,
          ∑ u ∈ Finset.range g,
            (if u < k then w ^ u * (((g ^ m : ℕ) : ℂ) * T0)
             else -(w ^ u * (((g ^ m : ℕ) : ℂ) * T1))) =
          ((g ^ m : ℕ) : ℂ) *
            ((∑ u ∈ Finset.range k, w ^ u) * T0 + (-(∑ u ∈ Finset.Ico k g, w ^ u)) * T1) := by
        intro k hk
        rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) hk]
        have hL : ∑ u ∈ Finset.Ico 0 k,
            (if u < k then w ^ u * (((g ^ m : ℕ) : ℂ) * T0)
             else -(w ^ u * (((g ^ m : ℕ) : ℂ) * T1))) =
            ((g ^ m : ℕ) : ℂ) * ((∑ u ∈ Finset.range k, w ^ u) * T0) := by
          rw [Nat.Ico_zero_eq_range]
          have : ∀ u ∈ Finset.range k,
              (if u < k then w ^ u * (((g ^ m : ℕ) : ℂ) * T0)
               else -(w ^ u * (((g ^ m : ℕ) : ℂ) * T1))) =
              w ^ u * (((g ^ m : ℕ) : ℂ) * T0) := fun u hu => by simp [Finset.mem_range.1 hu]
          rw [Finset.sum_congr rfl this, ← Finset.sum_mul]; ring
        have hR : ∑ u ∈ Finset.Ico k g,
            (if u < k then w ^ u * (((g ^ m : ℕ) : ℂ) * T0)
             else -(w ^ u * (((g ^ m : ℕ) : ℂ) * T1))) =
            ((g ^ m : ℕ) : ℂ) * ((-(∑ u ∈ Finset.Ico k g, w ^ u)) * T1) := by
          have : ∀ u ∈ Finset.Ico k g,
              (if u < k then w ^ u * (((g ^ m : ℕ) : ℂ) * T0)
               else -(w ^ u * (((g ^ m : ℕ) : ℂ) * T1))) =
              -(w ^ u * (((g ^ m : ℕ) : ℂ) * T1)) := fun u hu => by
            have := (Finset.mem_Ico.1 hu).1
            simp [show ¬ u < k by omega]
          rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib, ← Finset.sum_mul]; ring
        rw [hL, hR]; ring
      rcases fin2_cases c₀ with rfl | rfl
      · have heq : ∀ u ∈ Finset.range g,
            ((-1 : ℂ) ^ (stepBorrow b u 0).val * w ^ u) *
              (((g ^ m : ℕ) : ℂ) * avgTail g n θ (a + 1) m (stepBorrow b u 0)) =
            (if u < b + 1 then w ^ u * (((g ^ m : ℕ) : ℂ) * T0)
             else -(w ^ u * (((g ^ m : ℕ) : ℂ) * T1))) := by
          intro u _
          by_cases h : u < b + 1
          · have hstep : stepBorrow b u 0 = 0 := by unfold stepBorrow; simp only [Fin.val_zero, add_zero, show ¬ b < u by omega, ↓reduceIte]
            simp only [h, ↓reduceIte, hstep, Fin.val_zero, pow_zero, one_mul, T0]
          · have hstep : stepBorrow b u 0 = 1 := by unfold stepBorrow; simp only [Fin.val_zero, add_zero, show b < u by omega, ↓reduceIte]
            simp only [h, ↓reduceIte, hstep, Fin.val_one, pow_one, T1]; ring
        rw [Finset.sum_congr rfl heq, hcut (b + 1) (by omega)]
        simp only [matM, Matrix.of_apply]
        field_simp [hg_ne]
      · have heq : ∀ u ∈ Finset.range g,
            ((-1 : ℂ) ^ (stepBorrow b u 1).val * w ^ u) *
              (((g ^ m : ℕ) : ℂ) * avgTail g n θ (a + 1) m (stepBorrow b u 1)) =
            (if u < b then w ^ u * (((g ^ m : ℕ) : ℂ) * T0)
             else -(w ^ u * (((g ^ m : ℕ) : ℂ) * T1))) := by
          intro u _
          by_cases h : u < b
          · have hstep : stepBorrow b u 1 = 0 := by unfold stepBorrow; simp only [Fin.val_one, show ¬ b < u + 1 by omega, ↓reduceIte]
            simp only [h, ↓reduceIte, hstep, Fin.val_zero, pow_zero, one_mul, T0]
          · have hstep : stepBorrow b u 1 = 1 := by unfold stepBorrow; simp only [Fin.val_one, show b < u + 1 by omega, ↓reduceIte]
            simp only [h, ↓reduceIte, hstep, Fin.val_one, pow_one, T1]; ring
        rw [Finset.sum_congr rfl heq, hcut b (by omega)]
        simp only [matM, Matrix.of_apply]
        field_simp [hg_ne]
    rw [hsplit_u]
    have hcancel : (1 / ((g * g ^ m : ℕ) : ℂ)) * (((g ^ m : ℕ) : ℂ) * ((g : ℂ) *
        (matM g b w c₀ 0 * T0 + matM g b w c₀ 1 * T1))) =
        matM g b w c₀ 0 * T0 + matM g b w c₀ 1 * T1 := by
      have hcast : ((g * g ^ m : ℕ) : ℂ) = ((g ^ m : ℕ) : ℂ) * (g : ℂ) := by
        push_cast; ring
      rw [hcast]
      have hgm_ne : ((g ^ m : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast (pow_ne_zero m (show g ≠ 0 by omega))
      field_simp [hgm_ne, hg_ne]
    rw [hcancel]
    have hT0 : T0 = (matProd g (digit g n) θ (a + 1) m) 0 0 + (matProd g (digit g n) θ (a + 1) m) 0 1 :=
      ih (a + 1) 0
    have hT1 : T1 = (matProd g (digit g n) θ (a + 1) m) 1 0 + (matProd g (digit g n) θ (a + 1) m) 1 1 :=
      ih (a + 1) 1
    rw [hT0, hT1]
    simp only [matProd, Matrix.mul_apply, Fin.sum_univ_two, b, w]
    ring

/-- Norm of `avgTail` is bounded by `infNorm (matProd ...)`. -/
theorem norm_avgTail_le_infNorm {g n : ℕ} (hg : 3 ≤ g) (θ : ℝ) (len a : ℕ) (c₀ : Fin 2) :
    ‖avgTail g n θ a len c₀‖ ≤ infNorm (matProd g (digit g n) θ a len) := by
  rw [avgTail_eq_matProd hg]
  refine (norm_add_le _ _).trans ?_
  rcases fin2_cases c₀ with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

private theorem coprime_mod_iff {w g : ℕ} : Nat.Coprime (w % g) g ↔ Nat.Coprime w g := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]

set_option maxHeartbeats 600000 in
/-- **Lemma `lem:bgr-3step-add` (second claim, full statement on `(ℤ/g^t ℤ)^×`)**:
for every `g ≥ 3`, `t ≥ 4`, `n : ℕ`, and `θ ∈ ℝ`,
`‖(1 / |(ℤ/g^t ℤ)^×|) ∑_{w ∈ (ℤ/g^t ℤ)^×} H_bot(w) e(θ w)‖ ≤ (1 - 1 / (16 π² g⁹))^((N₀ - 1) / 3)`,
where `H_bot(w) = (-1)^{∑_{j=1}^{t-1} c_j(w)}` and `N₀ = countNonFlat g (digit g n) 1 (t - 2)`. -/
theorem lem_bgr_3step_add_Hbot {g t n : ℕ} (hg : 3 ≤ g) (ht : 4 ≤ t) (θ : ℝ) :
    ‖(1 / ((unitGroup g t).card : ℂ)) *
        ∑ w ∈ unitGroup g t, (Hbot g n t w : ℂ) * ee (θ * (w : ℝ))‖ ≤
      (1 - 1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 9)) ^
        ((countNonFlat g (digit g n) 1 (t - 2) - 1) / 3) := by
  have hg1 : 1 ≤ g := by omega
  have hgt_eq : g ^ t = g * (g ^ (t - 2) * g) := by
    have : t = 1 + (t - 2) + 1 := by omega
    conv_lhs => rw [this]
    ring
  have hgt1 : g ^ (t - 1) = g * g ^ (t - 2) := by
    rw [← pow_succ']; congr 1; omega
  set U := (Finset.range g).filter (fun u => Nat.Coprime u g)
  have hU_pos : 0 < U.card :=
    Finset.Nonempty.card_pos ⟨1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), Nat.coprime_one_left g⟩⟩
  have hbij_mem : ∀ w ∈ unitGroup g t,
      (w % g, (w / g % g ^ (t - 2), w / g ^ (t - 1))) ∈
        U ×ˢ (Finset.range (g ^ (t - 2)) ×ˢ Finset.range g) := by
    intro w hw
    rcases Finset.mem_filter.1 hw with ⟨hw_rng, hw_cop⟩
    have hw_lt : w < g ^ t := Finset.mem_range.1 hw_rng
    have hcop_g : Nat.Coprime (w % g) g :=
      coprime_mod_iff.2 (hw_cop.coprime_dvd_right (dvd_pow_self g (by omega)))
    have hw_top : w / g ^ (t - 1) < g := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) _)]
      rwa [show g * g ^ (t - 1) = g ^ t by rw [← pow_succ']; congr 1; omega]
    exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt w (by omega)), hcop_g⟩,
      Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ (pow_pos (by omega) _)),
        Finset.mem_range.2 hw_top⟩⟩
  have hbij_inj : ∀ w₁ w₂,
      (w₁ % g, (w₁ / g % g ^ (t - 2), w₁ / g ^ (t - 1))) =
      (w₂ % g, (w₂ / g % g ^ (t - 2), w₂ / g ^ (t - 1))) → w₁ = w₂ := by
    intro w₁ w₂ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    have hq : ∀ w, w / g / g ^ (t - 2) = w / g ^ (t - 1) := fun w => by
      rw [Nat.div_div_eq_div_mul, hgt1]
    have hrec : ∀ w, w = w % g + g * (w / g % g ^ (t - 2) + g ^ (t - 2) * (w / g ^ (t - 1))) := fun w => by
      rw [← hq w, Nat.mod_add_div, Nat.mod_add_div]
    rw [hrec w₁, hrec w₂, h0, h1, h2]
  have hbij_surj : ∀ p ∈ U ×ˢ (Finset.range (g ^ (t - 2)) ×ˢ Finset.range g),
      ∃ w ∈ unitGroup g t, (w % g, (w / g % g ^ (t - 2), w / g ^ (t - 1))) = p := by
    rintro ⟨w₀, v, w_top⟩ hmem
    rcases Finset.mem_product.1 hmem with ⟨hw₀, hrest⟩
    rcases Finset.mem_filter.1 hw₀ with ⟨hw₀_rng, hw₀_cop⟩
    rcases Finset.mem_product.1 hrest with ⟨hv_rng, htop_rng⟩
    have hw₀_lt : w₀ < g := Finset.mem_range.1 hw₀_rng
    have hv_lt : v < g ^ (t - 2) := Finset.mem_range.1 hv_rng
    have htop_lt : w_top < g := Finset.mem_range.1 htop_rng
    set w := w₀ + g * (v + g ^ (t - 2) * w_top)
    have hw_lt : w < g ^ t := by
      have h1 : v + g ^ (t - 2) * w_top < g ^ (t - 2) * g := by
        have h1a : g ^ (t - 2) * (w_top + 1) ≤ g ^ (t - 2) * g := Nat.mul_le_mul_left _ htop_lt
        have h1b : v + g ^ (t - 2) * w_top < g ^ (t - 2) * (w_top + 1) := by rw [mul_add, mul_one]; omega
        omega
      have h2 : g * (v + g ^ (t - 2) * w_top + 1) ≤ g * (g ^ (t - 2) * g) :=
        Nat.mul_le_mul_left g h1
      have h3 : w < g * (v + g ^ (t - 2) * w_top + 1) := by
        have : g * (v + g ^ (t - 2) * w_top + 1) = g * (v + g ^ (t - 2) * w_top) + g := by ring
        simp only [w]; omega
      rw [hgt_eq]; omega
    have hcop_w : Nat.Coprime w (g ^ t) := by
      apply Nat.Coprime.pow_right
      rw [← coprime_mod_iff]
      have hmod : w % g = w₀ := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw₀_lt]
      rwa [hmod]
    refine ⟨w, Finset.mem_filter.2 ⟨Finset.mem_range.2 hw_lt, hcop_w⟩, ?_⟩
    have d0 := divmod_digit (b := v + g ^ (t - 2) * w_top) hw₀_lt
    have d1 : (v + g ^ (t - 2) * w_top) % g ^ (t - 2) = v := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv_lt]
    have d2 : w / g ^ (t - 1) = w_top := by
      rw [hgt1, ← Nat.div_div_eq_div_mul, d0.1, Nat.add_mul_div_left _ _ (pow_pos (by omega) _),
        Nat.div_eq_of_lt hv_lt, zero_add]
    simp only [w, d0.1, d0.2, d1, d2]
  have hcard : (unitGroup g t).card = U.card * g ^ (t - 2) * g := by
    have hbij : (unitGroup g t).card = (U ×ˢ (Finset.range (g ^ (t - 2)) ×ˢ Finset.range g)).card :=
      Finset.card_bij (fun w _ => (w % g, (w / g % g ^ (t - 2), w / g ^ (t - 1))))
        hbij_mem (fun w₁ _ w₂ _ h => hbij_inj w₁ w₂ h)
        (fun p hp => by obtain ⟨w, hw, heq⟩ := hbij_surj p hp; exact ⟨w, hw, heq⟩)
    rw [hbij, Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range]
    ring
  have hsum_eq : ∑ w ∈ unitGroup g t, (Hbot g n t w : ℂ) * ee (θ * (w : ℝ)) =
      (∑ w_top ∈ Finset.range g, ee ((g : ℝ) ^ (t - 1) * θ * (w_top : ℝ))) *
      ∑ w₀ ∈ U, ((-1 : ℂ) ^ (stepBorrow (digit g n 0) w₀ 0).val * ee (θ * (w₀ : ℝ))) *
        (((g ^ (t - 2) : ℕ) : ℂ) * avgTail g n θ 1 (t - 2) (stepBorrow (digit g n 0) w₀ 0)) := by
    have hbij_sum : ∑ w ∈ unitGroup g t, (Hbot g n t w : ℂ) * ee (θ * (w : ℝ)) =
        ∑ p ∈ U ×ˢ (Finset.range (g ^ (t - 2)) ×ˢ Finset.range g),
          (Hbot g n t (p.1 + g * (p.2.1 + g ^ (t - 2) * p.2.2)) : ℂ) *
            ee (θ * ((p.1 + g * (p.2.1 + g ^ (t - 2) * p.2.2) : ℕ) : ℝ)) := by
      refine Finset.sum_bij
        (fun w _ => (w % g, (w / g % g ^ (t - 2), w / g ^ (t - 1))))
        hbij_mem (fun w₁ _ w₂ _ h => hbij_inj w₁ w₂ h)
        (fun p hp => by obtain ⟨w, hw, heq⟩ := hbij_surj p hp; exact ⟨w, hw, heq⟩) ?_
      intro w _
      dsimp only
      have hq : w / g / g ^ (t - 2) = w / g ^ (t - 1) := by rw [Nat.div_div_eq_div_mul, hgt1]
      have hrec : w = w % g + g * (w / g % g ^ (t - 2) + g ^ (t - 2) * (w / g ^ (t - 1))) := by
        rw [← hq, Nat.mod_add_div, Nat.mod_add_div]
      conv_lhs => rw [hrec]
    rw [hbij_sum, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w₀ hw₀ => ?_
    have hw₀_lt : w₀ < g := Finset.mem_range.1 (Finset.mem_filter.1 hw₀).1
    rw [Finset.sum_product]
    have hborrow_indep : ∀ v w_top, v < g ^ (t - 2) → ∀ k ≤ t - 2,
        borrowAt g n (v + g ^ (t - 2) * w_top) 1 (stepBorrow (digit g n 0) w₀ 0) k =
          borrowAt g n v 1 (stepBorrow (digit g n 0) w₀ 0) k := by
      intro v w_top hv k hk
      induction k with
      | zero => rfl
      | succ m ihm =>
        simp only [borrowAt]
        rw [ihm (by omega)]
        congr 1
        unfold digit
        have hdvd : g ^ m * g ∣ g ^ (t - 2) := by
          have : g ^ (m + 1) ∣ g ^ (t - 2) := pow_dvd_pow g (by omega)
          rwa [pow_succ] at this
        obtain ⟨q, hq⟩ := hdvd
        have hrew : (v + g ^ (t - 2) * w_top) / g ^ m = v / g ^ m + g * (q * w_top) := by
          rw [hq, show g ^ m * g * q * w_top = g ^ m * (g * (q * w_top)) by ring,
            Nat.add_mul_div_left _ _ (pow_pos (by omega) _)]
        rw [hrew, Nat.add_mul_mod_self_left]
    have hterm : ∀ v ∈ Finset.range (g ^ (t - 2)), ∀ w_top ∈ Finset.range g,
        (Hbot g n t (w₀ + g * (v + g ^ (t - 2) * w_top)) : ℂ) *
          ee (θ * ((w₀ + g * (v + g ^ (t - 2) * w_top) : ℕ) : ℝ)) =
        ee ((g : ℝ) ^ (t - 1) * θ * (w_top : ℝ)) *
          (((-1 : ℂ) ^ (stepBorrow (digit g n 0) w₀ 0).val * ee (θ * (w₀ : ℝ))) *
            (((-1 : ℂ) ^ (∑ k ∈ Finset.range (t - 2),
              (borrowAt g n v 1 (stepBorrow (digit g n 0) w₀ 0) (k + 1)).val)) *
              ee ((g : ℝ) ^ 1 * θ * (v : ℝ)))) := by
      intro v hv w_top _
      have hv_lt : v < g ^ (t - 2) := Finset.mem_range.1 hv
      have hHbot : (Hbot g n t (w₀ + g * (v + g ^ (t - 2) * w_top)) : ℂ) =
          (-1 : ℂ) ^ (stepBorrow (digit g n 0) w₀ 0).val *
            (-1 : ℂ) ^ (∑ k ∈ Finset.range (t - 2),
              (borrowAt g n v 1 (stepBorrow (digit g n 0) w₀ 0) (k + 1)).val) := by
        unfold Hbot
        push_cast
        rw [← pow_add]
        congr 1
        have hIco : Finset.Ico 1 t = insert 1 (Finset.Ico 2 t) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp)]
        have h1 : borrowAt g n (w₀ + g * (v + g ^ (t - 2) * w_top)) 0 0 1 =
            stepBorrow (digit g n 0) w₀ 0 :=
          borrowAt_div_g (by omega) hw₀_lt 0 0
        rw [h1]
        congr 1
        refine Finset.sum_bij (fun j _ => j - 2) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨k + 2, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          have hj2 : 2 ≤ j := (Finset.mem_Ico.1 hj).1
          have hjt : j < t := (Finset.mem_Ico.1 hj).2
          have hj_eq : j = (j - 2 + 1) + 1 := by omega
          conv_lhs => rw [hj_eq]
          rw [borrowAt_div_g (by omega) hw₀_lt 0 (j - 2 + 1),
            hborrow_indep v w_top hv_lt (j - 2 + 1) (by omega)]
      have hee : ee (θ * ((w₀ + g * (v + g ^ (t - 2) * w_top) : ℕ) : ℝ)) =
          ee ((g : ℝ) ^ (t - 1) * θ * (w_top : ℝ)) *
            (ee (θ * (w₀ : ℝ)) * ee ((g : ℝ) ^ 1 * θ * (v : ℝ))) := by
        rw [← ee_add, ← ee_add]
        congr 1
        have hgt1R : (g : ℝ) ^ (t - 1) = (g : ℝ) * (g : ℝ) ^ (t - 2) := by
          rw [← pow_succ']; congr 1; omega
        rw [hgt1R]; push_cast; ring
      rw [hHbot, hee]; ring
    rw [Finset.sum_congr rfl (fun v hv => Finset.sum_congr rfl (fun w_top hw_top => hterm v hv w_top hw_top))]
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    unfold avgTail
    have hgm_ne : ((g ^ (t - 2) : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (pow_ne_zero (t - 2) (show g ≠ 0 by omega))
    have hcancel : ((g ^ (t - 2) : ℕ) : ℂ) * ((1 / ((g ^ (t - 2) : ℕ) : ℂ)) *
        ∑ v ∈ Finset.range (g ^ (t - 2)),
          ((-1 : ℂ) ^ (∑ k ∈ Finset.range (t - 2),
            (borrowAt g n v 1 (stepBorrow (digit g n 0) w₀ 0) (k + 1)).val)) *
            ee ((g : ℝ) ^ 1 * θ * (v : ℝ))) =
        ∑ v ∈ Finset.range (g ^ (t - 2)),
          ((-1 : ℂ) ^ (∑ k ∈ Finset.range (t - 2),
            (borrowAt g n v 1 (stepBorrow (digit g n 0) w₀ 0) (k + 1)).val)) *
            ee ((g : ℝ) ^ 1 * θ * (v : ℝ)) := by
      rw [← mul_assoc, mul_one_div_cancel hgm_ne, one_mul]
    rw [hcancel]
  -- Take norms and apply three_step_prod_contraction
  rw [hsum_eq, hcard]
  have htop_norm : ‖∑ w_top ∈ Finset.range g, ee ((g : ℝ) ^ (t - 1) * θ * (w_top : ℝ))‖ ≤ (g : ℝ) := by
    calc ‖∑ w_top ∈ Finset.range g, ee ((g : ℝ) ^ (t - 1) * θ * (w_top : ℝ))‖
        ≤ ∑ w_top ∈ Finset.range g, ‖ee ((g : ℝ) ^ (t - 1) * θ * (w_top : ℝ))‖ := norm_sum_le _ _
      _ = (g : ℝ) := by simp only [norm_ee, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hU_norm : ‖∑ w₀ ∈ U, ((-1 : ℂ) ^ (stepBorrow (digit g n 0) w₀ 0).val * ee (θ * (w₀ : ℝ))) *
        (((g ^ (t - 2) : ℕ) : ℂ) * avgTail g n θ 1 (t - 2) (stepBorrow (digit g n 0) w₀ 0))‖ ≤
      (U.card : ℝ) * ((g ^ (t - 2) : ℕ) : ℝ) * infNorm (matProd g (digit g n) θ 1 (t - 2)) := by
    calc ‖∑ w₀ ∈ U, _‖
        ≤ ∑ w₀ ∈ U, ‖((-1 : ℂ) ^ (stepBorrow (digit g n 0) w₀ 0).val * ee (θ * (w₀ : ℝ))) *
            (((g ^ (t - 2) : ℕ) : ℂ) * avgTail g n θ 1 (t - 2) (stepBorrow (digit g n 0) w₀ 0))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _w₀ ∈ U, ((g ^ (t - 2) : ℕ) : ℝ) * infNorm (matProd g (digit g n) θ 1 (t - 2)) := by
          refine Finset.sum_le_sum fun w₀ _ => ?_
          rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, norm_ee, one_mul, one_mul,
            norm_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (norm_avgTail_le_infNorm hg θ (t - 2) 1 _) (by positivity)
      _ = (U.card : ℝ) * ((g ^ (t - 2) : ℕ) : ℝ) * infNorm (matProd g (digit g n) θ 1 (t - 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hden_pos : (0 : ℝ) < (U.card : ℝ) * ((g ^ (t - 2) : ℕ) : ℝ) * (g : ℝ) := by
    have h1 : (0 : ℝ) < U.card := by exact_mod_cast hU_pos
    have h2 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
    have h3 : (0 : ℝ) < (g ^ (t - 2) : ℕ) := by exact_mod_cast (pow_pos (show 0 < g by omega) (t - 2))
    positivity
  have hnorm_le : ‖(1 / ((U.card * g ^ (t - 2) * g : ℕ) : ℂ)) *
        ((∑ w_top ∈ Finset.range g, ee ((g : ℝ) ^ (t - 1) * θ * (w_top : ℝ))) *
          ∑ w₀ ∈ U, ((-1 : ℂ) ^ (stepBorrow (digit g n 0) w₀ 0).val * ee (θ * (w₀ : ℝ))) *
            (((g ^ (t - 2) : ℕ) : ℂ) * avgTail g n θ 1 (t - 2) (stepBorrow (digit g n 0) w₀ 0)))‖ ≤
      infNorm (matProd g (digit g n) θ 1 (t - 2)) := by
    rw [norm_mul, norm_mul, one_div, norm_inv, Complex.norm_natCast]
    have hcast : ((U.card * g ^ (t - 2) * g : ℕ) : ℝ) =
        (U.card : ℝ) * ((g ^ (t - 2) : ℕ) : ℝ) * (g : ℝ) := by push_cast; ring
    rw [hcast]
    have hprod := mul_le_mul htop_norm hU_norm (norm_nonneg _) (by positivity)
    calc ((U.card : ℝ) * ((g ^ (t - 2) : ℕ) : ℝ) * (g : ℝ))⁻¹ *
          (‖∑ w_top ∈ Finset.range g, ee ((g : ℝ) ^ (t - 1) * θ * (w_top : ℝ))‖ *
           ‖∑ w₀ ∈ U, _‖)
        ≤ ((U.card : ℝ) * ((g ^ (t - 2) : ℕ) : ℝ) * (g : ℝ))⁻¹ *
          ((g : ℝ) * ((U.card : ℝ) * ((g ^ (t - 2) : ℕ) : ℝ) *
            infNorm (matProd g (digit g n) θ 1 (t - 2)))) :=
          mul_le_mul_of_nonneg_left hprod (inv_nonneg.2 hden_pos.le)
      _ = infNorm (matProd g (digit g n) θ 1 (t - 2)) := by
          field_simp [ne_of_gt hden_pos]
  exact hnorm_le.trans (three_step_prod_contraction hg (digit g n) (fun j => digit_lt hg1 n j) θ (t - 2) 1)

/-! ## Part 2: Lemma `lem:bgr-pairing` (full coset contraction wired to `D9Finish5` & `D9Contraction`) -/

/-- Sum of the lowest `L` base-`g` digits of `x`. -/
def sL (g L x : ℕ) : ℕ := ∑ r ∈ Finset.range L, x / g ^ r % g

private theorem sL_mod_pow {g : ℕ} (hg : 1 ≤ g) (k x : ℕ) : sL g k (x % g ^ k) = sL g k x := by
  unfold sL
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrk : r < k := Finset.mem_range.1 hr
  have hdvd : g ^ r * g ∣ g ^ k := by
    have : g ^ (r + 1) ∣ g ^ k := pow_dvd_pow g (by omega)
    rwa [pow_succ] at this
  obtain ⟨q, hq⟩ := hdvd
  have hmod : x = x % g ^ k + g ^ r * (g * (q * (x / g ^ k))) := by
    have hm := Nat.mod_add_div x (g ^ k)
    conv_lhs => rw [← hm]
    rw [hq]; ring
  have hdiv : x / g ^ r = (x % g ^ k) / g ^ r + g * (q * (x / g ^ k)) := by
    conv_lhs => rw [hmod]
    rw [Nat.add_mul_div_left _ _ (pow_pos (by omega) _)]
  rw [hdiv, Nat.add_mul_mod_self_left]

/-- `sL` splits additively at `k ≤ L` into low `k` digits and high `L - k` digits. -/
theorem sL_split {g : ℕ} (hg : 1 ≤ g) {k L : ℕ} (hk : k ≤ L) (x : ℕ) :
    sL g L x = sL g k (x % g ^ k) + sL g (L - k) (x / g ^ k) := by
  rw [sL_mod_pow hg]
  unfold sL
  rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) hk, Nat.Ico_zero_eq_range]
  congr 1
  refine Finset.sum_bij (fun r _ => r - k) ?_ ?_ ?_ ?_
  · intro r hr; simp only [Finset.mem_Ico, Finset.mem_range] at hr ⊢; omega
  · intro r₁ hr₁ r₂ hr₂ h; simp only [Finset.mem_Ico] at hr₁ hr₂; omega
  · intro m hm; simp only [Finset.mem_range] at hm
    exact ⟨m + k, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
  · intro r hr
    have hrk : k ≤ r := (Finset.mem_Ico.1 hr).1
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le hrk]

/-- The `N`-free block function `Ψ_noN(Y) = ∑_ε σ_ε s_5(Y + |ε| g² + c_ε)`. -/
def PsiNoN (g k : ℕ) (c : Finset (Fin k) → ℕ) (Y : ℕ) : ℤ :=
  ∑ ε : Finset (Fin k), sgn k ε * (s5 g (Aval g Y ε.card (c ε)) : ℤ)

/-- **`N`-free 5-digit pairing** (for blocks `I_ℓ ⊂ [Q, λ)`):
there exist `Y₁ ≠ Y₂ < g^5` with `carryOut = 0` for both and `|PsiNoN(Y₂) - PsiNoN(Y₁)| = g - 1`. -/
theorem pairing_noN {g k : ℕ} (hg : 3 ≤ g) (hk : k = 1 ∨ k = 2)
    (c : Finset (Fin k) → ℕ) (hc : ∀ ε, c ε ≤ 3) :
    ∃ Y1 Y2 : ℕ, Y1 < g ^ 5 ∧ Y2 < g ^ 5 ∧ Y1 ≠ Y2 ∧
      (∀ ε, carryOut g k c Y1 ε = carryOut g k c Y2 ε) ∧
      |PsiNoN g k c Y2 - PsiNoN g k c Y1| = (g : ℤ) - 1 := by
  have hg2 : 9 ≤ g ^ 2 := by nlinarith
  have hg3 : 27 ≤ g ^ 3 := by
    have : g ^ 3 = g * g ^ 2 := by ring
    nlinarith
  have hg5_eq : g ^ 5 = g ^ 3 * g ^ 2 := by ring
  have hg5 : (g - 1) * g ^ 2 < g ^ 5 := by
    rw [hg5_eq]
    have hlt : g - 1 < g ^ 3 := by
      have h1 : g * 9 ≤ g * g ^ 2 := Nat.mul_le_mul_left g hg2
      have h2 : g ^ 3 = g * g ^ 2 := by ring
      omega
    exact Nat.mul_lt_mul_of_pos_right hlt (by positivity)
  refine ⟨0, (g - 1) * g ^ 2, pow_pos (by omega) 5, hg5, ?_, ?_, ?_⟩
  · have : 0 < (g - 1) * g ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
    omega
  · intro ε
    have hcard : ε.card ≤ 2 := le_trans (Finset.card_le_univ ε) (by simp; omega)
    have hcε : c ε ≤ 3 := hc ε
    have h1 : Aval g 0 ε.card (c ε) < g ^ 5 := by
      unfold Aval
      have : 2 * g ^ 2 + 3 < 27 * g ^ 2 := by nlinarith
      have : 27 * g ^ 2 ≤ g ^ 5 := by rw [hg5_eq]; exact Nat.mul_le_mul_right _ hg3
      nlinarith
    have h2 : Aval g ((g - 1) * g ^ 2) ε.card (c ε) < g ^ 5 := by
      unfold Aval
      have hge3 : g + 2 ≤ g ^ 3 := by
        have : g * 9 ≤ g * g ^ 2 := Nat.mul_le_mul_left g hg2
        have : g ^ 3 = g * g ^ 2 := by ring
        omega
      have hmul : (g - 1) * g ^ 2 + ε.card * g ^ 2 ≤ (g + 1) * g ^ 2 := by
        have : g - 1 + ε.card ≤ g + 1 := by omega
        calc (g - 1) * g ^ 2 + ε.card * g ^ 2 = (g - 1 + ε.card) * g ^ 2 := by ring
          _ ≤ (g + 1) * g ^ 2 := Nat.mul_le_mul_right _ this
      have htop : (g + 1) * g ^ 2 + 3 < g ^ 5 := by
        have : (g + 2) * g ^ 2 ≤ g ^ 5 := by rw [hg5_eq]; exact Nat.mul_le_mul_right _ hge3
        have : (g + 1) * g ^ 2 + g ^ 2 = (g + 2) * g ^ 2 := by ring
        omega
      omega
    unfold carryOut
    rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]
  · have hdiff : ∀ ε : Finset (Fin k),
        (s5 g (Aval g ((g - 1) * g ^ 2) ε.card (c ε)) : ℤ) - (s5 g (Aval g 0 ε.card (c ε)) : ℤ) =
        ((g : ℤ) - 1) * (if ε.card = 0 then 1 else 0) := by
      intro ε
      have hcard : ε.card ≤ 2 := le_trans (Finset.card_le_univ ε) (by simp; omega)
      have hcε : c ε ≤ 3 := hc ε
      have h1 : ((Aval g 0 ε.card (c ε) : ℕ) : ℤ) =
          (c ε : ℤ) + (g : ℤ) ^ 2 * (ε.card : ℤ) + (g : ℤ) ^ 3 * 0 + (g : ℤ) ^ 4 * 0 := by
        unfold Aval; push_cast; ring
      have s1 := s5_int (by omega : 2 ≤ g) (by positivity) (by exact_mod_cast (show c ε < g ^ 2 by omega))
        (by positivity) (by exact_mod_cast (show ε.card < g by omega)) (by omega) (by omega) (by omega) (by omega) h1
      rw [Int.toNat_natCast] at s1
      by_cases hm0 : ε.card = 0
      · have h2 : ((Aval g ((g - 1) * g ^ 2) ε.card (c ε) : ℕ) : ℤ) =
            (c ε : ℤ) + (g : ℤ) ^ 2 * ((g : ℤ) - 1) + (g : ℤ) ^ 3 * 0 + (g : ℤ) ^ 4 * 0 := by
          unfold Aval; rw [hm0]; push_cast [Nat.cast_sub (by omega : 1 ≤ g)]; ring
        have s2 := s5_int (by omega : 2 ≤ g) (by positivity) (by exact_mod_cast (show c ε < g ^ 2 by omega))
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h2
        rw [Int.toNat_natCast] at s2
        rw [s1, s2, hm0]; simp
      · have h2 : ((Aval g ((g - 1) * g ^ 2) ε.card (c ε) : ℕ) : ℤ) =
            (c ε : ℤ) + (g : ℤ) ^ 2 * ((ε.card : ℤ) - 1) + (g : ℤ) ^ 3 * 1 + (g : ℤ) ^ 4 * 0 := by
          unfold Aval; push_cast [Nat.cast_sub (by omega : 1 ≤ g)]; ring
        have s2 := s5_int (by omega : 2 ≤ g) (by positivity) (by exact_mod_cast (show c ε < g ^ 2 by omega))
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h2
        rw [Int.toNat_natCast] at s2
        rw [s1, s2]; simp [hm0]; ring
    unfold PsiNoN
    rw [← Finset.sum_sub_distrib]
    have hsum_eq : ∑ ε : Finset (Fin k),
        (sgn k ε * (s5 g (Aval g ((g - 1) * g ^ 2) ε.card (c ε)) : ℤ) -
         sgn k ε * (s5 g (Aval g 0 ε.card (c ε)) : ℤ)) =
        ((g : ℤ) - 1) * ∑ ε : Finset (Fin k), sgn k ε * (if ε.card = 0 then (1 : ℤ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [← mul_sub, hdiff ε]; ring
    rw [hsum_eq, sum_sgn hk (fun m => if m = 0 then (1 : ℤ) else 0)]
    rcases hk with rfl | rfl
    · simp only [Sk, ↓reduceIte, one_ne_zero, zero_sub, mul_neg, mul_one, abs_neg]
      exact abs_of_pos (by omega)
    · simp only [Sk, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, one_ne_zero,
        show (2 : ℕ) ≠ 0 by decide, mul_zero, sub_zero, add_zero, mul_one]
      exact abs_of_pos (by omega)

/-- Weighted 5-digit pairing contraction: if `Y₁ ≠ Y₂ < g^5` have identical high-digit factor
`G Y₁ = G Y₂`, `‖G Y‖ ≤ B` for all `Y < g^5`, and `|F Y₂ - F Y₁| = J`, then
`‖(1 / g^5) ∑_{Y < g^5} e(α F(Y)) G(Y)‖ ≤ (1 - 2 g⁻⁵ (1 - |cos(π J α)|)) * B`. -/
theorem weighted_pairing_block_contraction {g : ℕ} (hg : 2 ≤ g)
    (F : ℕ → ℤ) (G : ℕ → ℂ) (α B : ℝ) (_hB : 0 ≤ B)
    (hG_le : ∀ Y < g ^ 5, ‖G Y‖ ≤ B)
    {Y1 Y2 : ℕ} (hY1 : Y1 < g ^ 5) (hY2 : Y2 < g ^ 5) (hne : Y1 ≠ Y2)
    (hG_eq : G Y1 = G Y2) {J : ℕ} (hjump : |F Y2 - F Y1| = (J : ℤ)) :
    ‖(1 / ((g ^ 5 : ℕ) : ℂ)) * ∑ Y ∈ Finset.range (g ^ 5), ee (α * (F Y : ℝ)) * G Y‖ ≤
      (1 - 2 / ((g ^ 5 : ℕ) : ℝ) * (1 - |Real.cos (Real.pi * (J : ℝ) * α)|)) * B := by
  have hg5_pos : (0 : ℝ) < (g ^ 5 : ℕ) := by exact_mod_cast (pow_pos (by omega : 0 < g) 5)
  have hg5_ge2 : 2 ≤ g ^ 5 := by
    have : 2 ^ 5 ≤ g ^ 5 := Nat.pow_le_pow_left hg 5
    omega
  set S := ((Finset.range (g ^ 5)).erase Y1).erase Y2
  have hmem1 : Y1 ∈ Finset.range (g ^ 5) := Finset.mem_range.2 hY1
  have hmem2 : Y2 ∈ (Finset.range (g ^ 5)).erase Y1 :=
    Finset.mem_erase.2 ⟨hne.symm, Finset.mem_range.2 hY2⟩
  have hsplit : ∑ Y ∈ Finset.range (g ^ 5), ee (α * (F Y : ℝ)) * G Y =
      (ee (α * (F Y1 : ℝ)) + ee (α * (F Y2 : ℝ))) * G Y1 +
      ∑ Y ∈ S, ee (α * (F Y : ℝ)) * G Y := by
    have h1 := Finset.add_sum_erase (Finset.range (g ^ 5)) (fun Y => ee (α * (F Y : ℝ)) * G Y) hmem1
    have h2 := Finset.add_sum_erase ((Finset.range (g ^ 5)).erase Y1) (fun Y => ee (α * (F Y : ℝ)) * G Y) hmem2
    rw [← h1, ← h2, ← hG_eq]; ring
  have hpair : ‖(ee (α * (F Y1 : ℝ)) + ee (α * (F Y2 : ℝ))) * G Y1‖ ≤
      (2 * |Real.cos (Real.pi * (J : ℝ) * α)|) * B := by
    rw [norm_mul]
    have hsum_norm : ‖ee (α * (F Y1 : ℝ)) + ee (α * (F Y2 : ℝ))‖ =
        2 * |Real.cos (Real.pi * (J : ℝ) * α)| := by
      have hfac : ee (α * (F Y1 : ℝ)) + ee (α * (F Y2 : ℝ)) =
          ee (α * (F Y1 : ℝ)) * (1 + ee (α * ((F Y2 - F Y1 : ℤ) : ℝ))) := by
        rw [mul_add, mul_one, ← ee_add]; congr 2; push_cast; ring
      rw [hfac, norm_mul, norm_ee, one_mul, norm_one_add_ee]
      have hcos : Real.cos (Real.pi * (α * ((F Y2 - F Y1 : ℤ) : ℝ))) =
          Real.cos (Real.pi * (J : ℝ) * α) := by
        rcases le_or_gt 0 (F Y2 - F Y1) with h | h
        · have hEq : F Y2 - F Y1 = (J : ℤ) := by rw [← hjump, abs_of_nonneg h]
          have hEqR : ((F Y2 - F Y1 : ℤ) : ℝ) = (J : ℝ) := by exact_mod_cast hEq
          rw [hEqR, show Real.pi * (α * (J : ℝ)) = Real.pi * (J : ℝ) * α by ring]
        · have hEq : F Y2 - F Y1 = -(J : ℤ) := by have := abs_of_neg h; omega
          have hEqR : ((F Y2 - F Y1 : ℤ) : ℝ) = -(J : ℝ) := by exact_mod_cast hEq
          rw [hEqR, show Real.pi * (α * -(J : ℝ)) = -(Real.pi * (J : ℝ) * α) by ring, Real.cos_neg]
      rw [hcos]
    rw [hsum_norm]
    exact mul_le_mul_of_nonneg_left (hG_le Y1 hY1) (by positivity)
  have hScard : (S.card : ℝ) = ((g ^ 5 : ℕ) : ℝ) - 2 := by
    have hSc : S.card = g ^ 5 - 2 := by
      simp only [S, Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1, Finset.card_range]
      omega
    rw [hSc, Nat.cast_sub hg5_ge2]; push_cast; ring
  have hrest : ‖∑ Y ∈ S, ee (α * (F Y : ℝ)) * G Y‖ ≤ (((g ^ 5 : ℕ) : ℝ) - 2) * B := by
    calc ‖∑ Y ∈ S, ee (α * (F Y : ℝ)) * G Y‖
        ≤ ∑ Y ∈ S, ‖ee (α * (F Y : ℝ)) * G Y‖ := norm_sum_le _ _
      _ ≤ ∑ _Y ∈ S, B := by
          refine Finset.sum_le_sum fun Y hY => ?_
          have hY_lt : Y < g ^ 5 :=
            Finset.mem_range.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hY))
          rw [norm_mul, norm_ee, one_mul]
          exact hG_le Y hY_lt
      _ = (((g ^ 5 : ℕ) : ℝ) - 2) * B := by rw [Finset.sum_const, nsmul_eq_mul, hScard]
  rw [norm_mul, one_div, norm_inv, Complex.norm_natCast, hsplit]
  calc ((g ^ 5 : ℕ) : ℝ)⁻¹ * ‖(ee (α * (F Y1 : ℝ)) + ee (α * (F Y2 : ℝ))) * G Y1 +
          ∑ Y ∈ S, ee (α * (F Y : ℝ)) * G Y‖
      ≤ ((g ^ 5 : ℕ) : ℝ)⁻¹ * ((2 * |Real.cos (Real.pi * (J : ℝ) * α)|) * B +
          (((g ^ 5 : ℕ) : ℝ) - 2) * B) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hpair hrest))
          (inv_nonneg.2 hg5_pos.le)
    _ = (1 - 2 / ((g ^ 5 : ℕ) : ℝ) * (1 - |Real.cos (Real.pi * (J : ℝ) * α)|)) * B := by
        field_simp [ne_of_gt hg5_pos]; ring

/-- Valid list of disjoint 5-digit block starting positions `js` inside `[σ₀, λ)` with none
straddling `Q`: sorted strictly with gap `≥ 5`, all `≥ σ₀`, all `+ 5 ≤ λ`, and none straddling `Q`. -/
def ValidBlocks (σ₀ lam Q : ℕ) : List ℕ → Prop
  | [] => σ₀ ≤ lam
  | j :: rest => σ₀ ≤ j ∧ j + 5 ≤ lam ∧ (j + 5 ≤ Q ∨ Q ≤ j) ∧ ValidBlocks (j + 5) lam Q rest

/-- Whether block `[j, j + 5)` is either above `Q` or has non-flat `(n_2, n_3)` digits of `N`. -/
def IsGoodBlock (g N Q j : ℕ) : Prop :=
  Q ≤ j ∨ IsNonFlat g (n2 g (N / g ^ j % g ^ 5)) (n3 g (N / g ^ j % g ^ 5))

instance (g N Q j : ℕ) : Decidable (IsGoodBlock g N Q j) := by
  unfold IsGoodBlock; infer_instance

/-- The paper's shifted digit-sum difference on `Y ∈ [0, g^L)` with incoming carries `c` and
incoming borrows `d`, shifted by `h_ε` and modulus cutoff `M = min(L, Q')`:
`Φ(L, M, N, h, c, d, Y) = ∑_ε σ_ε (s_L(Y + h_ε + c_ε) - s_M((N - Y - h_ε - d_ε) mod g^M))`. -/
def cosetPhase (g k L M N : ℕ) (h c d : Finset (Fin k) → ℕ) (Y : ℕ) : ℤ :=
  ∑ ε : Finset (Fin k), sgn k ε *
    ((sL g L (Y + h ε + c ε) : ℤ) -
      (sL g M (((N : ℤ) - (Y : ℤ) - (h ε : ℤ) - (d ε : ℤ)) % (g : ℤ) ^ M).toNat : ℤ))

/-- Shift condition on blocks `js` relative to offset `σ₀`: in each block `[j, j + 5)` of `js`,
`h ε` has 5-digit slice `(h ε / g^(j - σ₀)) % g^5 = ε.card * g²`. -/
def ShiftsMatchBlocks (g k σ₀ : ℕ) (h : Finset (Fin k) → ℕ) : List ℕ → Prop
  | [] => True
  | j :: rest =>
    (∀ ε, h ε / g ^ (j - σ₀) % g ^ 5 = ε.card * g ^ 2) ∧
    ShiftsMatchBlocks g k (j + 5) (fun ε => h ε / g ^ (j + 5 - σ₀)) rest

private theorem carry_in_le_three {g A : ℕ} (hg : 3 ≤ g) {y h c : ℕ}
    (hy : y < g ^ A) (hh : h < g ^ A) (hc : c ≤ 3) :
    (y + h + c) / g ^ A ≤ 3 := by
  by_cases hA0 : A = 0
  · subst hA0; simp only [pow_zero, Nat.div_one] at hy hh ⊢; omega
  · have hgA : 3 ≤ g ^ A := le_trans hg (Nat.le_self_pow hA0 g)
    have hlt : y + h + c < 4 * g ^ A := by omega
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by linarith))

private theorem borrow_in_le_four {g A : ℕ} (hg : 3 ≤ g) {Nlo y h d : ℕ}
    (hy : y < g ^ A) (hh : h < g ^ A) (hd : d ≤ 4) (hN : Nlo < g ^ A) :
    (-(((Nlo : ℤ) - (y : ℤ) - (h : ℤ) - (d : ℤ)) / (g : ℤ) ^ A)).toNat ≤ 4 := by
  have hgA_pos : (0 : ℤ) < (g : ℤ) ^ A := by positivity
  have hge : (-4 : ℤ) ≤ ((Nlo : ℤ) - (y : ℤ) - (h : ℤ) - (d : ℤ)) / (g : ℤ) ^ A := by
    rw [Int.le_ediv_iff_mul_le hgA_pos]
    by_cases hA0 : A = 0
    · subst hA0; simp only [pow_zero] at hy hh hN ⊢; omega
    · have hgA3 : (3 : ℤ) ≤ (g : ℤ) ^ A := by
        exact_mod_cast le_trans hg (Nat.le_self_pow hA0 g)
      have hyZ : (y : ℤ) < (g : ℤ) ^ A := by exact_mod_cast hy
      have hhZ : (h : ℤ) < (g : ℤ) ^ A := by exact_mod_cast hh
      have hdZ : (d : ℤ) ≤ 4 := by exact_mod_cast hd
      linarith
  omega

/-- Single-step algebraic splitting of `cosetPhase` at a cut `r ≤ L` with `M = 0 ∨ r ≤ M`. -/
private theorem cosetPhase_split {g k L M N r : ℕ} (hg : 2 ≤ g) (hrL : r ≤ L)
    (hM : M = 0 ∨ r ≤ M) (h c d : Finset (Fin k) → ℕ) (Y_lo Y_hi : ℕ) (_hYlo : Y_lo < g ^ r) :
    cosetPhase g k L M N h c d (Y_lo + g ^ r * Y_hi) =
      (∑ ε : Finset (Fin k), sgn k ε *
        ((sL g r ((Y_lo + h ε % g ^ r + c ε) % g ^ r) : ℤ) -
          (if M = 0 then 0 else
            (sL g r (((((N % g ^ r : ℕ) : ℤ) - (Y_lo : ℤ) - ((h ε % g ^ r : ℕ) : ℤ) - (d ε : ℤ)) %
              (g : ℤ) ^ r).toNat) : ℤ)))) +
      cosetPhase g k (L - r) (M - r) (N / g ^ r)
        (fun ε => h ε / g ^ r)
        (fun ε => (Y_lo + h ε % g ^ r + c ε) / g ^ r)
        (fun ε => (-((((N % g ^ r : ℕ) : ℤ) - (Y_lo : ℤ) - ((h ε % g ^ r : ℕ) : ℤ) - (d ε : ℤ)) /
          (g : ℤ) ^ r)).toNat)
        Y_hi := by
  have hg1 : 1 ≤ g := by omega
  have hgr_pos : 0 < g ^ r := pow_pos (by omega) r
  have hgr_posZ : (0 : ℤ) < (g : ℤ) ^ r := by positivity
  unfold cosetPhase
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [← mul_add]
  congr 1
  have hA_eq : Y_lo + g ^ r * Y_hi + h ε + c ε =
      (Y_lo + h ε % g ^ r + c ε) % g ^ r +
      g ^ r * (Y_hi + h ε / g ^ r + (Y_lo + h ε % g ^ r + c ε) / g ^ r) := by
    have h1 := Nat.mod_add_div (h ε) (g ^ r)
    have h2 := Nat.mod_add_div (Y_lo + h ε % g ^ r + c ε) (g ^ r)
    linarith
  have hA_mod : (Y_lo + g ^ r * Y_hi + h ε + c ε) % g ^ r = (Y_lo + h ε % g ^ r + c ε) % g ^ r := by
    rw [hA_eq, Nat.add_mul_mod_self_left, Nat.mod_mod]
  have hA_div : (Y_lo + g ^ r * Y_hi + h ε + c ε) / g ^ r =
      Y_hi + h ε / g ^ r + (Y_lo + h ε % g ^ r + c ε) / g ^ r := by
    rw [hA_eq, Nat.add_mul_div_left _ _ hgr_pos, Nat.div_eq_of_lt (Nat.mod_lt _ hgr_pos), zero_add]
  have hsA : sL g L (Y_lo + g ^ r * Y_hi + h ε + c ε) =
      sL g r ((Y_lo + h ε % g ^ r + c ε) % g ^ r) +
      sL g (L - r) (Y_hi + h ε / g ^ r + (Y_lo + h ε % g ^ r + c ε) / g ^ r) := by
    rw [sL_split hg1 hrL, hA_mod, hA_div]
  rcases hM with rfl | hrM
  · have hsAZ : (sL g L (Y_lo + g ^ r * Y_hi + h ε + c ε) : ℤ) =
        (sL g r ((Y_lo + h ε % g ^ r + c ε) % g ^ r) : ℤ) +
        (sL g (L - r) (Y_hi + h ε / g ^ r + (Y_lo + h ε % g ^ r + c ε) / g ^ r) : ℤ) := by
      exact_mod_cast hsA
    have hs0 : ∀ m, sL g 0 m = 0 := fun m => by simp [sL]
    simp only [Nat.zero_sub, ↓reduceIte, hs0, Nat.cast_zero, sub_zero]
    linarith
  · by_cases hM0 : M = 0
    · subst hM0
      have hr0 : r = 0 := by omega
      subst hr0
      have hsAZ : (sL g L (Y_lo + g ^ 0 * Y_hi + h ε + c ε) : ℤ) =
          (sL g 0 ((Y_lo + h ε % g ^ 0 + c ε) % g ^ 0) : ℤ) +
          (sL g (L - 0) (Y_hi + h ε / g ^ 0 + (Y_lo + h ε % g ^ 0 + c ε) / g ^ 0) : ℤ) := by
        exact_mod_cast hsA
      have hs0 : ∀ m, sL g 0 m = 0 := fun m => by simp [sL]
      simp only [Nat.sub_zero, ↓reduceIte, hs0, Nat.cast_zero, sub_zero] at hsAZ ⊢
      linarith
    · simp only [hM0, ↓reduceIte]
      set X : ℤ := (N : ℤ) - ((Y_lo + g ^ r * Y_hi : ℕ) : ℤ) - (h ε : ℤ) - (d ε : ℤ)
      set Xlo : ℤ := ((N % g ^ r : ℕ) : ℤ) - (Y_lo : ℤ) - ((h ε % g ^ r : ℕ) : ℤ) - (d ε : ℤ)
      set b_out : ℤ := Xlo / (g : ℤ) ^ r
      have hb_lt1 : b_out < 1 := by
        apply Int.ediv_lt_of_lt_mul hgr_posZ
        have hNlo : ((N % g ^ r : ℕ) : ℤ) < (g : ℤ) ^ r := by exact_mod_cast Nat.mod_lt N hgr_pos
        simp only [Xlo]; linarith
      have hb_le0 : b_out ≤ 0 := by omega
      have hb_nat : ((-b_out).toNat : ℤ) = -b_out := Int.toNat_of_nonneg (by omega)
      have hX_eq : X = Xlo % (g : ℤ) ^ r +
          (g : ℤ) ^ r * (((N / g ^ r : ℕ) : ℤ) - (Y_hi : ℤ) - ((h ε / g ^ r : ℕ) : ℤ) - ((-b_out).toNat : ℤ)) := by
        rw [hb_nat]
        have hN := Nat.mod_add_div N (g ^ r)
        have hh := Nat.mod_add_div (h ε) (g ^ r)
        have hXlo_div := Int.emod_add_mul_ediv Xlo ((g : ℤ) ^ r)
        have hNZ : (N : ℤ) = ((N % g ^ r : ℕ) : ℤ) + (g : ℤ) ^ r * ((N / g ^ r : ℕ) : ℤ) := by
          exact_mod_cast hN.symm
        have hhZ : (h ε : ℤ) = ((h ε % g ^ r : ℕ) : ℤ) + (g : ℤ) ^ r * ((h ε / g ^ r : ℕ) : ℤ) := by
          exact_mod_cast hh.symm
        have hYcast : ((Y_lo + g ^ r * Y_hi : ℕ) : ℤ) = (Y_lo : ℤ) + (g : ℤ) ^ r * (Y_hi : ℤ) := by
          push_cast; rfl
        simp only [X, Xlo, b_out] at hXlo_div ⊢
        rw [hYcast]
        linarith
      set R : ℕ := (X % (g : ℤ) ^ M).toNat
      have hXmod_nn : 0 ≤ X % (g : ℤ) ^ M := Int.emod_nonneg X (by positivity)
      have hRZ : (R : ℤ) = X % (g : ℤ) ^ M := Int.toNat_of_nonneg hXmod_nn
      have hR_mod : R % g ^ r = (Xlo % (g : ℤ) ^ r).toNat := by
        have hdvd : (g : ℤ) ^ r ∣ (g : ℤ) ^ M := pow_dvd_pow (g : ℤ) hrM
        have h1 : (R : ℤ) % (g : ℤ) ^ r = Xlo % (g : ℤ) ^ r := by
          rw [hRZ, Int.emod_emod_of_dvd X hdvd, hX_eq, Int.add_mul_emod_self_left, Int.emod_emod]
        have hnn : 0 ≤ Xlo % (g : ℤ) ^ r := Int.emod_nonneg Xlo (ne_of_gt hgr_posZ)
        have : ((R % g ^ r : ℕ) : ℤ) = (((Xlo % (g : ℤ) ^ r).toNat : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg hnn, ← h1]; exact_mod_cast rfl
        exact_mod_cast this
      have hR_div : R / g ^ r =
          ((((N / g ^ r : ℕ) : ℤ) - (Y_hi : ℤ) - ((h ε / g ^ r : ℕ) : ℤ) - ((-b_out).toNat : ℤ)) %
            (g : ℤ) ^ (M - r)).toNat := by
        set Q_hi : ℤ := ((N / g ^ r : ℕ) : ℤ) - (Y_hi : ℤ) - ((h ε / g ^ r : ℕ) : ℤ) - ((-b_out).toNat : ℤ)
        have hpowM : (g : ℤ) ^ M = (g : ℤ) ^ r * (g : ℤ) ^ (M - r) := by
          rw [← pow_add, Nat.add_sub_of_le hrM]
        have hlo_nn : 0 ≤ Xlo % (g : ℤ) ^ r := Int.emod_nonneg Xlo (ne_of_gt hgr_posZ)
        have hlo_lt : Xlo % (g : ℤ) ^ r < (g : ℤ) ^ r := Int.emod_lt_of_pos Xlo hgr_posZ
        have hhi_nn : 0 ≤ Q_hi % (g : ℤ) ^ (M - r) := Int.emod_nonneg Q_hi (by positivity)
        have hhi_lt : Q_hi % (g : ℤ) ^ (M - r) < (g : ℤ) ^ (M - r) :=
          Int.emod_lt_of_pos Q_hi (by positivity)
        have hXmod_eq : X % (g : ℤ) ^ M = Xlo % (g : ℤ) ^ r + (g : ℤ) ^ r * (Q_hi % (g : ℤ) ^ (M - r)) := by
          have hsum_nn : 0 ≤ Xlo % (g : ℤ) ^ r + (g : ℤ) ^ r * (Q_hi % (g : ℤ) ^ (M - r)) := by positivity
          have hsum_lt : Xlo % (g : ℤ) ^ r + (g : ℤ) ^ r * (Q_hi % (g : ℤ) ^ (M - r)) < (g : ℤ) ^ M := by
            rw [hpowM]
            have : (g : ℤ) ^ r * (Q_hi % (g : ℤ) ^ (M - r) + 1) ≤ (g : ℤ) ^ r * (g : ℤ) ^ (M - r) :=
              mul_le_mul_of_nonneg_left (by omega) hgr_posZ.le
            linarith
          have hdiv_hi := Int.emod_add_mul_ediv Q_hi ((g : ℤ) ^ (M - r))
          have hX_rew : X = (Xlo % (g : ℤ) ^ r + (g : ℤ) ^ r * (Q_hi % (g : ℤ) ^ (M - r))) +
              (g : ℤ) ^ M * (Q_hi / (g : ℤ) ^ (M - r)) := by
            rw [hX_eq, hpowM]
            linear_combination (g : ℤ) ^ r * (-hdiv_hi)
          rw [hX_rew, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hsum_nn hsum_lt]
        have hdivZ : (R : ℤ) / (g : ℤ) ^ r = Q_hi % (g : ℤ) ^ (M - r) := by
          rw [hRZ, hXmod_eq, Int.add_mul_ediv_left _ _ (ne_of_gt hgr_posZ),
            Int.ediv_eq_zero_of_lt hlo_nn hlo_lt, zero_add]
        have : ((R / g ^ r : ℕ) : ℤ) = (((Q_hi % (g : ℤ) ^ (M - r)).toNat : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg hhi_nn, ← hdivZ]; exact_mod_cast rfl
        exact_mod_cast this
      have hsB : sL g M R =
          sL g r (Xlo % (g : ℤ) ^ r).toNat +
          sL g (M - r) ((((N / g ^ r : ℕ) : ℤ) - (Y_hi : ℤ) - ((h ε / g ^ r : ℕ) : ℤ) - ((-b_out).toNat : ℤ)) %
            (g : ℤ) ^ (M - r)).toNat := by
        rw [sL_split hg1 hrM, hR_mod, hR_div]
      rw [hsA, hsB]; push_cast; ring

private theorem contraction_factor_step {g m : ℕ} (hg : 3 ≤ g) (hm : m = 1 ∨ m = 2) (α : ℝ) :
    1 - 2 / ((g ^ 5 : ℕ) : ℝ) * (1 - |Real.cos (Real.pi * ((m * (g - 1) : ℕ) : ℝ) * α)|) ≤
      1 - (1 / ((g ^ 5 : ℕ) : ℝ)) * (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2 := by
  have hcos_ge := one_sub_abs_cos_ge_half_dist_sq (g := g) hm α
  have hcast : ((m * (g - 1) : ℕ) : ℝ) = (m : ℝ) * ((g : ℝ) - 1) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ g)]; ring
  rw [hcast]
  have harg : Real.pi * ((m : ℝ) * ((g : ℝ) - 1)) * α =
      Real.pi * (m : ℝ) * ((g : ℝ) - 1) * α := by ring
  rw [harg]
  have hmul := mul_le_mul_of_nonneg_left hcos_ge (by positivity : (0 : ℝ) ≤ 2 / ((g ^ 5 : ℕ) : ℝ))
  have hsimp : 2 / ((g ^ 5 : ℕ) : ℝ) * (1 / 2 * (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2) =
      1 / ((g ^ 5 : ℕ) : ℝ) * (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2 := by ring
  linarith

private theorem carryOut_le_three {g k : ℕ} (hg : 3 ≤ g) (hk : k = 1 ∨ k = 2)
    (c : Finset (Fin k) → ℕ) (hc : ∀ ε, c ε ≤ 3) {Y : ℕ} (hY : Y < g ^ 5) (ε : Finset (Fin k)) :
    carryOut g k c Y ε ≤ 3 := by
  unfold carryOut Aval
  have hcard : ε.card ≤ 2 := le_trans (Finset.card_le_univ ε) (by simp; omega)
  have h1 : ε.card * g ^ 2 < g ^ 5 := by
    have : g ^ 5 = g ^ 3 * g ^ 2 := by ring
    have : 27 ≤ g ^ 3 := by
      have : 9 ≤ g ^ 2 := by nlinarith
      have : g ^ 3 = g * g ^ 2 := by ring
      nlinarith
    nlinarith
  exact carry_in_le_three hg hY h1 (hc ε)

private theorem borrowOut_le_four {g NI k : ℕ} (hg : 3 ≤ g) (hNI : NI < g ^ 5) (hk : k = 1 ∨ k = 2)
    (d : Finset (Fin k) → ℕ) (hd : ∀ ε, d ε ≤ 4) {Y : ℕ} (hY : Y < g ^ 5) (ε : Finset (Fin k)) :
    (-borrowOut g NI k d Y ε).toNat ≤ 4 := by
  unfold borrowOut Braw
  have hcard : ε.card ≤ 2 := le_trans (Finset.card_le_univ ε) (by simp; omega)
  have h1 : ε.card * g ^ 2 < g ^ 5 := by
    have : g ^ 5 = g ^ 3 * g ^ 2 := by ring
    have : 27 ≤ g ^ 3 := by
      have : 9 ≤ g ^ 2 := by nlinarith
      have : g ^ 3 = g * g ^ 2 := by ring
      nlinarith
    nlinarith
  have hb := borrow_in_le_four hg hY h1 (hd ε) hNI
  have hcast : ((NI : ℤ) - (Y : ℤ) - ((ε.card * g ^ 2 : ℕ) : ℤ) - (d ε : ℤ)) =
      (NI : ℤ) - (Y : ℤ) - (ε.card : ℤ) * (g : ℤ) ^ 2 - (d ε : ℤ) := by push_cast; ring
  rwa [hcast] at hb

set_option maxHeartbeats 600000 in
/-- **Inductive coset contraction engine** for `lem:bgr-pairing`:
averages `e(α * cosetPhase ...)` over `x ∈ [0, g^(lam - σ₀))`, gaining:
- factor `1 - g⁻⁵ ‖2(g-1)α‖²` at every block in `js`, and
- factor `1 - 2 g⁻⁵ (1 - |cos(π(g-1)α)|)` at every good block (`Q ≤ j` or non-flat `(n_2, n_3)`). -/
theorem coset_contraction_ind {g k : ℕ} (hg : 3 ≤ g) (hk : k = 1 ∨ k = 2)
    (lam Q N : ℕ) (α : ℝ) (js : List ℕ) :
    ∀ (σ₀ : ℕ) (h c d : Finset (Fin k) → ℕ),
      ValidBlocks σ₀ lam Q js →
      ShiftsMatchBlocks g k σ₀ h js →
      (∀ ε, c ε ≤ 3) →
      (∀ ε, d ε ≤ 4) →
      ‖(1 / ((g ^ (lam - σ₀) : ℕ) : ℂ)) *
          ∑ x ∈ Finset.range (g ^ (lam - σ₀)),
            ee (α * (cosetPhase g k (lam - σ₀) (min (lam - σ₀) (Q - σ₀)) (N / g ^ σ₀) h c d x : ℝ))‖ ≤
        (1 - (1 / ((g ^ 5 : ℕ) : ℝ)) * (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2) ^ js.length ∧
      ‖(1 / ((g ^ (lam - σ₀) : ℕ) : ℂ)) *
          ∑ x ∈ Finset.range (g ^ (lam - σ₀)),
            ee (α * (cosetPhase g k (lam - σ₀) (min (lam - σ₀) (Q - σ₀)) (N / g ^ σ₀) h c d x : ℝ))‖ ≤
        (1 - 2 / ((g ^ 5 : ℕ) : ℝ) * (1 - |Real.cos (Real.pi * ((g : ℝ) - 1) * α)|)) ^
          (js.filter (fun j => decide (IsGoodBlock g N Q j))).length := by
  have hg5_pos : (0 : ℝ) < (g ^ 5 : ℕ) := by exact_mod_cast (pow_pos (by omega : 0 < g) 5)
  have hg5_ge2 : (2 : ℝ) ≤ (g ^ 5 : ℕ) := by
    have : 2 ≤ g ^ 5 := by have := Nat.pow_le_pow_left hg 5; omega
    exact_mod_cast this
  have hρ_univ_nn : 0 ≤ 1 - (1 / ((g ^ 5 : ℕ) : ℝ)) * (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2 := by
    have hd : (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2 ≤ 1 / 4 := by
      have := distInt_le_half (2 * ((g : ℝ) - 1) * α)
      have := distInt_nonneg (2 * ((g : ℝ) - 1) * α)
      nlinarith
    have hinv : 1 / ((g ^ 5 : ℕ) : ℝ) ≤ 1 := (div_le_one hg5_pos).2 (by linarith)
    have : (1 / ((g ^ 5 : ℕ) : ℝ)) * (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2 ≤ 1 / 4 := by
      calc _ ≤ 1 * (1 / 4) := mul_le_mul hinv hd (by positivity) (by norm_num)
        _ = 1 / 4 := one_mul _
    linarith
  have hρ_int_nn : 0 ≤ 1 - 2 / ((g ^ 5 : ℕ) : ℝ) * (1 - |Real.cos (Real.pi * ((g : ℝ) - 1) * α)|) := by
    have hc0 : 0 ≤ |Real.cos (Real.pi * ((g : ℝ) - 1) * α)| := abs_nonneg _
    have h2 : 2 / ((g ^ 5 : ℕ) : ℝ) ≤ 1 := (div_le_one hg5_pos).2 hg5_ge2
    have h2nn : 0 ≤ 2 / ((g ^ 5 : ℕ) : ℝ) := by positivity
    nlinarith
  have hρ_int_le1 : 1 - 2 / ((g ^ 5 : ℕ) : ℝ) * (1 - |Real.cos (Real.pi * ((g : ℝ) - 1) * α)|) ≤ 1 := by
    have hc1 : |Real.cos (Real.pi * ((g : ℝ) - 1) * α)| ≤ 1 := Real.abs_cos_le_one _
    have : 0 ≤ 2 / ((g ^ 5 : ℕ) : ℝ) * (1 - |Real.cos (Real.pi * ((g : ℝ) - 1) * α)|) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  induction js with
  | nil =>
    intro σ₀ h c d _ _ _ _
    simp only [List.length_nil, List.filter_nil, pow_zero]
    have htriv : ‖(1 / ((g ^ (lam - σ₀) : ℕ) : ℂ)) *
        ∑ x ∈ Finset.range (g ^ (lam - σ₀)),
          ee (α * (cosetPhase g k (lam - σ₀) (min (lam - σ₀) (Q - σ₀)) (N / g ^ σ₀) h c d x : ℝ))‖ ≤ 1 := by
      rw [norm_mul, one_div, norm_inv, Complex.norm_natCast]
      have hpos : (0 : ℝ) < (g ^ (lam - σ₀) : ℕ) := by exact_mod_cast (pow_pos (by omega : 0 < g) _)
      calc ((g ^ (lam - σ₀) : ℕ) : ℝ)⁻¹ * ‖∑ x ∈ Finset.range (g ^ (lam - σ₀)), _‖
          ≤ ((g ^ (lam - σ₀) : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (g ^ (lam - σ₀)), ‖ee _‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hpos.le)
        _ = 1 := by
            simp only [norm_ee, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
            exact inv_mul_cancel₀ (ne_of_gt hpos)
    exact ⟨htriv, htriv⟩
  | cons j rest ih =>
    intro σ₀ h c d hvalid hshifts hc hd
    obtain ⟨hσj, hj5, hQsplit, hvalid_rest⟩ := hvalid
    obtain ⟨hslice, hshifts_rest⟩ := hshifts
    set r₁ : ℕ := j - σ₀
    set L₁ : ℕ := lam - σ₀
    set M₁ : ℕ := min L₁ (Q - σ₀)
    set L₂ : ℕ := lam - (j + 5)
    have hr1L : r₁ ≤ L₁ := by omega
    have hpow_split : g ^ L₁ = g ^ r₁ * (g ^ 5 * g ^ L₂) := by
      rw [show L₁ = r₁ + (5 + L₂) by omega, pow_add, pow_add]
    -- Average over x_lo ∈ [0, g^r₁) via triangle inequality
    have havg_lo : ‖(1 / ((g ^ L₁ : ℕ) : ℂ)) *
        ∑ x ∈ Finset.range (g ^ L₁),
          ee (α * (cosetPhase g k L₁ M₁ (N / g ^ σ₀) h c d x : ℝ))‖ ≤
        (1 / ((g ^ r₁ : ℕ) : ℝ)) * ∑ x_lo ∈ Finset.range (g ^ r₁),
          ‖(1 / ((g ^ 5 : ℕ) : ℂ)) * ∑ Y_I ∈ Finset.range (g ^ 5),
            (1 / ((g ^ L₂ : ℕ) : ℂ)) * ∑ x_hi ∈ Finset.range (g ^ L₂),
              ee (α * (cosetPhase g k L₁ M₁ (N / g ^ σ₀) h c d (x_lo + g ^ r₁ * (Y_I + g ^ 5 * x_hi)) : ℝ))‖ := by
      have hsum_decomp : ∑ x ∈ Finset.range (g ^ L₁),
          ee (α * (cosetPhase g k L₁ M₁ (N / g ^ σ₀) h c d x : ℝ)) =
          ∑ x_lo ∈ Finset.range (g ^ r₁), ∑ Y_I ∈ Finset.range (g ^ 5), ∑ x_hi ∈ Finset.range (g ^ L₂),
            ee (α * (cosetPhase g k L₁ M₁ (N / g ^ σ₀) h c d (x_lo + g ^ r₁ * (Y_I + g ^ 5 * x_hi)) : ℝ)) := by
        rw [hpow_split, sum_range_mul_split (g ^ r₁) (g ^ 5 * g ^ L₂) (pow_pos (by omega) _)]
        refine Finset.sum_congr rfl fun x_lo _ => ?_
        exact sum_range_mul_split (g ^ 5) (g ^ L₂) (pow_pos (by omega) _) _
      rw [hsum_decomp, hpow_split]
      have hcast_den : (1 / ((g ^ r₁ * (g ^ 5 * g ^ L₂) : ℕ) : ℂ)) *
          ∑ x_lo ∈ Finset.range (g ^ r₁), ∑ Y_I ∈ Finset.range (g ^ 5), ∑ x_hi ∈ Finset.range (g ^ L₂),
            ee (α * (cosetPhase g k L₁ M₁ (N / g ^ σ₀) h c d (x_lo + g ^ r₁ * (Y_I + g ^ 5 * x_hi)) : ℝ)) =
          (1 / ((g ^ r₁ : ℕ) : ℂ)) * ∑ x_lo ∈ Finset.range (g ^ r₁),
            ((1 / ((g ^ 5 : ℕ) : ℂ)) * ∑ Y_I ∈ Finset.range (g ^ 5),
              ((1 / ((g ^ L₂ : ℕ) : ℂ)) * ∑ x_hi ∈ Finset.range (g ^ L₂),
                ee (α * (cosetPhase g k L₁ M₁ (N / g ^ σ₀) h c d (x_lo + g ^ r₁ * (Y_I + g ^ 5 * x_hi)) : ℝ)))) := by
        simp_rw [← Finset.mul_sum, ← mul_assoc]
        congr 1; push_cast; ring
      rw [hcast_den, norm_mul, one_div, norm_inv, Complex.norm_natCast, ← one_div]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    -- Bound the inner block average uniformly for every x_lo < g^r₁
    have hinner_bound : ∀ x_lo ∈ Finset.range (g ^ r₁),
        ‖(1 / ((g ^ 5 : ℕ) : ℂ)) * ∑ Y_I ∈ Finset.range (g ^ 5),
          (1 / ((g ^ L₂ : ℕ) : ℂ)) * ∑ x_hi ∈ Finset.range (g ^ L₂),
            ee (α * (cosetPhase g k L₁ M₁ (N / g ^ σ₀) h c d (x_lo + g ^ r₁ * (Y_I + g ^ 5 * x_hi)) : ℝ))‖ ≤
        (1 - (1 / ((g ^ 5 : ℕ) : ℝ)) * (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2) ^ (j :: rest).length ∧
        ‖(1 / ((g ^ 5 : ℕ) : ℂ)) * ∑ Y_I ∈ Finset.range (g ^ 5),
          (1 / ((g ^ L₂ : ℕ) : ℂ)) * ∑ x_hi ∈ Finset.range (g ^ L₂),
            ee (α * (cosetPhase g k L₁ M₁ (N / g ^ σ₀) h c d (x_lo + g ^ r₁ * (Y_I + g ^ 5 * x_hi)) : ℝ))‖ ≤
        (1 - 2 / ((g ^ 5 : ℕ) : ℝ) * (1 - |Real.cos (Real.pi * ((g : ℝ) - 1) * α)|)) ^
          ((j :: rest).filter (fun j => decide (IsGoodBlock g N Q j))).length := by
      intro x_lo hxlo
      have hxlo_lt : x_lo < g ^ r₁ := Finset.mem_range.1 hxlo
      set c₁ : Finset (Fin k) → ℕ := fun ε => (x_lo + h ε % g ^ r₁ + c ε) / g ^ r₁
      have hc1 : ∀ ε, c₁ ε ≤ 3 := fun ε =>
        carry_in_le_three hg hxlo_lt (Nat.mod_lt _ (pow_pos (by omega) _)) (hc ε)
      set h₁ : Finset (Fin k) → ℕ := fun ε => h ε / g ^ r₁
      set h₂ : Finset (Fin k) → ℕ := fun ε => h ε / g ^ (j + 5 - σ₀)
      have hh2_eq : ∀ ε, h₁ ε / g ^ 5 = h₂ ε := fun ε => by
        simp only [h₁, h₂, Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
      have hh1_mod : ∀ ε, h₁ ε % g ^ 5 = ε.card * g ^ 2 := fun ε => hslice ε
      rcases hQsplit with hjQ | hQj
      · -- Case 1: j + 5 ≤ Q
        have hr1M : r₁ ≤ M₁ := by simp only [M₁, L₁, r₁]; omega
        have h5M : 5 ≤ M₁ - r₁ := by simp only [M₁, L₁, r₁]; omega
        set N₁ := (N / g ^ σ₀) / g ^ r₁
        have hN1_eq : N₁ = N / g ^ j := by
          simp only [N₁, Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
        set NI := N₁ % g ^ 5
        have hNI_eq : NI = N / g ^ j % g ^ 5 := by rw [← hN1_eq]
        have hNI_lt : NI < g ^ 5 := Nat.mod_lt _ (pow_pos (by omega) 5)
        set d₁ : Finset (Fin k) → ℕ := fun ε =>
          (-((((N / g ^ σ₀ % g ^ r₁ : ℕ) : ℤ) - (x_lo : ℤ) - ((h ε % g ^ r₁ : ℕ) : ℤ) - (d ε : ℤ)) /
            (g : ℤ) ^ r₁)).toNat
        have hd1 : ∀ ε, d₁ ε ≤ 4 := fun ε =>
          borrow_in_le_four hg hxlo_lt (Nat.mod_lt _ (pow_pos (by omega) _)) (hd ε)
            (Nat.mod_lt _ (pow_pos (by omega) _))
        set C_lo : ℤ := ∑ ε : Finset (Fin k), sgn k ε *
          ((sL g r₁ ((x_lo + h ε % g ^ r₁ + c ε) % g ^ r₁) : ℤ) -
            (if M₁ = 0 then 0 else
              (sL g r₁ (((((N / g ^ σ₀ % g ^ r₁ : ℕ) : ℤ) - (x_lo : ℤ) - ((h ε % g ^ r₁ : ℕ) : ℤ) - (d ε : ℤ)) %
                (g : ℤ) ^ r₁).toNat) : ℤ)))
        set G : ℕ → ℂ := fun Y_I =>
          (1 / ((g ^ L₂ : ℕ) : ℂ)) * ∑ x_hi ∈ Finset.range (g ^ L₂),
            ee (α * (cosetPhase g k L₂ (min L₂ (Q - (j + 5))) (N / g ^ (j + 5)) h₂
              (fun ε => carryOut g k c₁ Y_I ε)
              (fun ε => (-borrowOut g NI k d₁ Y_I ε).toNat) x_hi : ℝ))
        have hfactor : ∀ Y_I < g ^ 5,
            (1 / ((g ^ L₂ : ℕ) : ℂ)) * ∑ x_hi ∈ Finset.range (g ^ L₂),
              ee (α * (cosetPhase g k L₁ M₁ (N / g ^ σ₀) h c d (x_lo + g ^ r₁ * (Y_I + g ^ 5 * x_hi)) : ℝ)) =
            ee (α * (C_lo : ℝ)) * (ee (α * (Psi g NI k c₁ d₁ Y_I : ℝ)) * G Y_I) := by
          intro Y_I hYI
          simp only [G]
          rw [← mul_assoc (ee (α * (C_lo : ℝ))), mul_comm (ee (α * (C_lo : ℝ)) * ee (α * (Psi g NI k c₁ d₁ Y_I : ℝ))), mul_assoc]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x_hi _ => ?_
          rw [← ee_add, ← ee_add]
          congr 1
          have h1 := cosetPhase_split (N := N / g ^ σ₀) (by omega : 2 ≤ g) hr1L (Or.inr hr1M) h c d x_lo (Y_I + g ^ 5 * x_hi) hxlo_lt
          have h2 := cosetPhase_split (N := N₁) (by omega : 2 ≤ g) (show 5 ≤ L₁ - r₁ by omega) (Or.inr h5M) h₁ c₁ d₁ Y_I x_hi hYI
          have hL2_eq : L₁ - r₁ - 5 = L₂ := by omega
          have hM2_eq : M₁ - r₁ - 5 = min L₂ (Q - (j + 5)) := by simp only [M₁, L₁, L₂, r₁]; omega
          have hN2_eq : N₁ / g ^ 5 = N / g ^ (j + 5) := by
            rw [hN1_eq, Nat.div_div_eq_div_mul, ← pow_add]
          have hM1_sub_ne : M₁ - r₁ ≠ 0 := by omega
          have hPsi_eq : (∑ ε : Finset (Fin k), sgn k ε *
              ((sL g 5 ((Y_I + h₁ ε % g ^ 5 + c₁ ε) % g ^ 5) : ℤ) -
                (if M₁ - r₁ = 0 then 0 else
                  (sL g 5 (((((NI : ℕ) : ℤ) - (Y_I : ℤ) - ((h₁ ε % g ^ 5 : ℕ) : ℤ) - (d₁ ε : ℤ)) %
                    (g : ℤ) ^ 5).toNat) : ℤ)))) = Psi g NI k c₁ d₁ Y_I := by
            unfold Psi
            refine Finset.sum_congr rfl fun ε _ => ?_
            simp only [hM1_sub_ne, ↓reduceIte, hh1_mod]
            congr 1
            have hA5 : sL g 5 ((Y_I + ε.card * g ^ 2 + c₁ ε) % g ^ 5) = s5 g (Aval g Y_I ε.card (c₁ ε)) := by
              rw [sL_mod_pow (by omega)]; rfl
            have hB5 : sL g 5 (((((NI : ℕ) : ℤ) - (Y_I : ℤ) - ((ε.card * g ^ 2 : ℕ) : ℤ) - (d₁ ε : ℤ)) %
                (g : ℤ) ^ 5).toNat) = s5 g ((Braw g NI Y_I ε.card (d₁ ε)) % (g : ℤ) ^ 5).toNat := by
              unfold sL s5 Braw; push_cast; rfl
            rw [hA5, hB5]
          have hcarry_eq : (fun ε => (Y_I + h₁ ε % g ^ 5 + c₁ ε) / g ^ 5) = (fun ε => carryOut g k c₁ Y_I ε) := by
            funext ε; unfold carryOut Aval; rw [hh1_mod]
          have hborrow_eq : (fun ε => (-((((NI : ℕ) : ℤ) - (Y_I : ℤ) - ((h₁ ε % g ^ 5 : ℕ) : ℤ) - (d₁ ε : ℤ)) /
              (g : ℤ) ^ 5)).toNat) = (fun ε => (-borrowOut g NI k d₁ Y_I ε).toNat) := by
            funext ε; unfold borrowOut Braw; rw [hh1_mod]; push_cast; rfl
          have hhh2 : (fun ε => h₁ ε / g ^ 5) = h₂ := funext hh2_eq
          rw [h1, h2, hPsi_eq, hL2_eq, hM2_eq, hN2_eq, hhh2, hcarry_eq, hborrow_eq]
          dsimp only [C_lo]; push_cast; ring
        have hpull : ‖(1 / ((g ^ 5 : ℕ) : ℂ)) * ∑ Y_I ∈ Finset.range (g ^ 5),
            (1 / ((g ^ L₂ : ℕ) : ℂ)) * ∑ x_hi ∈ Finset.range (g ^ L₂),
              ee (α * (cosetPhase g k L₁ M₁ (N / g ^ σ₀) h c d (x_lo + g ^ r₁ * (Y_I + g ^ 5 * x_hi)) : ℝ))‖ =
            ‖(1 / ((g ^ 5 : ℕ) : ℂ)) * ∑ Y_I ∈ Finset.range (g ^ 5),
              ee (α * (Psi g NI k c₁ d₁ Y_I : ℝ)) * G Y_I‖ := by
          have hsum_c : ∑ Y_I ∈ Finset.range (g ^ 5),
              (1 / ((g ^ L₂ : ℕ) : ℂ)) * ∑ x_hi ∈ Finset.range (g ^ L₂),
                ee (α * (cosetPhase g k L₁ M₁ (N / g ^ σ₀) h c d (x_lo + g ^ r₁ * (Y_I + g ^ 5 * x_hi)) : ℝ)) =
              ee (α * (C_lo : ℝ)) * ∑ Y_I ∈ Finset.range (g ^ 5),
                ee (α * (Psi g NI k c₁ d₁ Y_I : ℝ)) * G Y_I := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun Y_I hYI => hfactor Y_I (Finset.mem_range.1 hYI)
          rw [hsum_c, ← mul_assoc, mul_comm (1 / ((g ^ 5 : ℕ) : ℂ)), mul_assoc, norm_mul, norm_ee, one_mul]
        rw [hpull]
        have hG_ih : ∀ Y_I < g ^ 5,
            ‖G Y_I‖ ≤ (1 - (1 / ((g ^ 5 : ℕ) : ℝ)) * (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2) ^ rest.length ∧
            ‖G Y_I‖ ≤ (1 - 2 / ((g ^ 5 : ℕ) : ℝ) * (1 - |Real.cos (Real.pi * ((g : ℝ) - 1) * α)|)) ^
              (rest.filter (fun j => decide (IsGoodBlock g N Q j))).length := fun Y_I hYI =>
          ih (j + 5) h₂ (fun ε => carryOut g k c₁ Y_I ε)
            (fun ε => (-borrowOut g NI k d₁ Y_I ε).toNat) hvalid_rest hshifts_rest
            (carryOut_le_three hg hk c₁ hc1 hYI) (borrowOut_le_four hg hNI_lt hk d₁ hd1 hYI)
        rcases pairing_core hg hNI_lt hk c₁ d₁ hc1 hd1 with hJ1 | ⟨hflat, hJ2⟩
        · obtain ⟨Y1, Y2, hY1, hY2, hne, hout, hjump⟩ := hJ1
          have hG_eq : G Y1 = G Y2 := by
            simp only [G]
            rw [show (fun ε => carryOut g k c₁ Y1 ε) = (fun ε => carryOut g k c₁ Y2 ε) from funext fun ε => (hout ε).1,
                show (fun ε => (-borrowOut g NI k d₁ Y1 ε).toNat) = (fun ε => (-borrowOut g NI k d₁ Y2 ε).toNat) from
                  funext fun ε => by rw [(hout ε).2]]
          have hjump_nat : |Psi g NI k c₁ d₁ Y2 - Psi g NI k c₁ d₁ Y1| = ((1 * (g - 1) : ℕ) : ℤ) := by
            rw [hjump, one_mul, Nat.cast_sub (by omega), Nat.cast_one]
          have hcast_g1 : ((1 * (g - 1) : ℕ) : ℝ) = (g : ℝ) - 1 := by
            rw [one_mul, Nat.cast_sub (by omega), Nat.cast_one]
          constructor
          · have hw := weighted_pairing_block_contraction (by omega) (Psi g NI k c₁ d₁) G α
              ((1 - (1 / ((g ^ 5 : ℕ) : ℝ)) * (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2) ^ rest.length)
              (pow_nonneg hρ_univ_nn _) (fun Y hY => (hG_ih Y hY).1) hY1 hY2 hne hG_eq hjump_nat
            calc _ ≤ _ := hw
              _ ≤ (1 - (1 / ((g ^ 5 : ℕ) : ℝ)) * (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2) *
                    (1 - (1 / ((g ^ 5 : ℕ) : ℝ)) * (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2) ^ rest.length :=
                  mul_le_mul_of_nonneg_right (contraction_factor_step hg (Or.inl rfl) α) (pow_nonneg hρ_univ_nn _)
              _ = _ := by rw [← pow_succ', List.length_cons]
          · have hw := weighted_pairing_block_contraction (by omega) (Psi g NI k c₁ d₁) G α
              ((1 - 2 / ((g ^ 5 : ℕ) : ℝ) * (1 - |Real.cos (Real.pi * ((g : ℝ) - 1) * α)|)) ^
                (rest.filter (fun j => decide (IsGoodBlock g N Q j))).length)
              (pow_nonneg hρ_int_nn _) (fun Y hY => (hG_ih Y hY).2) hY1 hY2 hne hG_eq hjump_nat
            rw [hcast_g1] at hw
            by_cases hgood : IsGoodBlock g N Q j
            · simp only [List.filter_cons, hgood, decide_true, ↓reduceIte, List.length_cons]
              conv_rhs => rw [pow_succ']
              exact hw
            · simp only [List.filter_cons, hgood, decide_false, Bool.false_eq_true, ↓reduceIte]
              calc _ ≤ _ := hw
                _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hρ_int_le1 (pow_nonneg hρ_int_nn _)
                _ = _ := one_mul _
        · obtain ⟨Y1, Y2, hY1, hY2, hne, hout, hjump⟩ := hJ2
          have hG_eq : G Y1 = G Y2 := by
            simp only [G]
            rw [show (fun ε => carryOut g k c₁ Y1 ε) = (fun ε => carryOut g k c₁ Y2 ε) from funext fun ε => (hout ε).1,
                show (fun ε => (-borrowOut g NI k d₁ Y1 ε).toNat) = (fun ε => (-borrowOut g NI k d₁ Y2 ε).toNat) from
                  funext fun ε => by rw [(hout ε).2]]
          have hjump_nat : |Psi g NI k c₁ d₁ Y2 - Psi g NI k c₁ d₁ Y1| = ((2 * (g - 1) : ℕ) : ℤ) := by
            rw [hjump]; push_cast [Nat.cast_sub (by omega : 1 ≤ g)]; ring
          have hnotgood : ¬ IsGoodBlock g N Q j := by
            unfold IsGoodBlock IsNonFlat
            rw [← hNI_eq]
            rintro (hQ | ⟨hn0, hng⟩)
            · omega
            · rcases hflat with h0 | h1
              · exact hn0 h0
              · exact hng h1
          have hstep_le1 : 1 - 2 / ((g ^ 5 : ℕ) : ℝ) * (1 - |Real.cos (Real.pi * ((2 * (g - 1) : ℕ) : ℝ) * α)|) ≤ 1 := by
            have hc1 : |Real.cos (Real.pi * ((2 * (g - 1) : ℕ) : ℝ) * α)| ≤ 1 := Real.abs_cos_le_one _
            have : 0 ≤ 2 / ((g ^ 5 : ℕ) : ℝ) * (1 - |Real.cos (Real.pi * ((2 * (g - 1) : ℕ) : ℝ) * α)|) :=
              mul_nonneg (by positivity) (by linarith)
            linarith
          constructor
          · have hw := weighted_pairing_block_contraction (by omega) (Psi g NI k c₁ d₁) G α
              ((1 - (1 / ((g ^ 5 : ℕ) : ℝ)) * (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2) ^ rest.length)
              (pow_nonneg hρ_univ_nn _) (fun Y hY => (hG_ih Y hY).1) hY1 hY2 hne hG_eq hjump_nat
            calc _ ≤ _ := hw
              _ ≤ (1 - (1 / ((g ^ 5 : ℕ) : ℝ)) * (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2) *
                    (1 - (1 / ((g ^ 5 : ℕ) : ℝ)) * (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2) ^ rest.length :=
                  mul_le_mul_of_nonneg_right (contraction_factor_step hg (Or.inr rfl) α) (pow_nonneg hρ_univ_nn _)
              _ = _ := by rw [← pow_succ', List.length_cons]
          · simp only [List.filter_cons, hnotgood, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hw := weighted_pairing_block_contraction (by omega) (Psi g NI k c₁ d₁) G α
              ((1 - 2 / ((g ^ 5 : ℕ) : ℝ) * (1 - |Real.cos (Real.pi * ((g : ℝ) - 1) * α)|)) ^
                (rest.filter (fun j => decide (IsGoodBlock g N Q j))).length)
              (pow_nonneg hρ_int_nn _) (fun Y hY => (hG_ih Y hY).2) hY1 hY2 hne hG_eq hjump_nat
            calc _ ≤ _ := hw
              _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hstep_le1 (pow_nonneg hρ_int_nn _)
              _ = _ := one_mul _
      · -- Case 2: Q ≤ j (block above Q, N-free)
        have hM1_le_r1 : M₁ ≤ r₁ := by simp only [M₁, r₁]; omega
        have hgood : IsGoodBlock g N Q j := Or.inl hQj
        set C_lo : ℤ := ∑ ε : Finset (Fin k), sgn k ε *
          ((sL g r₁ ((x_lo + h ε % g ^ r₁ + c ε) % g ^ r₁) : ℤ) -
            (sL g M₁ ((((N / g ^ σ₀ : ℕ) : ℤ) - (x_lo : ℤ) - (h ε : ℤ) - (d ε : ℤ)) %
              (g : ℤ) ^ M₁).toNat : ℤ))
        set G : ℕ → ℂ := fun Y_I =>
          (1 / ((g ^ L₂ : ℕ) : ℂ)) * ∑ x_hi ∈ Finset.range (g ^ L₂),
            ee (α * (cosetPhase g k L₂ (min L₂ (Q - (j + 5))) (N / g ^ (j + 5)) h₂
              (fun ε => carryOut g k c₁ Y_I ε) (fun _ => 0) x_hi : ℝ))
        have hM2_zero : min L₂ (Q - (j + 5)) = 0 := by omega
        have hfactor : ∀ Y_I < g ^ 5,
            (1 / ((g ^ L₂ : ℕ) : ℂ)) * ∑ x_hi ∈ Finset.range (g ^ L₂),
              ee (α * (cosetPhase g k L₁ M₁ (N / g ^ σ₀) h c d (x_lo + g ^ r₁ * (Y_I + g ^ 5 * x_hi)) : ℝ)) =
            ee (α * (C_lo : ℝ)) * (ee (α * (PsiNoN g k c₁ Y_I : ℝ)) * G Y_I) := by
          intro Y_I _
          simp only [G]
          rw [← mul_assoc (ee (α * (C_lo : ℝ))), mul_comm (ee (α * (C_lo : ℝ)) * ee (α * (PsiNoN g k c₁ Y_I : ℝ))), mul_assoc]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x_hi _ => ?_
          rw [← ee_add, ← ee_add]
          congr 1
          have hphase_eq : cosetPhase g k L₁ M₁ (N / g ^ σ₀) h c d (x_lo + g ^ r₁ * (Y_I + g ^ 5 * x_hi)) =
              C_lo + PsiNoN g k c₁ Y_I +
                cosetPhase g k L₂ 0 (N / g ^ (j + 5)) h₂ (fun ε => carryOut g k c₁ Y_I ε) (fun _ => 0) x_hi := by
            unfold cosetPhase PsiNoN C_lo
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun ε _ => ?_
            rw [← mul_add, ← mul_add]
            congr 1
            have hB_indep : (((N / g ^ σ₀ : ℕ) : ℤ) - ((x_lo + g ^ r₁ * (Y_I + g ^ 5 * x_hi) : ℕ) : ℤ) -
                (h ε : ℤ) - (d ε : ℤ)) % (g : ℤ) ^ M₁ =
                (((N / g ^ σ₀ : ℕ) : ℤ) - (x_lo : ℤ) - (h ε : ℤ) - (d ε : ℤ)) % (g : ℤ) ^ M₁ := by
              have hdvd : (g : ℤ) ^ M₁ ∣ (g : ℤ) ^ r₁ := pow_dvd_pow (g : ℤ) hM1_le_r1
              obtain ⟨q, hq⟩ := hdvd
              have hrew : ((N / g ^ σ₀ : ℕ) : ℤ) - ((x_lo + g ^ r₁ * (Y_I + g ^ 5 * x_hi) : ℕ) : ℤ) -
                  (h ε : ℤ) - (d ε : ℤ) =
                  (((N / g ^ σ₀ : ℕ) : ℤ) - (x_lo : ℤ) - (h ε : ℤ) - (d ε : ℤ)) +
                  (g : ℤ) ^ M₁ * (-(q * ((Y_I + g ^ 5 * x_hi : ℕ) : ℤ))) := by
                push_cast; linear_combination -hq * ((Y_I : ℤ) + (g : ℤ) ^ 5 * (x_hi : ℤ))
              rw [hrew, Int.add_mul_emod_self_left]
            have hgr1_pos : 0 < g ^ r₁ := pow_pos (by omega) r₁
            have hg5_posN : 0 < g ^ 5 := pow_pos (by omega) 5
            have hA1 : x_lo + g ^ r₁ * (Y_I + g ^ 5 * x_hi) + h ε + c ε =
                (x_lo + h ε % g ^ r₁ + c ε) % g ^ r₁ +
                g ^ r₁ * (Y_I + g ^ 5 * x_hi + h₁ ε + c₁ ε) := by
              have h1 := Nat.mod_add_div (h ε) (g ^ r₁)
              have h2 := Nat.mod_add_div (x_lo + h ε % g ^ r₁ + c ε) (g ^ r₁)
              simp only [h₁, c₁]; linarith
            have hsA1 : sL g L₁ (x_lo + g ^ r₁ * (Y_I + g ^ 5 * x_hi) + h ε + c ε) =
                sL g r₁ ((x_lo + h ε % g ^ r₁ + c ε) % g ^ r₁) +
                sL g (L₁ - r₁) (Y_I + g ^ 5 * x_hi + h₁ ε + c₁ ε) := by
              rw [sL_split (by omega) hr1L, hA1, Nat.add_mul_mod_self_left, Nat.mod_mod,
                Nat.add_mul_div_left _ _ hgr1_pos, Nat.div_eq_of_lt (Nat.mod_lt _ hgr1_pos), zero_add]
            have hA2 : Y_I + g ^ 5 * x_hi + h₁ ε + c₁ ε =
                (Y_I + ε.card * g ^ 2 + c₁ ε) % g ^ 5 +
                g ^ 5 * (x_hi + h₂ ε + carryOut g k c₁ Y_I ε) := by
              have h1 := Nat.mod_add_div (h₁ ε) (g ^ 5)
              have h2 := Nat.mod_add_div (Y_I + ε.card * g ^ 2 + c₁ ε) (g ^ 5)
              rw [hh1_mod, hh2_eq] at h1
              unfold carryOut Aval; linarith
            have hsA2 : sL g (L₁ - r₁) (Y_I + g ^ 5 * x_hi + h₁ ε + c₁ ε) =
                s5 g (Aval g Y_I ε.card (c₁ ε)) +
                sL g L₂ (x_hi + h₂ ε + carryOut g k c₁ Y_I ε) := by
              rw [sL_split (by omega) (show 5 ≤ L₁ - r₁ by omega), hA2,
                Nat.add_mul_mod_self_left, Nat.mod_mod,
                Nat.add_mul_div_left _ _ hg5_posN, Nat.div_eq_of_lt (Nat.mod_lt _ hg5_posN), zero_add,
                show L₁ - r₁ - 5 = L₂ by omega, sL_mod_pow (by omega)]
              rfl
            have hs0 : ∀ m, sL g 0 m = 0 := fun m => by simp [sL]
            rw [hsA1, hsA2, hB_indep, hs0]; push_cast; ring
          rw [hM2_zero, hphase_eq]; push_cast; ring
        have hpull : ‖(1 / ((g ^ 5 : ℕ) : ℂ)) * ∑ Y_I ∈ Finset.range (g ^ 5),
            (1 / ((g ^ L₂ : ℕ) : ℂ)) * ∑ x_hi ∈ Finset.range (g ^ L₂),
              ee (α * (cosetPhase g k L₁ M₁ (N / g ^ σ₀) h c d (x_lo + g ^ r₁ * (Y_I + g ^ 5 * x_hi)) : ℝ))‖ =
            ‖(1 / ((g ^ 5 : ℕ) : ℂ)) * ∑ Y_I ∈ Finset.range (g ^ 5),
              ee (α * (PsiNoN g k c₁ Y_I : ℝ)) * G Y_I‖ := by
          have hsum_c : ∑ Y_I ∈ Finset.range (g ^ 5),
              (1 / ((g ^ L₂ : ℕ) : ℂ)) * ∑ x_hi ∈ Finset.range (g ^ L₂),
                ee (α * (cosetPhase g k L₁ M₁ (N / g ^ σ₀) h c d (x_lo + g ^ r₁ * (Y_I + g ^ 5 * x_hi)) : ℝ)) =
              ee (α * (C_lo : ℝ)) * ∑ Y_I ∈ Finset.range (g ^ 5),
                ee (α * (PsiNoN g k c₁ Y_I : ℝ)) * G Y_I := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun Y_I hYI => hfactor Y_I (Finset.mem_range.1 hYI)
          rw [hsum_c, ← mul_assoc, mul_comm (1 / ((g ^ 5 : ℕ) : ℂ)), mul_assoc, norm_mul, norm_ee, one_mul]
        rw [hpull]
        have hG_ih : ∀ Y_I < g ^ 5,
            ‖G Y_I‖ ≤ (1 - (1 / ((g ^ 5 : ℕ) : ℝ)) * (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2) ^ rest.length ∧
            ‖G Y_I‖ ≤ (1 - 2 / ((g ^ 5 : ℕ) : ℝ) * (1 - |Real.cos (Real.pi * ((g : ℝ) - 1) * α)|)) ^
              (rest.filter (fun j => decide (IsGoodBlock g N Q j))).length := fun Y_I hYI =>
          ih (j + 5) h₂ (fun ε => carryOut g k c₁ Y_I ε) (fun _ => 0)
            hvalid_rest hshifts_rest (carryOut_le_three hg hk c₁ hc1 hYI) (fun _ => by omega)
        obtain ⟨Y1, Y2, hY1, hY2, hne, hout, hjump⟩ := pairing_noN hg hk c₁ hc1
        have hG_eq : G Y1 = G Y2 := by
          simp only [G]
          rw [show (fun ε => carryOut g k c₁ Y1 ε) = (fun ε => carryOut g k c₁ Y2 ε) from funext hout]
        have hjump_nat : |PsiNoN g k c₁ Y2 - PsiNoN g k c₁ Y1| = ((1 * (g - 1) : ℕ) : ℤ) := by
          rw [hjump, one_mul, Nat.cast_sub (by omega), Nat.cast_one]
        have hcast_g1 : ((1 * (g - 1) : ℕ) : ℝ) = (g : ℝ) - 1 := by
          rw [one_mul, Nat.cast_sub (by omega), Nat.cast_one]
        constructor
        · have hw := weighted_pairing_block_contraction (by omega) (PsiNoN g k c₁) G α
            ((1 - (1 / ((g ^ 5 : ℕ) : ℝ)) * (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2) ^ rest.length)
            (pow_nonneg hρ_univ_nn _) (fun Y hY => (hG_ih Y hY).1) hY1 hY2 hne hG_eq hjump_nat
          calc _ ≤ _ := hw
            _ ≤ (1 - (1 / ((g ^ 5 : ℕ) : ℝ)) * (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2) *
                  (1 - (1 / ((g ^ 5 : ℕ) : ℝ)) * (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2) ^ rest.length :=
                mul_le_mul_of_nonneg_right (contraction_factor_step hg (Or.inl rfl) α) (pow_nonneg hρ_univ_nn _)
            _ = _ := by rw [← pow_succ', List.length_cons]
        · simp only [List.filter_cons, hgood, decide_true, ↓reduceIte, List.length_cons]
          conv_rhs => rw [pow_succ']
          have hw := weighted_pairing_block_contraction (by omega) (PsiNoN g k c₁) G α
            ((1 - 2 / ((g ^ 5 : ℕ) : ℝ) * (1 - |Real.cos (Real.pi * ((g : ℝ) - 1) * α)|)) ^
              (rest.filter (fun j => decide (IsGoodBlock g N Q j))).length)
            (pow_nonneg hρ_int_nn _) (fun Y hY => (hG_ih Y hY).2) hY1 hY2 hne hG_eq hjump_nat
          rwa [hcast_g1] at hw
    -- Average hinner_bound over x_lo ∈ [0, g^r₁)
    have hgr1_pos : (0 : ℝ) < (g ^ r₁ : ℕ) := by exact_mod_cast (pow_pos (by omega : 0 < g) r₁)
    constructor
    · calc _ ≤ (1 / ((g ^ r₁ : ℕ) : ℝ)) * ∑ x_lo ∈ Finset.range (g ^ r₁), _ := havg_lo
        _ ≤ (1 / ((g ^ r₁ : ℕ) : ℝ)) * ∑ _x_lo ∈ Finset.range (g ^ r₁),
              (1 - (1 / ((g ^ 5 : ℕ) : ℝ)) * (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2) ^ (j :: rest).length :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx => (hinner_bound x hx).1) (by positivity)
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [ne_of_gt hgr1_pos]
    · calc _ ≤ (1 / ((g ^ r₁ : ℕ) : ℝ)) * ∑ x_lo ∈ Finset.range (g ^ r₁), _ := havg_lo
        _ ≤ (1 / ((g ^ r₁ : ℕ) : ℝ)) * ∑ _x_lo ∈ Finset.range (g ^ r₁),
              (1 - 2 / ((g ^ 5 : ℕ) : ℝ) * (1 - |Real.cos (Real.pi * ((g : ℝ) - 1) * α)|)) ^
                ((j :: rest).filter (fun j => decide (IsGoodBlock g N Q j))).length :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx => (hinner_bound x hx).2) (by positivity)
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [ne_of_gt hgr1_pos]

/-- **Lemma `lem:bgr-pairing` (full coset statement, parts (i) and (ii))**:
for every `g ≥ 3`, `k ∈ {1, 2}`, `λ ≥ 5`, `Q`, `N : ℕ`, `α ∈ ℝ`, coset `y₀ + g^{σ₀} ℤ / g^λ ℤ`
(`y₀ < g^{σ₀}`), disjoint 5-digit blocks `js` in `[σ₀, λ)` (none straddling `Q`), and shifts `h`
matching `h* = g²` on each block of `js`:
1. Universal bound: `‖E_{Y ∈ y₀ + g^{σ₀}ℤ/g^λℤ} e(α Φ(Y))‖ ≤ (1 - g⁻⁵ ‖2(g-1)α‖²)^K`.
2. Non-flat / above-`Q` bound:
   `‖E_{Y ∈ y₀ + g^{σ₀}ℤ/g^λℤ} e(α Φ(Y))‖ ≤ (1 - 2 g⁻⁵ (1 - |cos(π(g-1)α)|))^{K_good}`. -/
theorem lem_bgr_pairing_coset {g k lam Q N σ₀ y₀ : ℕ} (hg : 3 ≤ g) (hk : k = 1 ∨ k = 2)
    (hy₀ : y₀ < g ^ σ₀) (α : ℝ) (js : List ℕ) (h : Finset (Fin k) → ℕ)
    (hvalid : ValidBlocks σ₀ lam Q js)
    (hshifts : ShiftsMatchBlocks g k σ₀ (fun ε => h ε / g ^ σ₀) js)
    (hQσ : Q = 0 ∨ σ₀ ≤ Q) :
    ‖(1 / ((g ^ (lam - σ₀) : ℕ) : ℂ)) *
        ∑ x ∈ Finset.range (g ^ (lam - σ₀)),
          ee (α * (cosetPhase g k lam (min lam Q) N h (fun _ => 0) (fun _ => 0) (y₀ + g ^ σ₀ * x) : ℝ))‖ ≤
      (1 - (1 / ((g ^ 5 : ℕ) : ℝ)) * (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2) ^ js.length ∧
    ‖(1 / ((g ^ (lam - σ₀) : ℕ) : ℂ)) *
        ∑ x ∈ Finset.range (g ^ (lam - σ₀)),
          ee (α * (cosetPhase g k lam (min lam Q) N h (fun _ => 0) (fun _ => 0) (y₀ + g ^ σ₀ * x) : ℝ))‖ ≤
      (1 - 2 / ((g ^ 5 : ℕ) : ℝ) * (1 - |Real.cos (Real.pi * ((g : ℝ) - 1) * α)|)) ^
        (js.filter (fun j => decide (IsGoodBlock g N Q j))).length := by
  have hσlam : σ₀ ≤ lam := by
    cases js with
    | nil => exact hvalid
    | cons j rest =>
      have h1 : σ₀ ≤ j := hvalid.1
      have h2 : j + 5 ≤ lam := hvalid.2.1
      omega
  have hM_split : min lam Q = 0 ∨ σ₀ ≤ min lam Q := by
    rcases hQσ with rfl | hσQ
    · left; simp
    · right; exact le_min hσlam hσQ
  set c₀ : Finset (Fin k) → ℕ := fun ε => (y₀ + h ε % g ^ σ₀ + 0) / g ^ σ₀
  set d₀ : Finset (Fin k) → ℕ := fun ε =>
    (-((((N % g ^ σ₀ : ℕ) : ℤ) - (y₀ : ℤ) - ((h ε % g ^ σ₀ : ℕ) : ℤ) - 0) / (g : ℤ) ^ σ₀)).toNat
  have hc₀ : ∀ ε, c₀ ε ≤ 3 := fun ε =>
    carry_in_le_three hg hy₀ (Nat.mod_lt _ (pow_pos (by omega) _)) (by omega)
  have hd₀ : ∀ ε, d₀ ε ≤ 4 := fun ε => by
    simpa only [d₀, Nat.cast_zero] using
      borrow_in_le_four (d := 0) hg hy₀ (Nat.mod_lt _ (pow_pos (by omega) _)) (by omega)
        (Nat.mod_lt _ (pow_pos (by omega) _))
  set C_lo : ℤ := ∑ ε : Finset (Fin k), sgn k ε *
    ((sL g σ₀ ((y₀ + h ε % g ^ σ₀ + 0) % g ^ σ₀) : ℤ) -
      (if min lam Q = 0 then 0 else
        (sL g σ₀ (((((N % g ^ σ₀ : ℕ) : ℤ) - (y₀ : ℤ) - ((h ε % g ^ σ₀ : ℕ) : ℤ) - 0) %
          (g : ℤ) ^ σ₀).toNat) : ℤ)))
  have hM_sub : min lam Q - σ₀ = min (lam - σ₀) (Q - σ₀) := by omega
  have hpull : ‖(1 / ((g ^ (lam - σ₀) : ℕ) : ℂ)) *
      ∑ x ∈ Finset.range (g ^ (lam - σ₀)),
        ee (α * (cosetPhase g k lam (min lam Q) N h (fun _ => 0) (fun _ => 0) (y₀ + g ^ σ₀ * x) : ℝ))‖ =
      ‖(1 / ((g ^ (lam - σ₀) : ℕ) : ℂ)) *
        ∑ x ∈ Finset.range (g ^ (lam - σ₀)),
          ee (α * (cosetPhase g k (lam - σ₀) (min (lam - σ₀) (Q - σ₀)) (N / g ^ σ₀)
            (fun ε => h ε / g ^ σ₀) c₀ d₀ x : ℝ))‖ := by
    have hsum : ∑ x ∈ Finset.range (g ^ (lam - σ₀)),
        ee (α * (cosetPhase g k lam (min lam Q) N h (fun _ => 0) (fun _ => 0) (y₀ + g ^ σ₀ * x) : ℝ)) =
        ee (α * (C_lo : ℝ)) * ∑ x ∈ Finset.range (g ^ (lam - σ₀)),
          ee (α * (cosetPhase g k (lam - σ₀) (min (lam - σ₀) (Q - σ₀)) (N / g ^ σ₀)
            (fun ε => h ε / g ^ σ₀) c₀ d₀ x : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← ee_add]
      congr 1
      have hs := cosetPhase_split (N := N) (by omega : 2 ≤ g) hσlam hM_split h (fun _ => 0) (fun _ => 0) y₀ x hy₀
      rw [hs, hM_sub]; dsimp only [C_lo, c₀, d₀]; push_cast; ring
    rw [hsum, ← mul_assoc, mul_comm (1 / ((g ^ (lam - σ₀) : ℕ) : ℂ)), mul_assoc, norm_mul, norm_ee, one_mul]
  rw [hpull]
  exact coset_contraction_ind hg hk lam Q N α js σ₀ (fun ε => h ε / g ^ σ₀) c₀ d₀ hvalid hshifts hc₀ hd₀

end DigitSums.D9PairingWired

#print axioms DigitSums.D9PairingWired.avgTail_eq_matProd
#print axioms DigitSums.D9PairingWired.lem_bgr_3step_add_Hbot
#print axioms DigitSums.D9PairingWired.pairing_noN
#print axioms DigitSums.D9PairingWired.coset_contraction_ind
#print axioms DigitSums.D9PairingWired.lem_bgr_pairing_coset
