import Mathlib
import DigitSums.D8RowB2e

/-!
# D8 Row 3, continued (work package D8-B6): Lemma `pv-lem:wg115-WF`

Paper: `papers-staging/D8-central-without-note/central_without_the_note.tex` (md5 9f926721…),
Lemma `pv-lem:wg115-WF` (the Wiener norm at `α = 1/2`).

The borrows are handled through the *generalized borrow* `gb N β x i = [N mod 2^i < x mod 2^i + β]`
(the borrow into bit `i` of `N - x` with an entry borrow `β ∈ {0,1}` at bit `0`); `c_j(u) =
gb n 0 u j`. The key identity `gb_split` cuts it at any position. The function
`Xf N β β' a ℓ t = (-1)^{Σ_{1 ≤ i < ℓ} (gb N β t i + gb N β' ((t+a) mod 2^ℓ) i)}` covers `F` and all
its block pieces; `Xf_split` is the decomposition over the `8` joint states (borrow of `y`, borrow of
`y'`, carry) at a block boundary, the step of the paper's `2·64`-term sum.
-/

set_option autoImplicit false

namespace DigitSums.D8RowB2f

open Finset DigitSums.ClassicalIneq DigitSums.D8RowB2e

/-! ## Part 1: generalized borrows -/

/-- `gb N β x i = [N mod 2^i < x mod 2^i + β]`. -/
def gb (N β x i : ℕ) : ℕ := if N % 2 ^ i < x % 2 ^ i + β then 1 else 0

theorem gb_le_one (N β x i : ℕ) : gb N β x i ≤ 1 := by unfold gb; split_ifs <;> omega

theorem gb_congr {N β x y i : ℕ} (h : x % 2 ^ i = y % 2 ^ i) : gb N β x i = gb N β y i := by
  unfold gb; rw [h]

theorem mod_mod_pow {x i k : ℕ} (h : i ≤ k) : x % 2 ^ k % 2 ^ i = x % 2 ^ i :=
  Nat.mod_mod_of_dvd x (pow_dvd_pow 2 h)

/-- **The cut**: `gb N β x (B+i) = gb (N/2^B) (gb N β x B) (x/2^B) i` for `β ≤ 1`. -/
theorem gb_split (N β x B i : ℕ) (hβ : β ≤ 1) :
    gb N β x (B + i) = gb (N / 2 ^ B) (gb N β x B) (x / 2 ^ B) i := by
  have hP : 0 < 2 ^ B := by positivity
  have eN : N % 2 ^ (B + i) = N % 2 ^ B + 2 ^ B * (N / 2 ^ B % 2 ^ i) := by rw [pow_add, Nat.mod_mul]
  have eX : x % 2 ^ (B + i) = x % 2 ^ B + 2 ^ B * (x / 2 ^ B % 2 ^ i) := by rw [pow_add, Nat.mod_mul]
  have hNL : N % 2 ^ B < 2 ^ B := Nat.mod_lt _ hP
  have hXL : x % 2 ^ B < 2 ^ B := Nat.mod_lt _ hP
  unfold gb
  rw [eN, eX]
  set NL := N % 2 ^ B
  set XL := x % 2 ^ B
  set NH := N / 2 ^ B % 2 ^ i
  set XH := x / 2 ^ B % 2 ^ i
  set P := 2 ^ B
  by_cases hlo : NL < XL + β
  · rw [if_pos hlo]
    by_cases hh : NH ≤ XH
    · have := Nat.mul_le_mul_left P hh
      rw [if_pos (by omega), if_pos (by omega)]
    · have := Nat.mul_le_mul_left P (show XH + 1 ≤ NH by omega)
      rw [mul_add, mul_one] at this
      rw [if_neg (by omega), if_neg (by omega)]
  · rw [if_neg hlo]
    by_cases hh : NH < XH
    · have := Nat.mul_le_mul_left P (show NH + 1 ≤ XH by omega)
      rw [mul_add, mul_one] at this
      rw [if_pos (by omega), if_pos (by omega)]
    · have := Nat.mul_le_mul_left P (show XH ≤ NH by omega)
      rw [if_neg (by omega), if_neg (by omega)]

/-! ## Part 2: the functions `Xf` and the 8-state cut -/

/-- `Xf N β β' a ℓ t = (-1)^{Σ_{1 ≤ i < ℓ} (gb N β t i + gb N β' ((t+a) mod 2^ℓ) i)}`. -/
def Xf (N β β' a ℓ t : ℕ) : ℂ :=
  (-1) ^ (∑ i ∈ Ico 1 ℓ, (gb N β t i + gb N β' ((t + a) % 2 ^ ℓ) i))

/-- The block piece below a cut at `P`, for the joint state `σ = (γ, γ', κ)` at the cut. -/
def Lowf (N β β' a P : ℕ) (σ : ℕ × ℕ × ℕ) (x : ℕ) : ℂ :=
  (if gb N β x P = σ.1 then 1 else 0) * (if gb N β' ((x + a % 2 ^ P) % 2 ^ P) P = σ.2.1 then 1 else 0) *
    (if (x + a % 2 ^ P) / 2 ^ P = σ.2.2 then 1 else 0) *
    (-1) ^ (∑ i ∈ Ico 1 (P + 1), (gb N β x i + gb N β' ((x + a % 2 ^ P) % 2 ^ P) i))

/-- The joint states `{0,1}³`. -/
def S8 : Finset (ℕ × ℕ × ℕ) := range 2 ×ˢ (range 2 ×ˢ range 2)

theorem card_S8 : S8.card = 8 := by simp [S8]

theorem div_add_carry (t a P Q : ℕ) :
    (t + a) % 2 ^ (P + Q) / 2 ^ P = (t / 2 ^ P + (a / 2 ^ P + (t % 2 ^ P + a % 2 ^ P) / 2 ^ P)) % 2 ^ Q := by
  have hP : 0 < 2 ^ P := by positivity
  rw [pow_add, Nat.mod_mul_right_div_self]
  congr 1
  have ht := Nat.div_add_mod t (2 ^ P)
  have ha := Nat.div_add_mod a (2 ^ P)
  conv_lhs => rw [← ht, ← ha]
  rw [show 2 ^ P * (t / 2 ^ P) + t % 2 ^ P + (2 ^ P * (a / 2 ^ P) + a % 2 ^ P) =
    (t % 2 ^ P + a % 2 ^ P) + 2 ^ P * (t / 2 ^ P + a / 2 ^ P) by ring,
    Nat.add_mul_div_left _ _ hP]
  ring

/-- **The 8-state cut** (the step of the decomposition in the proof of Lemma `pv-lem:wg115-WF`):
for `1 ≤ Q`, `β, β' ≤ 1` and `t < 2^{P+Q}`,
`Xf N β β' a (P+Q) t = Σ_{σ ∈ {0,1}³} Lowf_σ(t mod 2^P) · Xf (N/2^P) γ γ' (⌊a/2^P⌋ + κ) Q ⌊t/2^P⌋`. -/
theorem Xf_split (N β β' a P Q t : ℕ) (hQ : 1 ≤ Q) (hβ : β ≤ 1) (hβ' : β' ≤ 1) :
    Xf N β β' a (P + Q) t = ∑ σ ∈ S8, Lowf N β β' a P σ (t % 2 ^ P) *
      Xf (N / 2 ^ P) σ.1 σ.2.1 (a / 2 ^ P + σ.2.2) Q (t / 2 ^ P) := by
  set tl := t % 2 ^ P with htl
  set tp := (t + a) % 2 ^ (P + Q) with htp
  set γ := gb N β tl P
  set γ' := gb N β' ((tl + a % 2 ^ P) % 2 ^ P) P
  set κ := (tl + a % 2 ^ P) / 2 ^ P
  have hP : 0 < 2 ^ P := by positivity
  have hκ : κ ≤ 1 := by
    have h1 : tl < 2 ^ P := Nat.mod_lt _ hP
    have h2 : a % 2 ^ P < 2 ^ P := Nat.mod_lt _ hP
    have : tl + a % 2 ^ P < 2 ^ P * 2 := by omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hP).2 (by omega))
  have hmem : (γ, γ', κ) ∈ S8 := by
    simp only [S8, mem_product, mem_range]
    exact ⟨Nat.lt_succ_of_le (gb_le_one _ _ _ _), Nat.lt_succ_of_le (gb_le_one _ _ _ _), by omega⟩
  rw [sum_eq_single_of_mem (γ, γ', κ) hmem]
  · -- the true state
    -- low facts
    have hlo1 : ∀ i, i ≤ P → gb N β t i = gb N β tl i := fun i hi =>
      gb_congr (by rw [htl, mod_mod_pow hi])
    have hlo2 : ∀ i, i ≤ P → gb N β' tp i = gb N β' ((tl + a % 2 ^ P) % 2 ^ P) i := by
      intro i hi
      apply gb_congr
      rw [htp, mod_mod_pow (by omega : i ≤ P + Q), mod_mod_pow hi, htl, Nat.add_mod,
        Nat.add_mod (t % 2 ^ P), mod_mod_pow hi, mod_mod_pow hi]
    have hγ : gb N β t P = γ := hlo1 P le_rfl
    have hγ' : gb N β' tp P = γ' := hlo2 P le_rfl
    have htpd : tp / 2 ^ P = (t / 2 ^ P + (a / 2 ^ P + κ)) % 2 ^ Q := by
      rw [htp, div_add_carry]
    have hhi1 : ∀ k, gb N β t (P + k) = gb (N / 2 ^ P) γ (t / 2 ^ P) k := by
      intro k; rw [gb_split N β t P k hβ, hγ]
    have hhi2 : ∀ k, k ≤ Q → gb N β' tp (P + k) =
        gb (N / 2 ^ P) γ' ((t / 2 ^ P + (a / 2 ^ P + κ)) % 2 ^ Q) k := by
      intro k hk
      rw [gb_split N β' tp P k hβ', hγ', htpd]
    unfold Xf Lowf
    rw [if_pos rfl, if_pos rfl, if_pos rfl, one_mul, one_mul, one_mul]
    rw [← pow_add]
    congr 1
    have hsplit : Ico 1 (P + Q) = Ico 1 (P + 1) ∪ Ico (P + 1) (P + Q) := by
      ext j; simp only [mem_Ico, mem_union]; omega
    rw [hsplit, sum_union (by rw [disjoint_left]; intro j h1 h2; simp only [mem_Ico] at h1 h2; omega)]
    congr 1
    · apply sum_congr rfl; intro i hi
      have hi' : i ≤ P := by simp only [mem_Ico] at hi; omega
      rw [hlo1 i hi', hlo2 i hi']
    · rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, show P + Q - (P + 1) = Q - 1 by omega]
      apply sum_congr rfl; intro k hk
      have hk' : k < Q - 1 := mem_range.1 hk
      rw [show P + 1 + k = P + (1 + k) by ring, hhi1, hhi2 (1 + k) (by omega)]
  · -- the other states vanish
    intro σ _ hne
    unfold Lowf
    by_cases h1 : γ = σ.1
    · by_cases h2 : γ' = σ.2.1
      · have h3 : κ ≠ σ.2.2 := by
          intro h3; apply hne; ext <;> simp [h1, h2, h3]
        rw [if_neg h3]; simp
      · rw [if_neg h2]; simp
    · rw [if_neg h1]; simp

/-! ## Part 3: helpers -/

/-- Lemma `pv-lem:wg115-B` applied to a finite sum of block products. -/
theorem twN_split {ι : Type*} (S : Finset ι) (A B : ℕ) (hA : 0 < A) (hB : 0 < B) (F : ℕ → ℂ)
    (g h : ι → ℕ → ℂ) (bg bh : ι → ℝ)
    (hF : ∀ y < A * B, F y = ∑ σ ∈ S, g σ (y % A) * h σ (y / A))
    (hg : ∀ σ ∈ S, TwN A (g σ) (bg σ)) (hh : ∀ σ ∈ S, TwN B (h σ) (bh σ)) :
    TwN (A * B) F (∑ σ ∈ S, bg σ * bh σ) := by
  intro θ hθ hθN
  rw [D8Analytic5.W_congr (A * B) (g := fun x => ∑ σ ∈ S, g σ (x % A) * h σ (x / A) * eC (-(θ * x)))
    (fun x hx => by rw [hF x hx, sum_mul])]
  refine (D8Analytic5.W_sum _ _ _).trans (sum_le_sum (fun σ hσ => ?_))
  exact twN_mul A B hA hB (g σ) (h σ) (bg σ) (bh σ) (hg σ hσ) (hh σ hσ) θ hθ hθN

theorem twN_congr {N : ℕ} {F G : ℕ → ℂ} {B : ℝ} (h : ∀ x < N, F x = G x) (hG : TwN N G B) :
    TwN N F B := by
  intro θ hθ hθN
  rw [D8Analytic5.W_congr N (g := fun x => G x * eC (-(θ * x))) (fun x hx => by rw [h x hx])]
  exact hG θ hθ hθN

theorem twN_zero (N : ℕ) : TwN N (fun _ => 0) 0 := by
  intro θ _ _
  have := D8Analytic5.W_smul N 0 (fun _ => (1 : ℂ))
  simp only [zero_mul, norm_zero] at this
  simpa using this.le

theorem twN_mono {N : ℕ} {F : ℕ → ℂ} {B B' : ℝ} (h : B ≤ B') (hF : TwN N F B) : TwN N F B' :=
  fun θ h1 h2 => (hF θ h1 h2).trans h

/-- The borrow chain is the generalized borrow: `cf N x 0 γ i = gb N γ x i` (`γ ≤ 1`). -/
theorem cf_eq_gb (N x γ : ℕ) (hγ : γ ≤ 1) : ∀ i, D8Coverage.cf N x 0 γ i = gb N γ x i
  | 0 => by simp only [D8Coverage.cf, gb, pow_zero, Nat.mod_one]; split_ifs <;> omega
  | i + 1 => by
    have ih := cf_eq_gb N x γ hγ i
    have hs := gb_split N γ x i 1 hγ
    simp only [D8Coverage.cf, zero_add]
    rw [ih, hs]
    have hb := gb_le_one N γ x i
    unfold DigitSums.bit
    set c := gb N γ x i
    unfold gb
    simp only [pow_one]
    have h1 : N / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have h2 : x / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
    split_ifs <;> omega

/-- `Φ_γ(x) = (-1)^{Σ_{i=1}^m gb N γ x i}` is `D8Analytic5.Phi N 0 γ (m+1)`. -/
theorem phi_eq (N γ m x : ℕ) (hγ : γ ≤ 1) :
    ((-1 : ℂ) ^ (∑ i ∈ Ico 1 (m + 1), gb N γ x i)) = D8Analytic5.Phi N 0 γ (m + 1) x := by
  unfold D8Analytic5.Phi
  rw [sum_congr rfl (fun i _ => cf_eq_gb N x γ hγ i)]
  push_cast; rfl

/-- Indicators of `[α, 2^m)` and `[0, α)` have Wiener norm `≤ m + 1` on `ℤ/2^m`. -/
theorem W_ge (m α : ℕ) (hα : α ≤ 2 ^ m) :
    D8Analytic5.W (2 ^ m) (fun x => if α ≤ x % 2 ^ m then 1 else 0) ≤ m + 1 := by
  have := D8Analytic5.W_interval m m α (2 ^ m - α) le_rfl (by omega)
  rw [D8Analytic5.W_congr _ (g := fun x => if α ≤ x % 2 ^ m ∧ x % 2 ^ m < α + (2 ^ m - α) then 1 else 0)
    (fun x _ => by
      have := Nat.mod_lt x (show 0 < 2 ^ m by positivity)
      by_cases h : α ≤ x % 2 ^ m
      · rw [if_pos h, if_pos ⟨h, by omega⟩]
      · rw [if_neg h, if_neg (fun h' => h h'.1)])]
  linarith

theorem W_lt (m α : ℕ) (hα : α ≤ 2 ^ m) :
    D8Analytic5.W (2 ^ m) (fun x => if x % 2 ^ m < α then 1 else 0) ≤ m + 1 := by
  have := D8Analytic5.W_interval m m 0 α le_rfl (by omega)
  rw [D8Analytic5.W_congr _ (g := fun x => if 0 ≤ x % 2 ^ m ∧ x % 2 ^ m < 0 + α then 1 else 0)
    (fun x _ => by
      by_cases h : x % 2 ^ m < α
      · rw [if_pos h, if_pos ⟨Nat.zero_le _, by omega⟩]
      · rw [if_neg h, if_neg (fun h' => h (by omega))])]
  linarith

theorem W_zero (N : ℕ) : D8Analytic5.W N (fun _ => 0) = 0 := by
  have := D8Analytic5.W_smul N 0 (fun _ => (1 : ℂ))
  simp only [zero_mul, norm_zero] at this
  exact this

/-- `[gb N β x m = γ]` has Wiener norm `≤ m + 1` on `ℤ/2^m`. -/
theorem W_gb_ind (N β m γ : ℕ) (hβ : β ≤ 1) :
    D8Analytic5.W (2 ^ m) (fun x => if gb N β x m = γ then 1 else 0) ≤ m + 1 := by
  have hN : N % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
  have hm : (0 : ℝ) ≤ m + 1 := by positivity
  rcases Nat.lt_or_ge γ 2 with hγ | hγ
  · interval_cases γ
    · refine le_trans (le_of_eq (D8Analytic5.W_congr _ (fun x _ => ?_))) (W_lt m (N % 2 ^ m + 1 - β) (by omega))
      unfold gb; by_cases h : N % 2 ^ m < x % 2 ^ m + β
      · rw [if_pos h, if_neg (by omega), if_neg (by omega)]
      · rw [if_neg h, if_pos rfl, if_pos (by omega)]
    · refine le_trans (le_of_eq (D8Analytic5.W_congr _ (fun x _ => ?_))) (W_ge m (N % 2 ^ m + 1 - β) (by omega))
      unfold gb; by_cases h : N % 2 ^ m < x % 2 ^ m + β
      · rw [if_pos h, if_pos rfl, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega), if_neg (by omega)]
  · rw [D8Analytic5.W_congr _ (g := fun _ => 0) (fun x _ => by
      have := gb_le_one N β x m; rw [if_neg (by omega)]), W_zero]
    exact hm

/-- `[(x + a)/2^m = κ]` (`a < 2^m`) has Wiener norm `≤ m + 1` on `ℤ/2^m`. -/
theorem W_carry_ind (m a κ : ℕ) (ha : a < 2 ^ m) :
    D8Analytic5.W (2 ^ m) (fun x => if (x + a) / 2 ^ m = κ then 1 else 0) ≤ m + 1 := by
  have hP : 0 < 2 ^ m := by positivity
  have hm : (0 : ℝ) ≤ m + 1 := by positivity
  have key : ∀ x < 2 ^ m, (x + a) / 2 ^ m = if 2 ^ m - a ≤ x % 2 ^ m then 1 else 0 := by
    intro x hx
    rw [Nat.mod_eq_of_lt hx]
    split_ifs with h
    · exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · exact Nat.div_eq_of_lt (by omega)
  rcases Nat.lt_or_ge κ 2 with hκ | hκ
  · interval_cases κ
    · refine le_trans (le_of_eq (D8Analytic5.W_congr _ (fun x hx => ?_))) (W_lt m (2 ^ m - a) (by omega))
      rw [key x hx]; by_cases h : 2 ^ m - a ≤ x % 2 ^ m
      · rw [if_pos h, if_neg (by omega), if_neg (by omega)]
      · rw [if_neg h, if_pos rfl, if_pos (by omega)]
    · refine le_trans (le_of_eq (D8Analytic5.W_congr _ (fun x hx => ?_))) (W_ge m (2 ^ m - a) (by omega))
      rw [key x hx]; by_cases h : 2 ^ m - a ≤ x % 2 ^ m
      · rw [if_pos h, if_pos rfl, if_pos h]
      · rw [if_neg h, if_neg (by omega), if_neg h]
  · rw [D8Analytic5.W_congr _ (g := fun _ => 0) (fun x hx => by
      rw [key x hx]; split_ifs <;> first | rfl | omega), W_zero]
    exact hm

/-! ## Part 4: the block bounds -/

/-- The Lemma-R bound `((m+1)²)^{T+1}` for the mid block, `T = Tr N 0 (m+1)`. -/
noncomputable def Rb (N m : ℕ) : ℝ := (((m + 1 : ℕ) : ℝ) ^ 2) ^ (D8Analytic5.Tr N 0 (m + 1) + 1)

theorem Rb_nonneg (N m : ℕ) : 0 ≤ Rb N m := by unfold Rb; positivity

/-- **The mid block** (`G_mid` of the proof of Lemma `pv-lem:wg115-WF`):
`‖Lowf_σ‖_{A(ℤ/2^m)} ≤ (m+1)³ · Rb²` — three interval indicators (one translated) and the two
borrow chains `Φ_γ(t)`, `Φ_{γ'}(t')` (Lemma R, `lemmaR_W`, and `W_translate`). -/
theorem W_Lowf_mid (N β β' a m : ℕ) (σ : ℕ × ℕ × ℕ) (hβ : β ≤ 1) (hβ' : β' ≤ 1) :
    D8Analytic5.W (2 ^ m) (Lowf N β β' a m σ) ≤ ((m : ℝ) + 1) ^ 3 * (Rb N m * Rb N m) := by
  have hN : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  set a' := a % 2 ^ m with ha'
  have ha'lt : a' < 2 ^ m := Nat.mod_lt _ (by positivity)
  set I1 : ℕ → ℂ := fun x => if gb N β x m = σ.1 then 1 else 0
  set g2 : ℕ → ℂ := fun y => if gb N β' y m = σ.2.1 then 1 else 0
  set I3 : ℕ → ℂ := fun x => if (x + a') / 2 ^ m = σ.2.2 then 1 else 0
  set P1 : ℕ → ℂ := D8Analytic5.Phi N 0 β (m + 1)
  set P2 : ℕ → ℂ := D8Analytic5.Phi N 0 β' (m + 1)
  have hform : ∀ x, Lowf N β β' a m σ x =
      ((I1 x * g2 ((x + a') % 2 ^ m)) * I3 x) * (P1 x * P2 ((x + a') % 2 ^ m)) := by
    intro x
    unfold Lowf
    rw [sum_add_distrib, pow_add, phi_eq N β m x hβ, phi_eq N β' m _ hβ']
  rw [show Lowf N β β' a m σ = fun x => ((I1 x * g2 ((x + a') % 2 ^ m)) * I3 x) *
      (P1 x * P2 ((x + a') % 2 ^ m)) from funext hform]
  have w1 : D8Analytic5.W (2 ^ m) I1 ≤ m + 1 := W_gb_ind N β m σ.1 hβ
  have w2 : D8Analytic5.W (2 ^ m) (fun x => g2 ((x + a') % 2 ^ m)) ≤ m + 1 := by
    rw [W_translate _ hN g2 a']; exact W_gb_ind N β' m σ.2.1 hβ'
  have w3 : D8Analytic5.W (2 ^ m) I3 ≤ m + 1 := W_carry_ind m a' σ.2.2 ha'lt
  have w4 : D8Analytic5.W (2 ^ m) P1 ≤ Rb N m := lemmaR_W N m β hβ
  have w5 : D8Analytic5.W (2 ^ m) (fun x => P2 ((x + a') % 2 ^ m)) ≤ Rb N m := by
    rw [W_translate _ hN P2 a']; exact lemmaR_W N m β' hβ'
  have n1 := D8Analytic5.W_nonneg (2 ^ m) I1
  have n2 := D8Analytic5.W_nonneg (2 ^ m) (fun x => g2 ((x + a') % 2 ^ m))
  have n3 := D8Analytic5.W_nonneg (2 ^ m) I3
  have n4 := D8Analytic5.W_nonneg (2 ^ m) P1
  have n5 := D8Analytic5.W_nonneg (2 ^ m) (fun x => P2 ((x + a') % 2 ^ m))
  have m12 := D8Analytic5.W_mul_le (2 ^ m) hN I1 (fun x => g2 ((x + a') % 2 ^ m))
  have m123 := D8Analytic5.W_mul_le (2 ^ m) hN (fun x => I1 x * g2 ((x + a') % 2 ^ m)) I3
  have m45 := D8Analytic5.W_mul_le (2 ^ m) hN P1 (fun x => P2 ((x + a') % 2 ^ m))
  have mall := D8Analytic5.W_mul_le (2 ^ m) hN (fun x => (I1 x * g2 ((x + a') % 2 ^ m)) * I3 x)
    (fun x => P1 x * P2 ((x + a') % 2 ^ m))
  have hR := Rb_nonneg N m
  have hm : (0 : ℝ) ≤ m + 1 := by positivity
  have a12 : D8Analytic5.W (2 ^ m) (fun x => I1 x * g2 ((x + a') % 2 ^ m)) ≤ (m + 1) * (m + 1) :=
    m12.trans (mul_le_mul w1 w2 n2 hm)
  have a123 : D8Analytic5.W (2 ^ m) (fun x => (I1 x * g2 ((x + a') % 2 ^ m)) * I3 x) ≤
      (m + 1) * (m + 1) * (m + 1) :=
    m123.trans (mul_le_mul a12 w3 n3 (by positivity))
  have a45 : D8Analytic5.W (2 ^ m) (fun x => P1 x * P2 ((x + a') % 2 ^ m)) ≤ Rb N m * Rb N m :=
    m45.trans (mul_le_mul w4 w5 n5 hR)
  refine mall.trans ((mul_le_mul a123 a45 (D8Analytic5.W_nonneg _ _) (by positivity)).trans ?_)
  ring_nf; exact le_rfl

theorem norm_neg_one_pow (k : ℕ) : ‖(-1 : ℂ) ^ k‖ = 1 := by
  rw [norm_pow, norm_neg, norm_one, one_pow]

theorem norm_ind_le (p : Prop) [Decidable p] : ‖(if p then (1 : ℂ) else 0)‖ ≤ 1 := by
  split_ifs <;> simp

theorem norm_Xf (N β β' a ℓ t : ℕ) : ‖Xf N β β' a ℓ t‖ ≤ 1 := by
  unfold Xf; rw [norm_neg_one_pow]

theorem norm_Lowf (N β β' a P : ℕ) (σ : ℕ × ℕ × ℕ) (x : ℕ) : ‖Lowf N β β' a P σ x‖ ≤ 1 := by
  unfold Lowf
  rw [norm_mul, norm_mul, norm_mul, norm_neg_one_pow, mul_one]
  have h1 := norm_ind_le (gb N β x P = σ.1)
  have h2 := norm_ind_le (gb N β' ((x + a % 2 ^ P) % 2 ^ P) P = σ.2.1)
  have h3 := norm_ind_le ((x + a % 2 ^ P) / 2 ^ P = σ.2.2)
  have := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
  have := mul_le_mul this h3 (norm_nonneg _) (by norm_num)
  linarith

theorem S8_le {σ : ℕ × ℕ × ℕ} (h : σ ∈ S8) : σ.1 ≤ 1 ∧ σ.2.1 ≤ 1 ∧ σ.2.2 ≤ 1 := by
  simp only [S8, mem_product, mem_range] at h; omega

theorem sum_S8_const (c : ℝ) : ∑ _σ ∈ S8, c = 8 * c := by
  rw [sum_const, card_S8]; simp

/-! ## Part 5: the three levels -/

/-- The over block: `⦀Xf … e⦀ ≤ 2^{e/2}`. -/
theorem tw_over (N β β' a e : ℕ) : TwN (2 ^ e) (Xf N β β' a e) (Real.sqrt (2 ^ e)) := by
  have := twN_sqrt (2 ^ e) Nat.one_le_two_pow (Xf N β β' a e) (fun x _ => norm_Xf _ _ _ _ _ _)
  simpa using this

/-- The mid level: cut `Xf … (m+e)` at `m`. -/
noncomputable def MidB (N m e : ℕ) : ℝ :=
  8 * ((3 + Real.log (2 ^ m : ℕ)) * (((m : ℝ) + 1) ^ 3 * (Rb N m * Rb N m)) * Real.sqrt (2 ^ e))

theorem MidB_nonneg (N m e : ℕ) : 0 ≤ MidB N m e := by
  unfold MidB
  have : 0 ≤ Real.log ((2 ^ m : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_two_pow)
  have := Rb_nonneg N m
  positivity

theorem tw_mid (N β β' a m e : ℕ) (he : 1 ≤ e) (hβ : β ≤ 1) (hβ' : β' ≤ 1) :
    TwN (2 ^ (m + e)) (Xf N β β' a (m + e)) (MidB N m e) := by
  have h := twN_split S8 (2 ^ m) (2 ^ e) (by positivity) (by positivity) (Xf N β β' a (m + e))
    (fun σ => Lowf N β β' a m σ) (fun σ => Xf (N / 2 ^ m) σ.1 σ.2.1 (a / 2 ^ m + σ.2.2) e)
    (fun _ => (3 + Real.log (2 ^ m : ℕ)) * (((m : ℝ) + 1) ^ 3 * (Rb N m * Rb N m)))
    (fun _ => Real.sqrt (2 ^ e))
    (fun y _ => Xf_split N β β' a m e y he hβ hβ')
    (fun σ _ => twN_mono (mul_le_mul_of_nonneg_left (W_Lowf_mid N β β' a m σ hβ hβ')
        (by have : 0 ≤ Real.log ((2 ^ m : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_two_pow)
            linarith))
      (twN_of_W (2 ^ m) Nat.one_le_two_pow _))
    (fun σ _ => tw_over _ _ _ _ e)
  rw [sum_S8_const, ← pow_add] at h
  unfold MidB; exact h

/-- The dip level: cut `Xf … (d+(m+e))` at `d`. -/
theorem tw_dip (N β β' a d m e : ℕ) (he : 1 ≤ e) (hβ : β ≤ 1) (hβ' : β' ≤ 1) :
    TwN (2 ^ (d + (m + e))) (Xf N β β' a (d + (m + e)))
      (8 * (Real.sqrt (2 ^ d) * MidB (N / 2 ^ d) m e)) := by
  have h := twN_split S8 (2 ^ d) (2 ^ (m + e)) (by positivity) (by positivity)
    (Xf N β β' a (d + (m + e)))
    (fun σ => Lowf N β β' a d σ) (fun σ => Xf (N / 2 ^ d) σ.1 σ.2.1 (a / 2 ^ d + σ.2.2) (m + e))
    (fun _ => Real.sqrt (2 ^ d)) (fun _ => MidB (N / 2 ^ d) m e)
    (fun y _ => Xf_split N β β' a d (m + e) y (by omega) hβ hβ')
    (fun σ _ => by
      have := twN_sqrt (2 ^ d) Nat.one_le_two_pow (Lowf N β β' a d σ)
        (fun x _ => norm_Lowf _ _ _ _ _ _ _)
      simpa using this)
    (fun σ hσ => tw_mid _ _ _ _ m e he (S8_le hσ).1 (S8_le hσ).2.1)
  rw [sum_S8_const, ← pow_add] at h
  exact h

/-! ## Part 6: the low block and `F` -/

theorem twN_sub {N : ℕ} {f g : ℕ → ℂ} {Bf Bg : ℝ} (hf : TwN N f Bf) (hg : TwN N g Bg) :
    TwN N (fun x => f x - g x) (Bf + Bg) := by
  intro θ hθ hθN
  have h := D8Analytic5.W_add N (fun x => f x * eC (-(θ * x))) (fun x => (-1 : ℂ) * (g x * eC (-(θ * x))))
  rw [D8Analytic5.W_smul, norm_neg, norm_one, one_mul] at h
  rw [D8Analytic5.W_congr N (g := fun x => f x * eC (-(θ * x)) + (-1 : ℂ) * (g x * eC (-(θ * x))))
    (fun x _ => by ring)]
  exact h.trans (add_le_add (hf θ hθ hθN) (hg θ hθ hθN))

/-- The bound for the low block at state `σ`. -/
noncomputable def lb (ν1 : ℕ) (σ : ℕ × ℕ × ℕ) : ℝ :=
  if σ.1 = σ.2.1 ∧ σ.2.2 = 0 then 2 * (3 + Real.log (2 ^ ν1 : ℕ)) else 0

theorem sum_lb (ν1 : ℕ) : ∑ σ ∈ S8, lb ν1 σ = 4 * (3 + Real.log (2 ^ ν1 : ℕ)) := by
  simp only [S8, sum_product, sum_range_succ, sum_range_zero, lb]
  norm_num
  ring

/-- **The low block** (`G_lo^β` of the proof of Lemma `pv-lem:wg115-WF`): with `2^{ν₁} | s`,
`⦀Lowf_σ⦀_{ℤ/2^{ν₁}} ≤ 2(3 + ν₁ ln 2)` if `σ = (β, β, 0)`, and `0` otherwise. -/
theorem tw_lo (n s ν1 : ℕ) (hs : s % 2 ^ ν1 = 0) (σ : ℕ × ℕ × ℕ) :
    TwN (2 ^ ν1) (Lowf n 0 0 s ν1 σ) (lb ν1 σ) := by
  have hN : 1 ≤ 2 ^ ν1 := Nat.one_le_two_pow
  have hlog : 0 ≤ Real.log ((2 ^ ν1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  set a := n % 2 ^ ν1
  have hred : ∀ x < 2 ^ ν1, Lowf n 0 0 s ν1 σ x =
      (if gb n 0 x ν1 = σ.1 then 1 else 0) * (if gb n 0 x ν1 = σ.2.1 then 1 else 0) *
        (if 0 = σ.2.2 then 1 else 0) := by
    intro x hx
    unfold Lowf
    rw [hs, add_zero, Nat.mod_eq_of_lt hx, Nat.div_eq_of_lt hx, sum_add_distrib, ← two_mul, pow_mul,
      neg_one_sq, one_pow, mul_one]
  have hgb : ∀ x < 2 ^ ν1, gb n 0 x ν1 = if x ≤ a then 0 else 1 := by
    intro x hx; unfold gb; rw [Nat.mod_eq_of_lt hx, add_zero]; split_ifs <;> omega
  unfold lb
  split_ifs with hσ
  · obtain ⟨h12, h3⟩ := hσ
    rcases Nat.lt_or_ge σ.1 2 with hγ | hγ
    · rcases Nat.lt_or_ge σ.1 1 with hγ0 | hγ1
      · -- `σ = (0,0,0)`: the indicator of `x ≤ a`
        apply twN_mono (show 3 + Real.log ((2 ^ ν1 : ℕ) : ℝ) ≤ 2 * (3 + Real.log ((2 ^ ν1 : ℕ) : ℝ)) by linarith)
        refine twN_congr (fun x hx => ?_) (twN_le_interval (2 ^ ν1) a hN)
        rw [hred x hx, hgb x hx, ← h12, ← h3]
        split_ifs <;> simp_all <;> omega
      · -- `σ = (1,1,0)`: `1 - [x ≤ a]`
        refine twN_mono (le_of_eq (by ring)) (twN_congr (fun x hx => ?_)
          (twN_sub (twN_one (2 ^ ν1) hN) (twN_le_interval (2 ^ ν1) a hN)))
        rw [hred x hx, hgb x hx, ← h12, ← h3]
        split_ifs <;> simp_all <;> omega
    · refine twN_mono (by positivity) (twN_congr (fun x hx => ?_) (twN_zero _))
      rw [hred x hx]
      have := gb_le_one n 0 x ν1
      rw [if_neg (by omega)]; simp
  · refine twN_congr (fun x hx => ?_) (twN_zero _)
    rw [hred x hx]
    simp only [not_and_or] at hσ
    rcases hσ with h | h
    · by_cases h1 : gb n 0 x ν1 = σ.1
      · rw [if_pos h1, if_neg (by rw [← h1] at h; omega)]; simp
      · rw [if_neg h1]; simp
    · rw [if_neg (Ne.symm h)]; simp

/-- The shift `s = (2^{ν₁} c) mod 2^{μ₂}` (as a natural number). -/
noncomputable def sF (ν1 μ2 : ℕ) (c : ℤ) : ℕ := ((2 ^ ν1 * c) % 2 ^ μ2).toNat

theorem sF_mod (ν1 μ2 : ℕ) (c : ℤ) (h : ν1 ≤ μ2) : sF ν1 μ2 c % 2 ^ ν1 = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  have hM : (2 : ℤ) ^ μ2 ≠ 0 := by positivity
  have hcast : ((sF ν1 μ2 c : ℕ) : ℤ) = (2 ^ ν1 * c) % 2 ^ μ2 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hM)
  have : (2 : ℤ) ^ ν1 ∣ ((sF ν1 μ2 c : ℕ) : ℤ) := by
    rw [hcast, Int.emod_def]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (pow_dvd_pow 2 h) _)
  exact_mod_cast this

/-- `F_{ν₁,μ₂,c} = Xf n 0 0 s μ₂` on `[0, 2^{μ₂})`. -/
theorem Fw_eq (n ν1 μ2 : ℕ) (c : ℤ) (y : ℕ) :
    D8RowB2b.Fw n ν1 μ2 c y = Xf n 0 0 (sF ν1 μ2 c) μ2 y := by
  have hM : (2 : ℤ) ^ μ2 ≠ 0 := by positivity
  have hy' : ((((y : ℤ) + 2 ^ ν1 * c) % 2 ^ μ2).toNat) = (y + sF ν1 μ2 c) % 2 ^ μ2 := by
    have hcast : ((sF ν1 μ2 c : ℕ) : ℤ) = (2 ^ ν1 * c) % 2 ^ μ2 :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hM)
    rw [← Int.add_emod_emod, ← hcast]
    have : ((y : ℤ) + ((sF ν1 μ2 c : ℕ) : ℤ)) % 2 ^ μ2 = (((y + sF ν1 μ2 c) % 2 ^ μ2 : ℕ) : ℤ) := by
      push_cast; rfl
    rw [this, Int.toNat_natCast]
  have hbor : ∀ j u, D8RowB2b.bor n j u = gb n 0 u j := by
    intro j u; unfold D8RowB2b.bor gb; rw [add_zero]
  unfold D8RowB2b.Fw D8RowB2b.Vl Xf
  rw [hy', ← pow_add, sum_congr rfl (fun j _ => hbor j _), sum_congr rfl (fun j _ => hbor j y),
    ← sum_add_distrib]
  congr 1; apply sum_congr rfl; intro j _; ring

/-! ## Part 7: Lemma `pv-lem:wg115-WF` -/

theorem bit_div (n k j : ℕ) : DigitSums.bit (n / 2 ^ k) j = DigitSums.bit n (k + j) := by
  unfold DigitSums.bit; rw [Nat.div_div_eq_div_mul, ← pow_add]

/-- The transitions read by the mid chain are counted by `T(n; mid)`. -/
theorem Tr_le_fT (n L k m : ℕ) (h : k + m + 1 ≤ L) :
    D8Analytic5.Tr (n / 2 ^ k) 0 (m + 1) ≤ D8RowB2b.fT n L k (k + m) := by
  unfold D8Analytic5.Tr D8RowB2b.fT D8Coverage.Tp
  refine card_le_card_of_injOn (fun j => k + j) ?_ ?_
  · intro j hj
    simp only [coe_filter, mem_Ico, Set.mem_setOf_eq] at hj
    simp only [coe_filter, mem_range, Set.mem_setOf_eq]
    rw [bit_div, bit_div, show k + (j + 1) = k + j + 1 by ring] at hj
    refine ⟨by omega, by push_cast; linarith, ?_, by omega, hj.2⟩
    push_cast
    have : (j : ℝ) + 1 ≤ m := by exact_mod_cast (show j + 1 ≤ m by omega)
    linarith
  · intro a _ b _ hab; simp only at hab; omega

/-- `√(2^k) = 2^{k/2}`. -/
theorem sqrt_two_pow (k : ℕ) : Real.sqrt ((2 : ℝ) ^ k) = (2 : ℝ) ^ ((k : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf

/-- **Lemma `pv-lem:wg115-WF` (the Wiener norm at `α = 1/2`)**, D8 Subsection `pv-sec-wg115`, as
printed (`D8RowB2d.LemmaWF`). The proof is the paper's: the `2·64`-term decomposition over the
joint states (`Xf_split`, applied at `ν₁`, `ν₁+d`, `ν₁+d+m`), the low block by Lemma E
(`tw_lo`), dip and over by `⦀G⦀ ≤ N^{1/2}` (`twN_sqrt`), the mid block by three interval
indicators and Lemma R (`W_Lowf_mid`, `lemmaR_W`, `W_translate`) and Lemma E
(`twN_of_W`), and Lemma B (`twN_mul`, through `twN_split`). -/
theorem lemmaWF : D8RowB2d.LemmaWF := by
  intro L n _ ν1 d m e hν1 _ he hL c
  set s := sF ν1 (ν1 + d + m + e) c
  have hs : s % 2 ^ ν1 = 0 := sF_mod ν1 _ c (by omega)
  have hμ : ν1 + d + m + e = ν1 + (d + (m + e)) := by ring
  have htw : TwN (2 ^ ν1 * 2 ^ (d + (m + e))) (D8RowB2b.Fw n ν1 (ν1 + d + m + e) c)
      (∑ σ ∈ S8, lb ν1 σ * (8 * (Real.sqrt (2 ^ d) * MidB (n / 2 ^ ν1 / 2 ^ d) m e))) := by
    refine twN_split S8 (2 ^ ν1) (2 ^ (d + (m + e))) (by positivity) (by positivity) _
      (fun σ => Lowf n 0 0 s ν1 σ)
      (fun σ => Xf (n / 2 ^ ν1) σ.1 σ.2.1 (s / 2 ^ ν1 + σ.2.2) (d + (m + e)))
      (fun σ => lb ν1 σ) (fun _ => 8 * (Real.sqrt (2 ^ d) * MidB (n / 2 ^ ν1 / 2 ^ d) m e))
      (fun y _ => ?_) (fun σ _ => tw_lo n s ν1 hs σ)
      (fun σ hσ => tw_dip _ _ _ _ d m e he (S8_le hσ).1 (S8_le hσ).2.1)
    rw [Fw_eq]
    have := Xf_split n 0 0 s ν1 (d + (m + e)) y (by omega) (by omega) (by omega)
    rw [← hμ] at this
    exact this
  rw [← sum_mul, sum_lb, ← pow_add, ← hμ] at htw
  have h0 := htw 0 le_rfl (by simp)
  simp only [zero_mul, neg_zero, eC_zero, mul_one] at h0
  unfold D8RowB2b.wien
  refine h0.trans ?_
  -- the numbers
  set R := 1 + D8RowB2b.fT n L (ν1 + d) (ν1 + d + m)
  have hTr := Tr_le_fT n L (ν1 + d) m (by omega)
  have hnd : n / 2 ^ ν1 / 2 ^ d = n / 2 ^ (ν1 + d) := by rw [Nat.div_div_eq_div_mul, ← pow_add]
  have hRb : Rb (n / 2 ^ ν1 / 2 ^ d) m ≤ 2 ^ (R - 1) * ((m : ℝ) + 2) ^ (2 * R) := by
    unfold Rb
    rw [hnd]
    have hbase : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
      nlinarith
    exact (pow_le_pow_right₀ hbase (by omega)).trans (lemmaR_le_paper m R)
  have hRb0 := Rb_nonneg (n / 2 ^ ν1 / 2 ^ d) m
  have hlog : ∀ k : ℕ, Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
    intro k; push_cast; rw [Real.log_pow]
  have hsq : Real.sqrt ((2 : ℝ) ^ d) * Real.sqrt ((2 : ℝ) ^ e) = (2 : ℝ) ^ (((d + e : ℕ) : ℝ) / 2) := by
    rw [sqrt_two_pow, sqrt_two_pow, ← Real.rpow_add (by norm_num)]; push_cast; ring_nf
  unfold MidB D8RowB2d.WFbound
  rw [hlog, hlog]
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hA : 0 ≤ 3 + (ν1 : ℝ) * Real.log 2 := by positivity
  have hB : 0 ≤ 3 + (m : ℝ) * Real.log 2 := by positivity
  have hm3 : ((m : ℝ) + 1) ^ 3 ≤ ((m : ℝ) + 2) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hQ2 : Rb (n / 2 ^ ν1 / 2 ^ d) m * Rb (n / 2 ^ ν1 / 2 ^ d) m ≤
      (2 ^ (R - 1) * ((m : ℝ) + 2) ^ (2 * R)) ^ 2 := by
    rw [sq]; exact mul_le_mul hRb hRb hRb0 (le_trans hRb0 hRb)
  have hS : 0 ≤ (2 : ℝ) ^ (((d + e : ℕ) : ℝ) / 2) := by positivity
  calc 4 * (3 + (ν1 : ℝ) * Real.log 2) * (8 * (Real.sqrt (2 ^ d) * (8 * ((3 + (m : ℝ) * Real.log 2) *
        (((m : ℝ) + 1) ^ 3 * (Rb (n / 2 ^ ν1 / 2 ^ d) m * Rb (n / 2 ^ ν1 / 2 ^ d) m)) * Real.sqrt (2 ^ e)))))
      = 256 * (3 + (ν1 : ℝ) * Real.log 2) * (Real.sqrt ((2 : ℝ) ^ d) * Real.sqrt ((2 : ℝ) ^ e)) *
          (3 + (m : ℝ) * Real.log 2) * ((m : ℝ) + 1) ^ 3 *
          (Rb (n / 2 ^ ν1 / 2 ^ d) m * Rb (n / 2 ^ ν1 / 2 ^ d) m) := by ring
    _ ≤ _ := by
        rw [hsq]
        gcongr


/-- **Remark `pviv-rem:compat`** holds (from `lemmaWF`). -/
theorem remCompat : D8RowB2b.RemCompat := D8RowB2d.remCompat_of_WF lemmaWF

open DigitSums.D8Coverage DigitSums.D8RowB2 DigitSums.D8RowB2b in
/-- **Theorem `pv-thm:wg115-B`, first conclusion, at `A = 1`, from Input V alone.** -/
theorem thmBsup_of_V (hV : InputV) : ThmBsup 1 := D8RowB2d.thmBsup_of_VWF hV lemmaWF

open DigitSums.D8Coverage DigitSums.D8RowB2 DigitSums.D8RowB2b in
/-- **Theorem `pvcc-thm:conjC-all-n` (b)** with Row 3 resting on Input V alone. -/
theorem conjC_every_large_n_V (κ C₄ : ℝ)
    (h1 : D8Coverage.ThmRpoly κ) (hW : D8Assembly.WSNearHalf 1) (hV : InputV)
    (h4 : MidBand (3 * 2 ^ 90 + 1) C₄) (h5 : Residual κ (3 * 2 ^ 90 + 1) C₄)
    (hZ : D8Interfaces.CorZ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NonExc n → ConjCBound n L :=
  D8RowB2c.conjC_every_large_n_VC κ C₄ h1 hW hV remCompat h4 h5 hZ
end DigitSums.D8RowB2f

#print axioms DigitSums.D8RowB2f.gb_split
#print axioms DigitSums.D8RowB2f.Xf_split
#print axioms DigitSums.D8RowB2f.W_Lowf_mid
#print axioms DigitSums.D8RowB2f.tw_lo
#print axioms DigitSums.D8RowB2f.Fw_eq
#print axioms DigitSums.D8RowB2f.lemmaWF

#print axioms DigitSums.D8RowB2f.remCompat
#print axioms DigitSums.D8RowB2f.thmBsup_of_V
#print axioms DigitSums.D8RowB2f.conjC_every_large_n_V
