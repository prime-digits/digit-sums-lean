import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs
import DigitSums.H4.HeathBrown4
import DigitSums.H4.ArithIdentities
import DigitSums.H4.BilinearCauchy
import DigitSums.H4.PrimeSide
import DigitSums.H4.GelfondOfPrimes
import DigitSums.H4.DivisorBound

open Finset

namespace H4

namespace PA

/-! ## Abstract setting: an arbitrary real phase `Φ` on `ℕ`. -/

/-- abstract single estimate -/
def SE (Φ : ℕ → ℝ) (u : ℝ) : Prop :=
  ∀ D : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (X : ℝ) ^ u →
    ∀ a a' : ℕ, X ≤ a → a' ≤ 2 * X → ∀ R : Polynomial ℝ, R.natDegree ≤ D →
      ‖∑ x ∈ Ico a a', Spec.e (Φ (k * x) + R.eval (x : ℝ))‖ ≤ C * (X : ℝ) ^ (1 - c)

/-- abstract pair estimate -/
def PE (Φ : ℕ → ℝ) (u : ℝ) : Prop :=
  ∀ D : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ∀ K : ℕ, (X : ℝ) ^ u ≤ K → K ≤ X →
    ∀ a a' : ℕ → ℕ → ℕ, (∀ k₁ k₂, X ≤ a k₁ k₂ ∧ a' k₁ k₂ ≤ 2 * X) →
    ∀ R : ℕ → ℕ → Polynomial ℝ, (∀ k₁ k₂, (R k₁ k₂).natDegree ≤ D) →
      ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
        ‖∑ x ∈ Ico (a k₁ k₂) (a' k₁ k₂),
          Spec.e (Φ (k₁ * x) - Φ (k₂ * x) + (R k₁ k₂).eval (x : ℝ))‖
        ≤ C * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c)

/-- abstract conclusion for a weight `W` and a degree bound `D` -/
def Goal (Φ : ℕ → ℝ) (W : ℕ → ℂ) (D : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : Polynomial ℝ, R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', W n * Spec.e (Φ n + R.eval (n : ℝ))‖ ≤ C * (N : ℝ) ^ (1 - c)

/-- Vaughan-type decomposition data for a weight `W` at scale `N`, parameter `θ`. -/
def DecAt (W : ℕ → ℂ) (N : ℕ) (θ ε Cε : ℝ) : Prop :=
  ∃ T₁ T₂ α β E : ℕ → ℂ,
    (∀ k, (T₁ k ≠ 0 ∨ T₂ k ≠ 0) → 1 ≤ k ∧ (k : ℝ) ≤ (N : ℝ) ^ (4 * θ)) ∧
    (∀ k, ‖T₁ k‖ ≤ (N : ℝ) ^ (8 * θ) ∧ ‖T₂ k‖ ≤ (N : ℝ) ^ (8 * θ)) ∧
    (∀ a : ℕ, (a : ℝ) ≤ (N : ℝ) ^ θ → α a = 0 ∧ β a = 0) ∧
    (∀ a : ℕ, a ≤ 4 * N → ‖α a‖ ≤ Cε * (N : ℝ) ^ ε ∧ ‖β a‖ ≤ Cε * (N : ℝ) ^ ε) ∧
    (∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N → ∑ n ∈ Ico a a', ‖E n‖ ≤ Cε * (N : ℝ) ^ (1 - θ / 2)) ∧
    (∀ n, N ≤ n → n < 2 * N →
      W n = ∑ p ∈ n.divisorsAntidiagonal, (T₁ p.1 + T₂ p.1 * (Real.log p.2 : ℂ))
        + ∑ p ∈ n.divisorsAntidiagonal, α p.1 * β p.2 + E n)

def HasDec (W : ℕ → ℂ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 100 → ∀ ε : ℝ, 0 < ε →
    ∃ Cε : ℝ, ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → DecAt W N θ ε Cε

lemma e_norm (t : ℝ) : ‖Spec.e t‖ = 1 := by
  unfold Spec.e
  have : (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this]; exact Complex.norm_exp_ofReal_mul_I _

lemma e_mul_conj (s t : ℝ) : Spec.e s * (starRingEnd ℂ) (Spec.e t) = Spec.e (s - t) := by
  unfold Spec.e
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

lemma rpow_mono_exp (N : ℕ) (hN : 1 ≤ N) {s t : ℝ} (h : s ≤ t) :
    (N : ℝ) ^ s ≤ (N : ℝ) ^ t :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) h

/-! ## Combinatorial rearrangements -/

/-- ceiling division -/
def cdiv (a k : ℕ) : ℕ := (a + k - 1) / k

lemma le_cdiv_iff {a k x : ℕ} (hk : 1 ≤ k) : cdiv a k ≤ x ↔ a ≤ k * x := by
  unfold cdiv
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  omega

lemma lt_cdiv_iff {a k x : ℕ} (hk : 1 ≤ k) : x < cdiv a k ↔ k * x < a := by
  rw [← not_le, le_cdiv_iff hk, not_le]

lemma cdiv_mono {a b k : ℕ} (h : a ≤ b) : cdiv a k ≤ cdiv b k :=
  Nat.div_le_div_right (by omega)

lemma cdiv_two_le (N k : ℕ) (hk : 1 ≤ k) : cdiv (2 * N) k ≤ 2 * cdiv N k := by
  rw [le_cdiv_iff hk]
  have h := (le_cdiv_iff (a := N) (x := cdiv N k) hk).1 le_rfl
  calc 2 * N ≤ 2 * (k * cdiv N k) := by omega
    _ = k * (2 * cdiv N k) := by ring

lemma cdiv_le_self (N k : ℕ) (hk : 1 ≤ k) : cdiv N k ≤ N := by
  rw [le_cdiv_iff hk]; nlinarith

lemma le_mul_cdiv (N k : ℕ) (hk : 1 ≤ k) : N ≤ k * cdiv N k :=
  (le_cdiv_iff hk).1 le_rfl

lemma inner_bij (G : ℕ → ℕ → ℂ) (a a' M k : ℕ) (ha : 1 ≤ a) (hM : a' ≤ M) :
    ∑ x ∈ range M, (if a ≤ k * x ∧ k * x < a' then G k x else 0)
      = ∑ n ∈ Ico a a', (if k ∣ n then G k (n / k) else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 : (range M).filter (fun x => a ≤ 0 * x ∧ 0 * x < a') = ∅ := by
      apply Finset.filter_false_of_mem; intro x _; simp only [zero_mul]; omega
    have h2 : (Ico a a').filter (fun n => 0 ∣ n) = ∅ := by
      apply Finset.filter_false_of_mem; intro n hn; rw [mem_Ico] at hn; rw [Nat.zero_dvd]; omega
    rw [h1, h2]; simp
  · apply Finset.sum_nbij' (fun x => k * x) (fun n => n / k)
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hx ⊢
      exact ⟨⟨hx.2.1, hx.2.2⟩, dvd_mul_right k x⟩
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hn ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hn
      rw [Nat.mul_div_cancel' h3]
      refine ⟨?_, h1, h2⟩
      calc n / k ≤ n := Nat.div_le_self _ _
        _ < M := by omega
    · intro x _; simp [Nat.mul_div_cancel_left x hk]
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hn
      exact Nat.mul_div_cancel' hn.2
    · intro x _; simp [Nat.mul_div_cancel_left x hk]

lemma rearr (G : ℕ → ℕ → ℂ) (a a' M : ℕ) (ha : 1 ≤ a) (hM : a' ≤ M) :
    ∑ n ∈ Ico a a', ∑ p ∈ n.divisorsAntidiagonal, G p.1 p.2
      = ∑ k ∈ range M, ∑ x ∈ range M, (if a ≤ k * x ∧ k * x < a' then G k x else 0) := by
  rw [Finset.sum_congr rfl fun k _ => inner_bij G a a' M k ha hM, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [mem_Ico] at hn
  rw [Nat.sum_divisorsAntidiagonal (fun i j => G i j), ← Finset.sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_range, Nat.mem_divisors]
  constructor
  · rintro ⟨h, _⟩
    exact ⟨lt_of_le_of_lt (Nat.le_of_dvd (by omega) h) (by omega), h⟩
  · rintro ⟨_, h⟩; exact ⟨h, by omega⟩

lemma inner_Ico (G : ℕ → ℕ → ℂ) (a a' M k : ℕ) (hk : 1 ≤ k) (hM : a' ≤ M) :
    ∑ x ∈ range M, (if a ≤ k * x ∧ k * x < a' then G k x else 0)
      = ∑ x ∈ Ico (cdiv a k) (cdiv a' k), G k x := by
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp only [mem_filter, mem_range, mem_Ico, le_cdiv_iff hk, lt_cdiv_iff hk]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro h; refine ⟨?_, h⟩; nlinarith [h.2]

lemma dyadic_sum (f : ℕ → ℂ) (L : ℕ) :
    ∑ k ∈ range (2 ^ L), f k = f 0 + ∑ i ∈ range L, ∑ k ∈ Ico (2 ^ i) (2 ^ (i + 1)), f k := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ L)),
      ih, Finset.sum_range_succ]
    ring

lemma eval_comp_mul (R : Polynomial ℝ) (k x : ℕ) :
    (R.comp (Polynomial.C (k : ℝ) * Polynomial.X)).eval (x : ℝ) = R.eval ((k * x : ℕ) : ℝ) := by
  simp [Polynomial.eval_comp]

lemma natDegree_comp_mul (R : Polynomial ℝ) (k : ℕ) :
    (R.comp (Polynomial.C (k : ℝ) * Polynomial.X)).natDegree ≤ R.natDegree := by
  refine (Polynomial.natDegree_comp_le).trans ?_
  have : (Polynomial.C (k : ℝ) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  calc R.natDegree * (Polynomial.C (k : ℝ) * Polynomial.X).natDegree ≤ R.natDegree * 1 :=
        Nat.mul_le_mul_left _ this
    _ = _ := by ring

/-! ## Weighted partial sums -/

lemma weighted_bound (ω : ℕ → ℝ) (hω : Monotone ω) (Ω : ℝ) (c : ℕ → ℂ) (s s' : ℕ) (B : ℝ)
    (hB0 : 0 ≤ B) (hΩ0 : 0 ≤ Ω) (hΩ : ∀ x, s ≤ x → x ≤ s' → |ω x| ≤ Ω)
    (hB : ∀ t, s ≤ t → t ≤ s' → ‖∑ n ∈ Ico s t, c n‖ ≤ B) :
    ‖∑ n ∈ Ico s s', (ω n : ℂ) * c n‖ ≤ 3 * Ω * B := by
  rcases le_or_gt s s' with hss | hss
  · have hw : ∀ n, s ≤ n → n < s' → (fun n => -ω n) (n + 1) ≤ (fun n => -ω n) n := by
      intro n _ _; simp only [neg_le_neg_iff]; exact hω (Nat.le_succ n)
    have := abel_bound (fun n => -ω n) c s s' B hw hB s' hss le_rfl
    have hΩs := hΩ s le_rfl hss
    have hΩs' := hΩ s' hss le_rfl
    have hS := hB s' hss le_rfl
    have e1 : ∑ n ∈ Ico s s', (ω n : ℂ) * c n
        = -(∑ n ∈ Ico s s', (((fun n => -ω n) n : ℝ) : ℂ) * c n
            - (((fun n => -ω n) s' : ℝ) : ℂ) * ∑ n ∈ Ico s s', c n)
          + ((ω s' : ℝ) : ℂ) * ∑ n ∈ Ico s s', c n := by
      simp only [Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]; ring
    rw [e1]
    have h2 : ‖((ω s' : ℝ) : ℂ) * ∑ n ∈ Ico s s', c n‖ ≤ Ω * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hΩs' hS (norm_nonneg _) hΩ0
    calc _ ≤ ‖∑ n ∈ Ico s s', (((fun n => -ω n) n : ℝ) : ℂ) * c n
            - (((fun n => -ω n) s' : ℝ) : ℂ) * ∑ n ∈ Ico s s', c n‖
          + ‖((ω s' : ℝ) : ℂ) * ∑ n ∈ Ico s s', c n‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_neg]
      _ ≤ B * (-ω s - -ω s') + Ω * B := add_le_add this h2
      _ ≤ 3 * Ω * B := by
          have h3 : -ω s - -ω s' ≤ 2 * Ω := by
            have := abs_le.1 hΩs; have := abs_le.1 hΩs'; linarith
          nlinarith
  · rw [Finset.Ico_eq_empty (by omega)]; simp; positivity

/-! ## Type I -/

/-- single-estimate data at one degree -/
def SEdata (Φ : ℕ → ℝ) (u₀ c₁ C₁ : ℝ) (X₁ D : ℕ) : Prop :=
  ∀ X : ℕ, X₁ ≤ X → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (X : ℝ) ^ u₀ →
    ∀ a a' : ℕ, X ≤ a → a' ≤ 2 * X → ∀ R : Polynomial ℝ, R.natDegree ≤ D →
      ‖∑ x ∈ Ico a a', Spec.e (Φ (k * x) + R.eval (x : ℝ))‖ ≤ C₁ * (X : ℝ) ^ (1 - c₁)

lemma typeI_k (Φ : ℕ → ℝ) (u₀ c₁ C₁ : ℝ) (X₁ D : ℕ) (H1 : SEdata Φ u₀ c₁ C₁ X₁ D)
    (hC₁ : 0 ≤ C₁) (ω : ℕ → ℝ) (hω : Monotone ω) (Ω : ℝ) (hΩ0 : 0 ≤ Ω)
    (N k a a' : ℕ) (hΩ : ∀ x, x ≤ 2 * N → |ω x| ≤ Ω)
    (hk : 1 ≤ k) (ha : N ≤ a) (ha' : a' ≤ 2 * N) (hX : X₁ ≤ cdiv N k)
    (hku : (k : ℝ) ≤ ((cdiv N k : ℕ) : ℝ) ^ u₀) (R : Polynomial ℝ) (hR : R.natDegree ≤ D) :
    ‖∑ x ∈ Ico (cdiv a k) (cdiv a' k), (ω x : ℂ) * Spec.e (Φ (k * x) + R.eval ((k * x : ℕ) : ℝ))‖
      ≤ 3 * Ω * (C₁ * ((cdiv N k : ℕ) : ℝ) ^ (1 - c₁)) := by
  set X := cdiv N k
  have hXa : X ≤ cdiv a k := cdiv_mono ha
  have hXa' : cdiv a' k ≤ 2 * X := (cdiv_mono ha').trans (cdiv_two_le N k hk)
  apply weighted_bound ω hω Ω _ _ _ _ (by positivity) hΩ0
  · intro x _ hx
    apply hΩ
    have := (lt_cdiv_iff (a := a') (x := x - 1) hk)
    have h2 : x ≤ cdiv a' k := hx
    have h3 : cdiv a' k ≤ a' := cdiv_le_self a' k hk
    omega
  · intro t ht1 ht2
    have := H1 X hX k hk hku (cdiv a k) t hXa (ht2.trans hXa')
      (R.comp (Polynomial.C (k : ℝ) * Polynomial.X)) ((natDegree_comp_mul R k).trans hR)
    simpa [eval_comp_mul] using this

lemma sum_dA_mul (T : ℕ → ℂ) (ω : ℕ → ℂ) (h : ℕ → ℂ) (a a' : ℕ) :
    ∑ n ∈ Ico a a', (∑ p ∈ n.divisorsAntidiagonal, T p.1 * ω p.2) * h n
      = ∑ n ∈ Ico a a', ∑ p ∈ n.divisorsAntidiagonal, T p.1 * ω p.2 * h (p.1 * p.2) := by
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [(Nat.mem_divisorsAntidiagonal.1 hp).1]

lemma typeI (Φ : ℕ → ℝ) (u₀ c₁ C₁ : ℝ) (X₁ D : ℕ) (H1 : SEdata Φ u₀ c₁ C₁ X₁ D)
    (hC₁ : 0 ≤ C₁) (hc₁ : c₁ ≤ 1)
    (ω : ℕ → ℝ) (hω : Monotone ω) (Ω : ℝ) (hΩ0 : 0 ≤ Ω)
    (T : ℕ → ℂ) (K₀ : ℕ) (τ₀ : ℝ) (hT : ∀ k, T k ≠ 0 → 1 ≤ k ∧ k ≤ K₀) (hTb : ∀ k, ‖T k‖ ≤ τ₀)
    (N a a' : ℕ) (hN : 1 ≤ N) (hΩ : ∀ x, x ≤ 2 * N → |ω x| ≤ Ω) (ha : N ≤ a) (ha' : a' ≤ 2 * N)
    (hX : ∀ k, 1 ≤ k → k ≤ K₀ → X₁ ≤ cdiv N k ∧ (k : ℝ) ≤ ((cdiv N k : ℕ) : ℝ) ^ u₀)
    (R : Polynomial ℝ) (hR : R.natDegree ≤ D) :
    ‖∑ n ∈ Ico a a', (∑ p ∈ n.divisorsAntidiagonal, T p.1 * (ω p.2 : ℂ))
        * Spec.e (Φ n + R.eval (n : ℝ))‖
      ≤ K₀ * (τ₀ * (3 * Ω * (C₁ * (N : ℝ) ^ (1 - c₁)))) := by
  have hτ0 : 0 ≤ τ₀ := le_trans (norm_nonneg _) (hTb 0)
  set B : ℝ := τ₀ * (3 * Ω * (C₁ * (N : ℝ) ^ (1 - c₁))) with hBdef
  have hB0 : 0 ≤ B := by positivity
  rw [sum_dA_mul T (fun x => (ω x : ℂ)) (fun n => Spec.e (Φ n + R.eval (n : ℝ))) a a']
  rw [rearr (fun k x => T k * (ω x : ℂ) * Spec.e (Φ (k * x) + R.eval ((k * x : ℕ) : ℝ)))
    a a' a' (by omega) le_rfl]
  have hk : ∀ k ∈ range a', ‖∑ x ∈ range a', (if a ≤ k * x ∧ k * x < a' then
      T k * (ω x : ℂ) * Spec.e (Φ (k * x) + R.eval ((k * x : ℕ) : ℝ)) else 0)‖
      ≤ if 1 ≤ k ∧ k ≤ K₀ then B else 0 := by
    intro k _
    by_cases hTk : T k = 0
    · have : ∀ x ∈ range a', (if a ≤ k * x ∧ k * x < a' then
          T k * (ω x : ℂ) * Spec.e (Φ (k * x) + R.eval ((k * x : ℕ) : ℝ)) else 0) = 0 := by
        intro x _; simp [hTk]
      rw [Finset.sum_congr rfl this]; simp only [sum_const_zero, norm_zero]
      split_ifs <;> simp [hB0]
    · obtain ⟨hk1, hkK⟩ := hT k hTk
      rw [if_pos ⟨hk1, hkK⟩]
      rw [inner_Ico (fun k x => T k * (ω x : ℂ) * Spec.e (Φ (k * x) + R.eval ((k * x : ℕ) : ℝ)))
        a a' a' k hk1 le_rfl]
      simp only [mul_assoc]
      rw [← Finset.mul_sum, norm_mul]
      obtain ⟨hX1, hXu⟩ := hX k hk1 hkK
      have h1 := typeI_k Φ u₀ c₁ C₁ X₁ D H1 hC₁ ω hω Ω hΩ0 N k a a' hΩ hk1 ha ha' hX1 hXu R hR
      have h2 : ((cdiv N k : ℕ) : ℝ) ^ (1 - c₁) ≤ (N : ℝ) ^ (1 - c₁) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast cdiv_le_self N k hk1) (by linarith)
      have h3 : 3 * Ω * (C₁ * ((cdiv N k : ℕ) : ℝ) ^ (1 - c₁)) ≤ 3 * Ω * (C₁ * (N : ℝ) ^ (1 - c₁)) := by
        gcongr
      calc ‖T k‖ * ‖∑ x ∈ Ico (cdiv a k) (cdiv a' k),
            (ω x : ℂ) * Spec.e (Φ (k * x) + R.eval ((k * x : ℕ) : ℝ))‖
          ≤ τ₀ * (3 * Ω * (C₁ * (N : ℝ) ^ (1 - c₁))) :=
            mul_le_mul (hTb k) (h1.trans h3) (norm_nonneg _) hτ0
        _ = B := rfl
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hk).trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((range a').filter (fun k => 1 ≤ k ∧ k ≤ K₀)).card ≤ K₀ := by
    calc _ ≤ (Icc 1 K₀).card := by
          apply Finset.card_le_card
          intro k hk; simp only [mem_filter] at hk; simp only [mem_Icc]; exact hk.2
      _ = K₀ := by simp
  have : (((range a').filter (fun k => 1 ≤ k ∧ k ≤ K₀)).card : ℝ) ≤ K₀ := by exact_mod_cast hcard
  exact mul_le_mul_of_nonneg_right this hB0

/-! ## Type II box -/

/-- pair-estimate data at one degree -/
def PEdata (Φ : ℕ → ℝ) (u c₂ C₂ : ℝ) (X₂ D : ℕ) : Prop :=
  ∀ X : ℕ, X₂ ≤ X → ∀ K : ℕ, (X : ℝ) ^ u ≤ K → K ≤ X →
    ∀ a a' : ℕ → ℕ → ℕ, (∀ k₁ k₂, X ≤ a k₁ k₂ ∧ a' k₁ k₂ ≤ 2 * X) →
    ∀ R : ℕ → ℕ → Polynomial ℝ, (∀ k₁ k₂, (R k₁ k₂).natDegree ≤ D) →
      ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
        ‖∑ x ∈ Ico (a k₁ k₂) (a' k₁ k₂),
          Spec.e (Φ (k₁ * x) - Φ (k₂ * x) + (R k₁ k₂).eval (x : ℝ))‖
        ≤ C₂ * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂)

/-- the bilinear box sum -/
noncomputable def boxSum (Φ : ℕ → ℝ) (R : Polynomial ℝ) (α β : ℕ → ℂ) (a a' K X : ℕ) : ℂ :=
  ∑ k ∈ Ico K (2 * K), ∑ x ∈ Ico X (2 * X), α k * β x *
    (if a ≤ k * x ∧ k * x < a' then Spec.e (Φ (k * x) + R.eval ((k * x : ℕ) : ℝ)) else 0)

lemma boxSum_comm (Φ : ℕ → ℝ) (R : Polynomial ℝ) (α β : ℕ → ℂ) (a a' K X : ℕ) :
    boxSum Φ R α β a a' K X = boxSum Φ R β α a a' X K := by
  unfold boxSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm k x]; ring

lemma box_core (Φ : ℕ → ℝ) (u c₂ C₂ : ℝ) (X₂ D : ℕ) (H2 : PEdata Φ u c₂ C₂ X₂ D)
    (K X : ℕ) (hK1 : 1 ≤ K) (hX : X₂ ≤ X) (hKu : (X : ℝ) ^ u ≤ K) (hKX : K ≤ X)
    (α β : ℕ → ℂ) (A B : ℝ) (hA : 0 ≤ A) (hα : ∀ k ∈ Ico K (2 * K), ‖α k‖ ≤ A)
    (hβ : ∀ x ∈ Ico X (2 * X), ‖β x‖ ≤ B)
    (a a' : ℕ) (R : Polynomial ℝ) (hR : R.natDegree ≤ D) :
    ‖boxSum Φ R α β a a' K X‖ ^ 2
      ≤ (X * B ^ 2) * (A ^ 2 * (C₂ * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂))) := by
  unfold boxSum
  set F : ℕ → ℕ → ℂ := fun k x =>
    if a ≤ k * x ∧ k * x < a' then Spec.e (Φ (k * x) + R.eval ((k * x : ℕ) : ℝ)) else 0 with hF
  have hc := bilinear_cauchy (Ico K (2 * K)) (Ico X (2 * X)) α β F
  refine hc.trans ?_
  have hβs : ∑ x ∈ Ico X (2 * X), ‖β x‖ ^ 2 ≤ X * B ^ 2 := by
    calc _ ≤ ∑ x ∈ Ico X (2 * X), B ^ 2 := by
          apply Finset.sum_le_sum; intro x hx
          have := hβ x hx
          exact pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = X * B ^ 2 := by simp; left; omega
  set lo : ℕ → ℕ → ℕ := fun k₁ k₂ => max X (max (cdiv a k₁) (cdiv a k₂))
  set hi : ℕ → ℕ → ℕ := fun k₁ k₂ => min (2 * X) (min (cdiv a' k₁) (cdiv a' k₂))
  set R' : ℕ → ℕ → Polynomial ℝ := fun k₁ k₂ =>
    R.comp (Polynomial.C (k₁ : ℝ) * Polynomial.X) - R.comp (Polynomial.C (k₂ : ℝ) * Polynomial.X)
  have hpair : ∀ k₁ ∈ Ico K (2 * K), ∀ k₂ ∈ Ico K (2 * K),
      ∑ x ∈ Ico X (2 * X), F k₁ x * (starRingEnd ℂ) (F k₂ x)
        = ∑ x ∈ Ico (lo k₁ k₂) (hi k₁ k₂),
            Spec.e (Φ (k₁ * x) - Φ (k₂ * x) + (R' k₁ k₂).eval (x : ℝ)) := by
    intro k₁ hk₁ k₂ hk₂
    have h1 : 1 ≤ k₁ := by simp at hk₁; omega
    have h2 : 1 ≤ k₂ := by simp at hk₂; omega
    have e1 : ∀ x, F k₁ x * (starRingEnd ℂ) (F k₂ x)
        = if (a ≤ k₁ * x ∧ k₁ * x < a') ∧ (a ≤ k₂ * x ∧ k₂ * x < a') then
            Spec.e (Φ (k₁ * x) - Φ (k₂ * x) + (R' k₁ k₂).eval (x : ℝ)) else 0 := by
      intro x
      simp only [hF]
      by_cases g1 : a ≤ k₁ * x ∧ k₁ * x < a'
      · by_cases g2 : a ≤ k₂ * x ∧ k₂ * x < a'
        · rw [if_pos g1, if_pos g2, if_pos ⟨g1, g2⟩, e_mul_conj]
          congr 1
          simp only [R', Polynomial.eval_sub, eval_comp_mul]; ring
        · rw [if_pos g1, if_neg g2, if_neg (fun h => g2 h.2)]; simp
      · have g3 : ¬((a ≤ k₁ * x ∧ k₁ * x < a') ∧ (a ≤ k₂ * x ∧ k₂ * x < a')) := fun h => g1 h.1
        rw [if_neg g3, if_neg g1]; simp
    rw [Finset.sum_congr rfl fun x _ => e1 x, ← Finset.sum_filter]
    congr 1
    ext x
    simp only [mem_filter, mem_Ico, lo, hi, max_le_iff, lt_min_iff, le_cdiv_iff h1,
      le_cdiv_iff h2, lt_cdiv_iff h1, lt_cdiv_iff h2]
    tauto
  have hsum : ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
      ‖α k₁‖ * ‖α k₂‖ * ‖∑ x ∈ Ico X (2 * X), F k₁ x * (starRingEnd ℂ) (F k₂ x)‖
      ≤ A ^ 2 * ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
        ‖∑ x ∈ Ico (lo k₁ k₂) (hi k₁ k₂),
            Spec.e (Φ (k₁ * x) - Φ (k₂ * x) + (R' k₁ k₂).eval (x : ℝ))‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k₁ hk₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k₂ hk₂ => ?_
    rw [hpair k₁ hk₁ k₂ hk₂, sq]
    gcongr
    · exact hα k₁ hk₁
    · exact hα k₂ hk₂
  have hP := H2 X hX K hKu hKX lo hi (fun k₁ k₂ => ⟨le_max_left _ _, min_le_left _ _⟩) R'
    (fun k₁ k₂ => (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((natDegree_comp_mul R k₁).trans hR) ((natDegree_comp_mul R k₂).trans hR)))
  have hX0 : (0 : ℝ) ≤ X * B ^ 2 := by positivity
  calc (∑ x ∈ Ico X (2 * X), ‖β x‖ ^ 2) * ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
        ‖α k₁‖ * ‖α k₂‖ * ‖∑ x ∈ Ico X (2 * X), F k₁ x * (starRingEnd ℂ) (F k₂ x)‖
      ≤ (X * B ^ 2) * (A ^ 2 * ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
        ‖∑ x ∈ Ico (lo k₁ k₂) (hi k₁ k₂),
            Spec.e (Φ (k₁ * x) - Φ (k₂ * x) + (R' k₁ k₂).eval (x : ℝ))‖) := by
        apply mul_le_mul hβs hsum (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          by positivity) hX0
    _ ≤ (X * B ^ 2) * (A ^ 2 * (C₂ * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂))) := by
        gcongr

/-! ## Real-number helpers -/

lemma eventually_rpow_ge (p : ℝ) (hp : 0 < p) (Y : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Y ≤ (N : ℝ) ^ p := by
  refine ⟨⌈(max Y 0) ^ p⁻¹⌉₊, fun N hN => ?_⟩
  have h1 : (max Y 0) ^ p⁻¹ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have h2 : ((max Y 0) ^ p⁻¹) ^ p ≤ (N : ℝ) ^ p :=
    Real.rpow_le_rpow (by positivity) h1 hp.le
  rw [Real.rpow_inv_rpow (le_max_right _ _) hp.ne'] at h2
  exact (le_max_left _ _).trans h2

lemma four_pow_le (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) : (4 : ℝ) ^ (c / 2) ≤ 2 := by
  have : (4 : ℝ) ^ (c / 2) = 2 ^ c := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num, ← Real.rpow_mul (by norm_num)]
    ring_nf
  rw [this]
  calc (2 : ℝ) ^ c ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1
    _ = 2 := by simp

/-- `X^{c} ≥ N^{c/2}/2` when `N ≤ 4 X^2`. -/
lemma rpow_half_le (N X : ℕ) (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (h : (N : ℝ) ≤ 4 * (X : ℝ) ^ 2) :
    (N : ℝ) ^ (c / 2) ≤ 2 * (X : ℝ) ^ c := by
  have hX0 : (0 : ℝ) ≤ X := by positivity
  calc (N : ℝ) ^ (c / 2) ≤ (4 * (X : ℝ) ^ 2) ^ (c / 2) :=
        Real.rpow_le_rpow (by positivity) h (by linarith)
    _ = (4 : ℝ) ^ (c / 2) * (X : ℝ) ^ c := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX0]
        congr 1; push_cast; ring
    _ ≤ 2 * (X : ℝ) ^ c := by gcongr; exact four_pow_le c hc hc1

/-- the box count -/
lemma log_count (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ CL : ℝ, 0 ≤ CL ∧ ∀ N : ℕ, 1 ≤ N →
      (((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 ≤ CL * (N : ℝ) ^ (2 * δ) := by
  refine ⟨(1 + 4 / δ) ^ 2, by positivity, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2N : (0 : ℝ) < 2 * N := by linarith
  have hlog : (Nat.log 2 (2 * N) : ℝ) ≤ 2 * Real.log (2 * N) := by
    have h1 : (Nat.log 2 (2 * N) : ℝ) ≤ Real.logb 2 ((2 * N : ℕ) : ℝ) := by
      simpa using Real.natLog_le_logb (2 * N) 2
    have h2 : Real.logb 2 ((2 * N : ℕ) : ℝ) = Real.log (2 * N) / Real.log 2 := by
      rw [Real.logb]; push_cast; ring
    have hl2 : (1/2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hM0 : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
    have : Real.log (2 * N) / Real.log 2 ≤ 2 * Real.log (2 * N) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hl := Real.log_le_rpow_div h2N.le hδ
  have hpow : (2 * (N : ℝ)) ^ δ ≤ 2 * (N : ℝ) ^ δ := by
    rw [Real.mul_rpow (by norm_num) (by linarith)]
    have : (2 : ℝ) ^ δ ≤ 2 := by
      calc (2 : ℝ) ^ δ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
        _ = 2 := by simp
    gcongr
  have hNδ : 1 ≤ (N : ℝ) ^ δ := Real.one_le_rpow hN1 hδ.le
  have hL : ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ≤ (1 + 4 / δ) * (N : ℝ) ^ δ := by
    push_cast
    have h3 : Real.log (2 * N) ≤ 2 * (N : ℝ) ^ δ / δ := by
      calc Real.log (2 * N) ≤ (2 * (N : ℝ)) ^ δ / δ := hl
        _ ≤ 2 * (N : ℝ) ^ δ / δ := by gcongr
    have h4 : 4 / δ * (N : ℝ) ^ δ = 2 * (2 * (N : ℝ) ^ δ / δ) := by ring
    nlinarith
  calc (((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 ≤ ((1 + 4 / δ) * (N : ℝ) ^ δ) ^ 2 := by
        gcongr
    _ = (1 + 4 / δ) ^ 2 * (N : ℝ) ^ (2 * δ) := by
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ δ), ← Real.rpow_mul (by positivity)]
        push_cast; ring_nf

/-! ## Type II: all boxes -/

lemma box_main (Φ : ℕ → ℝ) (u c₂ C₂ : ℝ) (X₂ D : ℕ) (H2 : PEdata Φ u c₂ C₂ X₂ D)
    (hC₂ : 0 ≤ C₂) (hc₂0 : 0 < c₂) (hc₂ : c₂ ≤ 1)
    (N K X : ℕ) (hK1 : 1 ≤ K) (hKX : K ≤ X) (hX₂ : X₂ ≤ X) (hKu : (X : ℝ) ^ u ≤ K)
    (hprod1 : K * X < 2 * N) (hprod2 : N < 4 * (K * X))
    (α β : ℕ → ℂ) (A : ℝ) (hA : 0 ≤ A) (hα : ∀ k ∈ Ico K (2 * K), ‖α k‖ ≤ A)
    (hβ : ∀ x ∈ Ico X (2 * X), ‖β x‖ ≤ A)
    (a a' : ℕ) (R : Polynomial ℝ) (hR : R.natDegree ≤ D) :
    ‖boxSum Φ R α β a a' K X‖ ≤ 4 * A ^ 2 * Real.sqrt C₂ * (N : ℝ) ^ (1 - c₂ / 4) := by
  have hc := box_core Φ u c₂ C₂ X₂ D H2 K X hK1 hX₂ hKu hKX α β A A hA hα hβ a a' R hR
  have hX1 : 1 ≤ X := le_trans hK1 hKX
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hN1 : 1 ≤ N := by
    by_contra h; push_neg at h; interval_cases N; omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hKXr : (K : ℝ) * X ≤ 2 * N := by exact_mod_cast hprod1.le
  have hN4 : (N : ℝ) ≤ 4 * (X : ℝ) ^ 2 := by
    have : (N : ℝ) ≤ 4 * ((K : ℝ) * X) := by exact_mod_cast hprod2.le
    have h2 : (K : ℝ) * X ≤ (X : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hKX) (by positivity)
    linarith
  have hXc := rpow_half_le N X c₂ hc₂0.le hc₂ hN4
  have hXc0 : 0 < (X : ℝ) ^ c₂ := by positivity
  have hNc0 : 0 < (N : ℝ) ^ (c₂ / 2) := by positivity
  -- X * K^2 * X^(1-c₂) * X^c₂ = (K X)^2
  have hsplit : (X : ℝ) ^ (1 - c₂) * (X : ℝ) ^ c₂ = X := by
    rw [← Real.rpow_add (by linarith)]; simp
  have hP : (X : ℝ) * ((K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂)) ≤ 8 * (N : ℝ) ^ 2 / (N : ℝ) ^ (c₂ / 2) := by
    rw [le_div_iff₀ hNc0]
    have e : (X : ℝ) * ((K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂)) * (X : ℝ) ^ c₂ = ((K : ℝ) * X) ^ 2 := by
      calc (X : ℝ) * ((K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂)) * (X : ℝ) ^ c₂
          = (X : ℝ) * (K : ℝ) ^ 2 * ((X : ℝ) ^ (1 - c₂) * (X : ℝ) ^ c₂) := by ring
        _ = ((K : ℝ) * X) ^ 2 := by rw [hsplit]; ring
    have hP0 : 0 ≤ (X : ℝ) * ((K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂)) := by positivity
    calc (X : ℝ) * ((K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂)) * (N : ℝ) ^ (c₂ / 2)
        ≤ (X : ℝ) * ((K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂)) * (2 * (X : ℝ) ^ c₂) :=
          mul_le_mul_of_nonneg_left hXc hP0
      _ = 2 * ((K : ℝ) * X) ^ 2 := by rw [← e]; ring
      _ ≤ 2 * (2 * N) ^ 2 := by gcongr
      _ = 8 * (N : ℝ) ^ 2 := by ring
  have hNpow : (N : ℝ) ^ 2 / (N : ℝ) ^ (c₂ / 2) = ((N : ℝ) ^ (1 - c₂ / 4)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_sub (by positivity)]
    norm_num; ring_nf
  have hsq : ‖boxSum Φ R α β a a' K X‖ ^ 2 ≤ (4 * A ^ 2 * Real.sqrt C₂ * (N : ℝ) ^ (1 - c₂ / 4)) ^ 2 := by
    refine hc.trans ?_
    have hs : Real.sqrt C₂ ^ 2 = C₂ := Real.sq_sqrt hC₂
    calc (X : ℝ) * A ^ 2 * (A ^ 2 * (C₂ * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂)))
        = A ^ 4 * C₂ * ((X : ℝ) * ((K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂))) := by ring
      _ ≤ A ^ 4 * C₂ * (8 * (N : ℝ) ^ 2 / (N : ℝ) ^ (c₂ / 2)) := by gcongr
      _ = 8 * A ^ 4 * C₂ * ((N : ℝ) ^ 2 / (N : ℝ) ^ (c₂ / 2)) := by ring
      _ ≤ 16 * A ^ 4 * C₂ * ((N : ℝ) ^ 2 / (N : ℝ) ^ (c₂ / 2)) := by
          have : 0 ≤ A ^ 4 * C₂ * ((N : ℝ) ^ 2 / (N : ℝ) ^ (c₂ / 2)) := by positivity
          nlinarith
      _ = (4 * A ^ 2 * Real.sqrt C₂ * (N : ℝ) ^ (1 - c₂ / 4)) ^ 2 := by
          rw [hNpow]; ring_nf; rw [hs]; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 hsq

lemma boxSum_zero_of (Φ : ℕ → ℝ) (R : Polynomial ℝ) (α β : ℕ → ℂ) (a a' K X : ℕ)
    (h : ∀ k ∈ Ico K (2 * K), ∀ x ∈ Ico X (2 * X),
      α k = 0 ∨ β x = 0 ∨ ¬(a ≤ k * x ∧ k * x < a')) :
    boxSum Φ R α β a a' K X = 0 := by
  unfold boxSum
  refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun x hx => ?_
  rcases h k hk x hx with h | h | h
  · simp [h]
  · simp [h]
  · simp [h]

lemma box_bound (Φ : ℕ → ℝ) (u c₂ C₂ : ℝ) (X₂ D : ℕ) (H2 : PEdata Φ u c₂ C₂ X₂ D)
    (hC₂ : 0 ≤ C₂) (hc₂0 : 0 < c₂) (hc₂ : c₂ ≤ 1) (θ : ℝ)
    (N : ℕ) (α β : ℕ → ℂ) (A : ℝ) (hA : 0 ≤ A)
    (h0 : ∀ a : ℕ, (a : ℝ) ≤ (N : ℝ) ^ θ → α a = 0 ∧ β a = 0)
    (hb : ∀ a : ℕ, a ≤ 4 * N → ‖α a‖ ≤ A ∧ ‖β a‖ ≤ A)
    (hNX : ∀ X : ℕ, (N : ℝ) ≤ 4 * (X : ℝ) ^ 2 → X₂ ≤ X)
    (hNu : ∀ K X : ℕ, (N : ℝ) ^ θ < 2 * K → X < 2 * N → (X : ℝ) ^ u ≤ K)
    (a a' : ℕ) (ha : N ≤ a) (ha' : a' ≤ 2 * N) (R : Polynomial ℝ) (hR : R.natDegree ≤ D)
    (K X : ℕ) (hK : 1 ≤ K) (hX : 1 ≤ X) :
    ‖boxSum Φ R α β a a' K X‖ ≤ 4 * A ^ 2 * Real.sqrt C₂ * (N : ℝ) ^ (1 - c₂ / 4) := by
  have hY : 0 ≤ 4 * A ^ 2 * Real.sqrt C₂ * (N : ℝ) ^ (1 - c₂ / 4) := by positivity
  by_cases hKs : (2 * K : ℝ) ≤ (N : ℝ) ^ θ
  · rw [boxSum_zero_of]; · simpa using hY
    intro k hk x _
    left
    simp only [mem_Ico] at hk
    refine (h0 k ?_).1
    have : (k : ℝ) ≤ 2 * K := by exact_mod_cast (by omega : k ≤ 2 * K)
    linarith
  by_cases hXs : (2 * X : ℝ) ≤ (N : ℝ) ^ θ
  · rw [boxSum_zero_of]; · simpa using hY
    intro k _ x hx
    right; left
    simp only [mem_Ico] at hx
    refine (h0 x ?_).2
    have : (x : ℝ) ≤ 2 * X := by exact_mod_cast (by omega : x ≤ 2 * X)
    linarith
  push_neg at hKs hXs
  by_cases hc : a' ≤ K * X
  · rw [boxSum_zero_of]; · simpa using hY
    intro k hk x hx
    right; right
    simp only [mem_Ico] at hk hx
    have : K * X ≤ k * x := Nat.mul_le_mul hk.1 hx.1
    omega
  by_cases hd : 4 * (K * X) ≤ a
  · rw [boxSum_zero_of]; · simpa using hY
    intro k hk x hx
    right; right
    simp only [mem_Ico] at hk hx
    have : k * x < 2 * K * (2 * X) := Nat.mul_lt_mul'' hk.2 hx.2
    have e : 2 * K * (2 * X) = 4 * (K * X) := by ring
    omega
  push_neg at hc hd
  have hp1 : K * X < 2 * N := by omega
  have hp2 : N < 4 * (K * X) := by omega
  have hKle : K < 2 * N := lt_of_le_of_lt (Nat.le_mul_of_pos_right K hX) hp1
  have hXle : X < 2 * N := lt_of_le_of_lt (Nat.le_mul_of_pos_left X hK) hp1
  rcases le_or_gt K X with hKX | hXK
  · have hN4 : (N : ℝ) ≤ 4 * (X : ℝ) ^ 2 := by
      have h1 : (N : ℝ) ≤ 4 * ((K : ℝ) * X) := by exact_mod_cast hp2.le
      have h2 : (K : ℝ) * X ≤ (X : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hKX) (by positivity)
      linarith
    refine box_main Φ u c₂ C₂ X₂ D H2 hC₂ hc₂0 hc₂ N K X hK hKX (hNX X hN4)
      (hNu K X hKs hXle) hp1 hp2 α β A hA ?_ ?_ a a' R hR
    · intro k hk; simp only [mem_Ico] at hk; exact (hb k (by omega)).1
    · intro x hx; simp only [mem_Ico] at hx; exact (hb x (by omega)).2
  · have hN4 : (N : ℝ) ≤ 4 * (K : ℝ) ^ 2 := by
      have h1 : (N : ℝ) ≤ 4 * ((K : ℝ) * X) := by exact_mod_cast hp2.le
      have h2 : (K : ℝ) * X ≤ (K : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hXK.le) (by positivity)
      linarith
    rw [boxSum_comm]
    refine box_main Φ u c₂ C₂ X₂ D H2 hC₂ hc₂0 hc₂ N X K hX hXK.le (hNX K hN4)
      (hNu X K hXs hKle) (by rw [Nat.mul_comm X K]; exact hp1) (by rw [Nat.mul_comm X K]; exact hp2)
      β α A hA ?_ ?_ a a' R hR
    · intro x hx; simp only [mem_Ico] at hx; exact (hb x (by omega)).2
    · intro k hk; simp only [mem_Ico] at hk; exact (hb k (by omega)).1

lemma typeII_total (Φ : ℕ → ℝ) (α β : ℕ → ℂ) (hα0 : α 0 = 0) (hβ0 : β 0 = 0)
    (N a a' : ℕ) (ha1 : 1 ≤ a) (ha' : a' ≤ 2 * N) (R : Polynomial ℝ) (Y : ℝ)
    (hbox : ∀ i j : ℕ, ‖boxSum Φ R α β a a' (2 ^ i) (2 ^ j)‖ ≤ Y) :
    ‖∑ n ∈ Ico a a', (∑ p ∈ n.divisorsAntidiagonal, α p.1 * β p.2)
        * Spec.e (Φ n + R.eval (n : ℝ))‖
      ≤ (((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * Y := by
  set L := Nat.log 2 (2 * N) + 1 with hL
  have hM : a' ≤ 2 ^ L := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (2 * N)
    rw [hL]; omega
  rw [sum_dA_mul α β (fun n => Spec.e (Φ n + R.eval (n : ℝ))) a a']
  rw [rearr (fun k x => α k * β x * Spec.e (Φ (k * x) + R.eval ((k * x : ℕ) : ℝ)))
    a a' (2 ^ L) ha1 hM]
  set f : ℕ → ℕ → ℂ := fun k x => if a ≤ k * x ∧ k * x < a' then
    α k * β x * Spec.e (Φ (k * x) + R.eval ((k * x : ℕ) : ℝ)) else 0 with hf
  have hf0 : ∀ k, f k 0 = 0 := by intro k; simp [hf, hβ0]
  have hf0' : ∀ x, f 0 x = 0 := by intro x; simp [hf, hα0]
  have key : ∑ k ∈ range (2 ^ L), ∑ x ∈ range (2 ^ L), f k x
      = ∑ i ∈ range L, ∑ j ∈ range L, boxSum Φ R α β a a' (2 ^ i) (2 ^ j) := by
    rw [dyadic_sum (fun k => ∑ x ∈ range (2 ^ L), f k x) L]
    simp only [hf0', sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∀ k, ∑ x ∈ range (2 ^ L), f k x
        = ∑ j ∈ range L, ∑ x ∈ Ico (2 ^ j) (2 ^ (j + 1)), f k x := by
      intro k
      rw [dyadic_sum (fun x => f k x) L, hf0, zero_add]
    rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold boxSum
    rw [pow_succ', pow_succ']
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [hf, mul_ite, mul_zero]
  rw [key]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ range L, ‖∑ j ∈ range L, boxSum Φ R α β a a' (2 ^ i) (2 ^ j)‖
      ≤ ∑ i ∈ range L, ∑ j ∈ range L, Y :=
        Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hbox i j)
    _ = ((L : ℕ) : ℝ) ^ 2 * Y := by simp; ring

/-! ## The frame: single + pair + decomposition give the goal. -/

lemma typeI_part (Φ : ℕ → ℝ) (u₀ c₁ C₁ θ : ℝ) (X₁ D : ℕ) (H1 : SEdata Φ u₀ c₁ C₁ X₁ D)
    (hC₁ : 0 ≤ C₁) (hc₁ : c₁ ≤ 1 / 2) (hu₀ : 0 < u₀)
    (hθ : 0 < θ) (hθu : θ ≤ u₀ / 100) (hθ1 : θ ≤ 1 / 200)
    (N : ℕ) (hN : 1 ≤ N) (hNX : (X₁ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2))
    (T : ℕ → ℂ) (hTs : ∀ k, T k ≠ 0 → 1 ≤ k ∧ (k : ℝ) ≤ (N : ℝ) ^ (4 * θ))
    (hTb : ∀ k, ‖T k‖ ≤ (N : ℝ) ^ (8 * θ))
    (ω : ℕ → ℝ) (hω : Monotone ω) (Ω : ℝ) (hΩ0 : 0 ≤ Ω) (hΩ : ∀ x, x ≤ 2 * N → |ω x| ≤ Ω)
    (a a' : ℕ) (ha : N ≤ a) (ha' : a' ≤ 2 * N) (R : Polynomial ℝ) (hR : R.natDegree ≤ D) :
    ‖∑ n ∈ Ico a a', (∑ p ∈ n.divisorsAntidiagonal, T p.1 * (ω p.2 : ℂ))
        * Spec.e (Φ n + R.eval (n : ℝ))‖
      ≤ 3 * Ω * C₁ * (N : ℝ) ^ (1 - c₁ + 12 * θ) := by
  set K₀ : ℕ := ⌊(N : ℝ) ^ (4 * θ)⌋₊ with hK₀def
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hK₀ : (K₀ : ℝ) ≤ (N : ℝ) ^ (4 * θ) := Nat.floor_le (by positivity)
  have hT' : ∀ k, T k ≠ 0 → 1 ≤ k ∧ k ≤ K₀ :=
    fun k hk => ⟨(hTs k hk).1, Nat.le_floor (hTs k hk).2⟩
  have hX : ∀ k, 1 ≤ k → k ≤ K₀ → X₁ ≤ cdiv N k ∧ (k : ℝ) ≤ ((cdiv N k : ℕ) : ℝ) ^ u₀ := by
    intro k hk1 hkK
    have hkr : (k : ℝ) ≤ (N : ℝ) ^ (4 * θ) := (Nat.cast_le.2 hkK).trans hK₀
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hcd : (N : ℝ) ≤ k * (cdiv N k : ℝ) := by exact_mod_cast le_mul_cdiv N k hk1
    have hlow : (N : ℝ) ^ (1 - 4 * θ) ≤ (cdiv N k : ℝ) := by
      have e : (N : ℝ) ^ (1 - 4 * θ) * (N : ℝ) ^ (4 * θ) = N := by
        rw [← Real.rpow_add hNpos]; simp
      have : (N : ℝ) ^ (1 - 4 * θ) * k ≤ (cdiv N k : ℝ) * k := by
        calc (N : ℝ) ^ (1 - 4 * θ) * k ≤ (N : ℝ) ^ (1 - 4 * θ) * (N : ℝ) ^ (4 * θ) := by gcongr
          _ = N := e
          _ ≤ k * (cdiv N k : ℝ) := hcd
          _ = (cdiv N k : ℝ) * k := by ring
      exact le_of_mul_le_mul_right this hk0
    constructor
    · have h1 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ (1 - 4 * θ) := rpow_mono_exp N hN (by linarith)
      exact_mod_cast (hNX.trans (h1.trans hlow))
    · have hθu' : θ * u₀ ≤ u₀ / 200 := by nlinarith
      calc (k : ℝ) ≤ (N : ℝ) ^ (4 * θ) := hkr
        _ ≤ (N : ℝ) ^ ((1 - 4 * θ) * u₀) := rpow_mono_exp N hN (by nlinarith)
        _ = ((N : ℝ) ^ (1 - 4 * θ)) ^ u₀ := Real.rpow_mul hNpos.le _ _
        _ ≤ ((cdiv N k : ℕ) : ℝ) ^ u₀ := Real.rpow_le_rpow (by positivity) hlow hu₀.le
  have := typeI Φ u₀ c₁ C₁ X₁ D H1 hC₁ (by linarith) ω hω Ω hΩ0 T K₀ ((N : ℝ) ^ (8 * θ)) hT' hTb
    N a a' hN hΩ ha ha' hX R hR
  refine this.trans ?_
  have e : (N : ℝ) ^ (4 * θ) * (N : ℝ) ^ (8 * θ) * (N : ℝ) ^ (1 - c₁)
      = (N : ℝ) ^ (1 - c₁ + 12 * θ) := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; ring_nf
  have h0 : 0 ≤ (N : ℝ) ^ (8 * θ) * (3 * Ω * (C₁ * (N : ℝ) ^ (1 - c₁))) := by positivity
  calc (K₀ : ℝ) * ((N : ℝ) ^ (8 * θ) * (3 * Ω * (C₁ * (N : ℝ) ^ (1 - c₁))))
      ≤ (N : ℝ) ^ (4 * θ) * ((N : ℝ) ^ (8 * θ) * (3 * Ω * (C₁ * (N : ℝ) ^ (1 - c₁)))) :=
        mul_le_mul_of_nonneg_right hK₀ h0
    _ = 3 * Ω * C₁ * ((N : ℝ) ^ (4 * θ) * (N : ℝ) ^ (8 * θ) * (N : ℝ) ^ (1 - c₁)) := by ring
    _ = 3 * Ω * C₁ * (N : ℝ) ^ (1 - c₁ + 12 * θ) := by rw [e]

lemma log_monotone : Monotone (fun x : ℕ => Real.log (x : ℝ)) := by
  intro x y hxy
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp only [Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg y
  · exact Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hxy)

set_option maxHeartbeats 2000000 in
theorem goal_of_dec (Φ : ℕ → ℝ) (u₀ : ℝ) (hu₀ : 0 < u₀) (hS : SE Φ u₀)
    (hP : ∀ u : ℝ, 0 < u → PE Φ u) (W : ℕ → ℂ) (hW : HasDec W) (D : ℕ) :
    Goal Φ W D := by
  obtain ⟨c₁₀, hc₁₀, C₁₀, X₁, H1₀⟩ := hS D
  set c₁ := min c₁₀ (1 / 2) with hc₁def
  set C₁ := max C₁₀ 0 with hC₁def
  have hc₁0 : 0 < c₁ := lt_min hc₁₀ (by norm_num)
  have hc₁h : c₁ ≤ 1 / 2 := min_le_right _ _
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have H1 : SEdata Φ u₀ c₁ C₁ X₁ D := by
    intro X hX k hk hku a a' ha ha' R hR
    have h := H1₀ X hX k hk hku a a' ha ha' R hR
    have hX1 : 1 ≤ X := by
      by_contra hX0; push_neg at hX0
      have : X = 0 := by omega
      subst this
      rw [Nat.cast_zero, Real.zero_rpow hu₀.ne'] at hku
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    refine h.trans ?_
    calc C₁₀ * (X : ℝ) ^ (1 - c₁₀) ≤ C₁ * (X : ℝ) ^ (1 - c₁₀) := by
          gcongr; exact le_max_left _ _
      _ ≤ C₁ * (X : ℝ) ^ (1 - c₁) := by
          gcongr
          · exact_mod_cast hX1
          · exact min_le_left _ _
  set θ := min u₀ c₁ / 100 with hθdef
  have hθ : 0 < θ := by positivity
  have hθu : θ ≤ u₀ / 100 := by rw [hθdef]; gcongr; exact min_le_left _ _
  have hθc : θ ≤ c₁ / 100 := by rw [hθdef]; gcongr; exact min_le_right _ _
  have hθ1 : θ ≤ 1 / 200 := by linarith
  set u' := θ / 4 with hu'def
  obtain ⟨c₂₀, hc₂₀, C₂₀, X₂, H2₀⟩ := hP u' (by positivity) D
  set c₂ := min c₂₀ (1 / 2) with hc₂def
  set C₂ := max C₂₀ 0 with hC₂def
  have hc₂0 : 0 < c₂ := lt_min hc₂₀ (by norm_num)
  have hc₂h : c₂ ≤ 1 / 2 := min_le_right _ _
  have hC₂ : 0 ≤ C₂ := le_max_right _ _
  have H2 : PEdata Φ u' c₂ C₂ X₂ D := by
    intro X hX K hKu hKX a a' haa R hR
    rcases Nat.eq_zero_or_pos X with h0 | hX1
    · subst h0
      have : K = 0 := by omega
      subst this
      simp
    · refine (H2₀ X hX K hKu hKX a a' haa R hR).trans ?_
      have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
      calc C₂₀ * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂₀) ≤ C₂ * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂₀) := by
            gcongr; exact le_max_left _ _
        _ ≤ C₂ * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂) := by
            gcongr
            · exact min_le_left _ _
  set ε := c₂ / 32 with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨Cε₀, N₁, hdec⟩ := hW θ hθ (by linarith) ε hε
  set Cε := max Cε₀ 0 with hCεdef
  have hCε : 0 ≤ Cε := le_max_right _ _
  obtain ⟨CL, hCL, hlogc⟩ := log_count (c₂ / 32) (by positivity) (by linarith)
  obtain ⟨Na, hNa⟩ := eventually_rpow_ge ((1 : ℝ) / 2) (by norm_num) (X₁ : ℝ)
  obtain ⟨Nb, hNb⟩ := eventually_rpow_ge ((1 : ℝ) / 2) (by norm_num) (2 * (X₂ : ℝ))
  obtain ⟨Nc, hNc⟩ := eventually_rpow_ge (3 * θ / 4) (by positivity) 4
  set c := min (c₁ / 2) (min (c₂ / 16) (θ / 2)) with hcdef
  have hc0 : 0 < c := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hcc₁ : c ≤ c₁ / 2 := min_le_left _ _
  have hcc₂ : c ≤ c₂ / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hcθ : c ≤ θ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc0, 3 * C₁ * (1 + 2 / θ) + CL * (4 * Cε ^ 2 * Real.sqrt C₂) + Cε,
    max (max N₁ 2) (max Na (max Nb Nc)), fun N hN a a' ha ha' R hR => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNa' := hNa N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  have hNb' := hNb N (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hN)
  have hNc' := hNc N (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hN)
  have hNn : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hNn
  have hNpos : (0 : ℝ) < N := by linarith
  obtain ⟨T₁, T₂, α, β, E, hTs, hTb, h0, hb, hE, hid⟩ := hdec N hN1
  -- split the sum
  set ph : ℕ → ℂ := fun n => Spec.e (Φ n + R.eval (n : ℝ)) with hph
  have hsplit : ∑ n ∈ Ico a a', W n * Spec.e (Φ n + R.eval (n : ℝ))
      = ∑ n ∈ Ico a a', (∑ p ∈ n.divisorsAntidiagonal, T₁ p.1 * (((fun _ : ℕ => (1 : ℝ)) p.2 : ℝ) : ℂ)) * ph n
        + ∑ n ∈ Ico a a', (∑ p ∈ n.divisorsAntidiagonal,
            T₂ p.1 * (((fun x : ℕ => Real.log (x : ℝ)) p.2 : ℝ) : ℂ)) * ph n
        + ∑ n ∈ Ico a a', (∑ p ∈ n.divisorsAntidiagonal, α p.1 * β p.2) * ph n
        + ∑ n ∈ Ico a a', E n * ph n := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [mem_Ico] at hn
    rw [hid n (by omega) (by omega), Finset.sum_add_distrib]
    simp only [hph, Complex.ofReal_one, mul_one]
    ring
  rw [hsplit]
  -- Type I pieces
  have hS1 := typeI_part Φ u₀ c₁ C₁ θ X₁ D H1 hC₁ hc₁h hu₀ hθ hθu hθ1 N hNn hNa' T₁
    (fun k hk => hTs k (Or.inl hk)) (fun k => (hTb k).1) (fun _ => (1 : ℝ)) monotone_const 1
    zero_le_one (fun x _ => by simp) a a' ha ha' R hR
  have hlog2N : Real.log (2 * N) ≤ 2 * (N : ℝ) ^ θ / θ := by
    calc Real.log (2 * N) ≤ (2 * (N : ℝ)) ^ θ / θ := Real.log_le_rpow_div (by positivity) hθ
      _ ≤ 2 * (N : ℝ) ^ θ / θ := by
          gcongr
          rw [Real.mul_rpow (by norm_num) hNpos.le]
          have : (2 : ℝ) ^ θ ≤ 2 := by
            calc (2 : ℝ) ^ θ ≤ 2 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 2 := by simp
          gcongr
  have hS2 := typeI_part Φ u₀ c₁ C₁ θ X₁ D H1 hC₁ hc₁h hu₀ hθ hθu hθ1 N hNn hNa' T₂
    (fun k hk => hTs k (Or.inr hk)) (fun k => (hTb k).2) (fun x : ℕ => Real.log (x : ℝ))
    log_monotone (Real.log (2 * N)) (Real.log_nonneg (by linarith))
    (fun x hx => by
      rw [abs_of_nonneg (Real.log_natCast_nonneg x)]
      have := log_monotone hx
      simpa using this) a a' ha ha' R hR
  -- Type II piece
  have hα0 : α 0 = 0 := (h0 0 (by simp; positivity)).1
  have hβ0 : β 0 = 0 := (h0 0 (by simp; positivity)).2
  set A := Cε * (N : ℝ) ^ ε with hAdef
  have hA : 0 ≤ A := by positivity
  have hb' : ∀ x : ℕ, x ≤ 4 * N → ‖α x‖ ≤ A ∧ ‖β x‖ ≤ A := by
    intro x hx
    have := hb x hx
    have hm : Cε₀ * (N : ℝ) ^ ε ≤ A := by
      rw [hAdef]; gcongr; exact le_max_left _ _
    exact ⟨this.1.trans hm, this.2.trans hm⟩
  have hNX : ∀ X : ℕ, (N : ℝ) ≤ 4 * (X : ℝ) ^ 2 → X₂ ≤ X := by
    intro X hX
    have hsq : ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    have h1 : ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 ≤ (2 * (X : ℝ)) ^ 2 := by
      rw [hsq]; nlinarith
    have h2 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 * (X : ℝ) :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h1
    have : (X₂ : ℝ) ≤ X := by linarith
    exact_mod_cast this
  have hNu : ∀ K X : ℕ, (N : ℝ) ^ θ < 2 * K → X < 2 * N → (X : ℝ) ^ u' ≤ K := by
    intro K X hK hX
    have hXr : (X : ℝ) ≤ 2 * N := by exact_mod_cast hX.le
    have h1 : (X : ℝ) ^ u' ≤ (2 * (N : ℝ)) ^ u' :=
      Real.rpow_le_rpow (by positivity) hXr (by positivity)
    have h2 : (2 * (N : ℝ)) ^ u' ≤ 2 * (N : ℝ) ^ (θ / 4) := by
      rw [Real.mul_rpow (by norm_num) hNpos.le]
      have : (2 : ℝ) ^ u' ≤ 2 := by
        calc (2 : ℝ) ^ u' ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hu'def]; linarith)
          _ = 2 := by simp
      gcongr
    have h3 : (N : ℝ) ^ θ = (N : ℝ) ^ (θ / 4) * (N : ℝ) ^ (3 * θ / 4) := by
      rw [← Real.rpow_add hNpos]; ring_nf
    have h4 : 4 * (N : ℝ) ^ (θ / 4) ≤ (N : ℝ) ^ θ := by
      rw [h3]; have : 0 ≤ (N : ℝ) ^ (θ / 4) := by positivity
      nlinarith
    linarith
  have hS3 := typeII_total Φ α β hα0 hβ0 N a a' (by omega) ha' R
    (4 * A ^ 2 * Real.sqrt C₂ * (N : ℝ) ^ (1 - c₂ / 4))
    (fun i j => box_bound Φ u' c₂ C₂ X₂ D H2 hC₂ hc₂0 (by linarith) θ N α β A hA h0 hb' hNX hNu
      a a' ha ha' R hR (2 ^ i) (2 ^ j) (Nat.one_le_two_pow) (Nat.one_le_two_pow))
  -- error piece
  have hS4 : ‖∑ n ∈ Ico a a', E n * ph n‖ ≤ Cε * (N : ℝ) ^ (1 - θ / 2) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ n ∈ Ico a a', ‖E n * ph n‖ = ‖E n‖ := by
      intro n _; rw [norm_mul, hph]; simp [e_norm]
    rw [Finset.sum_congr rfl this]
    refine (hE a a' ha ha').trans ?_
    gcongr; exact le_max_left _ _
  -- combine
  have hpowc₁ : (N : ℝ) ^ (1 - c₁ + 12 * θ) ≤ (N : ℝ) ^ (1 - c) :=
    rpow_mono_exp N hNn (by linarith)
  have hpowc₁' : (N : ℝ) ^ θ * (N : ℝ) ^ (1 - c₁ + 12 * θ) ≤ (N : ℝ) ^ (1 - c) := by
    rw [← Real.rpow_add hNpos]; exact rpow_mono_exp N hNn (by linarith)
  have hL := hlogc N hNn
  have hII : (((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * (4 * A ^ 2 * Real.sqrt C₂ * (N : ℝ) ^ (1 - c₂ / 4))
      ≤ CL * (4 * Cε ^ 2 * Real.sqrt C₂) * (N : ℝ) ^ (1 - c) := by
    have e1 : A ^ 2 = Cε ^ 2 * (N : ℝ) ^ (2 * ε) := by
      rw [hAdef, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ε), ← Real.rpow_mul hNpos.le]
      push_cast; ring_nf
    have e2 : (N : ℝ) ^ (2 * (c₂ / 32)) * ((N : ℝ) ^ (2 * ε) * (N : ℝ) ^ (1 - c₂ / 4))
        = (N : ℝ) ^ (1 - c₂ / 8) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, hεdef]; ring_nf
    have h5 : (N : ℝ) ^ (1 - c₂ / 8) ≤ (N : ℝ) ^ (1 - c) := rpow_mono_exp N hNn (by linarith)
    have h6 : 0 ≤ 4 * A ^ 2 * Real.sqrt C₂ * (N : ℝ) ^ (1 - c₂ / 4) := by positivity
    calc (((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * (4 * A ^ 2 * Real.sqrt C₂ * (N : ℝ) ^ (1 - c₂ / 4))
        ≤ CL * (N : ℝ) ^ (2 * (c₂ / 32)) * (4 * A ^ 2 * Real.sqrt C₂ * (N : ℝ) ^ (1 - c₂ / 4)) :=
          mul_le_mul_of_nonneg_right hL h6
      _ = CL * (4 * Cε ^ 2 * Real.sqrt C₂) *
            ((N : ℝ) ^ (2 * (c₂ / 32)) * ((N : ℝ) ^ (2 * ε) * (N : ℝ) ^ (1 - c₂ / 4))) := by
          rw [e1]; ring
      _ = CL * (4 * Cε ^ 2 * Real.sqrt C₂) * (N : ℝ) ^ (1 - c₂ / 8) := by rw [e2]
      _ ≤ CL * (4 * Cε ^ 2 * Real.sqrt C₂) * (N : ℝ) ^ (1 - c) := by gcongr
  have hIV : Cε * (N : ℝ) ^ (1 - θ / 2) ≤ Cε * (N : ℝ) ^ (1 - c) := by
    exact mul_le_mul_of_nonneg_left (rpow_mono_exp N hNn (by linarith)) hCε
  have hI : 3 * 1 * C₁ * (N : ℝ) ^ (1 - c₁ + 12 * θ)
      + 3 * Real.log (2 * N) * C₁ * (N : ℝ) ^ (1 - c₁ + 12 * θ)
      ≤ 3 * C₁ * (1 + 2 / θ) * (N : ℝ) ^ (1 - c) := by
    have h7 : 3 * Real.log (2 * N) * C₁ * (N : ℝ) ^ (1 - c₁ + 12 * θ)
        ≤ 3 * (2 * (N : ℝ) ^ θ / θ) * C₁ * (N : ℝ) ^ (1 - c₁ + 12 * θ) := by gcongr
    have h8 : 3 * (2 * (N : ℝ) ^ θ / θ) * C₁ * (N : ℝ) ^ (1 - c₁ + 12 * θ)
        = 3 * C₁ * (2 / θ) * ((N : ℝ) ^ θ * (N : ℝ) ^ (1 - c₁ + 12 * θ)) := by ring
    have h9 : 3 * C₁ * (2 / θ) * ((N : ℝ) ^ θ * (N : ℝ) ^ (1 - c₁ + 12 * θ))
        ≤ 3 * C₁ * (2 / θ) * (N : ℝ) ^ (1 - c) := by gcongr
    have h10 : 3 * 1 * C₁ * (N : ℝ) ^ (1 - c₁ + 12 * θ) ≤ 3 * C₁ * (N : ℝ) ^ (1 - c) := by
      have : 3 * 1 * C₁ * (N : ℝ) ^ (1 - c₁ + 12 * θ) = 3 * C₁ * (N : ℝ) ^ (1 - c₁ + 12 * θ) := by ring
      rw [this]; gcongr
    have h11 := (h7.trans (le_of_eq h8)).trans h9
    have e : 3 * C₁ * (1 + 2 / θ) * (N : ℝ) ^ (1 - c)
        = 3 * C₁ * (N : ℝ) ^ (1 - c) + 3 * C₁ * (2 / θ) * (N : ℝ) ^ (1 - c) := by ring
    linarith
  calc ‖_ + _ + _ + _‖
      ≤ ‖∑ n ∈ Ico a a', (∑ p ∈ n.divisorsAntidiagonal, T₁ p.1 * (((fun _ : ℕ => (1 : ℝ)) p.2 : ℝ) : ℂ)) * ph n‖
        + ‖∑ n ∈ Ico a a', (∑ p ∈ n.divisorsAntidiagonal,
            T₂ p.1 * (((fun x : ℕ => Real.log (x : ℝ)) p.2 : ℝ) : ℂ)) * ph n‖
        + ‖∑ n ∈ Ico a a', (∑ p ∈ n.divisorsAntidiagonal, α p.1 * β p.2) * ph n‖
        + ‖∑ n ∈ Ico a a', E n * ph n‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ 3 * 1 * C₁ * (N : ℝ) ^ (1 - c₁ + 12 * θ)
        + 3 * Real.log (2 * N) * C₁ * (N : ℝ) ^ (1 - c₁ + 12 * θ)
        + CL * (4 * Cε ^ 2 * Real.sqrt C₂) * (N : ℝ) ^ (1 - c)
        + Cε * (N : ℝ) ^ (1 - c) := by
        exact add_le_add (add_le_add (add_le_add hS1 hS2) (hS3.trans hII)) (hS4.trans hIV)
    _ ≤ (3 * C₁ * (1 + 2 / θ) + CL * (4 * Cε ^ 2 * Real.sqrt C₂) + Cε) * (N : ℝ) ^ (1 - c) := by
        rw [add_mul, add_mul]; linarith [hI]

theorem goal_one (Φ : ℕ → ℝ) (u₀ : ℝ) (hu₀ : 0 < u₀) (hS : SE Φ u₀) (D : ℕ) :
    Goal Φ (fun _ => 1) D := by
  obtain ⟨c, hc, C, X₀, h⟩ := hS D
  refine ⟨c, hc, C, max X₀ 1, fun N hN a a' ha ha' R hR => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have h1 : ((1 : ℕ) : ℝ) ≤ (N : ℝ) ^ u₀ := by
    simpa using Real.one_le_rpow (by exact_mod_cast hN1) hu₀.le
  have := h N (le_trans (le_max_left _ _) hN) 1 le_rfl h1 a a' ha ha' R hR
  simpa using this

/-! ## Arithmetic decompositions -/

/-- `ζ` as an integer arithmetic function -/
abbrev ZZ : ArithmeticFunction ℤ := (ArithmeticFunction.zeta : ArithmeticFunction ℤ)

lemma af_mul_zero_of_gt {R : Type*} [Semiring R] (f g : ArithmeticFunction R) (A B : ℕ)
    (hf : ∀ n, A < n → f n = 0) (hg : ∀ n, B < n → g n = 0) (n : ℕ) (hn : A * B < n) :
    (f * g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro p hp
  have hpn := (Nat.mem_divisorsAntidiagonal.1 hp).1
  by_cases h1 : A < p.1
  · simp [hf _ h1]
  · by_cases h2 : B < p.2
    · simp [hg _ h2]
    · exfalso; push_neg at h1 h2
      have := Nat.mul_le_mul h1 h2
      omega

lemma af_abs_mul_le (f g : ArithmeticFunction ℤ) (n : ℕ) :
    |(f * g) n| ≤ ∑ p ∈ n.divisorsAntidiagonal, |f p.1| * |g p.2| := by
  rw [ArithmeticFunction.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun p _ => abs_mul _ _

lemma sum_dA_one (n : ℕ) : ∑ p ∈ n.divisorsAntidiagonal, (1 : ℤ) = (n.divisors.card : ℤ) := by
  rw [Nat.sum_divisorsAntidiagonal (fun _ _ => (1 : ℤ))]; simp

lemma card_divisors_le (n : ℕ) : (n.divisors.card : ℤ) ≤ n := by
  exact_mod_cast Nat.card_divisors_le_self n

lemma M0_apply (U n : ℕ) : M0 U n = if n ≤ U then ArithmeticFunction.moebius n else 0 := rfl

lemma M0_zero_of_gt (U n : ℕ) (h : U < n) : M0 U n = 0 := by
  rw [M0_apply, if_neg (by omega)]

lemma M0_abs_le (U n : ℕ) : |M0 U n| ≤ 1 := by
  rw [M0_apply]; split_ifs
  · exact ArithmeticFunction.abs_moebius_le_one
  · simp

lemma MM_abs_le (U n : ℕ) : |(M0 U * M0 U) n| ≤ (n.divisors.card : ℤ) := by
  refine (af_abs_mul_le _ _ n).trans ?_
  rw [← sum_dA_one]
  refine Finset.sum_le_sum fun p _ => ?_
  have h1 := M0_abs_le U p.1
  have h2 := M0_abs_le U p.2
  nlinarith [abs_nonneg (M0 U p.1), abs_nonneg (M0 U p.2)]

lemma oneSub_abs_le (U n : ℕ) : |(1 - M0 U * ZZ) n| ≤ 1 + (n.divisors.card : ℤ) := by
  rw [sub_apply, ArithmeticFunction.coe_mul_zeta_apply]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [ArithmeticFunction.one_apply]; split_ifs <;> simp
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ n.divisors, |M0 U i| ≤ ∑ i ∈ n.divisors, (1 : ℤ) :=
          Finset.sum_le_sum fun i _ => M0_abs_le U i
      _ = (n.divisors.card : ℤ) := by simp

lemma vaughan_moebius (M : ArithmeticFunction ℤ) :
    (ArithmeticFunction.moebius : ArithmeticFunction ℤ)
      = (ArithmeticFunction.moebius - M) * (1 - M * ZZ) + M + M - M * M * ZZ := by
  have h : (ArithmeticFunction.moebius : ArithmeticFunction ℤ) * ZZ = 1 :=
    ArithmeticFunction.moebius_mul_coe_zeta
  linear_combination M * h

/-- the floor of `N^θ`, basic facts -/
lemma U_facts (N : ℕ) (hN : 2 ≤ N) (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 100) :
    ((⌊(N : ℝ) ^ θ⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ θ ∧ ⌊(N : ℝ) ^ θ⌋₊ < N ∧ 1 ≤ (N : ℝ) ^ θ ∧
      1 ≤ ⌊(N : ℝ) ^ θ⌋₊ ∧ (N : ℝ) ^ θ < 2 * (⌊(N : ℝ) ^ θ⌋₊ : ℝ) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 1 ≤ (N : ℝ) ^ θ := Real.one_le_rpow (by linarith) hθ.le
  have hfl := Nat.floor_le (show 0 ≤ (N : ℝ) ^ θ by positivity)
  have hlt : (N : ℝ) ^ θ < N := by
    calc (N : ℝ) ^ θ < (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
      _ = N := by simp
  have hU1 : 1 ≤ ⌊(N : ℝ) ^ θ⌋₊ := Nat.le_floor (by simpa using h1)
  refine ⟨hfl, ?_, h1, hU1, ?_⟩
  · have : ((⌊(N : ℝ) ^ θ⌋₊ : ℕ) : ℝ) < N := lt_of_le_of_lt hfl hlt
    exact_mod_cast this
  · have := Nat.lt_floor_add_one ((N : ℝ) ^ θ)
    have hU1' : (1 : ℝ) ≤ (⌊(N : ℝ) ^ θ⌋₊ : ℝ) := by exact_mod_cast hU1
    linarith

lemma tau_le_4N (ε : ℝ) (hε : 0 < ε) (Cd : ℝ) (hCd : 0 < Cd)
    (hτ : ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℕ) : ℝ) ≤ Cd * (n : ℝ) ^ ε)
    (N a : ℕ) (ha : a ≤ 4 * N) :
    ((a.divisors.card : ℕ) : ℝ) ≤ Cd * 4 ^ ε * (N : ℝ) ^ ε := by
  rcases Nat.eq_zero_or_pos a with rfl | ha1
  · simp; positivity
  · refine (hτ a ha1).trans ?_
    have : (a : ℝ) ^ ε ≤ (4 * (N : ℝ)) ^ ε :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast ha) hε.le
    rw [Real.mul_rpow (by norm_num) (by positivity)] at this
    calc Cd * (a : ℝ) ^ ε ≤ Cd * ((4 : ℝ) ^ ε * (N : ℝ) ^ ε) := by gcongr
      _ = Cd * 4 ^ ε * (N : ℝ) ^ ε := by ring

theorem dec_moebius : HasDec (fun n => ((ArithmeticFunction.moebius n : ℝ) : ℂ)) := by
  intro θ hθ hθ1 ε hε
  obtain ⟨Cd, hCd, hτ⟩ := tau_bound ε hε
  refine ⟨2 + Cd * 4 ^ ε, 2, fun N hN => ?_⟩
  obtain ⟨hU, hUN, hNθ, hU1, -⟩ := U_facts N hN θ hθ hθ1
  set U := ⌊(N : ℝ) ^ θ⌋₊ with hUdef
  set M := M0 U with hMdef
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNε : 1 ≤ (N : ℝ) ^ ε := Real.one_le_rpow (by linarith) hε.le
  have hUU : ((U * U : ℕ) : ℝ) ≤ (N : ℝ) ^ (4 * θ) := by
    push_cast
    calc (U : ℝ) * U ≤ (N : ℝ) ^ θ * (N : ℝ) ^ θ := by gcongr
      _ = (N : ℝ) ^ (2 * θ) := by rw [← Real.rpow_add (by linarith)]; ring_nf
      _ ≤ (N : ℝ) ^ (4 * θ) := rpow_mono_exp N (by omega) (by linarith)
  have h48 : (N : ℝ) ^ (4 * θ) ≤ (N : ℝ) ^ (8 * θ) := rpow_mono_exp N (by omega) (by linarith)
  have hMM0 : ∀ k, U * U < k → (M * M) k = 0 :=
    fun k hk => af_mul_zero_of_gt M M U U (fun n hn => M0_zero_of_gt U n hn)
      (fun n hn => M0_zero_of_gt U n hn) k hk
  refine ⟨fun k => -(((M * M) k : ℤ) : ℂ), fun _ => 0,
    fun a => (((ArithmeticFunction.moebius - M) a : ℤ) : ℂ),
    fun b => (((1 - M * ZZ) b : ℤ) : ℂ), fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have hk' : (M * M) k ≠ 0 := by
      rcases hk with hk | hk
      · intro h; apply hk; simp [h]
      · exact absurd rfl hk
    have hk0 : k ≠ 0 := by rintro rfl; exact hk' (by simp)
    have hkU : k ≤ U * U := by
      by_contra h; push_neg at h; exact hk' (hMM0 k h)
    refine ⟨by omega, ?_⟩
    exact (show (k : ℝ) ≤ ((U * U : ℕ) : ℝ) by exact_mod_cast hkU).trans hUU
  · intro k
    refine ⟨?_, by simp; positivity⟩
    rw [norm_neg, Complex.norm_intCast]
    by_cases h : (M * M) k = 0
    · simp [h]; positivity
    · have hkU : k ≤ U * U := by
        by_contra h'; push_neg at h'; exact h (hMM0 k h')
      have h1 := MM_abs_le U k
      have h2 := card_divisors_le k
      have h3 : |((M * M) k : ℝ)| ≤ (k : ℝ) := by
        have : |(M * M) k| ≤ (k : ℤ) := h1.trans h2
        exact_mod_cast this
      calc |((M * M) k : ℝ)| ≤ (k : ℝ) := h3
        _ ≤ ((U * U : ℕ) : ℝ) := by exact_mod_cast hkU
        _ ≤ _ := hUU.trans h48
  · intro a ha
    have haU : a ≤ U := Nat.le_floor ha
    refine ⟨?_, ?_⟩
    · simp [sub_apply, hMdef, M0_apply, haU]
    · have := R_vanish U a (by omega)
      simp only [ZZ, hMdef]
      rw [this]; simp
  · intro a ha
    have hτa := tau_le_4N ε hε Cd hCd hτ N a ha
    have hC : (1 : ℝ) + Cd * 4 ^ ε * (N : ℝ) ^ ε ≤ (2 + Cd * 4 ^ ε) * (N : ℝ) ^ ε := by
      nlinarith
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_intCast]
      have h1 : |((ArithmeticFunction.moebius - M) a : ℤ)| ≤ 2 := by
        rw [sub_apply]
        refine (abs_sub _ _).trans ?_
        have := @ArithmeticFunction.abs_moebius_le_one a
        have := M0_abs_le U a
        linarith
      have h1' : |(((ArithmeticFunction.moebius - M) a : ℤ) : ℝ)| ≤ 2 := by exact_mod_cast h1
      have : (0:ℝ) ≤ Cd * 4 ^ ε * (N : ℝ) ^ ε := by positivity
      nlinarith
    · rw [Complex.norm_intCast]
      have h1 := oneSub_abs_le U a
      have h1' : |(((1 - M * ZZ) a : ℤ) : ℝ)| ≤ 1 + ((a.divisors.card : ℕ) : ℝ) := by
        exact_mod_cast h1
      linarith
  · intro a a' _ _
    simp; positivity
  · intro n hn _
    have hnU : U < n := by omega
    have hv := congrArg (fun f : ArithmeticFunction ℤ => f n) (vaughan_moebius M)
    simp only [sub_apply, add_apply] at hv
    rw [M0_zero_of_gt U n hnU] at hv
    have h1 : ∑ p ∈ n.divisorsAntidiagonal,
        (-(((M * M) p.1 : ℤ) : ℂ) + (fun _ => (0 : ℂ)) p.1 * ((Real.log p.2 : ℝ) : ℂ))
        = -(((M * M * ZZ) n : ℤ) : ℂ) := by
      rw [ArithmeticFunction.coe_mul_zeta_apply, Int.cast_sum, ← Finset.sum_neg_distrib]
      simp only [zero_mul, add_zero]
      exact Nat.sum_divisorsAntidiagonal (fun i _ => -(((M * M) i : ℤ) : ℂ))
    have h2 : ∑ p ∈ n.divisorsAntidiagonal,
        (((ArithmeticFunction.moebius - M) p.1 : ℤ) : ℂ) * (((1 - M * ZZ) p.2 : ℤ) : ℂ)
        = ((((ArithmeticFunction.moebius - M) * (1 - M * ZZ)) n : ℤ) : ℂ) := by
      rw [ArithmeticFunction.mul_apply]; push_cast; rfl
    simp only []
    rw [h1, h2]
    have hv' : ((ArithmeticFunction.moebius n : ℤ) : ℂ)
        = ((((ArithmeticFunction.moebius - M) * (1 - M * ZZ)) n : ℤ) : ℂ)
          - (((M * M * ZZ) n : ℤ) : ℂ) := by
      rw [hv]; push_cast; ring
    rw [show (((ArithmeticFunction.moebius n : ℤ) : ℝ) : ℂ) = ((ArithmeticFunction.moebius n : ℤ) : ℂ)
      by push_cast; rfl, hv']
    ring

/-- `ζ` as a real arithmetic function -/
abbrev ZR : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)

/-- `M0 U` as a real arithmetic function -/
noncomputable abbrev MR (U : ℕ) : ArithmeticFunction ℝ := ((M0 U : ArithmeticFunction ℤ) : ArithmeticFunction ℝ)

/-- `Λ` truncated to `[1, U]` -/
noncomputable def Fv (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then ArithmeticFunction.vonMangoldt n else 0, by simp⟩

lemma Fv_apply (U n : ℕ) : Fv U n = if n ≤ U then ArithmeticFunction.vonMangoldt n else 0 := rfl

lemma MR_apply (U n : ℕ) : MR U n = ((M0 U n : ℤ) : ℝ) := rfl

lemma vaughan_vonMangoldt (M F : ArithmeticFunction ℝ) :
    (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ)
      = (1 - M * ZR) * (ArithmeticFunction.vonMangoldt - F) + F + M * ArithmeticFunction.log
        - M * F * ZR := by
  have h : (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) * ZR = ArithmeticFunction.log :=
    ArithmeticFunction.vonMangoldt_mul_zeta
  linear_combination M * h

lemma alpha_cast (U a : ℕ) : (1 - MR U * ZR) a = (((1 - M0 U * ZZ) a : ℤ) : ℝ) := by
  simp only [sub_apply, ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
    MR_apply]
  push_cast
  split_ifs <;> simp

lemma af_abs_mul_le_R (f g : ArithmeticFunction ℝ) (n : ℕ) :
    |(f * g) n| ≤ ∑ p ∈ n.divisorsAntidiagonal, |f p.1| * |g p.2| := by
  rw [ArithmeticFunction.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun p _ => abs_mul _ _

lemma Fv_abs_le (U n : ℕ) : |Fv U n| ≤ ArithmeticFunction.vonMangoldt n := by
  rw [Fv_apply]; split_ifs
  · exact (abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg).le
  · simp

lemma vonMangoldt_le_self (n : ℕ) : ArithmeticFunction.vonMangoldt n ≤ n := by
  refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by exact_mod_cast hn); linarith

theorem dec_vonMangoldt : HasDec (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) := by
  intro θ hθ hθ1 ε hε
  obtain ⟨Cd, hCd, hτ⟩ := tau_bound ε hε
  refine ⟨2 + Cd * 4 ^ ε + 4 ^ ε / ε, 2, fun N hN => ?_⟩
  obtain ⟨hU, hUN, hNθ, hU1, -⟩ := U_facts N hN θ hθ hθ1
  set U := ⌊(N : ℝ) ^ θ⌋₊ with hUdef
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNε : 1 ≤ (N : ℝ) ^ ε := Real.one_le_rpow (by linarith) hε.le
  have hUU : ((U * U : ℕ) : ℝ) ≤ (N : ℝ) ^ (4 * θ) := by
    push_cast
    calc (U : ℝ) * U ≤ (N : ℝ) ^ θ * (N : ℝ) ^ θ := by gcongr
      _ = (N : ℝ) ^ (2 * θ) := by rw [← Real.rpow_add (by linarith)]; ring_nf
      _ ≤ (N : ℝ) ^ (4 * θ) := rpow_mono_exp N (by omega) (by linarith)
  have hU4 : ((U * U : ℕ) : ℝ) * ((U * U : ℕ) : ℝ) ≤ (N : ℝ) ^ (8 * θ) := by
    calc ((U * U : ℕ) : ℝ) * ((U * U : ℕ) : ℝ) ≤ (N : ℝ) ^ (4 * θ) * (N : ℝ) ^ (4 * θ) := by
          gcongr
      _ = (N : ℝ) ^ (8 * θ) := by rw [← Real.rpow_add (by linarith)]; ring_nf
  have h18 : (1 : ℝ) ≤ (N : ℝ) ^ (8 * θ) := Real.one_le_rpow (by linarith) (by linarith)
  have hMF0 : ∀ k, U * U < k → (MR U * Fv U) k = 0 :=
    fun k hk => af_mul_zero_of_gt (MR U) (Fv U) U U
      (fun n hn => by rw [MR_apply, M0_zero_of_gt U n hn]; simp)
      (fun n hn => by rw [Fv_apply, if_neg (by omega)]) k hk
  refine ⟨fun k => -(((MR U * Fv U) k : ℝ) : ℂ), fun k => ((M0 U k : ℤ) : ℂ),
    fun a => (((1 - M0 U * ZZ) a : ℤ) : ℂ),
    fun b => ((ArithmeticFunction.vonMangoldt b - Fv U b : ℝ) : ℂ), fun _ => 0,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rcases hk with hk | hk
    · have hk' : (MR U * Fv U) k ≠ 0 := by
        intro h; apply hk; simp [h]
      have hk0 : k ≠ 0 := by rintro rfl; exact hk' (by simp)
      have hkU : k ≤ U * U := by
        by_contra h; push_neg at h; exact hk' (hMF0 k h)
      exact ⟨by omega, (show (k : ℝ) ≤ ((U * U : ℕ) : ℝ) by exact_mod_cast hkU).trans hUU⟩
    · have hk' : M0 U k ≠ 0 := by
        intro h; apply hk; simp [h]
      have hk0 : k ≠ 0 := by rintro rfl; exact hk' (by simp)
      have hkU : k ≤ U := by
        by_contra h; push_neg at h; exact hk' (M0_zero_of_gt U k h)
      refine ⟨by omega, ?_⟩
      have : k ≤ U * U := le_trans hkU (Nat.le_mul_of_pos_left U (by omega))
      exact (show (k : ℝ) ≤ ((U * U : ℕ) : ℝ) by exact_mod_cast this).trans hUU
  · intro k
    refine ⟨?_, ?_⟩
    · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
      by_cases h : (MR U * Fv U) k = 0
      · rw [h]; simp; linarith
      · have hkU : k ≤ U * U := by
          by_contra h'; push_neg at h'; exact h (hMF0 k h')
        have hb : |(MR U * Fv U) k| ≤ (k : ℝ) * k := by
          refine (af_abs_mul_le_R _ _ k).trans ?_
          have : ∀ p ∈ k.divisorsAntidiagonal, |MR U p.1| * |Fv U p.2| ≤ (k : ℝ) := by
            intro p hp
            have hp' := Nat.mem_divisorsAntidiagonal.1 hp
            have h2k : p.2 ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hp'.2) ⟨p.1, by rw [← hp'.1]; ring⟩
            have h1 : |MR U p.1| ≤ 1 := by
              rw [MR_apply]; exact_mod_cast M0_abs_le U p.1
            have h2 : |Fv U p.2| ≤ (k : ℝ) :=
              (Fv_abs_le U p.2).trans ((vonMangoldt_le_self p.2).trans (by exact_mod_cast h2k))
            calc |MR U p.1| * |Fv U p.2| ≤ 1 * (k : ℝ) :=
                  mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
              _ = k := one_mul _
          refine (Finset.sum_le_sum this).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hc : ((k.divisorsAntidiagonal.card : ℕ) : ℝ) ≤ k := by
            rw [← Nat.map_div_right_divisors, Finset.card_map]
            exact_mod_cast Nat.card_divisors_le_self k
          exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
        refine hb.trans ?_
        have hk' : (k : ℝ) ≤ ((U * U : ℕ) : ℝ) := by exact_mod_cast hkU
        calc (k : ℝ) * k ≤ ((U * U : ℕ) : ℝ) * ((U * U : ℕ) : ℝ) := by gcongr
          _ ≤ _ := hU4
    · rw [Complex.norm_intCast]
      have : |((M0 U k : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast M0_abs_le U k
      linarith
  · intro a ha
    have haU : a ≤ U := Nat.le_floor ha
    refine ⟨?_, ?_⟩
    · have := R_vanish U a (by omega)
      simp only [ZZ]
      rw [this]; simp
    · simp [Fv_apply, haU]
  · intro a ha
    have hτa := tau_le_4N ε hε Cd hCd hτ N a ha
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_intCast]
      have h1 := oneSub_abs_le U a
      have h1' : |(((1 - M0 U * ZZ) a : ℤ) : ℝ)| ≤ 1 + ((a.divisors.card : ℕ) : ℝ) := by
        exact_mod_cast h1
      have : (0 : ℝ) ≤ 4 ^ ε / ε * (N : ℝ) ^ ε := by positivity
      nlinarith
    · rw [Complex.norm_real, Real.norm_eq_abs]
      have h1 : |ArithmeticFunction.vonMangoldt a - Fv U a| ≤ ArithmeticFunction.vonMangoldt a := by
        rw [Fv_apply]; split_ifs
        · simp
        · simp; exact (abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg).le
      have h2 : ArithmeticFunction.vonMangoldt a ≤ Real.log (4 * N) := by
        refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
        rcases Nat.eq_zero_or_pos a with rfl | ha0
        · simp; exact Real.log_nonneg (by linarith)
        · exact Real.log_le_log (by exact_mod_cast ha0) (by exact_mod_cast ha)
      have h3 : Real.log (4 * N) ≤ 4 ^ ε / ε * (N : ℝ) ^ ε := by
        refine (Real.log_le_rpow_div (by positivity) hε).trans (le_of_eq ?_)
        rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
      have : (0 : ℝ) ≤ Cd * 4 ^ ε * (N : ℝ) ^ ε := by positivity
      nlinarith
  · intro a a' _ _
    simp; positivity
  · intro n hn _
    have hnU : U < n := by omega
    have hv := congrArg (fun f : ArithmeticFunction ℝ => f n) (vaughan_vonMangoldt (MR U) (Fv U))
    simp only [sub_apply, add_apply] at hv
    rw [show Fv U n = 0 by rw [Fv_apply, if_neg (by omega)]] at hv
    have h1 : (MR U * Fv U * ZR) n = ∑ p ∈ n.divisorsAntidiagonal, (MR U * Fv U) p.1 := by
      rw [ArithmeticFunction.coe_mul_zeta_apply]
      exact (Nat.sum_divisorsAntidiagonal (fun i _ => (MR U * Fv U) i)).symm
    have h2 : (MR U * ArithmeticFunction.log) n
        = ∑ p ∈ n.divisorsAntidiagonal, ((M0 U p.1 : ℤ) : ℝ) * Real.log p.2 := by
      rw [ArithmeticFunction.mul_apply]; rfl
    have h3 : ((1 - MR U * ZR) * (ArithmeticFunction.vonMangoldt - Fv U)) n
        = ∑ p ∈ n.divisorsAntidiagonal, (((1 - M0 U * ZZ) p.1 : ℤ) : ℝ)
            * (ArithmeticFunction.vonMangoldt p.2 - Fv U p.2) := by
      rw [ArithmeticFunction.mul_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [alpha_cast]; rfl
    rw [h1, h2, h3] at hv
    have hreal : ArithmeticFunction.vonMangoldt n
        = ∑ p ∈ n.divisorsAntidiagonal, (-(MR U * Fv U) p.1 + ((M0 U p.1 : ℤ) : ℝ) * Real.log p.2)
          + ∑ p ∈ n.divisorsAntidiagonal, (((1 - M0 U * ZZ) p.1 : ℤ) : ℝ)
            * (ArithmeticFunction.vonMangoldt p.2 - Fv U p.2) := by
      rw [hv, Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring
    simp only []
    rw [hreal]
    simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_sub, Complex.ofReal_intCast, add_zero]

/-- squares up to `U^2` -/
def sqS (U : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≤ U * U then sqInd n else 0, by simp [sqInd_apply]⟩

lemma sqS_apply (U n : ℕ) : sqS U n = if n ≤ U * U then sqInd n else 0 := rfl

lemma sqS_abs_le (U n : ℕ) : |sqS U n| ≤ 1 := by
  rw [sqS_apply, sqInd_apply]; split_ifs <;> simp

lemma sqL_apply (U d : ℕ) :
    (sqInd - sqS U) d = if (d ≠ 0 ∧ IsSquare d ∧ U * U < d) then 1 else 0 := by
  rw [sub_apply, sqS_apply, sqInd_apply]
  by_cases h1 : d ≤ U * U
  · rw [if_pos h1]; simp only [sub_self]; rw [if_neg (by omega)]
  · rw [if_neg h1]; simp only [sub_zero]
    by_cases h2 : d ≠ 0 ∧ IsSquare d
    · rw [if_pos h2, if_pos ⟨h2.1, h2.2, by omega⟩]
    · rw [if_neg h2, if_neg (fun h => h2 ⟨h.1, h.2.1⟩)]

lemma vaughan_liouville (M S : ArithmeticFunction ℤ) :
    (ArithmeticFunction.liouville : ArithmeticFunction ℤ)
      = ((ArithmeticFunction.moebius - M) * S) * (1 - M * ZZ) + M * S + M * S
        - (M * M * S) * ZZ + ArithmeticFunction.moebius * (sqInd - S) := by
  have hl := liouville_eq_moebius_mul_sqInd
  have hv := vaughan_moebius M
  linear_combination hl + S * hv

/-- the large-square error term is small on average -/
lemma sqL_count (U N n : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ 2 * N) :
    ∑ d ∈ n.divisors, (sqInd - sqS U) d ≤ (((Ioc U (2 * N)).filter (fun v => v ^ 2 ∣ n)).card : ℤ) := by
  simp only [sqL_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsub : n.divisors.filter (fun d => d ≠ 0 ∧ IsSquare d ∧ U * U < d)
      ⊆ ((Ioc U (2 * N)).filter (fun v => v ^ 2 ∣ n)).image (fun v => v ^ 2) := by
    intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdn, _⟩, hd0, ⟨r, hr⟩, hUd⟩ := hd
    simp only [mem_image, mem_filter, mem_Ioc]
    have hr0 : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; simp at hr; exact absurd hr hd0
      · exact h
    have hrU : U < r := by
      by_contra h; push_neg at h
      have := Nat.mul_le_mul h h
      omega
    have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdn
    have hrd : r ≤ d := by rw [hr]; exact Nat.le_mul_of_pos_left r hr0
    refine ⟨r, ⟨⟨hrU, by omega⟩, ?_⟩, ?_⟩
    · rw [sq, ← hr]; exact hdn
    · rw [sq, hr]
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  exact_mod_cast this

theorem dec_liouville : HasDec (fun n => ((ArithmeticFunction.liouville n : ℝ) : ℂ)) := by
  intro θ hθ hθ1 ε hε
  obtain ⟨Cd, hCd, hτ⟩ := tau_bound ε hε
  refine ⟨6 + 2 * (Cd * 4 ^ ε), 2, fun N hN => ?_⟩
  obtain ⟨hU, hUN, hNθ, hU1, hU2⟩ := U_facts N hN θ hθ hθ1
  set U := ⌊(N : ℝ) ^ θ⌋₊ with hUdef
  set M := M0 U with hMdef
  set S := sqS U with hSdef
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNε : 1 ≤ (N : ℝ) ^ ε := Real.one_le_rpow (by linarith) hε.le
  have hUθ : ∀ m : ℕ, ((U ^ m : ℕ) : ℝ) ≤ (N : ℝ) ^ ((m : ℝ) * θ) := by
    intro m
    push_cast
    calc (U : ℝ) ^ m ≤ ((N : ℝ) ^ θ) ^ m := by gcongr
      _ = (N : ℝ) ^ ((m : ℝ) * θ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; ring_nf
  have hU3 : U * U * U < N := by
    have h := hUθ 3
    have h2 : (N : ℝ) ^ ((3 : ℕ) * θ) < N := by
      calc (N : ℝ) ^ ((3 : ℕ) * θ) < (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by push_cast; linarith)
        _ = N := by simp
    have : ((U ^ 3 : ℕ) : ℝ) < N := lt_of_le_of_lt h (by exact_mod_cast h2)
    have : U ^ 3 < N := by exact_mod_cast this
    calc U * U * U = U ^ 3 := by ring
      _ < N := this
  have hU4 : (((U * U) * (U * U) : ℕ) : ℝ) ≤ (N : ℝ) ^ (4 * θ) := by
    have := hUθ 4
    rw [show (U * U) * (U * U) = U ^ 4 by ring]
    refine this.trans (le_of_eq ?_); push_cast; ring_nf
  have hU8 : (((U * U) * (U * U) : ℕ) : ℝ) * (((U * U) * (U * U) : ℕ) : ℝ) ≤ (N : ℝ) ^ (8 * θ) := by
    calc _ ≤ (N : ℝ) ^ (4 * θ) * (N : ℝ) ^ (4 * θ) := by gcongr
      _ = (N : ℝ) ^ (8 * θ) := by rw [← Real.rpow_add hNpos]; ring_nf
  have hMM0 : ∀ k, U * U < k → (M * M) k = 0 :=
    fun k hk => af_mul_zero_of_gt M M U U (fun n hn => M0_zero_of_gt U n hn)
      (fun n hn => M0_zero_of_gt U n hn) k hk
  have hS0 : ∀ k, U * U < k → S k = 0 := fun k hk => by rw [hSdef, sqS_apply, if_neg (by omega)]
  have hMMS0 : ∀ k, (U * U) * (U * U) < k → (M * M * S) k = 0 :=
    fun k hk => af_mul_zero_of_gt (M * M) S (U * U) (U * U) hMM0 hS0 k hk
  have hMS0 : ∀ k, U * (U * U) < k → (M * S) k = 0 :=
    fun k hk => af_mul_zero_of_gt M S U (U * U) (fun n hn => M0_zero_of_gt U n hn) hS0 k hk
  refine ⟨fun k => -(((M * M * S) k : ℤ) : ℂ), fun _ => 0,
    fun a => ((((ArithmeticFunction.moebius - M) * S) a : ℤ) : ℂ),
    fun b => (((1 - M * ZZ) b : ℤ) : ℂ),
    fun n => (((ArithmeticFunction.moebius * (sqInd - S)) n : ℤ) : ℂ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have hk' : (M * M * S) k ≠ 0 := by
      rcases hk with hk | hk
      · intro h; apply hk; simp [h]
      · exact absurd rfl hk
    have hk0 : k ≠ 0 := by rintro rfl; exact hk' (by simp)
    have hkU : k ≤ (U * U) * (U * U) := by
      by_contra h; push_neg at h; exact hk' (hMMS0 k h)
    exact ⟨by omega, (show (k : ℝ) ≤ (((U * U) * (U * U) : ℕ) : ℝ) by exact_mod_cast hkU).trans hU4⟩
  · intro k
    refine ⟨?_, by simp; positivity⟩
    rw [norm_neg, Complex.norm_intCast]
    by_cases h : (M * M * S) k = 0
    · simp [h]; positivity
    · have hkU : k ≤ (U * U) * (U * U) := by
        by_contra h'; push_neg at h'; exact h (hMMS0 k h')
      have hb : |(M * M * S) k| ≤ (k : ℤ) * k := by
        refine (af_abs_mul_le _ _ k).trans ?_
        have : ∀ p ∈ k.divisorsAntidiagonal, |(M * M) p.1| * |S p.2| ≤ (k : ℤ) := by
          intro p hp
          have hp' := Nat.mem_divisorsAntidiagonal.1 hp
          have h1k : p.1 ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hp'.2) ⟨p.2, hp'.1.symm⟩
          have h1 : |(M * M) p.1| ≤ (k : ℤ) :=
            ((MM_abs_le U p.1).trans (card_divisors_le p.1)).trans (by exact_mod_cast h1k)
          have h2 : |S p.2| ≤ 1 := sqS_abs_le U p.2
          calc |(M * M) p.1| * |S p.2| ≤ (k : ℤ) * 1 :=
                mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
            _ = k := mul_one _
        refine (Finset.sum_le_sum this).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc : ((k.divisorsAntidiagonal.card : ℕ) : ℤ) ≤ k := by
          rw [← Nat.map_div_right_divisors, Finset.card_map]
          exact_mod_cast Nat.card_divisors_le_self k
        exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
      have hb' : |((M * M * S) k : ℝ)| ≤ (k : ℝ) * k := by exact_mod_cast hb
      refine hb'.trans ?_
      have hk' : (k : ℝ) ≤ (((U * U) * (U * U) : ℕ) : ℝ) := by exact_mod_cast hkU
      calc (k : ℝ) * k ≤ (((U * U) * (U * U) : ℕ) : ℝ) * (((U * U) * (U * U) : ℕ) : ℝ) := by
            gcongr
        _ ≤ _ := hU8
  · intro a ha
    have haU : a ≤ U := Nat.le_floor ha
    refine ⟨?_, ?_⟩
    · have : ((ArithmeticFunction.moebius - M) * S) a = 0 := by
        rw [ArithmeticFunction.mul_apply]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp' := Nat.mem_divisorsAntidiagonal.1 hp
        have h1k : p.1 ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero hp'.2) ⟨p.2, hp'.1.symm⟩
        have : (ArithmeticFunction.moebius - M) p.1 = 0 := by
          simp [sub_apply, hMdef, M0_apply, show p.1 ≤ U by omega]
        rw [this, zero_mul]
      simp [this]
    · have := R_vanish U a (by omega)
      simp only [ZZ, hMdef]
      rw [this]; simp
  · intro a ha
    have hτa := tau_le_4N ε hε Cd hCd hτ N a ha
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_intCast]
      have h1 : |((ArithmeticFunction.moebius - M) * S) a| ≤ 2 * (a.divisors.card : ℤ) := by
        refine (af_abs_mul_le _ _ a).trans ?_
        have : ∀ p ∈ a.divisorsAntidiagonal, |(ArithmeticFunction.moebius - M) p.1| * |S p.2| ≤ 2 := by
          intro p _
          have h1 : |(ArithmeticFunction.moebius - M) p.1| ≤ 2 := by
            rw [sub_apply]
            refine (abs_sub _ _).trans ?_
            have := @ArithmeticFunction.abs_moebius_le_one p.1
            have := M0_abs_le U p.1
            linarith
          have h2 := sqS_abs_le U p.2
          calc _ ≤ 2 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
            _ = 2 := by ring
        refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
        rw [Finset.sum_const, nsmul_eq_mul, ← Nat.map_div_right_divisors, Finset.card_map]; ring
      have h1' : |((((ArithmeticFunction.moebius - M) * S) a : ℤ) : ℝ)|
          ≤ 2 * ((a.divisors.card : ℕ) : ℝ) := by exact_mod_cast h1
      nlinarith
    · rw [Complex.norm_intCast]
      have h1 := oneSub_abs_le U a
      have h1' : |(((1 - M * ZZ) a : ℤ) : ℝ)| ≤ 1 + ((a.divisors.card : ℕ) : ℝ) := by
        exact_mod_cast h1
      nlinarith
  · intro a a' ha ha'
    have hpt : ∀ n ∈ Ico a a', ‖((((ArithmeticFunction.moebius * (sqInd - S)) n : ℤ)) : ℂ)‖
        ≤ ((((Ioc U (2 * N)).filter (fun v => v ^ 2 ∣ n)).card : ℕ) : ℝ) := by
      intro n hn
      rw [mem_Ico] at hn
      rw [Complex.norm_intCast]
      have h1 : |(ArithmeticFunction.moebius * (sqInd - S)) n|
          ≤ ∑ d ∈ n.divisors, (sqInd - S) d := by
        refine (af_abs_mul_le _ _ n).trans ?_
        rw [Nat.sum_divisorsAntidiagonal' (fun i j =>
          |ArithmeticFunction.moebius i| * |(sqInd - S) j|)]
        refine Finset.sum_le_sum fun d _ => ?_
        have hm := @ArithmeticFunction.abs_moebius_le_one (n / d)
        have hs : |(sqInd - S) d| = (sqInd - S) d := by
          rw [hSdef, sqL_apply]; split_ifs <;> simp
        rw [hs]
        have hs0 : 0 ≤ (sqInd - S) d := by rw [hSdef, sqL_apply]; split_ifs <;> simp
        nlinarith [abs_nonneg (ArithmeticFunction.moebius (n / d))]
      have h2 := sqL_count U N n (by omega) (by omega)
      have h3 : |(ArithmeticFunction.moebius * (sqInd - S)) n|
          ≤ (((Ioc U (2 * N)).filter (fun v => v ^ 2 ∣ n)).card : ℤ) := h1.trans h2
      exact_mod_cast h3
    refine (Finset.sum_le_sum hpt).trans ?_
    have hsub : Ico a a' ⊆ Icc 1 (2 * N) := by
      intro n hn; simp only [mem_Ico, mem_Icc] at hn ⊢; omega
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun n => ((((Ioc U (2 * N)).filter (fun v => v ^ 2 ∣ n)).card : ℕ) : ℝ))
      (fun _ _ _ => by positivity)
    have h2 := square_tail (2 * N) U hU1
    refine h1.trans (h2.trans ?_)
    -- 2N / U ≤ 4 N^{1-θ} ≤ C N^{1-θ/2}
    have hUr : (0 : ℝ) < U := by exact_mod_cast hU1
    have h3 : ((2 * N : ℕ) : ℝ) / U ≤ 4 * (N : ℝ) ^ (1 - θ) := by
      rw [div_le_iff₀ hUr]
      have e : (N : ℝ) ^ (1 - θ) * (N : ℝ) ^ θ = N := by rw [← Real.rpow_add hNpos]; simp
      have : (0 : ℝ) ≤ (N : ℝ) ^ (1 - θ) := by positivity
      push_cast
      nlinarith
    have h4 : (N : ℝ) ^ (1 - θ) ≤ (N : ℝ) ^ (1 - θ / 2) := rpow_mono_exp N (by omega) (by linarith)
    have h5 : (0 : ℝ) ≤ (N : ℝ) ^ (1 - θ / 2) := by positivity
    have h6 : (0 : ℝ) ≤ 2 * (Cd * 4 ^ ε) := by positivity
    nlinarith
  · intro n hn _
    have hnU : U * (U * U) < n := by
      have : U * (U * U) = U * U * U := by ring
      omega
    have hv := congrArg (fun f : ArithmeticFunction ℤ => f n) (vaughan_liouville M S)
    simp only [sub_apply, add_apply] at hv
    rw [hMS0 n hnU] at hv
    have h1 : ∑ p ∈ n.divisorsAntidiagonal,
        (-(((M * M * S) p.1 : ℤ) : ℂ) + (fun _ => (0 : ℂ)) p.1 * ((Real.log p.2 : ℝ) : ℂ))
        = -(((M * M * S * ZZ) n : ℤ) : ℂ) := by
      rw [ArithmeticFunction.coe_mul_zeta_apply, Int.cast_sum, ← Finset.sum_neg_distrib]
      simp only [zero_mul, add_zero]
      exact Nat.sum_divisorsAntidiagonal (fun i _ => -(((M * M * S) i : ℤ) : ℂ))
    have h2 : ∑ p ∈ n.divisorsAntidiagonal,
        ((((ArithmeticFunction.moebius - M) * S) p.1 : ℤ) : ℂ) * (((1 - M * ZZ) p.2 : ℤ) : ℂ)
        = (((((ArithmeticFunction.moebius - M) * S) * (1 - M * ZZ)) n : ℤ) : ℂ) := by
      rw [ArithmeticFunction.mul_apply]; push_cast; rfl
    simp only []
    rw [h1, h2]
    rw [show (((ArithmeticFunction.liouville n : ℤ) : ℝ) : ℂ) = ((ArithmeticFunction.liouville n : ℤ) : ℂ)
      by push_cast; rfl, hv]
    push_cast
    ring

/-- `log x ≤ 8 x^{1/8}` style bound used repeatedly. -/
lemma log_le_rpow (x : ℝ) (hx : 0 ≤ x) (δ : ℝ) (hδ : 0 < δ) : Real.log x ≤ x ^ δ / δ :=
  Real.log_le_rpow_div hx hδ

lemma ps_tail (N : ℕ) (hN : 1 ≤ N) :
    8 * Real.sqrt (2 * N) * (Real.log (2 * N)) ^ 2 ≤ 1024 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2N : (0 : ℝ) ≤ 2 * N := by positivity
  have hl0 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have hl := Real.log_le_rpow_div h2N (show (0:ℝ) < 1/8 by norm_num)
  have hl' : Real.log (2 * N) ≤ 8 * (2 * (N:ℝ)) ^ ((1:ℝ)/8) := by
    have : (2 * (N:ℝ)) ^ ((1:ℝ)/8) / (1/8) = 8 * (2 * (N:ℝ)) ^ ((1:ℝ)/8) := by ring
    linarith
  have hsq : Real.sqrt (2 * N) = (2 * (N:ℝ)) ^ ((1:ℝ)/2) := Real.sqrt_eq_rpow _
  have hpow : (Real.log (2 * N)) ^ 2 ≤ 64 * (2 * (N:ℝ)) ^ ((1:ℝ)/4) := by
    have h0 : 0 ≤ 8 * (2 * (N:ℝ)) ^ ((1:ℝ)/8) := by positivity
    calc (Real.log (2 * N)) ^ 2 ≤ (8 * (2 * (N:ℝ)) ^ ((1:ℝ)/8)) ^ 2 := by gcongr
      _ = 64 * ((2 * (N:ℝ)) ^ ((1:ℝ)/8)) ^ (2:ℕ) := by ring
      _ = 64 * (2 * (N:ℝ)) ^ ((1:ℝ)/4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h2N]; norm_num
  have hprod : Real.sqrt (2 * N) * (Real.log (2 * N)) ^ 2 ≤ 64 * (2 * (N:ℝ)) ^ ((3:ℝ)/4) := by
    rw [hsq]
    calc (2 * (N:ℝ)) ^ ((1:ℝ)/2) * (Real.log (2 * N)) ^ 2
        ≤ (2 * (N:ℝ)) ^ ((1:ℝ)/2) * (64 * (2 * (N:ℝ)) ^ ((1:ℝ)/4)) := by gcongr
      _ = 64 * ((2 * (N:ℝ)) ^ ((1:ℝ)/2) * (2 * (N:ℝ)) ^ ((1:ℝ)/4)) := by ring
      _ = 64 * (2 * (N:ℝ)) ^ ((3:ℝ)/4) := by rw [← Real.rpow_add (by linarith)]; norm_num
  have h2 : (2 * (N:ℝ)) ^ ((3:ℝ)/4) ≤ 2 * (N:ℝ) ^ ((3:ℝ)/4) := by
    rw [Real.mul_rpow (by norm_num) (by linarith)]
    have : (2:ℝ) ^ ((3:ℝ)/4) ≤ 2 := by
      calc (2:ℝ) ^ ((3:ℝ)/4) ≤ (2:ℝ) ^ (1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := by simp
    gcongr
  nlinarith

theorem goal_primeInd (Φ : ℕ → ℝ) (D : ℕ)
    (h : Goal Φ (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) D) :
    Goal Φ (fun n => (((if n.Prime then 1 else 0 : ℝ)) : ℂ)) D := by
  obtain ⟨c, hc, C, N₀, hb⟩ := h
  set c' := min c (1/4) with hc'
  have hc'0 : 0 < c' := lt_min hc (by norm_num)
  refine ⟨c', hc'0, 3 * max C 0 + 1024, max N₀ 3, fun N hN a a' ha ha' R hR => ?_⟩
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : 1 ≤ N := by omega
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hpos : 0 ≤ (N:ℝ) ^ (1 - c') := by positivity
  have hcmp : (N:ℝ) ^ (1 - c) ≤ (N:ℝ) ^ (1 - c') :=
    rpow_mono_exp N hN1 (by linarith [min_le_left c (1/4)])
  have hcmp2 : (N:ℝ) ^ ((3:ℝ)/4) ≤ (N:ℝ) ^ (1 - c') :=
    rpow_mono_exp N hN1 (by linarith [min_le_right c (1/4)])
  rcases le_or_gt a a' with haa | haa
  · set g : ℕ → ℂ := fun n => Spec.e (Φ n + R.eval (n : ℝ)) with hg
    have hg1 : ∀ n, ‖g n‖ ≤ 1 := fun n => (e_norm _).le
    have hB : ∀ t, a ≤ t → t ≤ a' →
        ‖∑ n ∈ Finset.Ico a t, (ArithmeticFunction.vonMangoldt n : ℂ) * g n‖ ≤ C * (N:ℝ) ^ (1 - c) :=
      fun t _ ht => hb N (le_trans (le_max_left _ _) hN) a t ha (le_trans ht ha') R hR
    have := partial_summation_primes_of_le g hg1 N a a' hN3 ha ha' haa _ hB
    have hsum : ∑ n ∈ Ico a a', (((if n.Prime then 1 else 0 : ℝ)) : ℂ) * Spec.e (Φ n + R.eval (n : ℝ))
        = ∑ n ∈ Finset.Ico a a', (if n.Prime then (1 : ℂ) else 0) * g n := by
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> simp [hg]
    rw [hsum]
    refine this.trans ?_
    have h1 := ps_tail N hN1
    have h2 : C * (N:ℝ) ^ (1 - c) ≤ max C 0 * (N:ℝ) ^ (1 - c') := by
      calc C * (N:ℝ) ^ (1 - c) ≤ max C 0 * (N:ℝ) ^ (1 - c) := by
            gcongr; exact le_max_left _ _
        _ ≤ max C 0 * (N:ℝ) ^ (1 - c') := by gcongr
    nlinarith
  · rw [Finset.Ico_eq_empty (by omega)]
    simp only [Finset.sum_empty, norm_zero]
    have : 0 ≤ max C 0 := le_max_right _ _
    positivity

end PA

/-- PR "required average", first bullet: the single estimate with exponent `u`. -/
def SingleEst (b : ℕ) (P : Polynomial ℤ) (γ : ℝ) (u : ℝ) : Prop :=
  ∀ D : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (X : ℝ) ^ u →
    ∀ a a' : ℕ, X ≤ a → a' ≤ 2 * X → ∀ R : Polynomial ℝ, R.natDegree ≤ D →
      ‖∑ x ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval ((k * x : ℕ) : ℤ)) : ℝ) + R.eval (x : ℝ))‖
        ≤ C * (X : ℝ) ^ (1 - c)

/-- PR "required average", second bullet: the pair estimate for `K ≥ X^u` (mean over
independent `k₁, k₂ ∈ [K, 2K)`, intervals and twists depending freely on the pair). -/
def PairEst (b : ℕ) (P : Polynomial ℤ) (γ : ℝ) (u : ℝ) : Prop :=
  ∀ D : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ∀ K : ℕ, (X : ℝ) ^ u ≤ K → K ≤ X →
    ∀ a a' : ℕ → ℕ → ℕ, (∀ k₁ k₂, X ≤ a k₁ k₂ ∧ a' k₁ k₂ ≤ 2 * X) →
    ∀ R : ℕ → ℕ → Polynomial ℝ, (∀ k₁ k₂, (R k₁ k₂).natDegree ≤ D) →
      ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
        ‖∑ x ∈ Ico (a k₁ k₂) (a' k₁ k₂),
          Spec.e (γ * (Spec.sb b (P.eval ((k₁ * x : ℕ) : ℤ)) : ℝ)
            - γ * (Spec.sb b (P.eval ((k₂ * x : ℕ) : ℤ)) : ℝ) + (R k₁ k₂).eval (x : ℝ))‖
        ≤ C * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c)

/-- PR "Arithmetic assembly": the single estimate (some `u₀ > 0`) and the pair estimate
(every `u > 0`) give the conclusion of `H4.Spec.primes` for every weight. -/
theorem primes_of_single_pair (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (u₀ : ℝ) (hu₀ : 0 < u₀)
    (hS : SingleEst b P γ u₀) (hP : ∀ u : ℝ, 0 < u → PairEst b P γ u)
    (w : Spec.Weight) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : Polynomial ℝ, R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', (w.f n : ℂ) * Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c) := by
  set Φ : ℕ → ℝ := fun n => γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) with hΦ
  have hS' : PA.SE Φ u₀ := hS
  have hP' : ∀ u : ℝ, 0 < u → PA.PE Φ u := hP
  have key : PA.Goal Φ (fun n => (w.f n : ℂ)) D := by
    cases w with
    | one =>
      have := PA.goal_one Φ u₀ hu₀ hS' D
      simpa [PA.Goal, Spec.Weight.f] using this
    | vonMangoldt =>
      exact PA.goal_of_dec Φ u₀ hu₀ hS' hP' _ PA.dec_vonMangoldt D
    | primeInd =>
      exact PA.goal_primeInd Φ D (PA.goal_of_dec Φ u₀ hu₀ hS' hP' _ PA.dec_vonMangoldt D)
    | moebius =>
      exact PA.goal_of_dec Φ u₀ hu₀ hS' hP' _ PA.dec_moebius D
    | liouville =>
      exact PA.goal_of_dec Φ u₀ hu₀ hS' hP' _ PA.dec_liouville D
  exact key

end H4
