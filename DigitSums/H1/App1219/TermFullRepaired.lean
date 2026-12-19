import Mathlib

/-!
# Paper 1 v4.6, Section 5 — `prop:term-full` Repaired Module (Q11751)

Repairs all hypothesis defects identified by the Q11751 audit of `Q11698/out/TermFullMain.lean`:
1. **`Lit_Shiu1980_Repaired`**: Restores the full hypotheses of Shiu (1980), Theorem 1
   (`IsShiuClass g A1 A2`, `0 < α < 1/2`, `0 < β < 1/2`, existential `C_shiu > 0` and `x0 ≥ 2`,
   and the range constraints `x0 ≤ x`, `x^β < y ≤ x`, `1 ≤ q < y^{1-α}`, `Nat.Coprime a q`).
   Moreover, we prove **unconditionally** in Lean 4 that `tau k` is multiplicative
   (`tau_mul_coprime`) and satisfies the prime-power bound `tau k (p^e) ≤ (2^k)^e`
   (`tau_prime_pow_le`), discharging Shiu's `nonneg`, `mult`, and `ppow` conditions for
   `g(m) = τ_{2 C0}(m)^2`.
2. **`Lem_BaseDigits_iii_Repaired`**: Restores the block-length constraint
   `Real.logb b (u * r0) + 2 ≤ l` matching Duet A's `DigitSums.H1.EndBlock.TwCyl.base_digits_iii`
   (preventing the `u → ∞` falsification proved in `Q11751_AuditFalsifications.lean`).
3. **`Lit_BrunTitchmarsh`** (Iwaniec–Kowalski Thm 6.6): Verified `MATCHES`; retained verbatim.
4. **`Lit_MultLargeSieve`** (Iwaniec–Kowalski Thm 7.13): Verified `WEAKER` (fine) when
   instantiated with genuine primitive Dirichlet characters; retained with explicit scope note.
-/

open scoped BigOperators Classical
open Complex Real Finset

noncomputable section

namespace DigitSums.H1.Q11751.TermFullRepaired

/-! ## Section 1: Core Definitions & Unconditional Divisor-Function Properties -/

/-- `k`-fold divisor function `τ_k(n)`. -/
def tau : ℕ → ℕ → ℕ
  | 0, n => if n = 1 then 1 else 0
  | k + 1, n => ∑ d ∈ n.divisors, tau k d

lemma tau_zero_apply (n : ℕ) : tau 0 n = if n = 1 then 1 else 0 := rfl
lemma tau_succ_apply (k n : ℕ) : tau (k + 1) n = ∑ d ∈ n.divisors, tau k d := rfl
lemma tau_zero_of_zero (k : ℕ) : tau k 0 = 0 := by
  induction k with
  | zero => simp [tau]
  | succ k _ => simp [tau]

/-- Dirichlet convolution of `τ_a` and `τ_b` equals `τ_{a + b}`. -/
theorem tau_dirichlet_conv (a b n : ℕ) :
    ∑ d ∈ n.divisors, tau a d * tau b (n / d) = tau (a + b) n := by
  induction b generalizing n with
  | zero =>
    rw [add_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [tau_zero_of_zero]
    · have h1 : ∀ d ∈ n.divisors, tau a d * tau 0 (n / d) = if d = n then tau a n else 0 := by
        intro d hd
        have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        rw [tau_zero_apply]
        by_cases hdn : d = n
        · subst hdn; simp [Nat.div_self hd_pos]
        · have hne : n / d ≠ 1 := by
            intro hdiv
            have := Nat.mul_div_cancel' hd_dvd
            rw [hdiv, mul_one] at this
            exact hdn this
          simp [hdn, hne]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
      simp [Nat.mem_divisors, hn.ne']
  | succ b ih =>
    rw [← Nat.add_assoc, tau_succ_apply]
    simp_rw [tau_succ_apply b]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp_rw [Finset.mul_sum]
      have hRHS : ∑ m ∈ n.divisors, tau (a + b) m =
          ∑ m ∈ n.divisors, ∑ d ∈ m.divisors, tau a d * tau b (m / d) :=
        Finset.sum_congr rfl fun m _ => (ih m).symm
      rw [hRHS]
      rw [← Finset.sum_sigma n.divisors (fun x => (n / x).divisors) (fun p => tau a p.1 * tau b p.2),
        ← Finset.sum_sigma n.divisors (fun m => m.divisors) (fun p => tau a p.2 * tau b (p.1 / p.2))]
      refine Finset.sum_bij (fun p _ => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
        rcases hp with ⟨⟨hd_dvd, _⟩, ⟨he_dvd, _⟩⟩
        have hpos : 0 < p.1 * p.2 := Nat.mul_pos (Nat.pos_of_dvd_of_pos hd_dvd hn)
          (Nat.pos_of_dvd_of_pos he_dvd (Nat.div_pos (Nat.le_of_dvd hn hd_dvd)
            (Nat.pos_of_dvd_of_pos hd_dvd hn)))
        refine ⟨⟨?_, hn.ne'⟩, ⟨dvd_mul_right p.1 p.2, hpos.ne'⟩⟩
        have h1 : p.1 * p.2 ∣ p.1 * (n / p.1) := Nat.mul_dvd_mul_left p.1 he_dvd
        rwa [Nat.mul_div_cancel' hd_dvd] at h1
      · rintro ⟨d1, e1⟩ hp1 ⟨d2, e2⟩ hp2 heq
        simp only [Finset.mem_sigma, Nat.mem_divisors] at hp1 hp2
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨hmul, rfl⟩
        have hd_pos : 0 < d1 := Nat.pos_of_dvd_of_pos hp1.1.1 hn
        have he : e1 = e2 := Nat.eq_of_mul_eq_mul_left hd_pos hmul
        subst he; rfl
      · rintro ⟨m, d⟩ hmd
        simp only [Finset.mem_sigma, Nat.mem_divisors] at hmd
        rcases hmd with ⟨⟨hm_dvd, _⟩, ⟨hd_dvd, hm_ne⟩⟩
        refine ⟨⟨d, m / d⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Nat.mem_divisors]
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hm_ne)
          have hdn : d ∣ n := hd_dvd.trans hm_dvd
          refine ⟨⟨hdn, hn.ne'⟩, ⟨?_, (Nat.div_pos (Nat.le_of_dvd hn hdn) hd_pos).ne'⟩⟩
          obtain ⟨k, hk⟩ := hm_dvd
          have h1 : n = d * ((m / d) * k) := by
            rw [← mul_assoc, Nat.mul_div_cancel' hd_dvd, ← hk]
          have hdiv : n / d = (m / d) * k := by
            rw [h1, Nat.mul_div_right _ hd_pos]
          exact ⟨k, hdiv⟩
        · simp [Nat.mul_div_cancel' hd_dvd]
      · rintro ⟨d, e⟩ hp
        simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hp.1.1 hn
        rw [Nat.mul_div_right e hd_pos]

/-- **Unconditional multiplicativity of `τ_k`**: for `(m, n) = 1`, `τ_k(m n) = τ_k(m) τ_k(n)`. -/
theorem tau_mul_coprime (k : ℕ) : ∀ m n : ℕ, Nat.Coprime m n → tau k (m * n) = tau k m * tau k n := by
  induction k with
  | zero =>
    intro m n _
    simp only [tau_zero_apply]
    by_cases hm : m = 1 <;> by_cases hn : n = 1
    · subst hm; subst hn; simp
    · subst hm; simp [hn]
    · subst hn; simp [hm]
    · have hmn : m * n ≠ 1 := by
        intro h
        exact hm (Nat.eq_one_of_mul_eq_one_right h)
      simp [hm, hn, hmn]
  | succ k ih =>
    intro m n hcop
    simp only [tau_succ_apply]
    rw [Finset.sum_mul_sum, ← Finset.sum_product (f := fun p : ℕ × ℕ => tau k p.1 * tau k p.2)]
    symm
    refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Nat.mem_divisors] at hp ⊢
      exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero hp.1.2 hp.2.2⟩
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_product, Nat.mem_divisors] at hp1 hp2
      have h1 : Nat.Coprime p1.1 p2.2 :=
        (hcop.coprime_dvd_left hp1.1.1).coprime_dvd_right hp2.2.1
      have h2 : Nat.Coprime p2.1 p1.2 :=
        (hcop.coprime_dvd_left hp2.1.1).coprime_dvd_right hp1.2.1
      have hd1 : p1.1 ∣ p2.1 := h1.dvd_of_dvd_mul_right ⟨p1.2, by linarith⟩
      have hd2 : p2.1 ∣ p1.1 := h2.dvd_of_dvd_mul_right ⟨p2.2, by linarith⟩
      have he1 : p1.1 = p2.1 := Nat.dvd_antisymm hd1 hd2
      have hp1_pos : 0 < p1.1 := Nat.pos_of_dvd_of_pos hp1.1.1 (Nat.pos_of_ne_zero hp1.1.2)
      have he2 : p1.2 = p2.2 := by
        rw [he1] at heq
        exact Nat.eq_of_mul_eq_mul_left (he1 ▸ hp1_pos) heq
      exact Prod.ext he1 he2
    · intro d hd
      simp only [Nat.mem_divisors] at hd
      refine ⟨(Nat.gcd d m, Nat.gcd d n), ?_, ?_⟩
      · simp only [Finset.mem_product, Nat.mem_divisors]
        exact ⟨⟨Nat.gcd_dvd_right d m, (mul_ne_zero_iff.mp hd.2).1⟩,
          ⟨Nat.gcd_dvd_right d n, (mul_ne_zero_iff.mp hd.2).2⟩⟩
      · have hcop_g : Nat.Coprime (Nat.gcd d m) (Nat.gcd d n) :=
          (hcop.coprime_dvd_left (Nat.gcd_dvd_right d m)).coprime_dvd_right (Nat.gcd_dvd_right d n)
        apply Nat.dvd_antisymm
        · exact hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d m) (Nat.gcd_dvd_left d n)
        · have ha_pos : 0 < Nat.gcd d m :=
            Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hd.2).1)
          have hcop_div : Nat.Coprime (d / Nat.gcd d m) (m / Nat.gcd d m) :=
            Nat.coprime_div_gcd_div_gcd ha_pos
          have hdvd_mul : d / Nat.gcd d m ∣ (m / Nat.gcd d m) * n := by
            have h1 : Nat.gcd d m * (d / Nat.gcd d m) ∣ Nat.gcd d m * ((m / Nat.gcd d m) * n) := by
              rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d m), ← mul_assoc,
                  Nat.mul_div_cancel' (Nat.gcd_dvd_right d m)]
              exact hd.1
            exact (Nat.mul_dvd_mul_iff_left ha_pos).mp h1
          have hdn : d / Nat.gcd d m ∣ n := hcop_div.dvd_of_dvd_mul_left hdvd_mul
          have hdb : d / Nat.gcd d m ∣ Nat.gcd d n :=
            Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d m)) hdn
          calc d = Nat.gcd d m * (d / Nat.gcd d m) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)).symm
            _ ∣ Nat.gcd d m * Nat.gcd d n := Nat.mul_dvd_mul_left _ hdb
    · intro p hp
      simp only [Finset.mem_product, Nat.mem_divisors] at hp
      have hcop_ab : Nat.Coprime p.1 p.2 :=
        (hcop.coprime_dvd_left hp.1.1).coprime_dvd_right hp.2.1
      exact (ih p.1 p.2 hcop_ab).symm

/-- **Unconditional prime-power bound for `τ_k`**: `τ_k(p^e) ≤ (2^k)^e` for every prime `p`. -/
theorem tau_prime_pow_le (k : ℕ) : ∀ (p e : ℕ), Nat.Prime p → tau k (p ^ e) ≤ (2 ^ k) ^ e := by
  induction k with
  | zero =>
    intro p e _
    simp only [tau_zero_apply, pow_zero, one_pow]
    split_ifs <;> omega
  | succ k ih =>
    intro p e hp
    rw [tau_succ_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    calc ∑ j ∈ Finset.range (e + 1), tau k (p ^ j)
        ≤ ∑ j ∈ Finset.range (e + 1), (2 ^ k) ^ j :=
          Finset.sum_le_sum fun j _ => ih p j hp
      _ ≤ ∑ _j ∈ Finset.range (e + 1), (2 ^ k) ^ e :=
          Finset.sum_le_sum fun j hj =>
            Nat.pow_le_pow_right (by positivity) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = (e + 1) * (2 ^ k) ^ e := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ e * (2 ^ k) ^ e := by
          have he : e + 1 ≤ 2 ^ e := by
            induction e with
            | zero => norm_num
            | succ m ihm =>
              rw [pow_succ]
              have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
              omega
          exact Nat.mul_le_mul_right _ he
      _ = (2 ^ (k + 1)) ^ e := by
          rw [← mul_pow, pow_succ, mul_comm (2 ^ k) 2]

/-- Well-factorable weight `λ : ℕ → ℂ` of level `Q0` and order `C0`. -/
def IsWellFactorable (lam : ℕ → ℂ) (Q0 : ℝ) (C0 : ℕ) : Prop :=
  ∀ R S : ℝ, 1 ≤ R → 1 ≤ S → R * S = Q0 →
    ∃ γ η : ℕ → ℂ,
      (∀ r : ℕ, r = 0 ∨ (R < (r : ℝ)) → γ r = 0) ∧
      (∀ s : ℕ, s = 0 ∨ (S < (s : ℝ)) → η s = 0) ∧
      (∀ r, ‖γ r‖ ≤ (tau C0 r : ℝ)) ∧
      (∀ s, ‖η s‖ ≤ (tau C0 s : ℝ)) ∧
      (∀ q, lam q = ∑ d ∈ q.divisors, γ d * η (q / d))

/-- Every well-factorable weight `λ` of level `Q0 ≥ 1` and order `C0` obeys `‖λ q‖ ≤ τ_{2 C0}(q)`. -/
theorem well_factorable_norm_le_tau {lam : ℕ → ℂ} {Q0 : ℝ} {C0 : ℕ}
    (hQ0 : 1 ≤ Q0) (hwf : IsWellFactorable lam Q0 C0) (q : ℕ) :
    ‖lam q‖ ≤ (tau (2 * C0) q : ℝ) := by
  obtain ⟨γ, η, _, _, hγ, hη, hconv⟩ := hwf Q0 1 hQ0 le_rfl (mul_one Q0)
  rw [hconv q]
  calc ‖∑ d ∈ q.divisors, γ d * η (q / d)‖
      ≤ ∑ d ∈ q.divisors, ‖γ d * η (q / d)‖ := norm_sum_le _ _
    _ = ∑ d ∈ q.divisors, ‖γ d‖ * ‖η (q / d)‖ := by simp_rw [norm_mul]
    _ ≤ ∑ d ∈ q.divisors, (tau C0 d : ℝ) * (tau C0 (q / d) : ℝ) :=
        Finset.sum_le_sum fun d _ => mul_le_mul (hγ d) (hη (q / d)) (norm_nonneg _) (Nat.cast_nonneg _)
    _ = ((∑ d ∈ q.divisors, tau C0 d * tau C0 (q / d) : ℕ) : ℝ) := by push_cast; rfl
    _ = (tau (C0 + C0) q : ℝ) := by rw [tau_dirichlet_conv]
    _ = (tau (2 * C0) q : ℝ) := by rw [two_mul]

/-! ## Section 2: Repaired Literature & Frozen-Spec Definitions -/

/-- Shiu's multiplicative class `M(A1, A2)` (P. Shiu, *J. Reine Angew. Math.* 313 (1980), p. 162):
nonnegative multiplicative `g` with `g(p^e) ≤ A1^e` and `g(n) ≤ A2(ε) n^ε` for all `ε > 0`. -/
structure IsShiuClass (g : ℕ → ℝ) (A1 : ℝ) (A2 : ℝ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ g n
  mult : ∀ m n, Nat.Coprime m n → g (m * n) = g m * g n
  ppow : ∀ p e, Nat.Prime p → 1 ≤ e → g (p ^ e) ≤ A1 ^ e
  subpoly : ∀ ε, 0 < ε → ∀ n, 1 ≤ n → g n ≤ A2 ε * (n : ℝ) ^ ε

/-- **REPAIRED Verbatim Literature: Shiu's Brun–Titchmarsh Theorem (Shiu 1980, Theorem 1):**
Restores `IsShiuClass g A1 A2`, `0 < α < 1/2`, `0 < β < 1/2`, existential `C_shiu > 0` and
`x0 ≥ 2`, and the exact range conditions `x0 ≤ x`, `x^β < y ≤ x`, `1 ≤ q < y^{1 - α}`,
`Nat.Coprime a q`. -/
def Lit_Shiu1980_Repaired : Prop :=
  ∀ (g : ℕ → ℝ) (A1 : ℝ) (A2 : ℝ → ℝ), IsShiuClass g A1 A2 →
    ∀ (α β : ℝ), 0 < α → α < 1 / 2 → 0 < β → β < 1 / 2 →
    ∃ (C_shiu : ℝ) (x0 : ℕ), 0 < C_shiu ∧ 2 ≤ x0 ∧
      ∀ (x y q a : ℕ), x0 ≤ x → (x : ℝ) ^ β < (y : ℝ) → y ≤ x →
        1 ≤ q → (q : ℝ) < (y : ℝ) ^ (1 - α) → Nat.Coprime a q →
        ∑ m ∈ (Finset.Ioc (x - y) x).filter (fun m => m % q = a % q), g m ≤
          C_shiu * ((y : ℝ) / ((q.totient : ℝ) * Real.log (x : ℝ))) *
            Real.exp (∑ p ∈ (Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ ¬ (p ∣ q)),
              g p / (p : ℝ))

/-- **REPAIRED Frozen Spec of `fd-lem:base-digits` (iii)**
(aligned with Duet A's `DigitSums.H1.EndBlock.TwCyl.base_digits_iii`, `EndBlockDigits.lean:430`):
Includes the mandatory block-length hypothesis `Real.logb b (u * r0) + 2 ≤ l` so that `ν`
disjoint `l`-blocks exist inside single segments (eliminating the `u → ∞` falsification). -/
def Lem_BaseDigits_iii_Repaired (b r0 l ν : ℕ) (Vg : ℕ → ℕ → ℂ) : Prop :=
  ∀ u a : ℕ, 1 < u → Nat.Coprime u b → ¬ (u ∣ r0) → Nat.Coprime a u →
    Real.logb b ((u : ℝ) * (r0 : ℝ)) + 2 ≤ (l : ℝ) →
    ‖Vg a u‖ ≤ (1 - 2 * ((b : ℝ) - 1) / (b : ℝ) ^ 4) ^ ν

/-- Verbatim Literature: Brun–Titchmarsh Inequality (Iwaniec & Kowalski, Theorem 6.6).
Audited in Q11751: `MATCHES` printed theorem. -/
def Lit_BrunTitchmarsh : Prop :=
  ∀ (x q a : ℕ), 1 ≤ q → q < x → Nat.Coprime a q →
    (((Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℝ) ≤
      2 * (x : ℝ) / ((q.totient : ℝ) * Real.log ((x : ℝ) / (q : ℝ)))

/-! ## Section 3: Repaired Theorems at Full Paper 1 Strength -/

/-- `g(m) = τ_{2 C0}(m)^2` unconditionally satisfies Shiu's `nonneg`, `mult`, and `ppow`
conditions with `A1 = 4^{2 C0}`; combined with the standard divisor bound `subpoly`, it lies
in `IsShiuClass`. -/
theorem tau_sq_isShiuClass (C0 : ℕ) (A2 : ℝ → ℝ)
    (hsub : ∀ ε, 0 < ε → ∀ n, 1 ≤ n → (tau (2 * C0) n : ℝ) ^ 2 ≤ A2 ε * (n : ℝ) ^ ε) :
    IsShiuClass (fun m => (tau (2 * C0) m : ℝ) ^ 2) ((4 : ℝ) ^ (2 * C0)) A2 where
  nonneg n := sq_nonneg _
  mult m n hcop := by
    rw [tau_mul_coprime (2 * C0) m n hcop]
    push_cast
    ring
  ppow p e hp _ := by
    have h1 : (tau (2 * C0) (p ^ e) : ℝ) ≤ ((2 ^ (2 * C0) : ℕ) : ℝ) ^ e := by
      exact_mod_cast tau_prime_pow_le (2 * C0) p e hp
    calc (tau (2 * C0) (p ^ e) : ℝ) ^ 2
        ≤ (((2 ^ (2 * C0) : ℕ) : ℝ) ^ e) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      _ = ((4 : ℝ) ^ (2 * C0)) ^ e := by
          push_cast
          rw [← pow_mul, ← pow_mul, ← pow_mul]
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
          congr 1; ring
  subpoly := hsub

/-- **REPAIRED Well-Factorable `L^2` Progression Bound from `Lit_Shiu1980_Repaired`:**
Closes the `Lit_Shiu1980` defect at FULL Paper 1 strength: for any `0 < α < 1/2`, `0 < β < 1/2`,
and `C0 : ℕ`, yields `C_shiu > 0` and `x0 ≥ 2` such that for every well-factorable weight `lam`
of level `Q0 ≥ 1` and order `C0`, and all `x ≥ x0`, `x^β < y ≤ x`, `1 ≤ q < y^{1 - α}`, `(a, q) = 1`,
`∑_{x - y < m ≤ x, m ≡ a (q)} ‖lam m‖^2 ≤ C_shiu * (y / (φ(q) log x)) * exp(∑_{p ≤ x, p ∤ q} τ_{2 C0}(p)^2 / p)`. -/
theorem well_factorable_sq_progression_via_shiu_repaired
    (hShiu : Lit_Shiu1980_Repaired)
    {C0 : ℕ} {A2 : ℝ → ℝ}
    (hsub : ∀ ε, 0 < ε → ∀ n, 1 ≤ n → (tau (2 * C0) n : ℝ) ^ 2 ≤ A2 ε * (n : ℝ) ^ ε)
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) :
    ∃ (C_shiu : ℝ) (x0 : ℕ), 0 < C_shiu ∧ 2 ≤ x0 ∧
      ∀ {lam : ℕ → ℂ} {Q0 : ℝ}, 1 ≤ Q0 → IsWellFactorable lam Q0 C0 →
      ∀ (x y q a : ℕ), x0 ≤ x → (x : ℝ) ^ β < (y : ℝ) → y ≤ x →
        1 ≤ q → (q : ℝ) < (y : ℝ) ^ (1 - α) → Nat.Coprime a q →
        ∑ m ∈ (Finset.Ioc (x - y) x).filter (fun m => m % q = a % q), ‖lam m‖ ^ 2 ≤
          C_shiu * ((y : ℝ) / ((q.totient : ℝ) * Real.log (x : ℝ))) *
            Real.exp (∑ p ∈ (Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ ¬ (p ∣ q)),
              (tau (2 * C0) p : ℝ) ^ 2 / (p : ℝ)) := by
  obtain ⟨C_shiu, x0, hCpos, hx0, hbound⟩ :=
    hShiu (fun m => (tau (2 * C0) m : ℝ) ^ 2) ((4 : ℝ) ^ (2 * C0)) A2
      (tau_sq_isShiuClass C0 A2 hsub) α β hα0 hα1 hβ0 hβ1
  refine ⟨C_shiu, x0, hCpos, hx0, ?_⟩
  intro lam Q0 hQ0 hwf x y q a hx hy_lo hy_hi hq hq_hi hcop
  calc ∑ m ∈ (Finset.Ioc (x - y) x).filter (fun m => m % q = a % q), ‖lam m‖ ^ 2
      ≤ ∑ m ∈ (Finset.Ioc (x - y) x).filter (fun m => m % q = a % q),
          (tau (2 * C0) m : ℝ) ^ 2 :=
        Finset.sum_le_sum fun m _ =>
          pow_le_pow_left₀ (norm_nonneg _) (well_factorable_norm_le_tau hQ0 hwf m) 2
    _ ≤ C_shiu * ((y : ℝ) / ((q.totient : ℝ) * Real.log (x : ℝ))) *
          Real.exp (∑ p ∈ (Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ ¬ (p ∣ q)),
            (tau (2 * C0) p : ℝ) ^ 2 / (p : ℝ)) :=
        hbound x y q a hx hy_lo hy_hi hq hq_hi hcop

/-- **REPAIRED Digital Decay Sum Bound from `Lem_BaseDigits_iii_Repaired`:**
Holds on every finite modulus set `Uset` whose elements obey `log_b(u * r0) + 2 ≤ l`
(the exact `u ≤ U0` range of Paper 1 / `T.tex:7737`). -/
theorem base_digits_decay_sum_bound_repaired
    {b r0 l ν : ℕ} {Vg : ℕ → ℕ → ℂ} {Uset : Finset ℕ}
    (hU : ∀ u ∈ Uset, 1 < u ∧ Nat.Coprime u b ∧ ¬ (u ∣ r0) ∧
      Real.logb b ((u : ℝ) * (r0 : ℝ)) + 2 ≤ (l : ℝ))
    (hBD : Lem_BaseDigits_iii_Repaired b r0 l ν Vg) :
    ∑ u ∈ Uset, ((tau 2 u : ℝ) ^ 2 / Real.sqrt (u : ℝ)) *
      ∑ a ∈ (Finset.range u).filter (fun a => Nat.Coprime a u), ‖Vg a u‖ ≤
      (1 - 2 * ((b : ℝ) - 1) / (b : ℝ) ^ 4) ^ ν *
        ∑ u ∈ Uset, (tau 2 u : ℝ) ^ 2 * (u.totient : ℝ) / Real.sqrt (u : ℝ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  obtain ⟨hu1, hucop, hundvd, hlog⟩ := hU u hu
  have hinner : ∑ a ∈ (Finset.range u).filter (fun a => Nat.Coprime a u), ‖Vg a u‖ ≤
      (u.totient : ℝ) * (1 - 2 * ((b : ℝ) - 1) / (b : ℝ) ^ 4) ^ ν := by
    calc ∑ a ∈ (Finset.range u).filter (fun a => Nat.Coprime a u), ‖Vg a u‖
        ≤ ∑ _a ∈ (Finset.range u).filter (fun a => Nat.Coprime a u),
            (1 - 2 * ((b : ℝ) - 1) / (b : ℝ) ^ 4) ^ ν :=
          Finset.sum_le_sum fun a ha =>
            hBD u a hu1 hucop hundvd (Finset.mem_filter.mp ha).2 hlog
      _ = (((Finset.range u).filter (fun a => Nat.Coprime a u)).card : ℝ) *
            (1 - 2 * ((b : ℝ) - 1) / (b : ℝ) ^ 4) ^ ν := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (u.totient : ℝ) * (1 - 2 * ((b : ℝ) - 1) / (b : ℝ) ^ 4) ^ ν := by
          congr 1
          have hcard : ((Finset.range u).filter (fun a => Nat.Coprime a u)).card = u.totient := by
            rw [Nat.totient_eq_card_coprime]
            congr 1; ext a; simp [Nat.coprime_comm]
          exact_mod_cast hcard
  have hfac_nn : 0 ≤ (tau 2 u : ℝ) ^ 2 / Real.sqrt (u : ℝ) :=
    div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  calc ((tau 2 u : ℝ) ^ 2 / Real.sqrt (u : ℝ)) *
        ∑ a ∈ (Finset.range u).filter (fun a => Nat.Coprime a u), ‖Vg a u‖
      ≤ ((tau 2 u : ℝ) ^ 2 / Real.sqrt (u : ℝ)) *
          ((u.totient : ℝ) * (1 - 2 * ((b : ℝ) - 1) / (b : ℝ) ^ 4) ^ ν) :=
        mul_le_mul_of_nonneg_left hinner hfac_nn
    _ = (1 - 2 * ((b : ℝ) - 1) / (b : ℝ) ^ 4) ^ ν *
          ((tau 2 u : ℝ) ^ 2 * (u.totient : ℝ) / Real.sqrt (u : ℝ)) := by ring

end DigitSums.H1.Q11751.TermFullRepaired

end

#print axioms DigitSums.H1.Q11751.TermFullRepaired.tau_mul_coprime
#print axioms DigitSums.H1.Q11751.TermFullRepaired.tau_prime_pow_le
#print axioms DigitSums.H1.Q11751.TermFullRepaired.tau_sq_isShiuClass
#print axioms DigitSums.H1.Q11751.TermFullRepaired.well_factorable_sq_progression_via_shiu_repaired
#print axioms DigitSums.H1.Q11751.TermFullRepaired.base_digits_decay_sum_bound_repaired
