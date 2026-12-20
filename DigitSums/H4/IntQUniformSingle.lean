import DigitSums.H4.IntervalAll
import DigitSums.H4.IntQUniform

/-!
# G2 for degree 2: the uniform single (dilated) estimate

`H4.single_quad_of_claims` (`QuadBridge`) goes through `glbound_of_shells` (shells `P(mx+r)`,
`1 ≤ m < b`, all again quadratic) and `single_of_bound` (`u₀ = c/2`).  Both pick their saving
after `P` only because their inputs do.  Here they are copied with the saving fixed in advance
(`prog_blockC`, `glbound_of_shellsC`, `single_of_boundC`), so that a saving chosen before `P`
(`IntQuadUnif`) gives `u₀` and the inner saving before `P` (`single_quad_uniform`).
-/

open Finset Polynomial

namespace H4

/-- the per-`D` single estimate with its saving `c` fixed (the body of `SingleEstD`). -/
def SingleEstDC (b : ℕ) (P : Polynomial ℤ) (γ : ℝ) (u c : ℝ) (D : ℕ) : Prop :=
  ∃ C : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (X : ℝ) ^ u →
    ∀ a a' : ℕ, X ≤ a → a' ≤ 2 * X → ∀ R : Polynomial ℝ, R.natDegree ≤ D →
      ‖∑ x ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval ((k * x : ℕ) : ℤ)) : ℝ) + R.eval (x : ℝ))‖
        ≤ C * (X : ℝ) ^ (1 - c)

theorem singleEstD_of_C {b : ℕ} {P : Polynomial ℤ} {γ u c : ℝ} {D : ℕ} (hc : 0 < c)
    (h : SingleEstDC b P γ u c D) : SingleEstD b P γ u D := ⟨c, hc, h⟩

namespace IV

/-- `prog_block` with the saving `c`, `γ` and `D` fixed in advance. -/
lemma prog_blockC (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (D : ℕ) (c : ℝ)
    (hInt : ∀ Q : ℤ[X], Q.natDegree = P.natDegree → 0 < Q.leadingCoeff →
      ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν →
      ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (Q.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c))
    (m r : ℕ) (hm : 1 ≤ m) (hr : r < m) :
    ∃ C : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ ∀ ν : ℕ, ν₀ ≤ ν →
      ∀ a a' : ℕ, m * b ^ ν ≤ a → a' ≤ (m + 1) * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ (Ico a a').filter (fun n => n % m = r),
            Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) := by
  set Q : ℤ[X] := P.comp (C (m : ℤ) * X + C (r : ℤ)) with hQ
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hlin := lin_natDegree (m : ℤ) (r : ℤ) hm0
  have hQd : Q.natDegree = P.natDegree := by
    rw [hQ, natDegree_comp, hlin, mul_one]
  have hQl : 0 < Q.leadingCoeff := by
    rw [hQ, leadingCoeff_comp (by rw [hlin]; norm_num), leadingCoeff_linear hm0]
    have : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
    positivity
  obtain ⟨C₀, ν₀, hint⟩ := hInt Q hQd hQl
  refine ⟨max C₀ 0, ν₀, le_max_right _ _, ?_⟩
  intro ν hν a a' ha ha' R hR
  have hbν : 1 ≤ b ^ ν := Nat.one_le_pow _ _ (by omega)
  have hra : r ≤ a := by nlinarith
  rw [prog_reindex _ m r a a' hm hr hra]
  set R' : ℝ[X] := R.comp (C (m : ℝ) * X + C (r : ℝ)) with hR'
  have hR'd : R'.natDegree ≤ D := by
    rw [hR']
    refine (natDegree_comp_le).trans ?_
    have : (C (m : ℝ) * X + C (r : ℝ)).natDegree ≤ 1 := natDegree_linear_le
    calc R.natDegree * (C (m : ℝ) * X + C (r : ℝ)).natDegree ≤ R.natDegree * 1 :=
          Nat.mul_le_mul_left _ this
      _ ≤ D := by omega
  have hA : b ^ ν ≤ PA.cdiv (a - r) m := by
    by_contra hcon
    push Not at hcon
    have h1 := (PA.le_cdiv_iff hm).1 (show PA.cdiv (a - r) m ≤ b ^ ν - 1 by omega)
    have : m * (b ^ ν - 1) + m = m * b ^ ν := by
      rw [Nat.mul_sub, mul_one]; have : m ≤ m * b ^ ν := Nat.le_mul_of_pos_right _ hbν; omega
    omega
  have hA' : PA.cdiv (a' - r) m ≤ 2 * b ^ ν := by
    rw [PA.le_cdiv_iff hm]
    have : (m + 1) * b ^ ν ≤ m * (2 * b ^ ν) := by nlinarith
    omega
  have key := hint ν hν (PA.cdiv (a - r) m) (PA.cdiv (a' - r) m) hA hA' R' hR'd
  have heq : ∑ x ∈ Ico (PA.cdiv (a - r) m) (PA.cdiv (a' - r) m),
        Spec.e (γ * (Spec.sb b (P.eval (((m * x + r : ℕ)) : ℤ)) : ℝ) + R.eval (((m * x + r : ℕ)) : ℝ))
      = ∑ x ∈ Ico (PA.cdiv (a - r) m) (PA.cdiv (a' - r) m),
        Spec.e (γ * (Spec.sb b (Q.eval (x : ℤ)) : ℝ) + R'.eval (x : ℝ)) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [hQ, hR', eval_comp, eval_comp]
    simp
  rw [heq]
  refine key.trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

theorem glbound_of_shellsC (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (D : ℕ) (c0 : ℝ) (hc0 : 0 < c0)
    (hInt : ∀ Q : ℤ[X], Q.natDegree = P.natDegree → 0 < Q.leadingCoeff →
      ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν →
      ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (Q.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c0)) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : Polynomial ℝ, R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', ((Spec.Weight.one).f n : ℂ) *
            Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - min c0 1) := by
  -- uniform constants for the family `P(m x + r)`
  set pf : ℕ × ℕ → ℝ → ℝ → ℕ → Prop := fun i c C n => 1 ≤ i.1 → i.2 < i.1 → 0 ≤ C ∧
      ∀ ν : ℕ, n ≤ ν → ∀ a a' : ℕ, i.1 * b ^ ν ≤ a → a' ≤ (i.1 + 1) * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ (Ico a a').filter (fun n => n % i.1 = i.2),
            Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) with hpf
  have hmono : ∀ i c c' C C' n n', 0 < c' → c' ≤ c → C ≤ C' → n ≤ n' → pf i c C n →
      pf i c' C' n' := by
    intro i c c' C C' n n' _ hcc hCC hnn h h1 h2
    obtain ⟨hC0, h⟩ := h h1 h2
    refine ⟨hC0.trans hCC, fun ν hν a a' ha ha' R hR => (h ν (hnn.trans hν) a a' ha ha' R hR).trans ?_⟩
    have hb1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
    have : ((b : ℝ) ^ ν) ^ (1 - c) ≤ ((b : ℝ) ^ ν) ^ (1 - c') :=
      Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
    have h0 : 0 ≤ ((b : ℝ) ^ ν) ^ (1 - c) := by positivity
    calc C * ((b : ℝ) ^ ν) ^ (1 - c) ≤ C' * ((b : ℝ) ^ ν) ^ (1 - c) :=
          mul_le_mul_of_nonneg_right hCC h0
      _ ≤ C' * ((b : ℝ) ^ ν) ^ (1 - c') := mul_le_mul_of_nonneg_left this (hC0.trans hCC)
  -- the saving is fixed (`c0`): uniform constants for the predicate with `c := c0`
  set pf0 : ℕ × ℕ → ℝ → ℝ → ℕ → Prop := fun i _ C n => pf i c0 C n with hpf0
  have hmono0 : ∀ i c c' C C' n n', 0 < c' → c' ≤ c → C ≤ C' → n ≤ n' → pf0 i c C n →
      pf0 i c' C' n' := fun i _ _ C C' n n' _ _ hCC hnn h =>
    hmono i c0 c0 C C' n n' hc0 le_rfl hCC hnn h
  have hex : ∀ i ∈ (range b ×ˢ range b), ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ n : ℕ, pf0 i c C n := by
    intro i _
    by_cases h : 1 ≤ i.1 ∧ i.2 < i.1
    · obtain ⟨C, ν₀, hC0, hb'⟩ := prog_blockC b hb P hlead γ D c0 hInt i.1 i.2 h.1 h.2
      exact ⟨1, one_pos, C, ν₀, fun _ _ => ⟨hC0, hb'⟩⟩
    · exact ⟨1, one_pos, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  obtain ⟨_cj, _hcj, C, n₀, hall⟩ := fin_uniform _ pf0 hmono0 hex
  set c : ℝ := c0 with hcdef
  have hc : 0 < c := hc0
  set c' : ℝ := min c 1 with hc'
  have hc'0 : 0 < c' := lt_min hc one_pos
  have hc'1 : c' ≤ 1 := min_le_right _ _
  have hcc' : c' ≤ c := min_le_left _ _
  have hC0 : 0 ≤ C := (hall (1, 0) (by simp [mem_product]; omega) le_rfl one_pos).1
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  -- decade bound: `[b^ν, b^{ν+1})`
  have hdec : ∀ ν : ℕ, n₀ ≤ ν → ∀ R : ℝ[X], R.natDegree ≤ D → ∀ a a' : ℕ, b ^ ν ≤ a →
      a' ≤ b ^ (ν + 1) →
      ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
        ≤ (b : ℝ) * ((b : ℝ) * C * ((b : ℝ) ^ ν) ^ (1 - c)) := by
    intro ν hν R hR a a' ha ha'
    have hE : 0 ≤ (b : ℝ) * C * ((b : ℝ) ^ ν) ^ (1 - c) := by positivity
    have hp : ∀ m : ℕ, 1 ≤ m → m ≤ b - 1 → ∀ a a' : ℕ, m * b ^ ν ≤ a → a' ≤ (m + 1) * b ^ ν →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ (b : ℝ) * C * ((b : ℝ) ^ ν) ^ (1 - c) := by
      intro m hm1 hm2 a a' ha ha'
      rw [sum_residues _ _ m hm1]
      refine (norm_sum_le _ _).trans ?_
      have hr : ∀ r ∈ range m, ‖∑ n ∈ (Ico a a').filter (fun n => n % m = r),
            Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
            ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) := by
        intro r hr
        have hmem : (m, r) ∈ range b ×ˢ range b := by
          simp only [mem_product, mem_range]; rw [mem_range] at hr; omega
        exact ((hall (m, r) hmem) hm1 (mem_range.1 hr)).2 ν hν a a' ha ha' R hR
      refine (sum_le_sum hr).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul]
      have : (m : ℝ) ≤ b := by exact_mod_cast (by omega : m ≤ b)
      have h0 : 0 ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) := by positivity
      nlinarith
    have hb1 : 1 ≤ b - 1 := by omega
    have := split_blocks _ (b ^ ν) (b - 1) _ hE hp (b - 1) hb1 le_rfl a a' ha
      (by rw [show b - 1 + 1 = b by omega, ← pow_succ']; exact ha')
    refine this.trans ?_
    have : ((b - 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast (by omega : b - 1 ≤ b)
    exact mul_le_mul_of_nonneg_right this hE
  refine ⟨2 * (b : ℝ) ^ 3 * C, b ^ (n₀ + 1), ?_⟩
  intro N hN a a' ha ha' R hR
  have hN0 : N ≠ 0 := by
    have : 0 < b ^ (n₀ + 1) := by positivity
    omega
  set μ := Nat.log b N with hμ
  have hlo : b ^ μ ≤ N := Nat.pow_log_le_self b hN0
  have hhi : N < b ^ (μ + 1) := Nat.lt_pow_succ_log_self (by omega) N
  have hμ0 : n₀ + 1 ≤ μ := Nat.le_log_of_pow_le (by omega) hN
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNc : 0 ≤ (N : ℝ) ^ (1 - c') := by positivity
  -- bounds of the two decade constants by `N^{1-c'}`
  have hpow1 : ((b : ℝ) ^ μ) ^ (1 - c) ≤ (N : ℝ) ^ (1 - c') := by
    have h1 : (1 : ℝ) ≤ (b : ℝ) ^ μ := one_le_pow₀ hbR
    calc ((b : ℝ) ^ μ) ^ (1 - c) ≤ ((b : ℝ) ^ μ) ^ (1 - c') :=
          Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ ≤ (N : ℝ) ^ (1 - c') :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlo) (by linarith)
  have hpow2 : ((b : ℝ) ^ (μ + 1)) ^ (1 - c) ≤ (b : ℝ) * (N : ℝ) ^ (1 - c') := by
    have h1 : (1 : ℝ) ≤ (b : ℝ) ^ (μ + 1) := one_le_pow₀ hbR
    have hbN : (b : ℝ) ^ (μ + 1) ≤ (b : ℝ) * N := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlo) (by positivity)
    calc ((b : ℝ) ^ (μ + 1)) ^ (1 - c) ≤ ((b : ℝ) ^ (μ + 1)) ^ (1 - c') :=
          Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ ≤ ((b : ℝ) * N) ^ (1 - c') := Real.rpow_le_rpow (by positivity) hbN (by linarith)
      _ = (b : ℝ) ^ (1 - c') * (N : ℝ) ^ (1 - c') := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (b : ℝ) * (N : ℝ) ^ (1 - c') := by
          apply mul_le_mul_of_nonneg_right _ hNc
          calc (b : ℝ) ^ (1 - c') ≤ (b : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hbR (by linarith)
            _ = b := Real.rpow_one _
  have hsum := two_ranges
    (fun n => Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ)))
    (b ^ μ) (b ^ (μ + 1)) (b ^ (μ + 2)) _ _ (by positivity) (by positivity)
    (fun a a' h h' => hdec μ (by omega) R hR a a' h h')
    (fun a a' h h' => hdec (μ + 1) (by omega) R hR a a' h h') a a' (by omega)
    (by
      have : 2 * N ≤ b ^ (μ + 2) := by
        rw [pow_succ]; have : 2 * N < 2 * b ^ (μ + 1) := by omega
        nlinarith
      omega)
  simp only [Spec.Weight.f, Complex.ofReal_one, one_mul]
  refine hsum.trans ?_
  have hb0 : (0 : ℝ) ≤ b := by positivity
  have e1 : (b : ℝ) * ((b : ℝ) * C * ((b : ℝ) ^ μ) ^ (1 - c))
      ≤ (b : ℝ) ^ 3 * C * (N : ℝ) ^ (1 - c') := by
    have : (b : ℝ) * ((b : ℝ) * C * ((b : ℝ) ^ μ) ^ (1 - c))
        = (b : ℝ) ^ 2 * C * ((b : ℝ) ^ μ) ^ (1 - c) := by ring
    rw [this]
    have hb2 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 3 := pow_le_pow_right₀ hbR (by norm_num)
    have := mul_le_mul hb2 (le_refl C) hC0 (by positivity)
    calc (b : ℝ) ^ 2 * C * ((b : ℝ) ^ μ) ^ (1 - c) ≤ (b : ℝ) ^ 2 * C * (N : ℝ) ^ (1 - c') :=
          mul_le_mul_of_nonneg_left hpow1 (by positivity)
      _ ≤ (b : ℝ) ^ 3 * C * (N : ℝ) ^ (1 - c') := mul_le_mul_of_nonneg_right this hNc
  have e2 : (b : ℝ) * ((b : ℝ) * C * ((b : ℝ) ^ (μ + 1)) ^ (1 - c))
      ≤ (b : ℝ) ^ 3 * C * (N : ℝ) ^ (1 - c') := by
    calc (b : ℝ) * ((b : ℝ) * C * ((b : ℝ) ^ (μ + 1)) ^ (1 - c))
        ≤ (b : ℝ) * ((b : ℝ) * C * ((b : ℝ) * (N : ℝ) ^ (1 - c'))) := by gcongr
      _ = (b : ℝ) ^ 3 * C * (N : ℝ) ^ (1 - c') := by ring
  linarith

theorem single_of_boundC (b : ℕ) (P : ℤ[X]) (γ : ℝ) (D : ℕ) (c : ℝ) (hc : 0 < c)
    (C₁ : ℝ) (N₀ : ℕ)
    (hB : ∀ N : ℕ, N₀ ≤ N → ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : ℝ[X], R.natDegree ≤ D + 1 →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C₁ * (N : ℝ) ^ (1 - c)) :
    SingleEstDC b P γ (min c 1 / 2) (min c 1 / 2) D := by
  set c' : ℝ := min c 1 with hc'
  have hc'0 : 0 < c' := lt_min hc one_pos
  have hc'1 : c' ≤ 1 := min_le_right _ _
  have hcc' : c' ≤ c := min_le_left _ _
  refine ⟨max C₁ 0, max N₀ 1, ?_⟩
  intro X hX k hk1 hkX' a a' ha ha' R hR
  have hX1 : 1 ≤ X := le_of_max_le_right hX
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkpos : (0 : ℝ) < k := by linarith
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  -- the phase of `n` (real division by `k`)
  set F : ℕ → ℂ := fun n => Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval ((n : ℝ) / k))
    with hF
  -- step 1: `x ↦ k x`
  have s1 : ∑ x ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval ((k * x : ℕ) : ℤ)) : ℝ) + R.eval (x : ℝ))
      = ∑ n ∈ (Ico (k * a) (k * a')).filter (fun n => k ∣ n), F n := by
    apply Finset.sum_nbij' (fun x => k * x) (fun n => n / k)
    · intro x hx
      simp only [Finset.mem_Ico] at hx
      simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨Nat.mul_le_mul_left _ hx.1, Nat.mul_lt_mul_of_pos_left hx.2 (by omega)⟩,
        dvd_mul_right _ _⟩
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico] at hn
      simp only [Finset.mem_Ico]
      obtain ⟨⟨h1, h2⟩, ⟨q, rfl⟩⟩ := hn
      rw [Nat.mul_div_cancel_left _ (by omega)]
      exact ⟨Nat.le_of_mul_le_mul_left h1 (by omega), Nat.lt_of_mul_lt_mul_left h2⟩
    · intro x _; rw [Nat.mul_div_cancel_left _ (by omega)]
    · intro n hn
      simp only [Finset.mem_filter] at hn
      exact Nat.mul_div_cancel' hn.2
    · intro x _
      simp only [hF]
      congr 2
      push_cast
      field_simp
  -- step 2: detect `k ∣ n` by characters
  set Rj : ℕ → ℝ[X] := fun j => R.comp (Polynomial.C (1 / (k : ℝ)) * Polynomial.X) + Polynomial.C ((j : ℝ) / k) * Polynomial.X with hRj
  have s2 : ∑ n ∈ (Ico (k * a) (k * a')).filter (fun n => k ∣ n), F n
      = (1 / (k : ℂ)) * ∑ j ∈ range k, ∑ n ∈ Ico (k * a) (k * a'),
          Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + (Rj j).eval (n : ℝ)) := by
    rw [Finset.sum_filter, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    have hind := indicator_modEq_eq_sum k hk1 (n : ℤ) 0
    have hiff : ((n : ℤ) ≡ 0 [ZMOD (k : ℤ)]) ↔ k ∣ n := by
      rw [Int.modEq_zero_iff_dvd]; exact Int.natCast_dvd_natCast
    have h1 : (if k ∣ n then F n else 0) = (if (n : ℤ) ≡ 0 [ZMOD (k : ℤ)] then (1 : ℂ) else 0) * F n := by
      by_cases hk : k ∣ n <;> simp [hk, hiff]
    rw [h1, hind, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hF, hRj, eval_add, eval_comp, eval_mul, eval_C, eval_X]
    rw [← CA.e_add]
    congr 1
    push_cast
    ring
  rw [s1, s2]
  -- step 3: bound
  have hN : N₀ ≤ k * X := le_trans (le_of_max_le_left hX) (Nat.le_mul_of_pos_left _ (by omega))
  have hRjd : ∀ j, (Rj j).natDegree ≤ D + 1 := by
    intro j
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_comp_le).trans ?_
      have : (Polynomial.C (1 / (k : ℝ)) * Polynomial.X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
      calc R.natDegree * (Polynomial.C (1 / (k : ℝ)) * Polynomial.X).natDegree ≤ R.natDegree * 1 :=
            Nat.mul_le_mul_left _ this
        _ ≤ D + 1 := by omega
    · exact ((natDegree_C_mul_le _ _).trans natDegree_X_le).trans (by omega)
  have hbound : ∀ j ∈ range k, ‖∑ n ∈ Ico (k * a) (k * a'),
      Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + (Rj j).eval (n : ℝ))‖
        ≤ max C₁ 0 * ((k * X : ℕ) : ℝ) ^ (1 - c) := by
    intro j _
    refine (hB (k * X) hN (k * a) (k * a') (Nat.mul_le_mul_left _ ha)
      (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ ha') (Rj j) (hRjd j)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hkX : (1 : ℝ) ≤ ((k * X : ℕ) : ℝ) := by push_cast; nlinarith
  calc ‖(1 / (k : ℂ)) * ∑ j ∈ range k, ∑ n ∈ Ico (k * a) (k * a'),
          Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + (Rj j).eval (n : ℝ))‖
      ≤ (1 / (k : ℝ)) * ∑ j ∈ range k, max C₁ 0 * ((k * X : ℕ) : ℝ) ^ (1 - c) := by
        rw [norm_mul]
        have : ‖(1 / (k : ℂ))‖ = 1 / (k : ℝ) := by simp
        rw [this]
        exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum hbound))
          (by positivity)
    _ = max C₁ 0 * ((k * X : ℕ) : ℝ) ^ (1 - c) := by
        rw [sum_const, card_range, nsmul_eq_mul]; field_simp
    _ ≤ max C₁ 0 * (X : ℝ) ^ (1 - c' / 2) := by
        apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
        have h1 : ((k * X : ℕ) : ℝ) ^ (1 - c) ≤ ((k * X : ℕ) : ℝ) ^ (1 - c') :=
          Real.rpow_le_rpow_of_exponent_le hkX (by linarith)
        refine h1.trans ?_
        rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
        have h2 : (k : ℝ) ^ (1 - c') ≤ (X : ℝ) ^ (c' / 2) := by
          calc (k : ℝ) ^ (1 - c') ≤ ((X : ℝ) ^ (c' / 2)) ^ (1 - c') :=
                Real.rpow_le_rpow (by positivity) hkX' (by linarith)
            _ = (X : ℝ) ^ (c' / 2 * (1 - c')) := by rw [← Real.rpow_mul (by positivity)]
            _ ≤ (X : ℝ) ^ (c' / 2) :=
                Real.rpow_le_rpow_of_exponent_le hXR (by nlinarith)
        calc (k : ℝ) ^ (1 - c') * (X : ℝ) ^ (1 - c') ≤ (X : ℝ) ^ (c' / 2) * (X : ℝ) ^ (1 - c') :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (X : ℝ) ^ (c' / 2 + (1 - c')) := by rw [← Real.rpow_add (by positivity)]
          _ = (X : ℝ) ^ (1 - c' / 2) := by ring_nf

end IV

open IV

/-- the quadratic integer bound with its saving chosen before `P` (the conclusion of
`H4.IntQU.integers_quadratic_uniform_of_claims`). -/
def IntQuadUnif (b : ℕ) (γ : ℝ) (D : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff →
    ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
    ∀ R : ℝ[X], R.natDegree ≤ D →
      ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
        ≤ C * ((b : ℝ) ^ ν) ^ (1 - c)

/-- uniform `GLBound`-type bound on every `[N, 2N)` for quadratics. -/
theorem glbound_quad_uniform (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D : ℕ) (hU : IntQuadUnif b γ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff →
      ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c) := by
  obtain ⟨c, hc, hP⟩ := hU
  refine ⟨min c 1, lt_min hc one_pos, fun P hd hlead => ?_⟩
  obtain ⟨C, N₀, h⟩ := glbound_of_shellsC b hb P hlead γ D c hc
    (fun Q hQ hQl => hP Q (hQ.trans hd) hQl)
  refine ⟨C, N₀, fun N hN a a' ha ha' R hR => ?_⟩
  simpa [Spec.Weight.f] using h N hN a a' ha ha' R hR

/-- **the uniform single estimate in degree 2**: from the uniform integer bound at `D + 1`,
`u₀` and the saving are chosen before `P` (port of `H4.single_quad_of_claims`). -/
theorem single_quad_uniform (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D : ℕ)
    (hU : IntQuadUnif b γ (D + 1)) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff →
      SingleEstDC b P γ u₀ c D := by
  obtain ⟨c, hc, hP⟩ := glbound_quad_uniform b hb γ (D + 1) hU
  have hc' : 0 < min c 1 / 2 := by have := lt_min hc one_pos; positivity
  refine ⟨min c 1 / 2, hc', min c 1 / 2, hc', fun P hd hlead => ?_⟩
  obtain ⟨C, N₀, h⟩ := hP P hd hlead
  exact single_of_boundC b P γ D c hc C N₀ h

/-- `IntQuadUnif` from the uniform claims of `IntQUniform`. -/
theorem intQuadUnif_of_open (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (hS : IntQU.SamplingQU b γ D) (hH : IntQU.HighQU b γ D) (h9 : IntQU.Eq9QU b γ)
    (hbd : IntQU.BlockDelQU b hb γ D) (hlm : IntQU.LawMassQU b) : IntQuadUnif b γ D :=
  IntQU.integers_quadratic_uniform_of_open b hb γ hγ D hS hH h9 hbd hlm

end H4

#print axioms H4.IV.prog_blockC
#print axioms H4.IV.glbound_of_shellsC
#print axioms H4.IV.single_of_boundC
#print axioms H4.singleEstD_of_C
#print axioms H4.glbound_quad_uniform
#print axioms H4.single_quad_uniform
#print axioms H4.intQuadUnif_of_open
