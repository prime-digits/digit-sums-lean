import DigitSums.H4.PrimesAssembly
import DigitSums.H4P.SpecHL

/-!
# DCAssembly — the Heath-Brown Type I/II assembly for a `1`-bounded complex factor

Paper 4 v7.6, proof of `thm:ur-uniform` (l.454–462): "Inserting `𝒟_r g` into the Heath-Brown
Type I/II assembly of Appendix `assembly` and applying Lemma `dual-insert` ...".  The assembly of
Appendix `assembly` (l.505–549) is formalized in `H4.PA` (`PrimesAssembly.lean`) for a *real* phase
`e(Φ(n) + R(n))`.  Here it is redone for a *family* of `1`-bounded complex factors
`G i : ℕ → ℂ` (`i : ι`), with the summand `G i(n) e(R(n))`, and with all constants explicit:

* the saving `c` of the conclusion is produced from the single-estimate saving `c₁`, the threshold
  `u₀` and the pair-estimate savings `u ↦ c₂(u)` **before** the family is given
  (so `c` is uniform in everything the hypotheses are uniform in, e.g. the polynomial `P`);
* the constant `C` and threshold `N₀` are uniform in `i : ι` (e.g. in `M` and the `1`-bounded `g`
  of the dual function).

This is the `D`-free half of the paper's proof of `thm:ur-uniform`; the single and pair estimates
with `G = e(γ s_b(P(·))) · 𝒟_r g` are the dual-inserted Proposition `box` of `lem:dual-insert`.

The decompositions `H4.PA.dec_vonMangoldt`, `dec_moebius`, `dec_liouville` and the combinatorial
helpers of `H4.PA` are reused unchanged.  No `sorry`, standard axioms only.
-/

open Finset BigOperators Polynomial

namespace H4P.HL.UR.DC

open H4.PA

/-- `e(t)` of `SpecHL`. -/
local notation "eH" => H4P.SpecHL.e

lemma eH_norm (t : ℝ) : ‖eH t‖ = 1 := by
  unfold H4P.SpecHL.e
  have : (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this]; exact Complex.norm_exp_ofReal_mul_I _

lemma eH_mul_conj (s t : ℝ) : eH s * (starRingEnd ℂ) (eH t) = eH (s - t) := by
  unfold H4P.SpecHL.e
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

variable {ι : Type*}

/-- Single-estimate data, uniform over the family. -/
def SEG (G : ι → ℕ → ℂ) (u₀ c₁ C₁ : ℝ) (X₁ D : ℕ) : Prop :=
  ∀ i : ι, ∀ X : ℕ, X₁ ≤ X → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (X : ℝ) ^ u₀ →
    ∀ a a' : ℕ, X ≤ a → a' ≤ 2 * X → ∀ R : ℝ[X], R.natDegree ≤ D →
      ‖∑ x ∈ Ico a a', G i (k * x) * eH (R.eval (x : ℝ))‖ ≤ C₁ * (X : ℝ) ^ (1 - c₁)

/-- Pair-estimate data, uniform over the family. -/
def PEG (G : ι → ℕ → ℂ) (u c₂ C₂ : ℝ) (X₂ D : ℕ) : Prop :=
  ∀ i : ι, ∀ X : ℕ, X₂ ≤ X → ∀ K : ℕ, (X : ℝ) ^ u ≤ K → K ≤ X →
    ∀ a a' : ℕ → ℕ → ℕ, (∀ k₁ k₂, X ≤ a k₁ k₂ ∧ a' k₁ k₂ ≤ 2 * X) →
    ∀ R : ℕ → ℕ → ℝ[X], (∀ k₁ k₂, (R k₁ k₂).natDegree ≤ D) →
      ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
        ‖∑ x ∈ Ico (a k₁ k₂) (a' k₁ k₂),
          G i (k₁ * x) * (starRingEnd ℂ) (G i (k₂ * x)) * eH ((R k₁ k₂).eval (x : ℝ))‖
        ≤ C₂ * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂)

/-! ## Type I -/

lemma typeI_kG (G : ι → ℕ → ℂ) (i : ι) (u₀ c₁ C₁ : ℝ) (X₁ D : ℕ) (H1 : SEG G u₀ c₁ C₁ X₁ D)
    (hC₁ : 0 ≤ C₁) (ω : ℕ → ℝ) (hω : Monotone ω) (Ω : ℝ) (hΩ0 : 0 ≤ Ω)
    (N k a a' : ℕ) (hΩ : ∀ x, x ≤ 2 * N → |ω x| ≤ Ω)
    (hk : 1 ≤ k) (ha : N ≤ a) (ha' : a' ≤ 2 * N) (hX : X₁ ≤ cdiv N k)
    (hku : (k : ℝ) ≤ ((cdiv N k : ℕ) : ℝ) ^ u₀) (R : ℝ[X]) (hR : R.natDegree ≤ D) :
    ‖∑ x ∈ Ico (cdiv a k) (cdiv a' k), (ω x : ℂ) * (G i (k * x) * eH (R.eval ((k * x : ℕ) : ℝ)))‖
      ≤ 3 * Ω * (C₁ * ((cdiv N k : ℕ) : ℝ) ^ (1 - c₁)) := by
  set X := cdiv N k
  have hXa : X ≤ cdiv a k := cdiv_mono ha
  have hXa' : cdiv a' k ≤ 2 * X := (cdiv_mono ha').trans (cdiv_two_le N k hk)
  apply weighted_bound ω hω Ω _ _ _ _ (by positivity) hΩ0
  · intro x _ hx
    apply hΩ
    have h2 : x ≤ cdiv a' k := hx
    have h3 : cdiv a' k ≤ a' := cdiv_le_self a' k hk
    omega
  · intro t ht1 ht2
    have := H1 i X hX k hk hku (cdiv a k) t hXa (ht2.trans hXa')
      (R.comp (Polynomial.C (k : ℝ) * Polynomial.X)) ((natDegree_comp_mul R k).trans hR)
    simpa [eval_comp_mul] using this

lemma typeIG (G : ι → ℕ → ℂ) (i : ι) (u₀ c₁ C₁ : ℝ) (X₁ D : ℕ) (H1 : SEG G u₀ c₁ C₁ X₁ D)
    (hC₁ : 0 ≤ C₁)
    (ω : ℕ → ℝ) (hω : Monotone ω) (Ω : ℝ) (hΩ0 : 0 ≤ Ω)
    (T : ℕ → ℂ) (K₀ : ℕ) (τ₀ : ℝ) (hT : ∀ k, T k ≠ 0 → 1 ≤ k ∧ k ≤ K₀) (hTb : ∀ k, ‖T k‖ ≤ τ₀)
    (N a a' : ℕ) (hN : 1 ≤ N) (hΩ : ∀ x, x ≤ 2 * N → |ω x| ≤ Ω) (ha : N ≤ a) (ha' : a' ≤ 2 * N)
    (hX : ∀ k, 1 ≤ k → k ≤ K₀ → X₁ ≤ cdiv N k ∧ (k : ℝ) ≤ ((cdiv N k : ℕ) : ℝ) ^ u₀)
    (R : ℝ[X]) (hR : R.natDegree ≤ D) (hc₁ : c₁ ≤ 1) :
    ‖∑ n ∈ Ico a a', (∑ p ∈ n.divisorsAntidiagonal, T p.1 * (ω p.2 : ℂ))
        * (G i n * eH (R.eval (n : ℝ)))‖
      ≤ K₀ * (τ₀ * (3 * Ω * (C₁ * (N : ℝ) ^ (1 - c₁)))) := by
  have hτ0 : 0 ≤ τ₀ := le_trans (norm_nonneg _) (hTb 0)
  set B : ℝ := τ₀ * (3 * Ω * (C₁ * (N : ℝ) ^ (1 - c₁))) with hBdef
  have hB0 : 0 ≤ B := by positivity
  rw [sum_dA_mul T (fun x => (ω x : ℂ)) (fun n => G i n * eH (R.eval (n : ℝ))) a a']
  rw [rearr (fun k x => T k * (ω x : ℂ) * (G i (k * x) * eH (R.eval ((k * x : ℕ) : ℝ))))
    a a' a' (by omega) le_rfl]
  have hk : ∀ k ∈ range a', ‖∑ x ∈ range a', (if a ≤ k * x ∧ k * x < a' then
      T k * (ω x : ℂ) * (G i (k * x) * eH (R.eval ((k * x : ℕ) : ℝ))) else 0)‖
      ≤ if 1 ≤ k ∧ k ≤ K₀ then B else 0 := by
    intro k _
    by_cases hTk : T k = 0
    · have : ∀ x ∈ range a', (if a ≤ k * x ∧ k * x < a' then
          T k * (ω x : ℂ) * (G i (k * x) * eH (R.eval ((k * x : ℕ) : ℝ))) else 0) = 0 := by
        intro x _; simp [hTk]
      rw [Finset.sum_congr rfl this]; simp only [sum_const_zero, norm_zero]
      split_ifs <;> simp [hB0]
    · obtain ⟨hk1, hkK⟩ := hT k hTk
      rw [if_pos ⟨hk1, hkK⟩]
      rw [inner_Ico (fun k x => T k * (ω x : ℂ) * (G i (k * x) * eH (R.eval ((k * x : ℕ) : ℝ))))
        a a' a' k hk1 le_rfl]
      simp only [mul_assoc]
      rw [← Finset.mul_sum, norm_mul]
      obtain ⟨hX1, hXu⟩ := hX k hk1 hkK
      have h1 := typeI_kG G i u₀ c₁ C₁ X₁ D H1 hC₁ ω hω Ω hΩ0 N k a a' hΩ hk1 ha ha' hX1 hXu R hR
      have h2 : ((cdiv N k : ℕ) : ℝ) ^ (1 - c₁) ≤ (N : ℝ) ^ (1 - c₁) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast cdiv_le_self N k hk1) (by linarith)
      have h3 : 3 * Ω * (C₁ * ((cdiv N k : ℕ) : ℝ) ^ (1 - c₁)) ≤ 3 * Ω * (C₁ * (N : ℝ) ^ (1 - c₁)) := by
        gcongr
      calc ‖T k‖ * ‖∑ x ∈ Ico (cdiv a k) (cdiv a' k),
            (ω x : ℂ) * (G i (k * x) * eH (R.eval ((k * x : ℕ) : ℝ)))‖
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

/-- the bilinear box sum -/
noncomputable def boxSumG (Gi : ℕ → ℂ) (R : ℝ[X]) (α β : ℕ → ℂ) (a a' K X : ℕ) : ℂ :=
  ∑ k ∈ Ico K (2 * K), ∑ x ∈ Ico X (2 * X), α k * β x *
    (if a ≤ k * x ∧ k * x < a' then Gi (k * x) * eH (R.eval ((k * x : ℕ) : ℝ)) else 0)

lemma boxSumG_comm (Gi : ℕ → ℂ) (R : ℝ[X]) (α β : ℕ → ℂ) (a a' K X : ℕ) :
    boxSumG Gi R α β a a' K X = boxSumG Gi R β α a a' X K := by
  unfold boxSumG
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm k x]; ring

lemma box_coreG (G : ι → ℕ → ℂ) (i : ι) (u c₂ C₂ : ℝ) (X₂ D : ℕ) (H2 : PEG G u c₂ C₂ X₂ D)
    (K X : ℕ) (hX : X₂ ≤ X) (hKu : (X : ℝ) ^ u ≤ K) (hKX : K ≤ X)
    (α β : ℕ → ℂ) (A B : ℝ) (hA : 0 ≤ A) (hα : ∀ k ∈ Ico K (2 * K), ‖α k‖ ≤ A)
    (hβ : ∀ x ∈ Ico X (2 * X), ‖β x‖ ≤ B)
    (a a' : ℕ) (R : ℝ[X]) (hR : R.natDegree ≤ D) :
    ‖boxSumG (G i) R α β a a' K X‖ ^ 2
      ≤ (X * B ^ 2) * (A ^ 2 * (C₂ * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂))) := by
  unfold boxSumG
  set F : ℕ → ℕ → ℂ := fun k x =>
    if a ≤ k * x ∧ k * x < a' then G i (k * x) * eH (R.eval ((k * x : ℕ) : ℝ)) else 0 with hF
  have hc := H4.bilinear_cauchy (Ico K (2 * K)) (Ico X (2 * X)) α β F
  refine hc.trans ?_
  have hβs : ∑ x ∈ Ico X (2 * X), ‖β x‖ ^ 2 ≤ X * B ^ 2 := by
    calc _ ≤ ∑ x ∈ Ico X (2 * X), B ^ 2 := by
          apply Finset.sum_le_sum; intro x hx
          have := hβ x hx
          exact pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = X * B ^ 2 := by simp; left; omega
  set lo : ℕ → ℕ → ℕ := fun k₁ k₂ => max X (max (cdiv a k₁) (cdiv a k₂))
  set hi : ℕ → ℕ → ℕ := fun k₁ k₂ => min (2 * X) (min (cdiv a' k₁) (cdiv a' k₂))
  set R' : ℕ → ℕ → ℝ[X] := fun k₁ k₂ =>
    R.comp (Polynomial.C (k₁ : ℝ) * Polynomial.X) - R.comp (Polynomial.C (k₂ : ℝ) * Polynomial.X)
  have hpair : ∀ k₁ ∈ Ico K (2 * K), ∀ k₂ ∈ Ico K (2 * K),
      ∑ x ∈ Ico X (2 * X), F k₁ x * (starRingEnd ℂ) (F k₂ x)
        = ∑ x ∈ Ico (lo k₁ k₂) (hi k₁ k₂),
            G i (k₁ * x) * (starRingEnd ℂ) (G i (k₂ * x)) * eH ((R' k₁ k₂).eval (x : ℝ)) := by
    intro k₁ hk₁ k₂ hk₂
    have h1 : 1 ≤ k₁ := by simp at hk₁; omega
    have h2 : 1 ≤ k₂ := by simp at hk₂; omega
    have e1 : ∀ x, F k₁ x * (starRingEnd ℂ) (F k₂ x)
        = if (a ≤ k₁ * x ∧ k₁ * x < a') ∧ (a ≤ k₂ * x ∧ k₂ * x < a') then
            G i (k₁ * x) * (starRingEnd ℂ) (G i (k₂ * x)) * eH ((R' k₁ k₂).eval (x : ℝ)) else 0 := by
      intro x
      simp only [hF]
      by_cases g1 : a ≤ k₁ * x ∧ k₁ * x < a'
      · by_cases g2 : a ≤ k₂ * x ∧ k₂ * x < a'
        · rw [if_pos g1, if_pos g2, if_pos ⟨g1, g2⟩, map_mul]
          have he : eH (R.eval ((k₁ * x : ℕ) : ℝ)) * (starRingEnd ℂ) (eH (R.eval ((k₂ * x : ℕ) : ℝ)))
              = eH ((R' k₁ k₂).eval (x : ℝ)) := by
            rw [eH_mul_conj]
            congr 1
            simp only [R', Polynomial.eval_sub, eval_comp_mul]
          rw [← he]; ring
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
            G i (k₁ * x) * (starRingEnd ℂ) (G i (k₂ * x)) * eH ((R' k₁ k₂).eval (x : ℝ))‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k₁ hk₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k₂ hk₂ => ?_
    rw [hpair k₁ hk₁ k₂ hk₂, sq]
    gcongr
    · exact hα k₁ hk₁
    · exact hα k₂ hk₂
  have hP := H2 i X hX K hKu hKX lo hi (fun k₁ k₂ => ⟨le_max_left _ _, min_le_left _ _⟩) R'
    (fun k₁ k₂ => (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((natDegree_comp_mul R k₁).trans hR) ((natDegree_comp_mul R k₂).trans hR)))
  have hX0 : (0 : ℝ) ≤ X * B ^ 2 := by positivity
  calc (∑ x ∈ Ico X (2 * X), ‖β x‖ ^ 2) * ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
        ‖α k₁‖ * ‖α k₂‖ * ‖∑ x ∈ Ico X (2 * X), F k₁ x * (starRingEnd ℂ) (F k₂ x)‖
      ≤ (X * B ^ 2) * (A ^ 2 * ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
        ‖∑ x ∈ Ico (lo k₁ k₂) (hi k₁ k₂),
            G i (k₁ * x) * (starRingEnd ℂ) (G i (k₂ * x)) * eH ((R' k₁ k₂).eval (x : ℝ))‖) := by
        apply mul_le_mul hβs hsum (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          by positivity) hX0
    _ ≤ (X * B ^ 2) * (A ^ 2 * (C₂ * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂))) := by
        gcongr

lemma box_mainG (G : ι → ℕ → ℂ) (i : ι) (u c₂ C₂ : ℝ) (X₂ D : ℕ) (H2 : PEG G u c₂ C₂ X₂ D)
    (hC₂ : 0 ≤ C₂) (hc₂0 : 0 < c₂) (hc₂ : c₂ ≤ 1)
    (N K X : ℕ) (hK1 : 1 ≤ K) (hKX : K ≤ X) (hX₂ : X₂ ≤ X) (hKu : (X : ℝ) ^ u ≤ K)
    (hprod1 : K * X < 2 * N) (hprod2 : N < 4 * (K * X))
    (α β : ℕ → ℂ) (A : ℝ) (hA : 0 ≤ A) (hα : ∀ k ∈ Ico K (2 * K), ‖α k‖ ≤ A)
    (hβ : ∀ x ∈ Ico X (2 * X), ‖β x‖ ≤ A)
    (a a' : ℕ) (R : ℝ[X]) (hR : R.natDegree ≤ D) :
    ‖boxSumG (G i) R α β a a' K X‖ ≤ 4 * A ^ 2 * Real.sqrt C₂ * (N : ℝ) ^ (1 - c₂ / 4) := by
  have hc := box_coreG G i u c₂ C₂ X₂ D H2 K X hX₂ hKu hKX α β A A hA hα hβ a a' R hR
  have hX1 : 1 ≤ X := le_trans hK1 hKX
  have hN1 : 1 ≤ N := by
    by_contra h; push_neg at h; interval_cases N; omega
  have hKXr : (K : ℝ) * X ≤ 2 * N := by exact_mod_cast hprod1.le
  have hN4 : (N : ℝ) ≤ 4 * (X : ℝ) ^ 2 := by
    have : (N : ℝ) ≤ 4 * ((K : ℝ) * X) := by exact_mod_cast hprod2.le
    have h2 : (K : ℝ) * X ≤ (X : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hKX) (by positivity)
    linarith
  have hXc := rpow_half_le N X c₂ hc₂0.le hc₂ hN4
  have hNc0 : 0 < (N : ℝ) ^ (c₂ / 2) := by positivity
  have hsplit : (X : ℝ) ^ (1 - c₂) * (X : ℝ) ^ c₂ = X := by
    rw [← Real.rpow_add (by exact_mod_cast hX1)]; simp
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
  have hsq : ‖boxSumG (G i) R α β a a' K X‖ ^ 2
      ≤ (4 * A ^ 2 * Real.sqrt C₂ * (N : ℝ) ^ (1 - c₂ / 4)) ^ 2 := by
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

lemma boxSumG_zero_of (Gi : ℕ → ℂ) (R : ℝ[X]) (α β : ℕ → ℂ) (a a' K X : ℕ)
    (h : ∀ k ∈ Ico K (2 * K), ∀ x ∈ Ico X (2 * X),
      α k = 0 ∨ β x = 0 ∨ ¬(a ≤ k * x ∧ k * x < a')) :
    boxSumG Gi R α β a a' K X = 0 := by
  unfold boxSumG
  refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun x hx => ?_
  rcases h k hk x hx with h | h | h
  · simp [h]
  · simp [h]
  · simp [h]

lemma box_boundG (G : ι → ℕ → ℂ) (i : ι) (u c₂ C₂ : ℝ) (X₂ D : ℕ) (H2 : PEG G u c₂ C₂ X₂ D)
    (hC₂ : 0 ≤ C₂) (hc₂0 : 0 < c₂) (hc₂ : c₂ ≤ 1) (θ : ℝ)
    (N : ℕ) (α β : ℕ → ℂ) (A : ℝ) (hA : 0 ≤ A)
    (h0 : ∀ a : ℕ, (a : ℝ) ≤ (N : ℝ) ^ θ → α a = 0 ∧ β a = 0)
    (hb : ∀ a : ℕ, a ≤ 4 * N → ‖α a‖ ≤ A ∧ ‖β a‖ ≤ A)
    (hNX : ∀ X : ℕ, (N : ℝ) ≤ 4 * (X : ℝ) ^ 2 → X₂ ≤ X)
    (hNu : ∀ K X : ℕ, (N : ℝ) ^ θ < 2 * K → X < 2 * N → (X : ℝ) ^ u ≤ K)
    (a a' : ℕ) (ha : N ≤ a) (ha' : a' ≤ 2 * N) (R : ℝ[X]) (hR : R.natDegree ≤ D)
    (K X : ℕ) (hK : 1 ≤ K) (hX : 1 ≤ X) :
    ‖boxSumG (G i) R α β a a' K X‖ ≤ 4 * A ^ 2 * Real.sqrt C₂ * (N : ℝ) ^ (1 - c₂ / 4) := by
  have hY : 0 ≤ 4 * A ^ 2 * Real.sqrt C₂ * (N : ℝ) ^ (1 - c₂ / 4) := by positivity
  by_cases hKs : (2 * K : ℝ) ≤ (N : ℝ) ^ θ
  · rw [boxSumG_zero_of]; · simpa using hY
    intro k hk x _
    left
    simp only [mem_Ico] at hk
    refine (h0 k ?_).1
    have : (k : ℝ) ≤ 2 * K := by exact_mod_cast (by omega : k ≤ 2 * K)
    linarith
  by_cases hXs : (2 * X : ℝ) ≤ (N : ℝ) ^ θ
  · rw [boxSumG_zero_of]; · simpa using hY
    intro k _ x hx
    right; left
    simp only [mem_Ico] at hx
    refine (h0 x ?_).2
    have : (x : ℝ) ≤ 2 * X := by exact_mod_cast (by omega : x ≤ 2 * X)
    linarith
  push_neg at hKs hXs
  by_cases hc : a' ≤ K * X
  · rw [boxSumG_zero_of]; · simpa using hY
    intro k hk x hx
    right; right
    simp only [mem_Ico] at hk hx
    have : K * X ≤ k * x := Nat.mul_le_mul hk.1 hx.1
    omega
  by_cases hd : 4 * (K * X) ≤ a
  · rw [boxSumG_zero_of]; · simpa using hY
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
    refine box_mainG G i u c₂ C₂ X₂ D H2 hC₂ hc₂0 hc₂ N K X hK hKX (hNX X hN4)
      (hNu K X hKs hXle) hp1 hp2 α β A hA ?_ ?_ a a' R hR
    · intro k hk; simp only [mem_Ico] at hk; exact (hb k (by omega)).1
    · intro x hx; simp only [mem_Ico] at hx; exact (hb x (by omega)).2
  · have hN4 : (N : ℝ) ≤ 4 * (K : ℝ) ^ 2 := by
      have h1 : (N : ℝ) ≤ 4 * ((K : ℝ) * X) := by exact_mod_cast hp2.le
      have h2 : (K : ℝ) * X ≤ (K : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hXK.le) (by positivity)
      linarith
    rw [boxSumG_comm]
    refine box_mainG G i u c₂ C₂ X₂ D H2 hC₂ hc₂0 hc₂ N X K hX hXK.le (hNX K hN4)
      (hNu X K hXs hKle) (by rw [Nat.mul_comm X K]; exact hp1) (by rw [Nat.mul_comm X K]; exact hp2)
      β α A hA ?_ ?_ a a' R hR
    · intro x hx; simp only [mem_Ico] at hx; exact (hb x (by omega)).2
    · intro k hk; simp only [mem_Ico] at hk; exact (hb k (by omega)).1

lemma typeII_totalG (Gi : ℕ → ℂ) (α β : ℕ → ℂ) (hα0 : α 0 = 0) (hβ0 : β 0 = 0)
    (N a a' : ℕ) (ha1 : 1 ≤ a) (ha' : a' ≤ 2 * N) (R : ℝ[X]) (Y : ℝ)
    (hbox : ∀ i j : ℕ, ‖boxSumG Gi R α β a a' (2 ^ i) (2 ^ j)‖ ≤ Y) :
    ‖∑ n ∈ Ico a a', (∑ p ∈ n.divisorsAntidiagonal, α p.1 * β p.2)
        * (Gi n * eH (R.eval (n : ℝ)))‖
      ≤ (((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * Y := by
  set L := Nat.log 2 (2 * N) + 1 with hL
  have hM : a' ≤ 2 ^ L := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (2 * N)
    rw [hL]; omega
  rw [sum_dA_mul α β (fun n => Gi n * eH (R.eval (n : ℝ))) a a']
  rw [rearr (fun k x => α k * β x * (Gi (k * x) * eH (R.eval ((k * x : ℕ) : ℝ))))
    a a' (2 ^ L) ha1 hM]
  set f : ℕ → ℕ → ℂ := fun k x => if a ≤ k * x ∧ k * x < a' then
    α k * β x * (Gi (k * x) * eH (R.eval ((k * x : ℕ) : ℝ))) else 0 with hf
  have hf0 : ∀ k, f k 0 = 0 := by intro k; simp [hf, hβ0]
  have hf0' : ∀ x, f 0 x = 0 := by intro x; simp [hf, hα0]
  have key : ∑ k ∈ range (2 ^ L), ∑ x ∈ range (2 ^ L), f k x
      = ∑ i ∈ range L, ∑ j ∈ range L, boxSumG Gi R α β a a' (2 ^ i) (2 ^ j) := by
    rw [dyadic_sum (fun k => ∑ x ∈ range (2 ^ L), f k x) L]
    simp only [hf0', sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∀ k, ∑ x ∈ range (2 ^ L), f k x
        = ∑ j ∈ range L, ∑ x ∈ Ico (2 ^ j) (2 ^ (j + 1)), f k x := by
      intro k
      rw [dyadic_sum (fun x => f k x) L, hf0, zero_add]
    rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold boxSumG
    rw [pow_succ', pow_succ']
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [hf, mul_ite, mul_zero]
  rw [key]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ range L, ‖∑ j ∈ range L, boxSumG Gi R α β a a' (2 ^ i) (2 ^ j)‖
      ≤ ∑ i ∈ range L, ∑ j ∈ range L, Y :=
        Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hbox i j)
    _ = ((L : ℕ) : ℝ) ^ 2 * Y := by simp; ring


/-! ## The frame: single + pair + decomposition give the goal, uniformly -/

lemma typeI_partG (G : ι → ℕ → ℂ) (i : ι) (u₀ c₁ C₁ θ : ℝ) (X₁ D : ℕ)
    (H1 : SEG G u₀ c₁ C₁ X₁ D)
    (hC₁ : 0 ≤ C₁) (hc₁ : c₁ ≤ 1 / 2) (hu₀ : 0 < u₀)
    (hθ : 0 < θ) (hθu : θ ≤ u₀ / 100) (hθ1 : θ ≤ 1 / 200)
    (N : ℕ) (hN : 1 ≤ N) (hNX : (X₁ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2))
    (T : ℕ → ℂ) (hTs : ∀ k, T k ≠ 0 → 1 ≤ k ∧ (k : ℝ) ≤ (N : ℝ) ^ (4 * θ))
    (hTb : ∀ k, ‖T k‖ ≤ (N : ℝ) ^ (8 * θ))
    (ω : ℕ → ℝ) (hω : Monotone ω) (Ω : ℝ) (hΩ0 : 0 ≤ Ω) (hΩ : ∀ x, x ≤ 2 * N → |ω x| ≤ Ω)
    (a a' : ℕ) (ha : N ≤ a) (ha' : a' ≤ 2 * N) (R : ℝ[X]) (hR : R.natDegree ≤ D) :
    ‖∑ n ∈ Ico a a', (∑ p ∈ n.divisorsAntidiagonal, T p.1 * (ω p.2 : ℂ))
        * (G i n * eH (R.eval (n : ℝ)))‖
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
    · calc (k : ℝ) ≤ (N : ℝ) ^ (4 * θ) := hkr
        _ ≤ (N : ℝ) ^ ((1 - 4 * θ) * u₀) := rpow_mono_exp N hN (by nlinarith)
        _ = ((N : ℝ) ^ (1 - 4 * θ)) ^ u₀ := Real.rpow_mul hNpos.le _ _
        _ ≤ ((cdiv N k : ℕ) : ℝ) ^ u₀ := Real.rpow_le_rpow (by positivity) hlow hu₀.le
  have := typeIG G i u₀ c₁ C₁ X₁ D H1 hC₁ ω hω Ω hΩ0 T K₀ ((N : ℝ) ^ (8 * θ)) hT' hTb
    N a a' hN hΩ ha ha' hX R hR (by linarith)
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

/-- The saving produced by the assembly from `u₀`, `c₁` and `u ↦ c₂(u)`. -/
noncomputable def assemblySaving (u₀ c₁₀ : ℝ) (c₂f : ℝ → ℝ) : ℝ :=
  let c₁ := min c₁₀ (1 / 2)
  let θ := min u₀ c₁ / 100
  let c₂ := min (c₂f (θ / 4)) (1 / 2)
  min (c₁ / 2) (min (c₂ / 16) (θ / 2))

set_option maxHeartbeats 4000000 in
/-- **Heath-Brown Type I/II assembly for a `1`-bounded complex family, uniform constants.**
The saving `c = assemblySaving u₀ c₁ c₂` depends only on `u₀`, the single-estimate saving `c₁` and
the pair savings `u ↦ c₂(u)`; the constant `C` and threshold `N₀` are uniform in `i : ι`. -/
theorem goalG (u₀ c₁₀ : ℝ) (hu₀ : 0 < u₀) (hc₁₀ : 0 < c₁₀) (c₂f : ℝ → ℝ)
    (hc₂f : ∀ u, 0 < u → 0 < c₂f u)
    {ι : Type*} (G : ι → ℕ → ℂ) (hG : ∀ i n, ‖G i n‖ ≤ 1) (W : ℕ → ℂ) (hW : HasDec W) (D : ℕ)
    (hS : ∃ C₁ : ℝ, ∃ X₁ : ℕ, SEG G u₀ c₁₀ C₁ X₁ D)
    (hP : ∀ u : ℝ, 0 < u → ∃ C₂ : ℝ, ∃ X₂ : ℕ, PEG G u (c₂f u) C₂ X₂ D) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ i : ι, ∀ N : ℕ, N₀ ≤ N → ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', W n * (G i n * eH (R.eval (n : ℝ)))‖
          ≤ C * (N : ℝ) ^ (1 - assemblySaving u₀ c₁₀ c₂f) := by
  obtain ⟨C₁₀, X₁, H1₀⟩ := hS
  set c₁ := min c₁₀ (1 / 2) with hc₁def
  set C₁ := max C₁₀ 0 with hC₁def
  have hc₁0 : 0 < c₁ := lt_min hc₁₀ (by norm_num)
  have hc₁h : c₁ ≤ 1 / 2 := min_le_right _ _
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have H1 : SEG G u₀ c₁ C₁ X₁ D := by
    intro i X hX k hk hku a a' ha ha' R hR
    have h := H1₀ i X hX k hk hku a a' ha ha' R hR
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
  obtain ⟨C₂₀, X₂, H2₀⟩ := hP u' (by positivity)
  set c₂₀ := c₂f u' with hc₂₀def
  have hc₂₀ : 0 < c₂₀ := hc₂f u' (by positivity)
  set c₂ := min c₂₀ (1 / 2) with hc₂def
  set C₂ := max C₂₀ 0 with hC₂def
  have hc₂0 : 0 < c₂ := lt_min hc₂₀ (by norm_num)
  have hc₂h : c₂ ≤ 1 / 2 := min_le_right _ _
  have hC₂ : 0 ≤ C₂ := le_max_right _ _
  have H2 : PEG G u' c₂ C₂ X₂ D := by
    intro i X hX K hKu hKX a a' haa R hR
    rcases Nat.eq_zero_or_pos X with h0 | hX1
    · subst h0
      have : K = 0 := by omega
      subst this
      simp
    · refine (H2₀ i X hX K hKu hKX a a' haa R hR).trans ?_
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
  have hcS : assemblySaving u₀ c₁₀ c₂f = c := rfl
  rw [hcS]
  have hcc₁ : c ≤ c₁ / 2 := min_le_left _ _
  have hcc₂ : c ≤ c₂ / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hcθ : c ≤ θ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨3 * C₁ * (1 + 2 / θ) + CL * (4 * Cε ^ 2 * Real.sqrt C₂) + Cε,
    max (max N₁ 2) (max Na (max Nb Nc)), fun i N hN a a' ha ha' R hR => ?_⟩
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
  set ph : ℕ → ℂ := fun n => G i n * eH (R.eval (n : ℝ)) with hph
  have hsplit : ∑ n ∈ Ico a a', W n * (G i n * eH (R.eval (n : ℝ)))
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
  have hS1 := typeI_partG G i u₀ c₁ C₁ θ X₁ D H1 hC₁ hc₁h hu₀ hθ hθu hθ1 N hNn hNa' T₁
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
  have hS2 := typeI_partG G i u₀ c₁ C₁ θ X₁ D H1 hC₁ hc₁h hu₀ hθ hθu hθ1 N hNn hNa' T₂
    (fun k hk => hTs k (Or.inr hk)) (fun k => (hTb k).2) (fun x : ℕ => Real.log (x : ℝ))
    log_monotone (Real.log (2 * N)) (Real.log_nonneg (by linarith))
    (fun x hx => by
      rw [abs_of_nonneg (Real.log_natCast_nonneg x)]
      have := log_monotone hx
      simpa using this) a a' ha ha' R hR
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
  have hS3 := typeII_totalG (G i) α β hα0 hβ0 N a a' (by omega) ha' R
    (4 * A ^ 2 * Real.sqrt C₂ * (N : ℝ) ^ (1 - c₂ / 4))
    (fun i' j => box_boundG G i u' c₂ C₂ X₂ D H2 hC₂ hc₂0 (by linarith) θ N α β A hA h0 hb' hNX hNu
      a a' ha ha' R hR (2 ^ i') (2 ^ j) (Nat.one_le_two_pow) (Nat.one_le_two_pow))
  have hS4 : ‖∑ n ∈ Ico a a', E n * ph n‖ ≤ Cε * (N : ℝ) ^ (1 - θ / 2) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ n ∈ Ico a a', ‖E n * ph n‖ ≤ ‖E n‖ := by
      intro n _
      rw [norm_mul, hph]
      simp only
      rw [norm_mul, eH_norm, mul_one]
      calc ‖E n‖ * ‖G i n‖ ≤ ‖E n‖ * 1 := mul_le_mul_of_nonneg_left (hG i n) (norm_nonneg _)
        _ = ‖E n‖ := mul_one _
    refine (Finset.sum_le_sum this).trans ?_
    refine (hE a a' ha ha').trans ?_
    gcongr; exact le_max_left _ _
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

lemma assemblySaving_pos (u₀ c₁₀ : ℝ) (hu₀ : 0 < u₀) (hc₁₀ : 0 < c₁₀) (c₂f : ℝ → ℝ)
    (hc₂f : ∀ u, 0 < u → 0 < c₂f u) : 0 < assemblySaving u₀ c₁₀ c₂f := by
  unfold assemblySaving
  simp only
  have hc₁ : 0 < min c₁₀ (1 / 2) := lt_min hc₁₀ (by norm_num)
  have hθ : 0 < min u₀ (min c₁₀ (1 / 2)) / 100 := by positivity
  have hc₂ : 0 < min (c₂f (min u₀ (min c₁₀ (1 / 2)) / 100 / 4)) (1 / 2) :=
    lt_min (hc₂f _ (by positivity)) (by norm_num)
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

/-- The unit weight: only the single estimate at `k = 1` is used. -/
theorem goalG_one (u₀ c₁ : ℝ) (hu₀ : 0 < u₀) {ι : Type*} (G : ι → ℕ → ℂ) (D : ℕ)
    (hS : ∃ C₁ : ℝ, ∃ X₁ : ℕ, SEG G u₀ c₁ C₁ X₁ D) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ i : ι, ∀ N : ℕ, N₀ ≤ N → ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', (1 : ℂ) * (G i n * eH (R.eval (n : ℝ)))‖ ≤ C * (N : ℝ) ^ (1 - c₁) := by
  obtain ⟨C, X₀, h⟩ := hS
  refine ⟨C, max X₀ 1, fun i N hN a a' ha ha' R hR => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have h1 : ((1 : ℕ) : ℝ) ≤ (N : ℝ) ^ u₀ := by
    simpa using Real.one_le_rpow (by exact_mod_cast hN1) hu₀.le
  have := h i N (le_trans (le_max_left _ _) hN) 1 le_rfl h1 a a' ha ha' R hR
  simpa using this

end H4P.HL.UR.DC

#print axioms H4P.HL.UR.DC.goalG
#print axioms H4P.HL.UR.DC.goalG_one
