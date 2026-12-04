import DigitSums.PaperIClass3
import DigitSums.PaperIPairing

/-!
# Paper I, Appendix B (`app:B`): more summands — the telescoping step and class (3)

Paper: `papers/paper-I-three-summands/digit_sums_three_primes.tex`, Appendix `app:B`, proof of
Theorem `thm:many`, step (5).

* `norm_prod_sub_prod_le`: if `|w_i| ≤ 1` and `|w_i - w̃_i| ≤ ē_i` on a finite set, then
  `|∏ w_i - ∏ w̃_i| ≤ ∏ (1 + ē_i) - 1`.
* `prod_one_add_sub_one_le`: `∏_{i<r} (1 + ē_i) - 1 ≤ (2^r - 1) Σ_i Σ_{1 ≤ N ≤ r} ē_i^N` (each
  monomial `∏_{k ∈ T} ē_k` is at most `max_k ē_k^{|T|} ≤ Σ_{k ∈ T} ē_k^{|T|}`).
* `telescope_r`: the paper's form `|∏ w_i - ∏ w̃_i| ≤ r 2^{r-1} Σ_i Σ_{N ≤ r} ē_i^N`.
* `class3_paper_r`: class (3) for `a_1 u_1 + … + a_r u_r = n`, `r ≥ 3`: on grids with spacing
  `s > 2ε`, the non-zero `ϑ` with `|a_j ϑ_i - a_i ϑ_j| ≤ ε` for all pairs have every coordinate
  non-zero and are determined by any one coordinate; bounding `c_1` by Lemma 5.1(g), `c_2`, `c_3` by
  the Cauchy–Schwarz inequality and (f), and `|c_i| ≤ 2` for `i ≥ 4` by (f), the class (3) sum is at
  most `2^{r-1} δ R`, and `2^{r+1} G η R` when `δ ≤ 4 G η` (`class3_paper_r_const`), the paper's.
* `rel_pairing`: Claim 2 of Lemma 6.1 for a relation `Σ m_i φ_i = 0` among `k` forms: if all
  `φ_i + ϑ_i ∈ 𝔐′(D, ε)`, `|ϑ_i| ≤ F`, `Σ|m_i| ≤ M` and `M(F + ε) < 1/D^k`, then
  `|Σ m_i ϑ_i| ≤ M ε` (`k = 2` is Claim 2; `k = 3` is Step 2 of the proof of Theorem `thm:twoeq`,
  with the third condition of its (C1)).
* `class3_twoeq`, `class3_twoeq_const`: Step 3 of the proof of Theorem `thm:twoeq`: for the system
  `a₁u₁ + a₂u₂ + a₃u₃ = b₁`, `c₃u₃ + c₄u₄ + c₅u₅ = b₂`, the four cases (all `ϑ_i ≠ 0`; `ϑ₃ = 0`;
  `ϑ₁ = ϑ₂ = 0`; `ϑ₄ = ϑ₅ = 0`) each contribute at most `16 δ R`, so class (3) is at most
  `64 δ R ≤ 256 G η R`; the spacing conditions `2e₂, 2e₃ < s` are the paper's `2^μ > 6A²P`.
-/

namespace DigitSums

open Finset

/-- **Telescoping**: `|∏ w_i - ∏ w̃_i| ≤ ∏ (1 + ē_i) - 1` for `|w_i| ≤ 1`, `|w_i - w̃_i| ≤ ē_i`. -/
theorem norm_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (w v : ι → ℂ)
    (e : ι → ℝ) (hw : ∀ i ∈ s, ‖w i‖ ≤ 1) (hd : ∀ i ∈ s, ‖w i - v i‖ ≤ e i) :
    ‖∏ i ∈ s, w i - ∏ i ∈ s, v i‖ ≤ ∏ i ∈ s, (1 + e i) - 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hw' : ∀ i ∈ s, ‖w i‖ ≤ 1 := fun i hi => hw i (mem_insert_of_mem hi)
    have hd' : ∀ i ∈ s, ‖w i - v i‖ ≤ e i := fun i hi => hd i (mem_insert_of_mem hi)
    have ih' := ih hw' hd'
    have hea : ‖w a - v a‖ ≤ e a := hd a (mem_insert_self a s)
    have he0 : 0 ≤ e a := (norm_nonneg _).trans hea
    have hva : ‖v a‖ ≤ 1 + e a := by
      have := norm_sub_le (w a) (w a - v a)
      rw [sub_sub_cancel] at this
      linarith [hw a (mem_insert_self a s)]
    have hpw : ‖∏ i ∈ s, w i‖ ≤ 1 := by
      rw [norm_prod]; exact prod_le_one₀ (fun _ _ => norm_nonneg _) hw'
    have hP1 : 1 ≤ ∏ i ∈ s, (1 + e i) := by
      apply one_le_prod₀
      intro i hi; linarith [(norm_nonneg _).trans (hd' i hi)]
    rw [prod_insert ha, prod_insert ha, prod_insert ha]
    have e1 : w a * ∏ i ∈ s, w i - v a * ∏ i ∈ s, v i =
        (w a - v a) * ∏ i ∈ s, w i + v a * (∏ i ∈ s, w i - ∏ i ∈ s, v i) := by ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have t1 : ‖w a - v a‖ * ‖∏ i ∈ s, w i‖ ≤ e a :=
      (mul_le_mul hea hpw (norm_nonneg _) he0).trans (le_of_eq (mul_one _))
    have t2 : ‖v a‖ * ‖∏ i ∈ s, w i - ∏ i ∈ s, v i‖ ≤ (1 + e a) * (∏ i ∈ s, (1 + e i) - 1) :=
      mul_le_mul hva ih' (norm_nonneg _) (by linarith)
    nlinarith

/-- `∏_{i<r} (1 + ē_i) - 1 ≤ (2^r - 1) Σ_i Σ_{1 ≤ N ≤ r} ē_i^N` for `ē ≥ 0`. -/
theorem prod_one_add_sub_one_le {r : ℕ} (e : Fin r → ℝ) (he : ∀ i, 0 ≤ e i) :
    ∏ i, (1 + e i) - 1 ≤ ((2 : ℝ) ^ r - 1) * ∑ i, ∑ N ∈ Icc 1 r, e i ^ N := by
  classical
  set Q := ∑ i, ∑ N ∈ Icc 1 r, e i ^ N with hQ
  rw [prod_one_add, ← add_sum_erase _ _ (empty_mem_powerset univ), prod_empty, add_sub_cancel_left]
  -- every non-empty monomial is at most `Q`
  have hmono : ∀ T ∈ (univ : Finset (Fin r)).powerset.erase ∅, ∏ i ∈ T, e i ≤ Q := by
    intro T hT
    rw [mem_erase] at hT
    have hTne : T.Nonempty := nonempty_of_ne_empty hT.1
    obtain ⟨k, hk, hkmax⟩ := T.exists_max_image e hTne
    have h1 : ∏ i ∈ T, e i ≤ e k ^ T.card := by
      rw [← prod_const]
      exact prod_le_prod₀ (fun i _ => he i) (fun i hi => hkmax i hi)
    have hcard1 : 1 ≤ T.card := card_pos.2 hTne
    have hcardr : T.card ≤ r := by
      have := card_le_univ T; simpa using this
    have h2 : e k ^ T.card ≤ ∑ N ∈ Icc 1 r, e k ^ N :=
      single_le_sum (f := fun N => e k ^ N) (fun N _ => pow_nonneg (he k) N)
        (mem_Icc.2 ⟨hcard1, hcardr⟩)
    have h3 : ∑ N ∈ Icc 1 r, e k ^ N ≤ Q :=
      single_le_sum (f := fun i => ∑ N ∈ Icc 1 r, e i ^ N)
        (fun i _ => sum_nonneg (fun N _ => pow_nonneg (he i) N)) (mem_univ k)
    linarith
  calc ∑ T ∈ (univ : Finset (Fin r)).powerset.erase ∅, ∏ i ∈ T, e i
      ≤ ∑ T ∈ (univ : Finset (Fin r)).powerset.erase ∅, Q := sum_le_sum hmono
    _ = ((2 : ℝ) ^ r - 1) * Q := by
        rw [sum_const, card_erase_of_mem (empty_mem_powerset _), card_powerset, card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        push_cast [this]
        ring

theorem two_pow_le (r : ℕ) : (2 : ℝ) ^ r - 1 ≤ r * 2 ^ (r - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst h0; norm_num
    · have hr : (2 : ℝ) ^ r = 2 * 2 ^ (r - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [show r + 1 - 1 = r by omega, pow_succ]
      push_cast
      have h1 : (1 : ℝ) ≤ 2 ^ (r - 1) := one_le_pow₀ (by norm_num)
      nlinarith

/-- **The telescoping step for `r` summands** (step (5) of the proof of Theorem `thm:many`):
`|∏ w_i - ∏ w̃_i| ≤ r 2^{r-1} Σ_i Σ_{N ≤ r} ē_i^N`. -/
theorem telescope_r {r : ℕ} (w v : Fin r → ℂ) (e : Fin r → ℝ) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hd : ∀ i, ‖w i - v i‖ ≤ e i) :
    ‖∏ i, w i - ∏ i, v i‖ ≤ r * 2 ^ (r - 1) * ∑ i, ∑ N ∈ Icc 1 r, e i ^ N := by
  have he : ∀ i, 0 ≤ e i := fun i => (norm_nonneg _).trans (hd i)
  have hQ : 0 ≤ ∑ i, ∑ N ∈ Icc 1 r, e i ^ N :=
    sum_nonneg (fun i _ => sum_nonneg (fun N _ => pow_nonneg (he i) N))
  calc ‖∏ i, w i - ∏ i, v i‖ ≤ ∏ i, (1 + e i) - 1 :=
        norm_prod_sub_prod_le univ w v e (fun i _ => hw i) (fun i _ => hd i)
    _ ≤ ((2 : ℝ) ^ r - 1) * ∑ i, ∑ N ∈ Icc 1 r, e i ^ N := prod_one_add_sub_one_le e he
    _ ≤ r * 2 ^ (r - 1) * ∑ i, ∑ N ∈ Icc 1 r, e i ^ N :=
        mul_le_mul_of_nonneg_right (two_pow_le r) hQ

open Classical in
/-- **Class (3) for `r` summands** (step (5) of the proof of Theorem `thm:many`). -/
theorem class3_paper_r {r : ℕ} (hr : 3 ≤ r) (a : Fin r → ℤ) (ha : ∀ i, a i ≠ 0)
    (T : Fin r → Finset ℝ) {s ε : ℝ} (hsε : 2 * ε < s)
    (hsep : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, x ≠ y → s ≤ |x - y|)
    (hsep0 : ∀ i, ∀ x ∈ T i, x ≠ 0 → s ≤ |x|)
    (c : Fin r → ℝ → ℂ) (J : (Fin r → ℝ) → ℂ) {δ R : ℝ} (hδ0 : 0 ≤ δ)
    (hg : ∀ x ∈ T ⟨0, by omega⟩, x ≠ 0 → ‖c ⟨0, by omega⟩ x‖ ≤ δ)
    (hf : ∀ i, ∑ x ∈ T i, ‖c i x‖ ^ 2 ≤ 4) (hJ : ∀ p, ‖J p‖ ≤ R) :
    ‖∑ p ∈ (Fintype.piFinset T).filter
        (fun p => p ≠ 0 ∧ ∀ i j, |(a j : ℝ) * p i - a i * p j| ≤ ε),
      (∏ i, c i (p i)) * J p‖ ≤ 2 ^ (r - 1) * δ * R := by
  set C := (Fintype.piFinset T).filter
    (fun p => p ≠ 0 ∧ ∀ i j, |(a j : ℝ) * p i - a i * p j| ≤ ε) with hC
  have memC : ∀ p ∈ C, (∀ i, p i ∈ T i) ∧ p ≠ 0 ∧ ∀ i j, |(a j : ℝ) * p i - a i * p j| ≤ ε := by
    intro p hp
    rw [hC, mem_filter, Fintype.mem_piFinset] at hp
    exact ⟨hp.1, hp.2⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hJ 0)
  -- any one coordinate determines a class (3) vector
  have hdet : ∀ j, ∀ p ∈ C, ∀ q ∈ C, p j = q j → p = q := by
    intro j p hp q hq hpq
    obtain ⟨hpT, -, hpε⟩ := memC p hp
    obtain ⟨hqT, -, hqε⟩ := memC q hq
    funext i
    refine grid_eq (ha j) hsε (hsep i _ (hpT i) _ (hqT i)) ?_
    have := abs_sub ((a j : ℝ) * p i - a i * p j) ((a j : ℝ) * q i - a i * q j)
    rw [show (a j : ℝ) * p i - a i * p j - ((a j : ℝ) * q i - a i * q j) = a j * (p i - q i) by
      rw [hpq]; ring] at this
    linarith [hpε i j, hqε i j]
  -- every coordinate is non-zero
  have hnz : ∀ j, ∀ p ∈ C, p j ≠ 0 := by
    intro j p hp h0
    obtain ⟨hpT, hne, hpε⟩ := memC p hp
    apply hne
    funext i
    by_contra hi
    have h1 := hsep0 i _ (hpT i) hi
    have h2 := hpε i j
    rw [h0, mul_zero, sub_zero, abs_mul] at h2
    have h3 : (1 : ℝ) ≤ |(a j : ℝ)| := by have := Int.one_le_abs (ha j); exact_mod_cast this
    nlinarith [abs_nonneg (p i)]
  set i₀ : Fin r := ⟨0, by omega⟩
  set i₁ : Fin r := ⟨1, by omega⟩
  set i₂ : Fin r := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  have hinjS : ∀ j : Fin r, Set.InjOn (fun ϑ : Fin r → ℝ => fun k : ({j} : Finset (Fin r)) => ϑ k)
      C := by
    intro j p hp q hq hpq
    have := congrFun hpq ⟨j, mem_singleton_self j⟩
    exact hdet j p hp q hq this
  have h := class3_systems_abstract C c J T (fun p hp => (memC p hp).1) {i₀} (fun _ => i₀)
    (fun _ _ => mem_singleton_self _) (fun _ => {i₁}) (fun _ => {i₂}) (d := 1)
    (fun _ _ => disjoint_singleton.2 h12)
    (fun i hi => by rw [mem_singleton.1 hi, mem_singleton]; exact h01)
    (fun i hi => by rw [mem_singleton.1 hi, mem_singleton]; exact h02)
    (fun _ _ => card_singleton _) (fun _ _ => card_singleton _)
    (fun _ _ => hinjS i₁) (fun _ _ => hinjS i₂) hδ0 hR0
    (fun p hp => hg _ ((memC p hp).1 i₀) (hnz i₀ p hp)) (fun p _ => hJ p) hf
  refine h.trans (le_of_eq ?_)
  rw [card_singleton, Nat.cast_one, one_mul]
  have hpow : (2 : ℝ) ^ (r - 1 - 2 * 1) * 4 ^ 1 = 2 ^ (r - 1) := by
    rw [show (4 : ℝ) ^ 1 = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  calc δ * 2 ^ (r - 1 - 2 * 1) * 4 ^ 1 * R = (2 ^ (r - 1 - 2 * 1) * 4 ^ 1) * δ * R := by ring
    _ = 2 ^ (r - 1) * δ * R := by rw [hpow]

open Classical in
/-- With `δ = π g_1 η + ε₀ ≤ 4 G η`, class (3) contributes at most `2^{r+1} G η R`. -/
theorem class3_paper_r_const {r : ℕ} (hr : 3 ≤ r) (a : Fin r → ℤ) (ha : ∀ i, a i ≠ 0)
    (T : Fin r → Finset ℝ) {s ε : ℝ} (hsε : 2 * ε < s)
    (hsep : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, x ≠ y → s ≤ |x - y|)
    (hsep0 : ∀ i, ∀ x ∈ T i, x ≠ 0 → s ≤ |x|)
    (c : Fin r → ℝ → ℂ) (J : (Fin r → ℝ) → ℂ) {δ R G η : ℝ} (hδ0 : 0 ≤ δ)
    (hδG : δ ≤ 4 * G * η)
    (hg : ∀ x ∈ T ⟨0, by omega⟩, x ≠ 0 → ‖c ⟨0, by omega⟩ x‖ ≤ δ)
    (hf : ∀ i, ∑ x ∈ T i, ‖c i x‖ ^ 2 ≤ 4) (hJ : ∀ p, ‖J p‖ ≤ R) :
    ‖∑ p ∈ (Fintype.piFinset T).filter
        (fun p => p ≠ 0 ∧ ∀ i j, |(a j : ℝ) * p i - a i * p j| ≤ ε),
      (∏ i, c i (p i)) * J p‖ ≤ 2 ^ (r + 1) * G * η * R := by
  have h := class3_paper_r hr a ha T hsε hsep hsep0 c J hδ0 hg hf hJ
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hJ 0)
  have hp : (2 : ℝ) ^ (r + 1) = 2 ^ (r - 1) * 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  rw [hp]
  have h2 : (0 : ℝ) ≤ 2 ^ (r - 1) * R := by positivity
  calc _ ≤ 2 ^ (r - 1) * δ * R := h
    _ = δ * (2 ^ (r - 1) * R) := by ring
    _ ≤ (4 * G * η) * (2 ^ (r - 1) * R) := mul_le_mul_of_nonneg_right hδG h2
    _ = 2 ^ (r - 1) * 4 * G * η * R := by ring

/-! ### Claim 2 for a relation among `k` forms -/

/-- **Claim 2, `k` forms** (Lemma 6.1(ii) for `k = 2`; Step 2 of the proof of Theorem `thm:twoeq`
for `k = 3`; also Claim 2 of Lemma 6.1′ in `notes/unified-systems-proof.tex` for `k = d + 1`): if `Σ_i m_i φ_i = 0` with
`Σ |m_i| ≤ M`, `|ϑ_i| ≤ F`, `M (F + ε) < 1/D^k`, and every `φ_i + ϑ_i` lies in `𝔐′(D, ε)`, then
`|Σ_i m_i ϑ_i| ≤ M ε`. -/
theorem rel_pairing {k D : ℕ} (m : Fin k → ℤ) (φ ϑ : Fin k → ℝ) {ε F M : ℝ}
    (hrel : ∑ i, (m i : ℝ) * φ i = 0) (hM : ∑ i, |(m i : ℝ)| ≤ M) (hϑ : ∀ i, |ϑ i| ≤ F)
    (hε : 0 ≤ ε) (hC : M * (F + ε) < 1 / (D : ℝ) ^ k)
    (hin : ∀ i, InMprime D ε (φ i + ϑ i)) : |∑ i, (m i : ℝ) * ϑ i| ≤ M * ε := by
  classical
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp only [univ_eq_empty, sum_empty, abs_zero] at hM ⊢
    exact mul_nonneg hM hε
  have hF : 0 ≤ F := (abs_nonneg _).trans (hϑ ⟨0, hk⟩)
  choose b q hq1 hqD hbq using hin
  -- `φ_i + ϑ_i = b_i/q_i + η_i` with `|η_i| ≤ ε`
  set η : Fin k → ℝ := fun i => φ i + ϑ i - b i / q i with hη
  have hηε : ∀ i, |η i| ≤ ε := hbq
  set ρ : ℝ := ∑ i, (m i : ℝ) * (b i / q i) with hρ
  have hsum : ∑ i, (m i : ℝ) * ϑ i = ρ + ∑ i, (m i : ℝ) * η i := by
    have : ∑ i, (m i : ℝ) * ϑ i = ∑ i, (m i : ℝ) * (φ i + ϑ i) := by
      rw [← sub_eq_zero, ← sum_sub_distrib]
      simp only [← mul_sub, show ∀ i, ϑ i - (φ i + ϑ i) = -φ i from fun i => by ring, mul_neg,
        sum_neg_distrib, hrel, neg_zero]
    rw [this, hρ, ← sum_add_distrib]
    apply sum_congr rfl; intro i _
    rw [hη]; ring
  have hmη : |∑ i, (m i : ℝ) * η i| ≤ M * ε := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |(m i : ℝ) * η i| ≤ ∑ i, |(m i : ℝ)| * ε := by
          apply sum_le_sum; intro i _; rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hηε i) (abs_nonneg _)
      _ = (∑ i, |(m i : ℝ)|) * ε := by rw [sum_mul]
      _ ≤ M * ε := mul_le_mul_of_nonneg_right hM hε
  have hmϑ : |∑ i, (m i : ℝ) * ϑ i| ≤ M * F := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |(m i : ℝ) * ϑ i| ≤ ∑ i, |(m i : ℝ)| * F := by
          apply sum_le_sum; intro i _; rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hϑ i) (abs_nonneg _)
      _ = (∑ i, |(m i : ℝ)|) * F := by rw [sum_mul]
      _ ≤ M * F := mul_le_mul_of_nonneg_right hM hF
  -- `ρ Q` is an integer, `Q = ∏ q_i ≤ D^k`
  set Q : ℕ := ∏ i, q i with hQ
  have hQpos : (0 : ℝ) < Q := by
    rw [hQ]; push_cast; exact prod_pos (fun i _ => by exact_mod_cast hq1 i)
  have hQD : (Q : ℝ) ≤ (D : ℝ) ^ k := by
    rw [hQ]; push_cast
    calc ∏ i, (q i : ℝ) ≤ ∏ _i : Fin k, (D : ℝ) :=
          prod_le_prod₀ (fun i _ => by positivity) (fun i _ => by exact_mod_cast hqD i)
      _ = (D : ℝ) ^ k := by rw [prod_const, card_univ, Fintype.card_fin]
  obtain ⟨z, hz⟩ : ∃ z : ℤ, ρ * Q = z := by
    refine ⟨∑ i, m i * b i * ∏ j ∈ univ.erase i, (q j : ℤ), ?_⟩
    rw [hρ, sum_mul]
    push_cast
    apply sum_congr rfl; intro i _
    rw [hQ]; push_cast
    rw [← mul_prod_erase univ (fun j => (q j : ℝ)) (mem_univ i)]
    have : (q i : ℝ) ≠ 0 := by exact_mod_cast (show q i ≠ 0 by have := hq1 i; omega)
    field_simp
  have hρsmall : |ρ| < 1 / (D : ℝ) ^ k := by
    have : ρ = ∑ i, (m i : ℝ) * ϑ i - ∑ i, (m i : ℝ) * η i := by rw [hsum]; ring
    rw [this]
    have := abs_sub (∑ i, (m i : ℝ) * ϑ i) (∑ i, (m i : ℝ) * η i)
    nlinarith
  have hz0 : z = 0 := by
    have h1 : |(z : ℝ)| < 1 := by
      rw [← hz, abs_mul, abs_of_pos hQpos]
      have hD : (0 : ℝ) < (D : ℝ) ^ k := lt_of_lt_of_le hQpos hQD
      calc |ρ| * Q < 1 / (D : ℝ) ^ k * Q := mul_lt_mul_of_pos_right hρsmall hQpos
        _ ≤ 1 / (D : ℝ) ^ k * (D : ℝ) ^ k := mul_le_mul_of_nonneg_left hQD (by positivity)
        _ = 1 := by field_simp
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  have hρ0 : ρ = 0 := by
    have : ρ * Q = 0 := by rw [hz, hz0, Int.cast_zero]
    exact (mul_eq_zero.1 this).resolve_right hQpos.ne'
  rw [hsum, hρ0, zero_add]
  exact hmη

/-! ### Class (3) for the two equations (Step 3 of the proof of Theorem `thm:twoeq`) -/

theorem close_diff {x x' : ℝ} {z : ℤ} (hz : z ≠ 0) {e s : ℝ} (hs : 2 * e < s)
    (hsep : x ≠ x' → s ≤ |x - x'|) {u v : ℝ} (hu : |u| ≤ e) (hv : |v| ≤ e)
    (huv : u - v = (z : ℝ) * (x - x')) : x = x' :=
  grid_eq hz hs hsep (by rw [← huv]; have := abs_sub u v; linarith)

theorem zero_of_small {x : ℝ} {z : ℤ} (hz : z ≠ 0) {e s : ℝ} (hs : 2 * e < s)
    (hsep0 : x ≠ 0 → s ≤ |x|) (h : |(z : ℝ) * x| ≤ e) : x = 0 := by
  by_contra hx
  have h1 := hsep0 hx
  have h2 : (1 : ℝ) ≤ |(z : ℝ)| := by have := Int.one_le_abs hz; exact_mod_cast this
  rw [abs_mul] at h
  have h3 : 0 ≤ e := (mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans h
  nlinarith [abs_nonneg x]

/-- One case of Step 3: `|c_{i₀}| ≤ δ`, two blocks of `d ≤ 2` coordinates injective on the case. -/
theorem twoeq_case (K : Finset (Fin 5 → ℝ)) (T : Fin 5 → Finset ℝ)
    (hKT : ∀ p ∈ K, ∀ i, p i ∈ T i) (c : Fin 5 → ℝ → ℂ) (J : (Fin 5 → ℝ) → ℂ) (i₀ : Fin 5)
    (S₁ S₂ : Finset (Fin 5)) {d : ℕ} (hd : d ≤ 2) (hdisj : Disjoint S₁ S₂) (hn₁ : i₀ ∉ S₁)
    (hn₂ : i₀ ∉ S₂) (hc₁ : S₁.card = d) (hc₂ : S₂.card = d)
    (hinj₁ : ∀ p ∈ K, ∀ q ∈ K, (∀ j ∈ S₁, p j = q j) → p = q)
    (hinj₂ : ∀ p ∈ K, ∀ q ∈ K, (∀ j ∈ S₂, p j = q j) → p = q)
    {δ R : ℝ} (hδ0 : 0 ≤ δ) (hR0 : 0 ≤ R) (hδ : ∀ p ∈ K, ‖c i₀ (p i₀)‖ ≤ δ)
    (hR : ∀ p ∈ K, ‖J p‖ ≤ R) (hf : ∀ i, ∑ x ∈ T i, ‖c i x‖ ^ 2 ≤ 4) :
    ‖∑ p ∈ K, (∏ i, c i (p i)) * J p‖ ≤ 16 * δ * R := by
  have h := class3_systems_abstract K c J T hKT {i₀} (fun _ => i₀) (fun _ _ => mem_singleton_self _)
    (fun _ => S₁) (fun _ => S₂) (d := d) (fun _ _ => hdisj)
    (fun i hi => by rw [mem_singleton.1 hi]; exact hn₁)
    (fun i hi => by rw [mem_singleton.1 hi]; exact hn₂) (fun _ _ => hc₁) (fun _ _ => hc₂)
    (fun _ _ p hp q hq hpq => hinj₁ p hp q hq (fun j hj => congrFun hpq ⟨j, hj⟩))
    (fun _ _ p hp q hq hpq => hinj₂ p hp q hq (fun j hj => congrFun hpq ⟨j, hj⟩))
    hδ0 hR0 hδ hR hf
  refine h.trans (le_of_eq ?_)
  rw [card_singleton, Nat.cast_one, one_mul]
  have hpow : (2 : ℝ) ^ (5 - 1 - 2 * d) * 4 ^ d = 16 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add,
      show 5 - 1 - 2 * d + 2 * d = 4 by omega]
    norm_num
  calc δ * 2 ^ (5 - 1 - 2 * d) * 4 ^ d * R = (2 ^ (5 - 1 - 2 * d) * 4 ^ d) * δ * R := by ring
    _ = 16 * δ * R := by rw [hpow]

open Classical in
/-- **Class (3) for the system `a₁u₁ + a₂u₂ + a₃u₃ = b₁`, `c₃u₃ + c₄u₄ + c₅u₅ = b₂`** (Step 3 of
the proof of Theorem `thm:twoeq`): over the non-zero `ϑ` with `|a₂ϑ₁ - a₁ϑ₂| ≤ e₂`,
`|c₅ϑ₄ - c₄ϑ₅| ≤ e₂` and `|Δ| ≤ e₃`, `Δ = a₁c₄ϑ₃ - a₃c₄ϑ₁ - a₁c₃ϑ₄`, on grids with spacing
`s > 2e₂, 2e₃`, the sum is at most `4 · 16 δ R` (coordinates `ϑ₁, …, ϑ₅` are `p 0, …, p 4`). -/
theorem class3_twoeq (a1 a2 a3 c3 c4 c5 : ℤ) (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (ha3 : a3 ≠ 0)
    (hc3 : c3 ≠ 0) (hc4 : c4 ≠ 0) (hc5 : c5 ≠ 0) (T : Fin 5 → Finset ℝ) {s e₂ e₃ : ℝ}
    (h2 : 2 * e₂ < s) (h3 : 2 * e₃ < s)
    (hsep : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, x ≠ y → s ≤ |x - y|)
    (hsep0 : ∀ i, ∀ x ∈ T i, x ≠ 0 → s ≤ |x|)
    (c : Fin 5 → ℝ → ℂ) (J : (Fin 5 → ℝ) → ℂ) {δ R : ℝ} (hδ0 : 0 ≤ δ)
    (hg : ∀ i, ∀ x ∈ T i, x ≠ 0 → ‖c i x‖ ≤ δ) (hf : ∀ i, ∑ x ∈ T i, ‖c i x‖ ^ 2 ≤ 4)
    (hJ : ∀ p, ‖J p‖ ≤ R) :
    ‖∑ p ∈ (Fintype.piFinset T).filter (fun p => p ≠ 0 ∧
        |(a2 : ℝ) * p 0 - a1 * p 1| ≤ e₂ ∧ |(c5 : ℝ) * p 3 - c4 * p 4| ≤ e₂ ∧
        |(a1 : ℝ) * c4 * p 2 - a3 * c4 * p 0 - a1 * c3 * p 3| ≤ e₃),
      (∏ i, c i (p i)) * J p‖ ≤ 64 * δ * R := by
  set K := (Fintype.piFinset T).filter (fun p => p ≠ 0 ∧
        |(a2 : ℝ) * p 0 - a1 * p 1| ≤ e₂ ∧ |(c5 : ℝ) * p 3 - c4 * p 4| ≤ e₂ ∧
        |(a1 : ℝ) * c4 * p 2 - a3 * c4 * p 0 - a1 * c3 * p 3| ≤ e₃) with hK
  have memK : ∀ p ∈ K, (∀ i, p i ∈ T i) ∧ p ≠ 0 ∧
      |(a2 : ℝ) * p 0 - a1 * p 1| ≤ e₂ ∧ |(c5 : ℝ) * p 3 - c4 * p 4| ≤ e₂ ∧
      |(a1 : ℝ) * c4 * p 2 - a3 * c4 * p 0 - a1 * c3 * p 3| ≤ e₃ := by
    intro p hp
    rw [hK, mem_filter, Fintype.mem_piFinset] at hp
    exact ⟨hp.1, hp.2⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hJ 0)
  have hsp : ∀ p ∈ K, ∀ q ∈ K, ∀ i, p i ≠ q i → s ≤ |p i - q i| := fun p hp q hq i =>
    hsep i _ ((memK p hp).1 i) _ ((memK q hq).1 i)
  have hs0 : ∀ p ∈ K, ∀ i, p i ≠ 0 → s ≤ |p i| := fun p hp i => hsep0 i _ ((memK p hp).1 i)
  -- one coordinate (or two) determines another
  have L12 : ∀ p ∈ K, ∀ q ∈ K, p 0 = q 0 → p 1 = q 1 := fun p hp q hq e =>
    close_diff (z := -a1) (neg_ne_zero.2 ha1) h2 (hsp p hp q hq 1) (memK p hp).2.2.1
      (memK q hq).2.2.1 (by rw [e]; push_cast; ring)
  have L21 : ∀ p ∈ K, ∀ q ∈ K, p 1 = q 1 → p 0 = q 0 := fun p hp q hq e =>
    close_diff (z := a2) ha2 h2 (hsp p hp q hq 0) (memK p hp).2.2.1
      (memK q hq).2.2.1 (by rw [e]; ring)
  have L45 : ∀ p ∈ K, ∀ q ∈ K, p 3 = q 3 → p 4 = q 4 := fun p hp q hq e =>
    close_diff (z := -c4) (neg_ne_zero.2 hc4) h2 (hsp p hp q hq 4) (memK p hp).2.2.2.1
      (memK q hq).2.2.2.1 (by rw [e]; push_cast; ring)
  have L54 : ∀ p ∈ K, ∀ q ∈ K, p 4 = q 4 → p 3 = q 3 := fun p hp q hq e =>
    close_diff (z := c5) hc5 h2 (hsp p hp q hq 3) (memK p hp).2.2.2.1
      (memK q hq).2.2.2.1 (by rw [e]; ring)
  have L3 : ∀ p ∈ K, ∀ q ∈ K, p 0 = q 0 → p 3 = q 3 → p 2 = q 2 := fun p hp q hq e0 e3 =>
    close_diff (z := a1 * c4) (mul_ne_zero ha1 hc4) h3 (hsp p hp q hq 2) (memK p hp).2.2.2.2
      (memK q hq).2.2.2.2 (by rw [e0, e3]; push_cast; ring)
  have L1 : ∀ p ∈ K, ∀ q ∈ K, p 2 = q 2 → p 3 = q 3 → p 0 = q 0 := fun p hp q hq e2 e3 =>
    close_diff (z := -(a3 * c4)) (neg_ne_zero.2 (mul_ne_zero ha3 hc4)) h3 (hsp p hp q hq 0)
      (memK p hp).2.2.2.2 (memK q hq).2.2.2.2 (by rw [e2, e3]; push_cast; ring)
  have L4 : ∀ p ∈ K, ∀ q ∈ K, p 0 = q 0 → p 2 = q 2 → p 3 = q 3 := fun p hp q hq e0 e2 =>
    close_diff (z := -(a1 * c3)) (neg_ne_zero.2 (mul_ne_zero ha1 hc3)) h3 (hsp p hp q hq 3)
      (memK p hp).2.2.2.2 (memK q hq).2.2.2.2 (by rw [e0, e2]; push_cast; ring)
  -- zero coordinates
  have Z12 : ∀ p ∈ K, p 0 = 0 → p 1 = 0 := fun p hp h0 =>
    zero_of_small (z := -a1) (neg_ne_zero.2 ha1) h2 (hs0 p hp 1)
      (by have := (memK p hp).2.2.1; rw [h0] at this; push_cast; convert this using 2; ring)
  have Z21 : ∀ p ∈ K, p 1 = 0 → p 0 = 0 := fun p hp h1 =>
    zero_of_small (z := a2) ha2 h2 (hs0 p hp 0)
      (by have := (memK p hp).2.2.1; rw [h1] at this; convert this using 2; ring)
  have Z45 : ∀ p ∈ K, p 3 = 0 → p 4 = 0 := fun p hp h3' =>
    zero_of_small (z := -c4) (neg_ne_zero.2 hc4) h2 (hs0 p hp 4)
      (by have := (memK p hp).2.2.2.1; rw [h3'] at this; push_cast; convert this using 2; ring)
  have Z54 : ∀ p ∈ K, p 4 = 0 → p 3 = 0 := fun p hp h4 =>
    zero_of_small (z := c5) hc5 h2 (hs0 p hp 3)
      (by have := (memK p hp).2.2.2.1; rw [h4] at this; convert this using 2; ring)
  have Z3 : ∀ p ∈ K, p 0 = 0 → p 3 = 0 → p 2 = 0 := fun p hp h0 h3' =>
    zero_of_small (z := a1 * c4) (mul_ne_zero ha1 hc4) h3 (hs0 p hp 2)
      (by have := (memK p hp).2.2.2.2; rw [h0, h3'] at this; push_cast; convert this using 2; ring)
  have hall : ∀ p q : Fin 5 → ℝ, p 0 = q 0 → p 1 = q 1 → p 2 = q 2 → p 3 = q 3 → p 4 = q 4 →
      p = q := by
    intro p q e0 e1 e2 e3 e4
    funext i; fin_cases i
    exacts [e0, e1, e2, e3, e4]
  have hne : ∀ p ∈ K, p ≠ 0 := fun p hp => (memK p hp).2.1
  have hz : ∀ p : Fin 5 → ℝ, p 0 = 0 → p 1 = 0 → p 2 = 0 → p 3 = 0 → p 4 = 0 → p = 0 :=
    fun p e0 e1 e2 e3 e4 => hall p 0 e0 e1 e2 e3 e4
  -- the four cases
  set KC := K.filter (fun p => p 0 = 0)
  set KD := (K.filter (fun p => ¬ p 0 = 0)).filter (fun p => p 3 = 0)
  set KA := ((K.filter (fun p => ¬ p 0 = 0)).filter (fun p => ¬ p 3 = 0)).filter (fun p => p 2 ≠ 0)
  set KB := ((K.filter (fun p => ¬ p 0 = 0)).filter (fun p => ¬ p 3 = 0)).filter
    (fun p => ¬ p 2 ≠ 0)
  have hsplit : ∑ p ∈ K, (∏ i, c i (p i)) * J p = (∑ p ∈ KC, (∏ i, c i (p i)) * J p) +
      ((∑ p ∈ KD, (∏ i, c i (p i)) * J p) + ((∑ p ∈ KA, (∏ i, c i (p i)) * J p) +
        ∑ p ∈ KB, (∏ i, c i (p i)) * J p)) := by
    rw [← sum_filter_add_sum_filter_not K (fun p => p 0 = 0),
      ← sum_filter_add_sum_filter_not (K.filter (fun p => ¬ p 0 = 0)) (fun p => p 3 = 0),
      ← sum_filter_add_sum_filter_not ((K.filter (fun p => ¬ p 0 = 0)).filter
        (fun p => ¬ p 3 = 0)) (fun p => p 2 ≠ 0)]
  have mem : ∀ {P : (Fin 5 → ℝ) → Prop} [DecidablePred P] {L : Finset (Fin 5 → ℝ)},
      L ⊆ K → ∀ p ∈ L.filter P, p ∈ K ∧ P p := fun hL p hp =>
    ⟨hL (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩
  have sub1 : K.filter (fun p => ¬ p 0 = 0) ⊆ K := filter_subset _ _
  have sub2 : (K.filter (fun p => ¬ p 0 = 0)).filter (fun p => ¬ p 3 = 0) ⊆ K :=
    (filter_subset _ _).trans sub1
  have mKC : ∀ p ∈ KC, p ∈ K ∧ p 0 = 0 := mem subset_rfl
  have mKD : ∀ p ∈ KD, p ∈ K ∧ p 0 ≠ 0 ∧ p 3 = 0 := fun p hp =>
    ⟨(mem sub1 p hp).1, (mem_filter.1 (mem_filter.1 hp).1).2, (mem sub1 p hp).2⟩
  have mKA : ∀ p ∈ KA, p ∈ K ∧ p 0 ≠ 0 ∧ p 3 ≠ 0 ∧ p 2 ≠ 0 := fun p hp =>
    ⟨(mem sub2 p hp).1, (mem_filter.1 (mem_filter.1 (mem_filter.1 hp).1).1).2,
      (mem_filter.1 (mem_filter.1 hp).1).2, (mem sub2 p hp).2⟩
  have mKB : ∀ p ∈ KB, p ∈ K ∧ p 0 ≠ 0 ∧ p 3 ≠ 0 ∧ p 2 = 0 := fun p hp =>
    ⟨(mem sub2 p hp).1, (mem_filter.1 (mem_filter.1 (mem_filter.1 hp).1).1).2,
      (mem_filter.1 (mem_filter.1 hp).1).2, not_not.1 (mem sub2 p hp).2⟩
  have hT : ∀ L : Finset (Fin 5 → ℝ), (∀ p ∈ L, p ∈ K) → ∀ p ∈ L, ∀ i, p i ∈ T i :=
    fun L hL p hp => (memK p (hL p hp)).1
  -- case C: `ϑ₁ = ϑ₂ = 0`; `c₅` small, blocks `{ϑ₄}`, `{ϑ₃}`
  have bC := twoeq_case KC T (hT KC fun p hp => (mKC p hp).1) c J 4 {3} {2} (d := 1) (by norm_num)
    (by decide) (by decide) (by decide) (card_singleton _) (card_singleton _)
    (fun p hp q hq e => by
      obtain ⟨hpK, hp0⟩ := mKC p hp; obtain ⟨hqK, hq0⟩ := mKC q hq
      have e3 := e 3 (mem_singleton_self _)
      have e0 : p 0 = q 0 := by rw [hp0, hq0]
      exact hall p q e0 (by rw [Z12 p hpK hp0, Z12 q hqK hq0]) (L3 p hpK q hqK e0 e3) e3
        (L45 p hpK q hqK e3))
    (fun p hp q hq e => by
      obtain ⟨hpK, hp0⟩ := mKC p hp; obtain ⟨hqK, hq0⟩ := mKC q hq
      have e2 := e 2 (mem_singleton_self _)
      have e0 : p 0 = q 0 := by rw [hp0, hq0]
      have e3 := L4 p hpK q hqK e0 e2
      exact hall p q e0 (by rw [Z12 p hpK hp0, Z12 q hqK hq0]) e2 e3 (L45 p hpK q hqK e3))
    hδ0 hR0
    (fun p hp => by
      obtain ⟨hpK, hp0⟩ := mKC p hp
      refine hg 4 _ ((memK p hpK).1 4) (fun h4 => hne p hpK ?_)
      have h3' := Z54 p hpK h4
      exact hz p hp0 (Z12 p hpK hp0) (Z3 p hpK hp0 h3') h3' h4)
    (fun p _ => hJ p) hf
  -- case D: `ϑ₄ = ϑ₅ = 0`; `c₂` small, blocks `{ϑ₁}`, `{ϑ₃}`
  have bD := twoeq_case KD T (hT KD fun p hp => (mKD p hp).1) c J 1 {0} {2} (d := 1) (by norm_num)
    (by decide) (by decide) (by decide) (card_singleton _) (card_singleton _)
    (fun p hp q hq e => by
      obtain ⟨hpK, -, hp3⟩ := mKD p hp; obtain ⟨hqK, -, hq3⟩ := mKD q hq
      have e0 := e 0 (mem_singleton_self _)
      have e3 : p 3 = q 3 := by rw [hp3, hq3]
      exact hall p q e0 (L12 p hpK q hqK e0) (L3 p hpK q hqK e0 e3) e3
        (by rw [Z45 p hpK hp3, Z45 q hqK hq3]))
    (fun p hp q hq e => by
      obtain ⟨hpK, -, hp3⟩ := mKD p hp; obtain ⟨hqK, -, hq3⟩ := mKD q hq
      have e2 := e 2 (mem_singleton_self _)
      have e3 : p 3 = q 3 := by rw [hp3, hq3]
      have e0 := L1 p hpK q hqK e2 e3
      exact hall p q e0 (L12 p hpK q hqK e0) e2 e3 (by rw [Z45 p hpK hp3, Z45 q hqK hq3]))
    hδ0 hR0
    (fun p hp => by
      obtain ⟨hpK, hp0, -⟩ := mKD p hp
      exact hg 1 _ ((memK p hpK).1 1) (fun h1 => hp0 (Z21 p hpK h1)))
    (fun p _ => hJ p) hf
  -- case A: all non-zero; `c₃` small, blocks `{ϑ₂, ϑ₅}`, `{ϑ₁, ϑ₄}`
  have bA := twoeq_case KA T (hT KA fun p hp => (mKA p hp).1) c J 2 {1, 4} {0, 3} (d := 2)
    le_rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun p hp q hq e => by
      obtain ⟨hpK, -⟩ := mKA p hp; obtain ⟨hqK, -⟩ := mKA q hq
      have e1 := e 1 (by decide); have e4 := e 4 (by decide)
      have e0 := L21 p hpK q hqK e1; have e3 := L54 p hpK q hqK e4
      exact hall p q e0 e1 (L3 p hpK q hqK e0 e3) e3 e4)
    (fun p hp q hq e => by
      obtain ⟨hpK, -⟩ := mKA p hp; obtain ⟨hqK, -⟩ := mKA q hq
      have e0 := e 0 (by decide); have e3 := e 3 (by decide)
      exact hall p q e0 (L12 p hpK q hqK e0) (L3 p hpK q hqK e0 e3) e3 (L45 p hpK q hqK e3))
    hδ0 hR0
    (fun p hp => by
      obtain ⟨hpK, -, -, hp2⟩ := mKA p hp
      exact hg 2 _ ((memK p hpK).1 2) hp2)
    (fun p _ => hJ p) hf
  -- case B: `ϑ₃ = 0`, the others non-zero; `c₁` small, blocks `{ϑ₂}`, `{ϑ₄}`
  have bB := twoeq_case KB T (hT KB fun p hp => (mKB p hp).1) c J 0 {1} {3} (d := 1) (by norm_num)
    (by decide) (by decide) (by decide) (card_singleton _) (card_singleton _)
    (fun p hp q hq e => by
      obtain ⟨hpK, -, -, hp2⟩ := mKB p hp; obtain ⟨hqK, -, -, hq2⟩ := mKB q hq
      have e1 := e 1 (mem_singleton_self _)
      have e0 := L21 p hpK q hqK e1
      have e2 : p 2 = q 2 := by rw [hp2, hq2]
      have e3 := L4 p hpK q hqK e0 e2
      exact hall p q e0 e1 e2 e3 (L45 p hpK q hqK e3))
    (fun p hp q hq e => by
      obtain ⟨hpK, -, -, hp2⟩ := mKB p hp; obtain ⟨hqK, -, -, hq2⟩ := mKB q hq
      have e3 := e 3 (mem_singleton_self _)
      have e2 : p 2 = q 2 := by rw [hp2, hq2]
      have e0 := L1 p hpK q hqK e2 e3
      exact hall p q e0 (L12 p hpK q hqK e0) e2 e3 (L45 p hpK q hqK e3))
    hδ0 hR0
    (fun p hp => by
      obtain ⟨hpK, hp0, -⟩ := mKB p hp
      exact hg 0 _ ((memK p hpK).1 0) hp0)
    (fun p _ => hJ p) hf
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add bC ((norm_add_le _ _).trans (add_le_add bD
    ((norm_add_le _ _).trans (add_le_add bA bB))))).trans (le_of_eq ?_)
  ring

/-- With `δ ≤ 4 G η`, class (3) for the two equations contributes at most `256 G η R`. -/
theorem class3_twoeq_const (a1 a2 a3 c3 c4 c5 : ℤ) (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (ha3 : a3 ≠ 0)
    (hc3 : c3 ≠ 0) (hc4 : c4 ≠ 0) (hc5 : c5 ≠ 0) (T : Fin 5 → Finset ℝ) {s e₂ e₃ : ℝ}
    (h2 : 2 * e₂ < s) (h3 : 2 * e₃ < s)
    (hsep : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, x ≠ y → s ≤ |x - y|)
    (hsep0 : ∀ i, ∀ x ∈ T i, x ≠ 0 → s ≤ |x|)
    (c : Fin 5 → ℝ → ℂ) (J : (Fin 5 → ℝ) → ℂ) {δ R G η : ℝ} (hδ0 : 0 ≤ δ)
    (hδG : δ ≤ 4 * G * η)
    (hg : ∀ i, ∀ x ∈ T i, x ≠ 0 → ‖c i x‖ ≤ δ) (hf : ∀ i, ∑ x ∈ T i, ‖c i x‖ ^ 2 ≤ 4)
    (hJ : ∀ p, ‖J p‖ ≤ R) :
    ‖∑ p ∈ (Fintype.piFinset T).filter (fun p => p ≠ 0 ∧
        |(a2 : ℝ) * p 0 - a1 * p 1| ≤ e₂ ∧ |(c5 : ℝ) * p 3 - c4 * p 4| ≤ e₂ ∧
        |(a1 : ℝ) * c4 * p 2 - a3 * c4 * p 0 - a1 * c3 * p 3| ≤ e₃),
      (∏ i, c i (p i)) * J p‖ ≤ 256 * G * η * R := by
  have h := class3_twoeq a1 a2 a3 c3 c4 c5 ha1 ha2 ha3 hc3 hc4 hc5 T h2 h3 hsep hsep0 c J hδ0 hg
    hf hJ
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hJ 0)
  nlinarith

end DigitSums

#print axioms DigitSums.norm_prod_sub_prod_le
#print axioms DigitSums.two_pow_le
#print axioms DigitSums.twoeq_case
#print axioms DigitSums.prod_one_add_sub_one_le
#print axioms DigitSums.telescope_r
#print axioms DigitSums.class3_paper_r
#print axioms DigitSums.class3_paper_r_const
#print axioms DigitSums.rel_pairing
#print axioms DigitSums.class3_twoeq
#print axioms DigitSums.class3_twoeq_const
