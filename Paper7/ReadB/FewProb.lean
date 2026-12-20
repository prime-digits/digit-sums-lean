/-
  ReadB/FewProb.lean — lem:few (paper §6.3), finitary form at one length, in the m-subset model
  of Scale.lean (V uniform among the m-subsets of [n], X uniform on E).

  * `card_large_inter`, `hyper_tail`: P_V(|V ∩ P| ≥ s) ≤ (|P| m / n)^s / s!  (union bound over
    s-subsets of P; replaces the binomial tail of the paper);
  * `few_finitary`: the fraction of (V, x) with log |fib_J(V,x)| < m/2 is at most
    max_x P_V(|V ∩ P_J(x)| > s₀) + 100 (n log 2 - log |E|)/m + (Σ_{i≤s₀} C(m,i) 2^i) ⌈e^{m/2}⌉ / e^{m log 2 - m/100}.
-/
import Mathlib
import ReadB.Scale
import ReadB.Tail
import ReadB.Few

open Finset Real

namespace ReadB

/-! ## The hypergeometric tail by a union bound -/

theorem card_contain (n : ℕ) (T : Finset (Fin n)) (m : ℕ) (hTm : T.card ≤ m) :
    ((powersetCard m (univ : Finset (Fin n))).filter (fun V => T ⊆ V)).card
      ≤ (n - T.card).choose (m - T.card) := by
  classical
  have hsub : (powersetCard m (univ : Finset (Fin n))).filter (fun V => T ⊆ V)
      ⊆ (powersetCard (m - T.card) (univ \ T)).image (fun W => W ∪ T) := by
    intro V hV
    obtain ⟨hV1, hV2⟩ := mem_filter.1 hV
    refine mem_image.2 ⟨V \ T, ?_, sdiff_union_of_subset hV2⟩
    rw [mem_powersetCard]
    refine ⟨sdiff_subset_sdiff (subset_univ V) le_rfl, ?_⟩
    rw [card_sdiff_of_subset hV2, (mem_powersetCard.1 hV1).2]
  calc _ ≤ _ := card_le_card hsub
    _ ≤ (powersetCard (m - T.card) (univ \ T)).card := card_image_le
    _ = _ := by rw [card_powersetCard, card_univ_diff, Fintype.card_fin]

theorem card_large_inter (n : ℕ) (P : Finset (Fin n)) (m s : ℕ) :
    ((powersetCard m (univ : Finset (Fin n))).filter (fun V => s ≤ (V ∩ P).card)).card
      ≤ P.card.choose s * (n - s).choose (m - s) := by
  classical
  by_cases hsm : s ≤ m
  · have hsub : (powersetCard m (univ : Finset (Fin n))).filter (fun V => s ≤ (V ∩ P).card)
        ⊆ (powersetCard s P).biUnion
            (fun T => (powersetCard m (univ : Finset (Fin n))).filter (fun V => T ⊆ V)) := by
      intro V hV
      obtain ⟨hV1, hV2⟩ := mem_filter.1 hV
      obtain ⟨T, hT1, hT2⟩ := exists_subset_card_eq hV2
      refine mem_biUnion.2 ⟨T, mem_powersetCard.2 ⟨hT1.trans inter_subset_right, hT2⟩, ?_⟩
      exact mem_filter.2 ⟨hV1, hT1.trans inter_subset_left⟩
    calc _ ≤ _ := card_le_card hsub
      _ ≤ ∑ T ∈ powersetCard s P,
            ((powersetCard m (univ : Finset (Fin n))).filter (fun V => T ⊆ V)).card :=
          card_biUnion_le
      _ ≤ ∑ T ∈ powersetCard s P, (n - s).choose (m - s) := by
          apply sum_le_sum; intro T hT
          have hTc := (mem_powersetCard.1 hT).2
          have := card_contain n T m (by omega)
          rwa [hTc] at this
      _ = _ := by rw [sum_const, card_powersetCard, smul_eq_mul]
  · have : (powersetCard m (univ : Finset (Fin n))).filter (fun V => s ≤ (V ∩ P).card) = ∅ := by
      apply filter_false_of_mem
      intro V hV h
      have := (card_le_card (inter_subset_left (s₁ := V) (s₂ := P))).trans
        (mem_powersetCard.1 hV).2.le
      omega
    rw [this]; simp

/-- `C(m,s) n^s ≤ C(n,s) m^s` for `m ≤ n`. -/
theorem choose_mul_pow_le {m n : ℕ} (hmn : m ≤ n) (s : ℕ) :
    ((m.choose s : ℕ) : ℝ) * (n : ℝ) ^ s ≤ ((n.choose s : ℕ) : ℝ) * (m : ℝ) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hm := Nat.choose_succ_right_eq m s
    have hn := Nat.choose_succ_right_eq n s
    have hm' : ((m.choose (s + 1) : ℕ) : ℝ) * (s + 1) = (m.choose s : ℕ) * ((m - s : ℕ) : ℝ) := by
      exact_mod_cast hm
    have hn' : ((n.choose (s + 1) : ℕ) : ℝ) * (s + 1) = (n.choose s : ℕ) * ((n - s : ℕ) : ℝ) := by
      exact_mod_cast hn
    have hs1 : (0 : ℝ) < s + 1 := by positivity
    have hmr : (m : ℝ) ≤ n := by exact_mod_cast hmn
    -- (m - s) n ≤ (n - s) m in ℕ-subtraction form
    have key : ((m - s : ℕ) : ℝ) * n ≤ ((n - s : ℕ) : ℝ) * m := by
      by_cases hs : s ≤ m
      · rw [Nat.cast_sub hs, Nat.cast_sub (hs.trans hmn)]
        nlinarith [show (0:ℝ) ≤ s from Nat.cast_nonneg s]
      · rw [Nat.sub_eq_zero_of_le (by omega)]; simp; positivity
    have h0 : (0 : ℝ) ≤ (m.choose s : ℕ) := Nat.cast_nonneg _
    have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ s := by positivity
    have hm0 : (0 : ℝ) ≤ (m : ℝ) ^ s := by positivity
    rw [← mul_le_mul_iff_of_pos_right hs1]
    calc ((m.choose (s + 1) : ℕ) : ℝ) * (n : ℝ) ^ (s + 1) * (s + 1)
        = ((m.choose (s + 1) : ℕ) : ℝ) * (s + 1) * (n : ℝ) ^ s * n := by ring
      _ = (m.choose s : ℕ) * ((m - s : ℕ) : ℝ) * (n : ℝ) ^ s * n := by rw [hm']
      _ = ((m.choose s : ℕ) * (n : ℝ) ^ s) * (((m - s : ℕ) : ℝ) * n) := by ring
      _ ≤ ((n.choose s : ℕ) * (m : ℝ) ^ s) * (((n - s : ℕ) : ℝ) * m) := by
          apply mul_le_mul ih key (by positivity) (by positivity)
      _ = (n.choose s : ℕ) * ((n - s : ℕ) : ℝ) * (m : ℝ) ^ s * m := by ring
      _ = ((n.choose (s + 1) : ℕ) : ℝ) * (s + 1) * (m : ℝ) ^ s * m := by rw [hn']
      _ = ((n.choose (s + 1) : ℕ) : ℝ) * (m : ℝ) ^ (s + 1) * (s + 1) := by ring

/-- **Hypergeometric tail.** For `V` uniform among the `m`-subsets of `[n]`,
`P(|V ∩ P| ≥ s) ≤ (|P| m / n)^s / s!`. -/
theorem hyper_tail {n : ℕ} (P : Finset (Fin n)) {m : ℕ} (hmn : m ≤ n) (hn : 0 < n) (s : ℕ) :
    (((powersetCard m (univ : Finset (Fin n))).filter (fun V => s ≤ (V ∩ P).card)).card : ℝ)
      / (n.choose m : ℕ) ≤ ((P.card : ℝ) * m / n) ^ s / s.factorial := by
  have hC : (0 : ℝ) < (n.choose m : ℕ) := by exact_mod_cast Nat.choose_pos hmn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hC]
  by_cases hsm : s ≤ m
  · have h1 := card_large_inter n P m s
    -- C(n,m) C(m,s) = C(n,s) C(n-s, m-s)
    have hid := Nat.choose_mul (n := n) (k := m) (s := s) hsm
    have hid' : ((n.choose m : ℕ) : ℝ) * (m.choose s : ℕ) = (n.choose s : ℕ) * ((n - s).choose (m - s) : ℕ) := by
      exact_mod_cast hid
    have hCns : (0 : ℝ) < (n.choose s : ℕ) := by exact_mod_cast Nat.choose_pos (hsm.trans hmn)
    have hP := Nat.choose_le_pow_div (α := ℝ) s P.card
    have hcm := choose_mul_pow_le hmn s
    have hf : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
    calc (((powersetCard m (univ : Finset (Fin n))).filter (fun V => s ≤ (V ∩ P).card)).card : ℝ)
        ≤ ((P.card.choose s : ℕ) : ℝ) * ((n - s).choose (m - s) : ℕ) := by exact_mod_cast h1
      _ = ((P.card.choose s : ℕ) : ℝ) * ((n.choose m : ℕ) * (m.choose s : ℕ) / (n.choose s : ℕ)) := by
          rw [hid']; field_simp
      _ ≤ ((P.card : ℝ) ^ s / s.factorial) * ((n.choose m : ℕ) * ((m : ℝ) ^ s / (n : ℝ) ^ s)) := by
          apply mul_le_mul hP _ (by positivity) (by positivity)
          rw [mul_div_assoc]
          apply mul_le_mul_of_nonneg_left _ hC.le
          rw [div_le_div_iff₀ hCns (by positivity)]
          linarith
      _ = _ := by rw [div_pow, mul_pow]; field_simp
  · have : ((powersetCard m (univ : Finset (Fin n))).filter (fun V => s ≤ (V ∩ P).card)) = ∅ := by
      apply filter_false_of_mem
      intro V hV h
      have := (card_le_card (inter_subset_left (s₁ := V) (s₂ := P))).trans
        (mem_powersetCard.1 hV).2.le
      omega
    rw [this]; simp; positivity

/-! ## lem:few at one length -/

section FewLemma

variable {n k : ℕ} {τ : Type*} [DecidableEq τ]

/-- Bits tested by the terms indexed by `J`. -/
def PJ (t : Fin k → (Fin n → Bool) → τ) (S : τ → Finset (Fin n)) (J : Finset (Fin k))
    (x : Fin n → Bool) : Finset (Fin n) :=
  J.biUnion fun j => S (t j x)

theorem fib_const_eq {τ' τ'' : Type*} [DecidableEq τ'] [DecidableEq τ'']
    (E : Finset (Fin n → Bool)) (u : (Fin n → Bool) → τ') (u' : (Fin n → Bool) → τ'')
    (hu : ∀ y z, u y = u z) (hu' : ∀ y z, u' y = u' z) (V : Finset (Fin n)) (x : Fin n → Bool) :
    fib E u V x = fib E u' V x := by
  ext y; simp only [mem_fib, hu y x, hu' y x]

theorem fibJ_eq_filter (E : Finset (Fin n → Bool)) (t : Fin k → (Fin n → Bool) → τ)
    (J : Finset (Fin k)) (V : Finset (Fin n)) (y : Fin n → Bool) :
    fib E (tJ t J) V y = (fib E (tJ t ∅) V y).filter fun z => tJ t J z = tJ t J y := by
  ext z
  simp only [mem_filter, mem_fib, tJ_eq_iff, notMem_empty, IsEmpty.forall_iff, implies_true,
    and_true]
  tauto

/-- **lem:few (finitary).** -/
theorem few_finitary (E : Finset (Fin n → Bool)) (hE : E.Nonempty)
    (t : Fin k → (Fin n → Bool) → τ) (S : τ → Finset (Fin n))
    (hpriv : ∀ j, ∀ x ∈ E, ∀ y ∈ E, (∀ i ∈ S (t j x), y i = x i) → t j y = t j x)
    (J : Finset (Fin k)) {m : ℕ} (hm : m ≤ n) (hn : 0 < n) (hm0 : 0 < m) {p : ℝ}
    (hp : ∀ x ∈ E, ((PJ t S J x).card : ℝ) ≤ p) (s0 : ℕ) :
    (((powersetCard m (univ : Finset (Fin n)) ×ˢ E).filter
        (fun Vx => Real.log (fib E (tJ t J) Vx.1 Vx.2).card < m / 2)).card : ℝ)
      / ((n.choose m : ℕ) * E.card)
      ≤ (p * m / n) ^ (s0 + 1) / (s0 + 1).factorial
        + 100 * (n * Real.log 2 - Real.log E.card) / m
        + (∑ i ∈ range (s0 + 1), m.choose i * 2 ^ i : ℕ) * (⌈Real.exp (m / 2)⌉₊ : ℝ)
          / Real.exp (m * Real.log 2 - m / 100) := by
  classical
  set PV := powersetCard m (univ : Finset (Fin n)) with hPV
  set CV := ((n.choose m : ℕ) : ℝ) with hCV
  have hCV0 : 0 < CV := by rw [hCV]; exact_mod_cast Nat.choose_pos hm
  have hc : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
  set f0 := fun (V : Finset (Fin n)) (x : Fin n → Bool) => fib E (tJ t ∅) V x with hf0
  set T := Real.exp (m * Real.log 2 - m / 100) with hT
  set c := ⌈Real.exp (m / 2)⌉₊ with hcdef
  set C0 := ∑ i ∈ range (s0 + 1), m.choose i * 2 ^ i with hC0
  set B1 := (PV ×ˢ E).filter (fun Vx => s0 + 1 ≤ (Vx.1 ∩ PJ t S J Vx.2).card)
  set B2 := (PV ×ˢ E).filter (fun Vx => (m : ℝ) / 100 <
    m * Real.log 2 - Real.log (f0 Vx.1 Vx.2).card)
  set B3 := (PV ×ˢ E).filter (fun Vx => (Vx.1 ∩ PJ t S J Vx.2).card ≤ s0 ∧
    T ≤ (f0 Vx.1 Vx.2).card ∧ (fib E (tJ t J) Vx.1 Vx.2).card < c)
  have hsub : (PV ×ˢ E).filter (fun Vx => Real.log (fib E (tJ t J) Vx.1 Vx.2).card < m / 2)
      ⊆ B1 ∪ B2 ∪ B3 := by
    intro Vx hVx
    obtain ⟨hmem, hlog⟩ := mem_filter.1 hVx
    have hx := (mem_product.1 hmem).2
    by_cases h1 : s0 + 1 ≤ (Vx.1 ∩ PJ t S J Vx.2).card
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hmem, h1⟩))
    by_cases h2 : (m : ℝ) / 100 < m * Real.log 2 - Real.log (f0 Vx.1 Vx.2).card
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hmem, h2⟩))
    apply mem_union_right
    refine mem_filter.2 ⟨hmem, by omega, ?_, ?_⟩
    · have hpos : (0 : ℝ) < (f0 Vx.1 Vx.2).card := by
        exact_mod_cast (fib_nonempty (t := tJ t ∅) (V := Vx.1) hx).card_pos
      rw [hT, ← Real.exp_log hpos]
      apply Real.exp_le_exp.2; push_neg at h2; linarith
    · have hpos : (0 : ℝ) < (fib E (tJ t J) Vx.1 Vx.2).card := by
        exact_mod_cast (fib_nonempty (t := tJ t J) (V := Vx.1) hx).card_pos
      have : ((fib E (tJ t J) Vx.1 Vx.2).card : ℝ) < Real.exp (m / 2) := by
        rw [← Real.exp_log hpos]; exact Real.exp_lt_exp.2 hlog
      have := this.trans_le (Nat.le_ceil _)
      exact_mod_cast this
  -- B1
  have hB1 : (B1.card : ℝ) ≤ E.card * CV * ((p * m / n) ^ (s0 + 1) / (s0 + 1).factorial) := by
    have : B1.card = ∑ x ∈ E, (PV.filter fun V => s0 + 1 ≤ (V ∩ PJ t S J x).card).card := by
      rw [card_filter, sum_product_right]
      apply sum_congr rfl; intro x _; rw [card_filter]
    rw [this]; push_cast
    calc ∑ x ∈ E, (((PV.filter fun V => s0 + 1 ≤ (V ∩ PJ t S J x).card).card : ℕ) : ℝ)
        ≤ ∑ _x ∈ E, CV * ((p * m / n) ^ (s0 + 1) / (s0 + 1).factorial) := by
          apply sum_le_sum; intro x hx
          have ht := hyper_tail (PJ t S J x) hm hn (s0 + 1)
          rw [div_le_iff₀ hCV0] at ht
          have hq : ((PJ t S J x).card : ℝ) * m / n ≤ p * m / n := by
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_right (hp x hx) (Nat.cast_nonneg _)
          have hq0 : 0 ≤ ((PJ t S J x).card : ℝ) * m / n := by positivity
          calc _ ≤ _ := ht
            _ ≤ ((p * m / n) ^ (s0 + 1) / (s0 + 1).factorial) * CV := by
                apply mul_le_mul_of_nonneg_right _ hCV0.le
                apply div_le_div_of_nonneg_right (pow_le_pow_left₀ hq0 hq _) (Nat.cast_nonneg _)
            _ = _ := by ring
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  -- B2 (Markov on the deficit)
  have hdef0 : ∀ V ∈ PV, ∀ x ∈ E, 0 ≤ m * Real.log 2 - Real.log (f0 V x).card := by
    intro V hV x hx
    have hpos : (0 : ℝ) < (f0 V x).card := by
      exact_mod_cast (fib_nonempty (t := tJ t ∅) (V := V) hx).card_pos
    have h := card_fib_le E (tJ t ∅) V x
    rw [(mem_powersetCard.1 hV).2] at h
    have : Real.log (f0 V x).card ≤ Real.log ((2 : ℝ) ^ m) :=
      Real.log_le_log hpos (by exact_mod_cast h)
    rw [Real.log_pow] at this; linarith
  have hB2 : (B2.card : ℝ) ≤ 100 / m * (E.card * CV * (n * Real.log 2 - Real.log E.card)) := by
    have hmark : (B2.card : ℝ) * (m / 100)
        ≤ ∑ Vx ∈ PV ×ˢ E, (m * Real.log 2 - Real.log (f0 Vx.1 Vx.2).card) := by
      rw [card_eq_sum_ones, Nat.cast_sum, sum_mul]
      calc ∑ Vx ∈ B2, ((1 : ℕ) : ℝ) * (m / 100)
          ≤ ∑ Vx ∈ B2, (m * Real.log 2 - Real.log (f0 Vx.1 Vx.2).card) := by
            apply sum_le_sum; intro Vx hVx; simp only [Nat.cast_one, one_mul]
            exact (mem_filter.1 hVx).2.le
        _ ≤ _ := by
            apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            intro Vx hVx _
            exact hdef0 Vx.1 (mem_product.1 hVx).1 Vx.2 (mem_product.1 hVx).2
    have hsum : ∑ Vx ∈ PV ×ˢ E, (m * Real.log 2 - Real.log (f0 Vx.1 Vx.2).card)
        ≤ E.card * CV * (n * Real.log 2 - Real.log E.card) := by
      rw [sum_product]
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul]
      have hphi : ∀ V ∈ PV, ∑ x ∈ E, Real.log (f0 V x).card = E.card * phi E (fun _ => ()) V := by
        intro V _
        unfold phi
        rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
        apply sum_congr rfl; intro x _
        simp only [hf0]
        rw [fib_const_eq E (tJ t ∅) (fun _ => ()) (fun y z => by funext j; simp [tJ]) (fun _ _ => rfl)]
      rw [sum_congr rfl hphi, ← mul_sum]
      have hPhi := Phi_unit_ge E hE hm
      unfold Phi at hPhi
      rw [← hCV, ← hPV] at hPhi
      have hPVc : (PV.card : ℝ) = CV := by
        rw [hPV, card_powersetCard, card_univ, Fintype.card_fin]
      rw [hPVc]
      have : CV * (Real.log E.card - (n - m) * Real.log 2) ≤ ∑ V ∈ PV, phi E (fun _ => ()) V := by
        rw [le_inv_mul_iff₀ hCV0] at hPhi; linarith
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0']
    nlinarith
  -- B3 (few values of t_J, small classes)
  have hB3 : (B3.card : ℝ) ≤ CV * (C0 * c * E.card / T) := by
    have hTpos : 0 < T := Real.exp_pos _
    have hB3' : B3.card = ∑ V ∈ PV, (E.filter fun x => (V ∩ PJ t S J x).card ≤ s0 ∧
        T ≤ (f0 V x).card ∧ (fib E (tJ t J) V x).card < c).card := by
      rw [card_filter, sum_product]
      apply sum_congr rfl; intro V _; rw [card_filter]
    rw [hB3']; push_cast
    have hPVc : (PV.card : ℝ) = CV := by
      rw [hPV, card_powersetCard, card_univ, Fintype.card_fin]
    rw [← hPVc, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum; intro V hV
    -- fiberwise over the fibers of V
    set img := E.image (vkey (tJ t ∅) V)
    rw [card_eq_sum_ones, Nat.cast_sum, ← sum_fiberwise_of_maps_to (s := E.filter _) (t := img)
      (g := vkey (tJ t ∅) V) (fun x hx => mem_image_of_mem _ (mem_filter.1 hx).1)]
    have hper : ∀ κ ∈ img, ∑ x ∈ (E.filter fun x => (V ∩ PJ t S J x).card ≤ s0 ∧
        T ≤ (f0 V x).card ∧ (fib E (tJ t J) V x).card < c).filter
          (fun x => vkey (tJ t ∅) V x = κ), ((1 : ℕ) : ℝ)
        ≤ C0 * c * ((E.filter fun x => vkey (tJ t ∅) V x = κ).card : ℝ) / T := by
      intro κ hκ
      obtain ⟨x0, hx0, rfl⟩ := mem_image.1 hκ
      set F := E.filter fun x => vkey (tJ t ∅) V x = vkey (tJ t ∅) V x0 with hFdef
      have hFeq : F = f0 V x0 := rfl
      have hfx : ∀ x ∈ F, f0 V x = F := fun x hx => by
        simp only [hf0]; rw [fib_eq_of_mem (show x ∈ fib E (tJ t ∅) V x0 from hx)]; rfl
      rw [sum_const, nsmul_eq_mul, Nat.cast_one, mul_one]
      by_cases hTF : T ≤ (F.card : ℝ)
      · -- the counted words lie in the small classes of F among words with few hidden tests
        set S' := F.filter fun y => (PJ t S J y ∩ V).card ≤ s0 with hS'
        have hsub3 : ((E.filter fun x => (V ∩ PJ t S J x).card ≤ s0 ∧
            T ≤ (f0 V x).card ∧ (fib E (tJ t J) V x).card < c).filter
              (fun x => vkey (tJ t ∅) V x = vkey (tJ t ∅) V x0))
            ⊆ S'.filter fun y => (S'.filter fun y' => tJ t J y' = tJ t J y).card < c := by
          intro y hy
          obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
          obtain ⟨hyE, hyc, _, hyl⟩ := mem_filter.1 hy1
          have hyF : y ∈ F := mem_filter.2 ⟨hyE, hy2⟩
          have hyS : y ∈ S' := mem_filter.2 ⟨hyF, by rw [inter_comm]; exact hyc⟩
          refine mem_filter.2 ⟨hyS, lt_of_le_of_lt (card_le_card ?_) hyl⟩
          intro z hz
          obtain ⟨hzS, hzt⟩ := mem_filter.1 hz
          rw [fibJ_eq_filter, mem_filter]
          refine ⟨?_, hzt⟩
          have := (mem_filter.1 hzS).1
          rw [← hfx y hyF] at this; exact this
        have hcount := card_small_classes S' (tJ t J) c
        have himg : (S'.image (tJ t J)).card ≤ C0 := by
          have := card_image_few V F (PJ t S J) (tJ t J) s0 (by
            intro y hy y' hy' hQ hbits
            rw [eq_comm, tJ_eq_iff]
            intro j hj
            have hyE : y ∈ E := (mem_filter.1 hy).1
            have hy'E : y' ∈ E := (mem_filter.1 hy').1
            apply hpriv j y hyE y' hy'E
            intro i hi
            by_cases hiV : i ∈ V
            · have hiQ : i ∈ PJ t S J y ∩ V := mem_inter.2 ⟨mem_biUnion.2 ⟨j, hj, hi⟩, hiV⟩
              exact (hbits i hiQ).symm
            · have h1 : y ∈ fib E (tJ t ∅) V x0 := hy
              have h2 : y' ∈ fib E (tJ t ∅) V x0 := hy'
              rw [(mem_fib.1 h2).2.1 i hiV, (mem_fib.1 h1).2.1 i hiV])
          rw [(mem_powersetCard.1 hV).2] at this; exact this
        have h1 := card_le_card hsub3
        have h2 : (((E.filter fun x => (V ∩ PJ t S J x).card ≤ s0 ∧
            T ≤ (f0 V x).card ∧ (fib E (tJ t J) V x).card < c).filter
              (fun x => vkey (tJ t ∅) V x = vkey (tJ t ∅) V x0)).card : ℝ) ≤ C0 * c := by
          exact_mod_cast h1.trans (hcount.trans (Nat.mul_le_mul_right c himg))
        calc _ ≤ (C0 : ℝ) * c := h2
          _ ≤ (C0 : ℝ) * c * (F.card / T) :=
              le_mul_of_one_le_right (by positivity) (by rw [le_div_iff₀ hTpos]; linarith)
          _ = _ := by ring
      · rw [card_eq_zero.2 (eq_empty_of_forall_notMem fun x hx => ?_)]
        · simp only [Nat.cast_zero]; positivity
        obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
        obtain ⟨hxE, _, hT', _⟩ := mem_filter.1 hx1
        apply hTF
        have : f0 V x = F := hfx x (mem_filter.2 ⟨hxE, hx2⟩)
        rw [← this]; exact hT'
    calc _ ≤ ∑ κ ∈ img, (C0 : ℝ) * c * ((E.filter fun x => vkey (tJ t ∅) V x = κ).card : ℝ) / T :=
          sum_le_sum hper
      _ = (C0 : ℝ) * c * (∑ κ ∈ img, ((E.filter fun x => vkey (tJ t ∅) V x = κ).card : ℝ)) / T := by
          rw [← sum_div, mul_sum]
      _ = (C0 : ℝ) * c * E.card / T := by
          rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem _ hx)]
  -- assemble
  have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans
    (add_le_add (card_union_le _ _) le_rfl))
  have hcard' : (((PV ×ˢ E).filter (fun Vx => Real.log (fib E (tJ t J) Vx.1 Vx.2).card
      < m / 2)).card : ℝ) ≤ B1.card + B2.card + B3.card := by exact_mod_cast hcard
  rw [div_le_iff₀ (by positivity)]
  have e : ((p * m / n) ^ (s0 + 1) / (s0 + 1).factorial
        + 100 * (n * Real.log 2 - Real.log E.card) / m + (C0 : ℝ) * c / T) * (CV * E.card)
      = E.card * CV * ((p * m / n) ^ (s0 + 1) / (s0 + 1).factorial)
        + 100 / m * (E.card * CV * (n * Real.log 2 - Real.log E.card))
        + CV * (C0 * c * E.card / T) := by
    field_simp
  push_cast at e ⊢
  linarith

end FewLemma

end ReadB
