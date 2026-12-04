import DigitSums.D5FewRunsExt

/-!
# D5, Theorem `thm:e19-fewruns` (R_Δ): exact offset, few runs, from P1, P2, PNT2

Paper: `papers/D5-prime-plus-integer/prime_plus_integer_every_n.tex`, Section 12, proof of
Theorem `thm:e19-fewruns`. The proof follows the formalized proof of Theorem R
(`TheoremR*.lean`) with the four changes of the paper: (1) the classes with
`D ≡ Δ (mod 2)` (`lemma_e19_parity`, `count_good_D`); (2) the large frequencies are bounded as
before (`|e(-αΔ)| = 1`: `large_freq_class` applied to `D - Δ`); (3) the small frequencies with
`κ - Δ` in place of `κ`, the model value bounded below by `lemma_e19_binom`; (4) the main term
carries `exp(-Δ²/L)`, which needs every error to be `o(L^{-1/4} 2^L/√L)`.

Main theorem: `theoremR_Delta` (from P1, P2, PNT2, as `theoremR`). Chain: `pattern_estimate_D` →
`bound_fixed_n_D` → `theoremR_core_D` (one `n`) ← `LBSD_le_LBRD`, `LBSD_ge` ← `eventually_final_D`
(uses `delta_uniform`: `S²/(ℓ_min - S) ≤ Δ²/L + 1/500` uniformly for `Δ² ≤ L log L/4`, and the
errors `errq1`, `errq2`, `errq3`, `errq_rpow`, `errq7`, each `≤ ε L^{-1/4} 2^L/√L`).
Everything is a copy-and-adapt of `TheoremR.lean`, `TheoremRAsymp.lean`, `TheoremRFinal.lean`;
the lemmas of those files that do not involve `D = 0` are reused unchanged.
-/

namespace DigitSums
namespace D5RDelta

open Finset ArithmeticFunction

open Classical in

open Classical in
/-- **The estimate for one pattern, with an offset** (the Δ-version of `pattern_estimate`; proof
of Theorem `thm:e19-fewruns`, changes (1)-(3)): for the class of a good `u₀` (odd, `u₀ ≤ n`, in
`𝒞`, `s(u₀) - s(n - u₀) ≡ Δ (mod 2)`), with `κ - Δ = ℓ' - 2j` and `|ℓ' - 2j| ≤ |W| + 2μ + |Δ|`,
the weighted number of `u ≤ n - 1` in the class with `s(u) - s(n - u) = Δ` is at least
`M_ϖ 2^{-ℓ'} C(ℓ', j) - (E_S + E_L + M_ϖ e^{-π²η²ℓ'})`, with the same errors as for `Δ = 0`. -/
theorem pattern_estimate_D {c₁ K₁ : ℝ} {Δ : ℤ} (hP1 : P1K c₁ K₁) (hK₁ : 0 ≤ K₁) (hc₁ : 0 ≤ c₁)
    {n T μ q₀ : ℕ} (hn3 : 3 ≤ n) (hT : 1 ≤ T) (hμ1 : 1 ≤ μ) (hq0 : q₀ ≤ μ)
    (hμT : μ + T ≤ n.size)
    (hsplit : ∀ j, InW n T j → j < n.size - μ ∨ n.size - q₀ ≤ j)
    {B : ℝ} (hB : 0 ≤ B)
    (hTr : ∀ y x : ℕ, y ≤ x → x ≤ 2 ^ n.size → ∀ (F : ℕ → ℂ) (M : ℝ),
      HasExp (2 ^ (n.size - μ)) F M →
        ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * F u - (psiJ y x : ℂ) * EV (n.size - μ) F‖ ≤ M * B)
    {u₀ : ℕ} (hu₀n : u₀ ≤ n) (hodd : u₀ % 2 = 1) (hC : InC n n.size T u₀)
    (heven : Even (Dfun n u₀ - Δ)) (hΔL : Δ.natAbs ≤ n.size)
    {η t : ℝ} (hη : 0 ≤ η) (hη1 : 2 * Real.pi * η ≤ 1) (ht : 0 < t) (K : ℕ)
    (hbig : (Wset n n.size T).card + 2 * μ + Δ.natAbs ≤ (Iset n T μ (n.size - μ)).card) :
    ∃ j, j ≤ (Iset n T μ (n.size - μ)).card ∧
      ((Iset n T μ (n.size - μ)).card ≤ 2 * j + ((Wset n n.size T).card + 2 * μ + Δ.natAbs)) ∧
      (2 * j ≤ (Iset n T μ (n.size - μ)).card + ((Wset n n.size T).card + 2 * μ + Δ.natAbs)) ∧
      (1 / 2 ^ (Wlow n n.size T (n.size - μ)).card *
          ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ => ∀ j ∈ Wtop n n.size T q₀,
            bit τ (j - (n.size - q₀)) = bit u₀ j),
          psiJ (τ * 2 ^ (n.size - q₀) - 1) ((τ + 1) * 2 ^ (n.size - q₀) - 1)) *
        ((Iset n T μ (n.size - μ)).card.choose j / 2 ^ (Iset n T μ (n.size - μ)).card) -
      ((4 * η + 2 / ((2 ^ n.size : ℕ) : ℝ)) * (4 * Real.pi * η * (2 * μ) *
          ∑ u ∈ (Icc 1 (n - 1)).filter (fun u => key n n.size T u = key n n.size T u₀), Λ u +
          n.size +
          (2 ^ q₀ * ((((n.size - μ : ℕ) : ℝ) + 2) ^ (Wlow n n.size T (n.size - μ)).card *
              (∑ k ∈ range (2 * K), (2 * Real.pi * (2 * η) * ((Iset n T μ (n.size - μ)).card *
                ((n.size - μ : ℕ) + 2))) ^ k / k.factorial) * B +
            (((n.size - μ : ℕ) : ℝ) + 2) ^ (Wlow n n.size T (n.size - μ)).card *
              ((2 * Real.pi * (2 * η) * ((Iset n T μ (n.size - μ)).card *
                ((n.size - μ : ℕ) + 2))) ^ (2 * K) / (2 * K).factorial) * B) +
            4 * ((2 * Real.pi * (2 * η) / t) ^ (2 * K) *
              Real.cosh (t / 2) ^ (Iset n T μ (n.size - μ)).card) *
              ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ => ∀ j ∈ Wtop n n.size T q₀,
                bit τ (j - (n.size - q₀)) = bit u₀ j),
                psiJ (τ * 2 ^ (n.size - q₀) - 1) ((τ + 1) * 2 ^ (n.size - q₀) - 1) +
            n.size * Real.log 2)) +
        (((n.size : ℝ) + 2) ^ (Wset n n.size T).card *
          (K₁ * Real.log (n - 1 : ℕ) ^ 4 * ((n - 1 : ℕ) : ℝ) ^ (1 - 4 * c₁ * η ^ 2))) +
        (1 / 2 ^ (Wlow n n.size T (n.size - μ)).card *
          ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ => ∀ j ∈ Wtop n n.size T q₀,
            bit τ (j - (n.size - q₀)) = bit u₀ j),
          psiJ (τ * 2 ^ (n.size - q₀) - 1) ((τ + 1) * 2 ^ (n.size - q₀) - 1)) *
          Real.exp (-(Real.pi ^ 2 * η ^ 2 * (Iset n T μ (n.size - μ)).card))) ≤
      ∑ u ∈ (Icc 1 (n - 1)).filter (fun u => key n n.size T u = key n n.size T u₀),
        if Dfun n u = Δ then Λ u else 0 := by
  set L := n.size with hLdef
  set lam0 := L - μ with hlam0
  set W := Wset n L T with hW
  set I := Iset n T μ lam0 with hI
  set O := Oset n L T μ lam0 with hO
  set ℓ := I.card with hℓ
  set S := (Icc 1 (n - 1)).filter (fun u => key n L T u = key n L T u₀) with hS
  set Tset := (range (2 ^ q₀)).filter (fun τ => ∀ j ∈ Wtop n L T q₀,
    bit τ (j - (L - q₀)) = bit u₀ j) with hTset
  set Mv : ℝ := 1 / 2 ^ (Wlow n L T lam0).card *
    ∑ τ ∈ Tset, psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) with hMv
  have hnX : n < 2 ^ L := Nat.lt_size_self n
  have hu₀X : u₀ < 2 ^ L := lt_of_le_of_lt hu₀n hnX
  have hL1 : 1 ≤ L := by omega
  have hlamL : lam0 + μ = L := by omega
  have hlam1 : 1 ≤ lam0 := by omega
  obtain ⟨hcover, hWI, hWO, hIO⟩ := partition_WIO (n := n) (L := L) (T := T) (μ := μ)
    (lam0 := lam0) (by omega)
  set c₀ : ℤ := Aw n L T u₀ - 2 * ∑ j ∈ W, (bit u₀ j : ℤ) - (L - W.card : ℤ) with hc₀
  set κ : ℤ := c₀ + 2 * ∑ j ∈ W, (bit u₀ j : ℤ) + ℓ with hκ
  have hcls : ∀ u, u < 2 ^ L → key n L T u = key n L T u₀ →
      u ≤ n ∧ Dfun n u = c₀ + 2 * s u := by
    intro u hu hk
    obtain ⟨-, hun, hD⟩ := class_facts hT hnX hu hu₀X hu₀n hC hk
    exact ⟨hun, by rw [Dfun, hD]⟩
  have hcard : W.card + ℓ + O.card = L := by
    have h1 : (W ∪ I ∪ O).card = W.card + I.card + O.card := by
      rw [card_union_of_disjoint (disjoint_union_left.2 ⟨hWO, hIO⟩),
        card_union_of_disjoint hWI]
    rw [hcover, card_range] at h1
    rw [hℓ]; omega
  have hκval : κ = Aw n L T u₀ - O.card := by
    rw [hκ, hc₀]
    have : (W.card : ℤ) + ℓ + O.card = L := by exact_mod_cast hcard
    linarith
  have hOcard : O.card ≤ 2 * μ := card_Oset_le hlamL
  have hκabs : |κ| ≤ W.card + 2 * μ := by
    rw [hκval]
    have hA : |Aw n L T u₀| ≤ W.card := abs_Aw_le n L T u₀
    have : ((O.card : ℕ) : ℤ) ≤ 2 * μ := by exact_mod_cast hOcard
    rw [abs_le] at hA ⊢
    constructor <;> push_cast at hA ⊢ <;> linarith [hA.1, hA.2]
  have hc₀even : Even (c₀ - Δ) := by
    have h := (hcls u₀ hu₀X rfl).2
    rw [h] at heven
    obtain ⟨m, hm⟩ := heven
    exact ⟨m - s u₀, by linarith⟩
  set κ' : ℤ := κ - Δ with hκ'
  have hΔabs : |Δ| = (Δ.natAbs : ℤ) := Int.abs_eq_natAbs Δ
  have hκ'abs : |κ'| ≤ W.card + 2 * μ + Δ.natAbs := by
    rw [hκ']
    have := abs_sub κ Δ
    linarith
  have hbigZ : ((W.card : ℕ) : ℤ) + 2 * μ + Δ.natAbs ≤ ℓ := by exact_mod_cast hbig
  obtain ⟨j, hjdef⟩ : ∃ j : ℕ, κ' = ℓ - 2 * j := by
    obtain ⟨m, hm⟩ := hc₀even
    refine ⟨((ℓ - κ') / 2).toNat, ?_⟩
    have hdiv : (ℓ - κ') % 2 = 0 := by rw [hκ', hκ]; omega
    have hnn : 0 ≤ (ℓ - κ') / 2 := by
      have := (abs_le.1 hκ'abs).2; omega
    rw [Int.toNat_of_nonneg hnn]
    omega
  have hjℓ : j ≤ ℓ := by
    have := (abs_le.1 hκ'abs).1
    omega
  refine ⟨j, hjℓ, ?_, ?_, ?_⟩
  · have := (abs_le.1 hκ'abs).2; omega
  · have := (abs_le.1 hκ'abs).1; omega
  -- the ingredients of `pattern_count'`
  have hIsub : I ⊆ Ico 1 lam0 := Iset_sub hμ1
  have hℓL : ℓ < 2 ^ L := by
    have h1 : ℓ ≤ lam0 := by
      have := card_le_card hIsub
      rw [Nat.card_Ico] at this
      rw [hℓ]; omega
    exact lt_of_le_of_lt (h1.trans (by omega)) (Nat.lt_two_pow_self)
  set Y : ℕ → ℝ := fun u => ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2) with hY
  set σ : ℕ → ℝ := fun u => ∑ j ∈ O, (bit u j : ℝ) with hσ
  have hmemS : ∀ u ∈ S, u < 2 ^ L ∧ 1 ≤ u ∧ key n L T u = key n L T u₀ := by
    intro u hu
    rw [hS, mem_filter, mem_Icc] at hu
    exact ⟨by omega, hu.1.1, hu.2⟩
  have hDS : ∀ u ∈ S, Even (Dfun n u - Δ) ∧ |Dfun n u - Δ| < 2 * 2 ^ L := by
    intro u hu
    obtain ⟨huX, -, hk⟩ := hmemS u hu
    obtain ⟨hun, hD⟩ := hcls u huX hk
    refine ⟨?_, ?_⟩
    · rw [hD]; obtain ⟨m, hm⟩ := hc₀even; exact ⟨m + s u, by linarith⟩
    · have h1 := s_le_of_lt_two_pow huX
      have h2 := s_le_of_lt_two_pow (lt_of_le_of_lt (Nat.sub_le n u) hnX)
      have h3 : (2 * L : ℤ) < 2 * 2 ^ L := by
        have := Nat.lt_two_pow_self (n := L); push_cast; exact_mod_cast (by omega : 2 * L < 2 * 2 ^ L)
      have h4 : (Δ.natAbs : ℤ) ≤ L := by exact_mod_cast hΔL
      rw [Dfun, abs_lt]; constructor <;> push_cast <;> omega
  have hDdec : ∀ u ∈ S, ((Dfun n u - Δ : ℤ) : ℝ) = (κ' : ℝ) + 2 * Y u + 2 * σ u := by
    intro u hu
    obtain ⟨huX, -, hk⟩ := hmemS u hu
    obtain ⟨-, hD⟩ := hcls u huX hk
    have h := D_decomp huX hcover hWI hWO hIO hD
    have hW' : ∑ j ∈ W, (bit u j : ℝ) = ∑ j ∈ W, (bit u₀ j : ℝ) := by
      refine sum_congr rfl fun j hj => ?_
      rw [key_eq_iff.1 hk j hj]
    push_cast
    rw [h, hW', hκ', hκ]
    push_cast
    ring
  have hMv0 : 0 ≤ Mv := by
    rw [hMv]; exact mul_nonneg (by positivity) (sum_nonneg fun τ _ => psiJ_nonneg _ _)
  have hψS0 : 0 ≤ ∑ u ∈ S, Λ u := sum_nonneg fun _ _ => vonMangoldt_nonneg
  have hψT0 : 0 ≤ ∑ τ ∈ Tset, psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) :=
    sum_nonneg fun _ _ => psiJ_nonneg _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hconv : (∑ u ∈ S, if Dfun n u - Δ = 0 then Λ u else 0) =
      ∑ u ∈ S, if Dfun n u = Δ then Λ u else 0 :=
    sum_congr rfl fun u _ => by simp only [sub_eq_zero]
  rw [← hconv]
  apply pattern_count'' (M := 2 ^ L) hℓL hjℓ S (fun u => Λ u) (fun u => Dfun n u - Δ) hDS hMv0 hη hη1
  · positivity
  · have : (0 : ℝ) ≤ Real.log (n - 1 : ℕ) := Real.log_nonneg (by
      have : 1 ≤ n - 1 := by omega
      exact_mod_cast this)
    positivity
  · -- small frequencies
    intro α hα
    set S' := (Ioc 0 (2 ^ L - 1)).filter (fun u => key n L T u = key n L T u₀) with hS'
    have hSS : S ⊆ S' := by
      intro u hu
      obtain ⟨huX, hu1, hk⟩ := hmemS u hu
      rw [hS', mem_filter, mem_Ioc]
      exact ⟨⟨hu1, by omega⟩, hk⟩
    have hrest : ∑ u ∈ S' \ S, Λ u ≤ L := by
      have hsub : S' \ S ⊆ {n} := by
        intro u hu
        rw [mem_sdiff, hS', mem_filter, mem_Ioc] at hu
        obtain ⟨⟨⟨hu1, huX⟩, hk⟩, hnS⟩ := hu
        have hun := (hcls u (by omega) hk).1
        rw [mem_singleton]
        by_contra hne
        exact hnS (by rw [hS, mem_filter, mem_Icc]; exact ⟨⟨hu1, by omega⟩, hk⟩)
      calc ∑ u ∈ S' \ S, Λ u ≤ ∑ u ∈ ({n} : Finset ℕ), Λ u :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
        _ = Λ n := sum_singleton _ _
        _ ≤ Real.log n := vonMangoldt_le_log
        _ ≤ L := by
            have h1 : (n : ℝ) ≤ 2 ^ L := by exact_mod_cast hnX.le
            have h2 := Real.log_le_log (by positivity) h1
            rw [Real.log_pow] at h2
            have := Real.log_two_lt_d9
            nlinarith [Nat.cast_nonneg (α := ℝ) L]
    have hsplit' : ∀ j, InW n T j → j < L - μ ∨ L - q₀ ≤ j := hsplit
    have hfilt : (Ioc 0 (2 ^ L - 1)).filter (fun u => u % 2 = 1 ∧
        (∀ j ∈ Wlow n L T lam0, bit u j = bit u₀ j) ∧ (∀ j ∈ Wtop n L T q₀, bit u j = bit u₀ j)) =
        S' := by
      rw [hS']
      exact filter_congr fun u _ => (key_iff_parts hL1 hT hodd hsplit').symm
    have hsfc := small_freq_class (L := L) (q₀ := q₀) (lam0 := lam0) (Wlow := Wlow n L T lam0)
      (Wtop := Wtop n L T q₀) (I := I) (by omega) hlam1 hB hTr Wlow_sub hIsub disjoint_Wlow_Iset (fun j hj => by
        simp only [Wtop, mem_filter] at hj; exact hj.2) (bit u₀) (bit_le_one u₀) (2 * α) ht K
    rw [hfilt] at hsfc
    have hσb : ∀ u ∈ S, 0 ≤ σ u ∧ σ u ≤ O.card := by
      intro u _
      refine ⟨sum_nonneg fun j _ => Nat.cast_nonneg _, ?_⟩
      calc σ u ≤ ∑ j ∈ O, (1 : ℝ) := sum_le_sum fun j _ => by exact_mod_cast bit_le_one u j
        _ = O.card := by simp
    have hglue := small_glue hSS (fun u => Λ u) (fun _ => vonMangoldt_nonneg) (κ := (κ' : ℝ))
      (m := (O.card : ℝ)) (Y := Y) (σ := σ) (D := fun u => Dfun n u - Δ) hDdec hσb α hsfc hrest
    have hz : ee (α * (κ' : ℝ)) * (((1 / 2 ^ (Wlow n L T lam0).card *
        Real.cos (Real.pi * (2 * α)) ^ ℓ *
        ∑ τ ∈ Tset, psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) : ℝ)) : ℂ) =
        (Mv : ℂ) * (ee (α * ((ℓ : ℝ) - 2 * j)) * (Real.cos (2 * Real.pi * α) : ℂ) ^ ℓ) := by
      rw [show (κ' : ℝ) = (ℓ : ℝ) - 2 * j by rw [hjdef]; push_cast; ring,
        show Real.pi * (2 * α) = 2 * Real.pi * α by ring, hMv]
      push_cast
      ring
    rw [hz] at hglue
    refine hglue.trans ?_
    have hα0 : |α| ≤ η := hα
    have h2α : |2 * α| ≤ 2 * η := by rw [abs_mul, abs_two]; linarith
    have hOR : (O.card : ℝ) ≤ 2 * μ := by exact_mod_cast hOcard
    have hlamR : ((n.size - μ : ℕ) : ℝ) = (lam0 : ℝ) := rfl
    rw [hℓ]
    have hA1 : (0 : ℝ) ≤ ((lam0 : ℝ) + 2) ^ (Wlow n L T lam0).card := by positivity
    have hcI : (0 : ℝ) ≤ (I.card : ℝ) * ((lam0 : ℝ) + 2) := by positivity
    have hb0 : 0 ≤ 2 * Real.pi * |2 * α| * ((I.card : ℝ) * ((lam0 : ℝ) + 2)) := by positivity
    have hb : 2 * Real.pi * |2 * α| * ((I.card : ℝ) * ((lam0 : ℝ) + 2)) ≤
        2 * Real.pi * (2 * η) * ((I.card : ℝ) * ((lam0 : ℝ) + 2)) := by
      apply mul_le_mul_of_nonneg_right _ hcI
      exact mul_le_mul_of_nonneg_left h2α (by positivity)
    have hsumk : ∑ k ∈ range (2 * K), (2 * Real.pi * |2 * α| * ((I.card : ℝ) * ((lam0 : ℝ) + 2))) ^ k /
        (k.factorial : ℝ) ≤ ∑ k ∈ range (2 * K),
          (2 * Real.pi * (2 * η) * ((I.card : ℝ) * ((lam0 : ℝ) + 2))) ^ k / (k.factorial : ℝ) :=
      sum_le_sum fun k _ => div_le_div_of_nonneg_right (pow_le_pow_left₀ hb0 hb k)
        (Nat.cast_nonneg _)
    have hpowK : (2 * Real.pi * |2 * α| * ((I.card : ℝ) * ((lam0 : ℝ) + 2))) ^ (2 * K) /
        ((2 * K).factorial : ℝ) ≤
        (2 * Real.pi * (2 * η) * ((I.card : ℝ) * ((lam0 : ℝ) + 2))) ^ (2 * K) /
          ((2 * K).factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hb0 hb _) (Nat.cast_nonneg _)
    have ht1 : (2 * Real.pi * |2 * α| / t) ^ (2 * K) ≤ (2 * Real.pi * (2 * η) / t) ^ (2 * K) := by
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2α (by positivity)) ht.le
    have hcosh : 0 ≤ Real.cosh (t / 2) ^ I.card := by positivity
    have e1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsumk hA1) hB
    have e2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowK hA1) hB
    have e3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ht1 hcosh) (by norm_num : (0 : ℝ) ≤ 4)) hψT0
    have e4 : 4 * Real.pi * |α| * (O.card : ℝ) * ∑ u ∈ S, Λ u ≤
        4 * Real.pi * η * (2 * μ) * ∑ u ∈ S, Λ u := by
      apply mul_le_mul_of_nonneg_right _ hψS0
      exact mul_le_mul (mul_le_mul_of_nonneg_left hα0 (by positivity)) hOR (Nat.cast_nonneg _)
        (by positivity)
    have hq : (0 : ℝ) ≤ 2 ^ q₀ := by positivity
    have e5 := mul_le_mul_of_nonneg_left (add_le_add e1 e2) hq
    linarith
  · -- large frequencies
    intro α hα1 hα2
    have hF : HasExp (2 ^ L) (fun u => if key n L T u = key n L T u₀ then (1 : ℂ) else 0)
        (((L : ℝ) + 2) ^ W.card) := by
      refine (hasExp_pattern (b := L) (S := W) (fun j hj => by
          simp only [hW, Wset, mem_filter, mem_range] at hj; exact hj.1) (bit u₀)
        (bit_le_one u₀)).congr fun u => ?_
      rw [prod_boole]
      by_cases hk : key n L T u = key n L T u₀
      · rw [if_pos (key_eq_iff.1 hk), if_pos hk]
      · rw [if_neg (fun h => hk (key_eq_iff.2 h)), if_neg hk]
    have hLF := large_freq_class hP1 hK₁ hc₁ hF (D := fun u => Dfun n u - Δ) (c := c₀ - Δ)
      (x := n - 1)
      (fun u hu hFu => by
        rw [(hcls u (by rw [mem_Icc] at hu; omega)
          (by by_contra h; exact hFu (if_neg h))).2]; ring) hη
      (dnorm_ge_of_mem (by linarith) (by linarith)) (by omega)
    have hsum : ∑ u ∈ S, (((fun u => Λ u) u : ℝ) : ℂ) * ee (α * ((Dfun n u - Δ : ℤ) : ℝ)) =
        ∑ u ∈ Icc 1 (n - 1), (Λ u : ℂ) *
          (if key n L T u = key n L T u₀ then (1 : ℂ) else 0) * ee (α * ((Dfun n u - Δ : ℤ) : ℝ)) := by
      rw [hS, sum_filter]
      refine sum_congr rfl fun u _ => ?_
      split_ifs <;> simp
    rw [hsum]
    exact hLF


/-- **The model value with an offset**: for `|2j - ℓ| ≤ S < ℓ`,
`exp(-S²/(ℓ - S))/√(2ℓ+2) ≤ 2^{-ℓ} C(ℓ, j)` (from `lemma_e19_binom`). -/
theorem model_lower_D {ℓ j S : ℕ} (hℓ : 1 ≤ ℓ) (hS : S < ℓ) (h1 : ℓ ≤ 2 * j + S)
    (h2 : 2 * j ≤ ℓ + S) :
    Real.exp (-((S : ℝ) ^ 2 / (ℓ - (S : ℝ)))) / Real.sqrt (2 * ℓ + 2) ≤ (ℓ.choose j : ℝ) / 2 ^ ℓ := by
  set d : ℤ := (2 * j : ℤ) - ℓ with hd
  have hdS : |d| ≤ S := by rw [abs_le]; constructor <;> omega
  have hdℓ : |d| < ℓ := by omega
  have hb := lemma_e19_binom (N := ℓ) (j := j) (d := d) hℓ hdℓ (by rw [hd]; ring)
  refine le_trans ?_ hb
  have hdR : |(d : ℝ)| ≤ S := by rw [← Int.cast_abs]; exact_mod_cast hdS
  have hSℓ : (S : ℝ) < ℓ := by exact_mod_cast hS
  have hd0 : 0 ≤ |(d : ℝ)| := abs_nonneg _
  have hq : (d : ℝ) ^ 2 / (ℓ - |(d : ℝ)|) ≤ (S : ℝ) ^ 2 / (ℓ - S) := by
    rw [← sq_abs]
    apply div_le_div₀ (by positivity) (pow_le_pow_left₀ hd0 hdR 2) (by linarith) (by linarith)
  rw [div_eq_mul_one_div, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.2
  rw [neg_div]
  linarith

open Classical in
/-- **The good `u` are the union of their classes** (Δ-version of `card_good_eq`): with `G` the odd `u ≤ n` in `𝒞` with
`s(u) - s(n - u)` even, `#G = #V · 2^{L - |W|}` for the set `V` of their patterns. -/
theorem card_good_eq_D {Δ : ℤ} {n T : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T) :
    ((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u - Δ) ∧ InC n n.size T u)).card =
      (((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u - Δ) ∧ InC n n.size T u)).image
        (key n n.size T)).card * 2 ^ (n.size - (Wset n n.size T).card) := by
  set L := n.size
  set G := (range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u - Δ) ∧ InC n L T u) with hG
  have hnX : n < 2 ^ L := Nat.lt_size_self n
  have hL1 : 1 ≤ L := Nat.size_pos.2 hn
  have hmaps : ∀ u ∈ G, key n L T u ∈ G.image (key n L T) := fun u hu => mem_image_of_mem _ hu
  rw [card_eq_sum_card_fiberwise hmaps]
  apply sum_const_nat
  intro v hv
  obtain ⟨u₀, hu₀, rfl⟩ := mem_image.1 hv
  rw [hG, mem_filter, mem_range] at hu₀
  obtain ⟨hu₀n, hodd, heven, hC⟩ := hu₀
  rw [← card_class n L T u₀]
  congr 1
  ext u
  simp only [mem_filter, mem_range, hG]
  constructor
  · rintro ⟨⟨hun, -⟩, hk⟩; exact ⟨by omega, hk⟩
  · rintro ⟨huX, hk⟩
    obtain ⟨hCu, hun, hD⟩ := class_facts hT hnX huX (by omega) (by omega) hC hk
    refine ⟨⟨by omega, odd_of_key hL1 hT hodd hk, ?_, hCu⟩, hk⟩
    obtain ⟨-, -, hD₀⟩ := class_facts hT hnX (by omega : u₀ < 2 ^ L) (by omega) (by omega) hC rfl
    rw [Dfun] at heven ⊢
    rw [hD₀] at heven
    rw [hD]
    obtain ⟨m, hm⟩ := heven
    exact ⟨m - s u₀ + s u, by linarith⟩

open Classical in
/-- **Theorem R_Δ for one `n`** (Δ-version of `bound_fixed_n`; the main factor is now `c_m = exp(-s₀²/(ℓ - s₀))/√(2ℓ+2)`, `s₀ = |W| + 2μ + |Δ|`, from `lemma_e19_binom`). Original docstring: Theorem R for one `n` (the bound before the asymptotics): with `G` the good `u`, `V` their
patterns, `ℓ = |I′|`, `s₀ = |W| + 2μ` and `c_m = (1 - 2s₀(s₀+1)/ℓ)/√(2ℓ+2) ≥ 0`, the weighted
number of `u ≤ n - 1` with `s(u) = s(n - u)` is at least
`c_m (2|G| - |V|(1 + 2^{q₀}E_J)) - (4πη·2μ·6X + |V|(L + E₁₂ + L log 2) + 4E₃|V|·6X) - |V|E_L
  - e^{-π²η²ℓ}|V|·6X`, `X = 2^L`. -/
theorem bound_fixed_n_D {c₁ K₁ c₃ c₄ C : ℝ} {Δ : ℤ} (hP1 : P1K c₁ K₁) (hK₁ : 0 ≤ K₁) (hc₁ : 0 ≤ c₁)
    (hPNT : PNT2K c₃ c₄ C) (hC : 0 ≤ C) (hc₃ : 0 < c₃) (hc₄ : 0 ≤ c₄)
    {n T μ q₀ : ℕ} (hn3 : 3 ≤ n) (hT : 1 ≤ T) (hμ1 : 1 ≤ μ) (hq0 : q₀ ≤ μ)
    (hμT : μ + T ≤ n.size)
    (hsplit : ∀ j, InW n T j → j < n.size - μ ∨ n.size - q₀ ≤ j)
    (hkq : (2 : ℝ) ^ 1 ≤ Real.exp (c₃ * Real.sqrt (n.size * Real.log 2 / 2)))
    {B : ℝ} (hB : 0 ≤ B)
    (hTr : ∀ y x : ℕ, y ≤ x → x ≤ 2 ^ n.size → ∀ (F : ℕ → ℂ) (M : ℝ),
      HasExp (2 ^ (n.size - μ)) F M →
        ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * F u - (psiJ y x : ℂ) * EV (n.size - μ) F‖ ≤ M * B)
    {η t : ℝ} (hη : 0 ≤ η) (hη1 : 2 * Real.pi * η ≤ 1) (ht : 0 < t) (K : ℕ)
    (hbig : (Wset n n.size T).card + 2 * μ + Δ.natAbs < (Iset n T μ (n.size - μ)).card)
    (hΔL : Δ.natAbs ≤ n.size) :
    Real.exp (-((((Wset n n.size T).card + 2 * μ + Δ.natAbs : ℕ) : ℝ) ^ 2 /
        ((Iset n T μ (n.size - μ)).card - (((Wset n n.size T).card + 2 * μ + Δ.natAbs : ℕ) : ℝ)))) /
        Real.sqrt (2 * (Iset n T μ (n.size - μ)).card + 2) *
      (2 * ((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u - Δ) ∧
          InC n n.size T u)).card -
        (((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u - Δ) ∧
          InC n n.size T u)).image (key n n.size T)).card * (1 + 2 ^ q₀ * EJq n.size C c₄)) -
      (4 * η + 2 / ((2 ^ n.size : ℕ) : ℝ)) * (4 * Real.pi * η * (2 * μ) * (6 * 2 ^ n.size) +
        (((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u - Δ) ∧
          InC n n.size T u)).image (key n n.size T)).card *
          (n.size + E12q (n.size - μ) (Wlow n n.size T (n.size - μ)).card
            (Iset n T μ (n.size - μ)).card q₀ K η B + n.size * Real.log 2) +
        4 * E3q (Iset n T μ (n.size - μ)).card K η t *
          ((((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u - Δ) ∧
            InC n n.size T u)).image (key n n.size T)).card * (6 * 2 ^ n.size))) -
      (((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u - Δ) ∧
          InC n n.size T u)).image (key n n.size T)).card *
        ELq n.size (Wset n n.size T).card n c₁ K₁ η -
      Real.exp (-(Real.pi ^ 2 * η ^ 2 * (Iset n T μ (n.size - μ)).card)) *
        ((((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u - Δ) ∧
          InC n n.size T u)).image (key n n.size T)).card * (6 * 2 ^ n.size)) ≤
      ∑ u ∈ Icc 1 (n - 1), if Dfun n u = Δ then Λ u else 0 := by
  set L := n.size with hLdef
  set lam0 := L - μ with hlam0
  set W := Wset n L T with hW
  set I := Iset n T μ lam0 with hI
  set ℓ := I.card with hℓ
  set G := (range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u - Δ) ∧ InC n L T u) with hG
  set V := G.image (key n L T) with hV
  set s₀ : ℕ := W.card + 2 * μ + Δ.natAbs with hs₀
  set cm : ℝ := Real.exp (-((s₀ : ℝ) ^ 2 / (ℓ - (s₀ : ℝ)))) / Real.sqrt (2 * ℓ + 2) with hcmdef
  have hcm : 0 ≤ cm := by positivity
  set eη := Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓ)) with heη
  have hnX : n < 2 ^ L := Nat.lt_size_self n
  have hq : q₀ ≤ L := by omega
  have hℓ1 : 1 ≤ ℓ := by omega
  have hEJ0 : 0 ≤ EJq L C c₄ := by unfold EJq; positivity
  have hWtopW : ∀ j ∈ Wtop n L T q₀, j ∈ W := fun j hj => (mem_filter.1 hj).1
  have hWt : ∀ j ∈ Wtop n L T q₀, L - q₀ ≤ j ∧ j < L := fun j hj =>
    ⟨(mem_filter.1 hj).2, mem_range.1 (mem_filter.1 (mem_filter.1 hj).1).1⟩
  -- the per-pattern bound
  have hLB : ∀ v ∈ V,
      (1 / 2 ^ (Wlow n L T lam0).card * ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ =>
          ∀ j ∈ Wtop n L T q₀, bit τ (j - (L - q₀)) = v j),
          psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1)) * cm -
      ((4 * η + 2 / ((2 ^ L : ℕ) : ℝ)) * (4 * Real.pi * η * (2 * μ) *
          ∑ u ∈ (Icc 1 (n - 1)).filter (fun u => key n L T u = v), Λ u +
          L + (E12q lam0 (Wlow n L T lam0).card ℓ q₀ K η B +
            4 * E3q ℓ K η t * ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ =>
              ∀ j ∈ Wtop n L T q₀, bit τ (j - (L - q₀)) = v j),
              psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) + L * Real.log 2)) +
        ELq L W.card n c₁ K₁ η +
        (1 / 2 ^ (Wlow n L T lam0).card * ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ =>
          ∀ j ∈ Wtop n L T q₀, bit τ (j - (L - q₀)) = v j),
          psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1)) * eη) ≤
      ∑ u ∈ (Icc 1 (n - 1)).filter (fun u => key n L T u = v), if Dfun n u = Δ then Λ u else 0 := by
    intro v hv
    obtain ⟨u₀, hu₀, rfl⟩ := mem_image.1 hv
    rw [hG, mem_filter, mem_range] at hu₀
    obtain ⟨hu₀n, hodd, heven, hC⟩ := hu₀
    obtain ⟨j, hjℓ, h1, h2, hest⟩ := pattern_estimate_D hP1 hK₁ hc₁ hn3 hT hμ1 hq0 hμT hsplit hB
      hTr (by omega) hodd hC heven hΔL hη hη1 ht K hbig.le
    have hkey : ∀ i ∈ Wtop n L T q₀, key n L T u₀ i = bit u₀ i := fun i hi => by
      unfold key
      exact if_pos (hWtopW i hi)
    have hTs : (range (2 ^ q₀)).filter (fun τ => ∀ i ∈ Wtop n L T q₀,
        bit τ (i - (L - q₀)) = key n L T u₀ i) = (range (2 ^ q₀)).filter (fun τ =>
          ∀ i ∈ Wtop n L T q₀, bit τ (i - (L - q₀)) = bit u₀ i) :=
      filter_congr fun τ _ => forall₂_congr fun i hi => by rw [hkey i hi]
    rw [hTs]
    have hml := model_lower_D (ℓ := ℓ) (j := j) (S := s₀) hℓ1 hbig h1 h2
    have hMv0 : 0 ≤ 1 / 2 ^ (Wlow n L T lam0).card * ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ =>
        ∀ i ∈ Wtop n L T q₀, bit τ (i - (L - q₀)) = bit u₀ i),
        psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => psiJ_nonneg _ _)
    have hMC := mul_le_mul_of_nonneg_left hml hMv0
    unfold E12q E3q ELq
    push_cast at hMC
    linarith
  have hagg := aggregate V _ _ _ hLB
  -- the sums of `M_v`
  have hWc : W.card = 1 + (Wlow n L T lam0).card + (Wtop n L T q₀).card :=
    card_W_split (n := n) (L := L) (T := T) (μ := μ) (q₀ := q₀) (by omega) hT (by omega) hq0 hsplit
  have hWL : W.card ≤ L := by
    have := card_le_card (filter_subset (fun j => InW n T j) (range L))
    rw [card_range] at this; exact this
  have hMlow : ∀ v ∈ V, 2 * (2 : ℝ) ^ (L - W.card) - (1 + 2 ^ q₀ * EJq L C c₄) ≤
      1 / 2 ^ (Wlow n L T lam0).card * ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ =>
        ∀ j ∈ Wtop n L T q₀, bit τ (j - (L - q₀)) = v j),
        psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) := by
    intro v hv
    obtain ⟨u₀, -, rfl⟩ := mem_image.1 hv
    have hβ : ∀ j, key n L T u₀ j ≤ 1 := fun j => by
      unfold key; split_ifs; exacts [bit_le_one u₀ j, zero_le_one]
    have h := sum_psiJ_lower hPNT hC hc₃ hc₄ hq hkq hWt (key n L T u₀) hβ
    have hpow : (2 : ℝ) ^ (L - (Wtop n L T q₀).card) =
        2 ^ (Wlow n L T lam0).card * (2 * 2 ^ (L - W.card)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have hp : (0 : ℝ) < 2 ^ (Wlow n L T lam0).card := by positivity
    have hp1 : (1 : ℝ) ≤ 2 ^ (Wlow n L T lam0).card := one_le_pow₀ (by norm_num)
    rw [hpow] at h
    have key1 : 2 * (2 : ℝ) ^ (L - W.card) - (1 + 2 ^ q₀ * EJq L C c₄) ≤
        (2 ^ (Wlow n L T lam0).card * (2 * 2 ^ (L - W.card)) - 1 - 2 ^ q₀ * EJq L C c₄) /
          2 ^ (Wlow n L T lam0).card := by
      rw [le_div_iff₀ hp]
      have : 0 ≤ 1 + 2 ^ q₀ * EJq L C c₄ := by positivity
      nlinarith
    refine key1.trans ?_
    rw [div_le_iff₀ hp, one_div, inv_mul_eq_div, div_mul_cancel₀ _ hp.ne']
    unfold EJq; exact h
  have hX0 : (0 : ℝ) ≤ 6 * 2 ^ L := by positivity
  have hcardG := card_good_eq_D (Δ := Δ) (n := n) (T := T) (by omega) hT
  have hSumMlow : 2 * (G.card : ℝ) - V.card * (1 + 2 ^ q₀ * EJq L C c₄) ≤
      ∑ v ∈ V, 1 / 2 ^ (Wlow n L T lam0).card * ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ =>
        ∀ j ∈ Wtop n L T q₀, bit τ (j - (L - q₀)) = v j),
        psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) := by
    refine le_trans ?_ (sum_le_sum hMlow)
    rw [sum_const, nsmul_eq_mul]
    have : (G.card : ℝ) = V.card * 2 ^ (L - W.card) := by exact_mod_cast hcardG
    rw [this]; ring_nf; rfl
  have hMup : ∀ v ∈ V, 1 / 2 ^ (Wlow n L T lam0).card * ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ =>
        ∀ j ∈ Wtop n L T q₀, bit τ (j - (L - q₀)) = v j),
        psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) ≤ 6 * 2 ^ L := by
    intro v _
    have h1 : ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ =>
        ∀ j ∈ Wtop n L T q₀, bit τ (j - (L - q₀)) = v j),
        psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) ≤ 6 * 2 ^ L :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => psiJ_nonneg _ _)).trans
        (sum_psiJ_all_le hq)
    have h2 : 1 / (2 : ℝ) ^ (Wlow n L T lam0).card ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have h3 : 0 ≤ ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ =>
        ∀ j ∈ Wtop n L T q₀, bit τ (j - (L - q₀)) = v j),
        psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) :=
      sum_nonneg fun _ _ => psiJ_nonneg _ _
    nlinarith
  have hSumMup := sum_le_sum hMup
  rw [sum_const, nsmul_eq_mul] at hSumMup
  have hSumTau : ∀ v ∈ V, ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ =>
        ∀ j ∈ Wtop n L T q₀, bit τ (j - (L - q₀)) = v j),
        psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) ≤ 6 * 2 ^ L := fun v _ =>
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => psiJ_nonneg _ _)).trans
      (sum_psiJ_all_le hq)
  have hSumS : ∑ v ∈ V, ∑ u ∈ (Icc 1 (n - 1)).filter (fun u => key n L T u = v), Λ u ≤ 6 * 2 ^ L := by
    refine (sum_classes_le V (fun u => Λ u) (fun _ => vonMangoldt_nonneg)).trans ?_
    rw [← Ioc_zero_eq_Icc]
    refine (sum_vonMangoldt_le_six _).trans ?_
    have : ((n - 1 : ℕ) : ℝ) ≤ 2 ^ L := by exact_mod_cast (by omega : n - 1 ≤ 2 ^ L)
    linarith
  have hcls := sum_classes_le (n := n) (L := L) (T := T) V
    (fun u => if Dfun n u = Δ then Λ u else 0) (fun u => by split_ifs; exacts [vonMangoldt_nonneg, le_rfl])
  have hE3 : 0 ≤ E3q ℓ K η t := by unfold E3q; positivity
  have hold : ∑ v ∈ V, (4 * Real.pi * η * (2 * μ) *
        ∑ u ∈ (Icc 1 (n - 1)).filter (fun u => key n L T u = v), Λ u +
        L + (E12q lam0 (Wlow n L T lam0).card ℓ q₀ K η B +
          4 * E3q ℓ K η t * ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ =>
            ∀ j ∈ Wtop n L T q₀, bit τ (j - (L - q₀)) = v j),
            psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) + L * Real.log 2)) ≤
      4 * Real.pi * η * (2 * μ) * (6 * 2 ^ L) +
        V.card * (L + E12q lam0 (Wlow n L T lam0).card ℓ q₀ K η B + L * Real.log 2) +
        4 * E3q ℓ K η t * (V.card * (6 * 2 ^ L)) := by
    have h4 : (0 : ℝ) ≤ 4 * Real.pi * η * (2 * μ) := by positivity
    have hA := mul_le_mul_of_nonneg_left hSumS h4
    have hB' := mul_le_mul_of_nonneg_left (sum_le_sum hSumTau) (by positivity : (0 : ℝ) ≤ 4 * E3q ℓ K η t)
    rw [sum_const, nsmul_eq_mul] at hB'
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hA hB' ⊢
    linarith
  have hf : (0 : ℝ) ≤ 4 * η + 2 / ((2 ^ L : ℕ) : ℝ) := by positivity
  have hSumE : ∑ v ∈ V, (4 * η + 2 / ((2 ^ L : ℕ) : ℝ)) * (4 * Real.pi * η * (2 * μ) *
        ∑ u ∈ (Icc 1 (n - 1)).filter (fun u => key n L T u = v), Λ u +
        L + (E12q lam0 (Wlow n L T lam0).card ℓ q₀ K η B +
          4 * E3q ℓ K η t * ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ =>
            ∀ j ∈ Wtop n L T q₀, bit τ (j - (L - q₀)) = v j),
            psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) + L * Real.log 2)) ≤
      (4 * η + 2 / ((2 ^ L : ℕ) : ℝ)) * (4 * Real.pi * η * (2 * μ) * (6 * 2 ^ L) +
        V.card * (L + E12q lam0 (Wlow n L T lam0).card ℓ q₀ K η B + L * Real.log 2) +
        4 * E3q ℓ K η t * (V.card * (6 * 2 ^ L))) := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hold hf
  have hcmM := mul_le_mul_of_nonneg_left hSumMlow hcm
  have heM := mul_le_mul_of_nonneg_left hSumMup (Real.exp_pos (-(Real.pi ^ 2 * η ^ 2 * ℓ))).le
  linarith

/-- **From `Λ` to the primes, with an offset** (Δ-version of `primes_from_Lambda`). -/
theorem primes_from_Lambda_D {Δ : ℤ} (n : ℕ) :
    ∑ u ∈ Icc 1 (n - 1), (if Dfun n u = Δ then Λ u else 0) ≤
      ∑ p ∈ (range n).filter (fun p => p.Prime ∧ (s p : ℤ) - s (n - p) = Δ), Real.log p +
        ∑ u ∈ (Icc 1 (n - 1)).filter (fun u => ¬ u.Prime), Λ u := by
  classical
  rw [← sum_filter_add_sum_filter_not (Icc 1 (n - 1)) (fun u => u.Prime)]
  apply add_le_add
  · have hsub : ((Icc 1 (n - 1)).filter (fun u => u.Prime)).filter (fun u => Dfun n u = Δ) ⊆
        (range n).filter (fun p => p.Prime ∧ (s p : ℤ) - s (n - p) = Δ) := by
      intro u hu
      rw [mem_filter, mem_filter, mem_Icc] at hu
      obtain ⟨⟨⟨h1, h2⟩, hp⟩, hD⟩ := hu
      rw [mem_filter, mem_range]
      exact ⟨by omega, hp, hD⟩
    calc ∑ u ∈ (Icc 1 (n - 1)).filter (fun u => u.Prime), (if Dfun n u = Δ then Λ u else 0)
        = ∑ u ∈ ((Icc 1 (n - 1)).filter (fun u => u.Prime)).filter (fun u => Dfun n u = Δ),
            Real.log u := by
          rw [← sum_filter]
          refine sum_congr rfl fun u hu => ?_
          rw [mem_filter, mem_filter] at hu
          exact vonMangoldt_apply_prime hu.1.2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => Real.log_natCast_nonneg u)
  · exact sum_le_sum fun u _ => by split_ifs; exacts [le_rfl, vonMangoldt_nonneg]

open Classical in

/-- The explicit lower bound of Theorem R_Δ for one `n` (as `LBR`, with the main factor `exp(-s₀²/(ℓ-s₀))/√(2ℓ+2)`, `s₀ = |W| + 2μ + |Δ|`) (with `|G| ≥ 2^L/16 - r 2^{L-T}` and
`|V| ≤ 2^{|W|}` inserted). -/
noncomputable def LBRD (L T μ q₀ K wc wl ℓ r n da : ℕ) (η t B c₁ K₁ C c₄ : ℝ) : ℝ :=
  Real.exp (-(((wc + 2 * μ + da : ℕ) : ℝ) ^ 2 / (ℓ - ((wc + 2 * μ + da : ℕ) : ℝ)))) /
      Real.sqrt (2 * ℓ + 2) *
      (2 * ((2 : ℝ) ^ L / 16 - r * 2 ^ (L - T)) - 2 ^ wc * (1 + 2 ^ q₀ * EJq L C c₄)) -
    (4 * η + 2 / ((2 ^ L : ℕ) : ℝ)) * (4 * Real.pi * η * (2 * μ) * (6 * 2 ^ L) +
      2 ^ wc * (L + E12q (L - μ) wl ℓ q₀ K η B + L * Real.log 2) +
      4 * E3q ℓ K η t * (2 ^ wc * (6 * 2 ^ L))) -
    2 ^ wc * ELq L wc n c₁ K₁ η -
    Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓ)) * (2 ^ wc * (6 * 2 ^ L))

open Classical in
/-- **Theorem R for one `n`, from explicit inequalities**: with the parameters chosen and the
explicit bound `LBR` exceeding `2^L/(12√L)` plus the prime powers, the conclusion of Theorem R
holds for `n`. -/
theorem theoremR_core_D {c₁ K₁ C₂ c₃ c₄ C : ℝ} {Δ : ℤ} (hP1 : P1K c₁ K₁) (hK₁ : 0 ≤ K₁) (hc₁ : 0 ≤ c₁)
    (hP2 : P2K C₂) (hC₂ : 0 ≤ C₂) (hPNT : PNT2K c₃ c₄ C) (hC : 0 ≤ C) (hc₃ : 0 < c₃)
    (hc₄ : 0 ≤ c₄) {n T μ q₀ K : ℕ} {η t : ℝ}
    (hn3 : 3 ≤ n) (hF : ¬ InFDelta Δ n) (hΔL : Δ.natAbs ≤ n.size)
    (hT : 1 ≤ T) (hμ1 : 1 ≤ μ) (hq0 : q₀ ≤ μ) (hμq : μ ≤ 4 * q₀) (hμT : μ + T ≤ n.size)
    (hfree : ∀ k, IsRunStart n k → 1 ≤ k → ¬ (n.size - μ < k + T ∧ 4 * k < 4 * n.size - μ))
    (hμexp : (2 : ℝ) ^ μ ≤ Real.exp (c₃ * Real.sqrt (n.size * Real.log 2 / 2)))
    (hη : 0 ≤ η) (hη1 : 2 * Real.pi * η ≤ 1) (ht : 0 < t)
    (hbig : (Wset n n.size T).card + 2 * μ + Δ.natAbs < (Iset n T μ (n.size - μ)).card)
    (hfinal : Real.exp (-((Δ : ℝ) ^ 2 / n.size)) * ((2 : ℝ) ^ n.size / (12 * Real.sqrt n.size)) +
        Real.sqrt (n - 1 : ℕ) * Nat.log 2 (n - 1) * Real.log (n - 1 : ℕ) ≤
      LBRD n.size T μ q₀ K (Wset n n.size T).card (Wlow n n.size T (n.size - μ)).card
        (Iset n T μ (n.size - μ)).card ((range n.size).filter (fun k => IsRunStart n k)).card n
        Δ.natAbs η t (max (max (2 * n.size * Real.log 2) (2 ^ μ * (C * 2 ^ n.size *
          Real.exp (-(c₄ * Real.sqrt (n.size * Real.log 2 / 2))) + 7 * Real.sqrt (2 ^ n.size)) +
          n.size * Real.log 2)) (2 * (C₂ * (n.size : ℝ) ^ 4 * (2 ^ n.size / Real.sqrt (2 ^ μ) +
          ((2 : ℝ) ^ n.size) ^ (4 / 5 : ℝ) + Real.sqrt (2 ^ n.size) *
          Real.sqrt (2 ^ (n.size - μ)))))) c₁ K₁ C c₄) :
    Real.exp (-((Δ : ℝ) ^ 2 / n.size)) * ((2 : ℝ) ^ n.size / (12 * Real.sqrt n.size)) ≤
      ∑ p ∈ (range n).filter (fun p => p.Prime ∧ (s p : ℤ) - s (n - p) = Δ), Real.log p := by
  set L := n.size with hLdef
  set B : ℝ := max (max (2 * L * Real.log 2) (2 ^ μ * (C * 2 ^ L *
          Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) + 7 * Real.sqrt (2 ^ L)) +
          L * Real.log 2)) (2 * (C₂ * (L : ℝ) ^ 4 * (2 ^ L / Real.sqrt (2 ^ μ) +
          ((2 : ℝ) ^ L) ^ (4 / 5 : ℝ) + Real.sqrt (2 ^ L) * Real.sqrt (2 ^ (L - μ))))) with hBdef
  have hlam1 : 1 ≤ L - μ := by omega
  have hsplit := W_low_or_top (n := n) (L := L) (T := T) (μ := μ) (q₀ := q₀) (by omega) hμq hfree
  have hkq : (2 : ℝ) ^ 1 ≤ Real.exp (c₃ * Real.sqrt (L * Real.log 2 / 2)) :=
    le_trans (pow_le_pow_right₀ (by norm_num) hμ1) hμexp
  have hTr : ∀ y x : ℕ, y ≤ x → x ≤ 2 ^ L → ∀ (F : ℕ → ℂ) (M : ℝ), HasExp (2 ^ (L - μ)) F M →
      ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * F u - (psiJ y x : ℂ) * EV (L - μ) F‖ ≤ M * B :=
    fun y x hyx hx F M hF => transfer hPNT hC hc₃ hc₄ hP2 hC₂ hlam1 hyx hx hμexp
      (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
      (le_max_right _ _) hF
  have hB0 : 0 ≤ B := le_trans (by positivity) (le_max_of_le_left (le_max_left _ _))
  have hbf := bound_fixed_n_D hP1 hK₁ hc₁ hPNT hC hc₃ hc₄ hn3 hT hμ1 hq0 hμT hsplit hkq hB0 hTr
    hη hη1 ht K hbig hΔL
  set G := (range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u - Δ) ∧ InC n L T u) with hG
  have hcg := count_good_D (Δ := Δ) (by omega) hF T
  have hcgR : (2 : ℝ) ^ L ≤ 16 * ((G.card : ℝ) +
      ((range L).filter (fun k => IsRunStart n k)).card * 2 ^ (L - T)) := by
    have : 2 ^ L ≤ 16 * (G.card + ((range L).filter (fun k => IsRunStart n k)).card *
        2 ^ (L - T)) := hcg
    exact_mod_cast this
  have hV := card_keys_le n L T G
  have hVR : ((G.image (key n L T)).card : ℝ) ≤ 2 ^ (Wset n L T).card := by exact_mod_cast hV
  set cm : ℝ := Real.exp (-((((Wset n L T).card + 2 * μ + Δ.natAbs : ℕ) : ℝ) ^ 2 /
        ((Iset n T μ (L - μ)).card - (((Wset n L T).card + 2 * μ + Δ.natAbs : ℕ) : ℝ)))) /
        Real.sqrt (2 * (Iset n T μ (L - μ)).card + 2) with hcmdef
  have hcm : 0 ≤ cm := by positivity
  set f : ℝ := 4 * η + 2 / ((2 ^ L : ℕ) : ℝ) with hf
  have hf0 : 0 ≤ f := by positivity
  have hEJ : 0 ≤ EJq L C c₄ := by unfold EJq; positivity
  have hE12 : 0 ≤ E12q (L - μ) (Wlow n L T (L - μ)).card (Iset n T μ (L - μ)).card q₀ K η B := by
    unfold E12q; positivity
  have hE3 : 0 ≤ E3q (Iset n T μ (L - μ)).card K η t := by unfold E3q; positivity
  have hEL : 0 ≤ ELq L (Wset n L T).card n c₁ K₁ η := by
    unfold ELq
    have : (0 : ℝ) ≤ Real.log (n - 1 : ℕ) := Real.log_nonneg (by
      have : 1 ≤ n - 1 := by omega
      exact_mod_cast this)
    positivity
  have hX : (0 : ℝ) ≤ 6 * 2 ^ L := by positivity
  set Vn : ℝ := ((G.image (key n L T)).card : ℝ)
  set Vm : ℝ := 2 ^ (Wset n L T).card
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hVR
    (by positivity : (0 : ℝ) ≤ 1 + 2 ^ q₀ * EJq L C c₄)) hcm
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hVR
    (by positivity : (0 : ℝ) ≤ L + E12q (L - μ) (Wlow n L T (L - μ)).card
      (Iset n T μ (L - μ)).card q₀ K η B + L * Real.log 2)) hf0
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hVR hX) (by positivity : (0 : ℝ) ≤
      4 * E3q (Iset n T μ (L - μ)).card K η t)) hf0
  have h5 := mul_le_mul_of_nonneg_right hVR hEL
  have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hVR hX)
    (Real.exp_pos (-(Real.pi ^ 2 * η ^ 2 * (Iset n T μ (L - μ)).card))).le
  have h2 : cm * (2 * ((2 : ℝ) ^ L / 16 - ((range L).filter (fun k => IsRunStart n k)).card *
      2 ^ (L - T))) ≤ cm * (2 * (G.card : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hcm
    linarith
  have hpr := primes_from_Lambda_D (Δ := Δ) n
  have hnp := sum_nonprime_Icc (n - 1)
  unfold LBRD at hfinal
  linarith

/-- The simplified lower bound of Theorem R_Δ (as `LBS`, main factor `exp(-S²/(ℓ_min - S))/√(2L+2)`, `S = w + 2μ + |Δ|`), in terms of `L`, `μ`, `w ≥ |W|`, `r₀ ≥ r` and `ℓ_min ≤ ℓ′`. -/
noncomputable def LBSD (L T μ q₀ K w r₀ ℓmin n da : ℕ) (η B c₁ K₁ C c₄ : ℝ) : ℝ :=
  Real.exp (-(((w + 2 * μ + da : ℕ) : ℝ) ^ 2 / (ℓmin - ((w + 2 * μ + da : ℕ) : ℝ)))) /
      Real.sqrt (2 * L + 2) *
      (2 * ((2 : ℝ) ^ L / 16 - r₀ * 2 ^ (L - T))) -
    2 ^ w * (1 + 2 ^ q₀ * EJq L C c₄) -
    (4 * η + 2 / ((2 ^ L : ℕ) : ℝ)) * (4 * Real.pi * η * (2 * μ) * (6 * 2 ^ L) +
      2 ^ w * (L + E12q (L - μ) w L q₀ K η B + L * Real.log 2) +
      4 * (2 * Real.pi ^ 2 * η ^ 2 * L * Real.exp 1 / K) ^ K * (2 ^ w * (6 * 2 ^ L))) -
    2 ^ w * ELq L w n c₁ K₁ η -
    Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓmin)) * (2 ^ w * (6 * 2 ^ L))

/-- `LBSD ≤ LBRD` under the bounds `|W| ≤ w`, `|W_low| ≤ w`, `ℓ_min ≤ ℓ ≤ L`, `r ≤ r₀`. -/
theorem LBSD_le_LBRD {L T μ q₀ K wc wl w ℓ ℓmin r r₀ n da : ℕ} {η B c₁ K₁ C c₄ : ℝ}
    (hwc : wc ≤ w) (hwl : wl ≤ w) (hℓmin : 1 ≤ ℓmin) (hℓ1 : ℓmin ≤ ℓ) (hℓL : ℓ ≤ L) (hr : r ≤ r₀)
    (hK : 1 ≤ K) (hη : 0 ≤ η) (hB : 0 ≤ B) (hK₁ : 0 ≤ K₁) (hC : 0 ≤ C) (hn : 2 ≤ n)
    (hSl : w + 2 * μ + da < ℓmin)
    (hg : 0 ≤ (2 : ℝ) ^ L / 16 - r₀ * 2 ^ (L - T)) :
    LBSD L T μ q₀ K w r₀ ℓmin n da η B c₁ K₁ C c₄ ≤
      LBRD L T μ q₀ K wc wl ℓ r n da η (Real.sqrt (8 * K / ℓ)) B c₁ K₁ C c₄ := by
  unfold LBSD LBRD
  have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓmin.trans hℓ1
  have hℓminR : (1 : ℝ) ≤ ℓmin := by exact_mod_cast hℓmin
  have hℓ1R : (ℓmin : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
  have hℓLR : (ℓ : ℝ) ≤ L := by exact_mod_cast hℓL
  have hsS' : ((wc + 2 * μ + da : ℕ) : ℝ) ≤ ((w + 2 * μ + da : ℕ) : ℝ) := by
    exact_mod_cast (by omega : wc + 2 * μ + da ≤ w + 2 * μ + da)
  set S : ℝ := ((w + 2 * μ + da : ℕ) : ℝ)
  set s0 : ℝ := ((wc + 2 * μ + da : ℕ) : ℝ)
  have hsS : s0 ≤ S := hsS'
  have hs0 : 0 ≤ s0 := Nat.cast_nonneg _
  have hSl' : S < ℓmin := Nat.cast_lt.mpr hSl
  -- `c_m`
  have hq : s0 ^ 2 / (ℓ - s0) ≤ S ^ 2 / (ℓmin - S) :=
    div_le_div₀ (by positivity) (pow_le_pow_left₀ hs0 hsS 2) (by linarith) (by linarith)
  have hnumA : Real.exp (-(S ^ 2 / (ℓmin - S))) ≤ Real.exp (-(s0 ^ 2 / (ℓ - s0))) :=
    Real.exp_le_exp.2 (by linarith)
  have hsqA : Real.sqrt (2 * ℓ + 2) ≤ Real.sqrt (2 * L + 2) := Real.sqrt_le_sqrt (by linarith)
  have hsq1 : 1 ≤ Real.sqrt (2 * ℓ + 2) := Real.one_le_sqrt.2 (by linarith)
  have hcmS : Real.exp (-(S ^ 2 / (ℓmin - S))) / Real.sqrt (2 * L + 2) ≤
      Real.exp (-(s0 ^ 2 / (ℓ - s0))) / Real.sqrt (2 * ℓ + 2) :=
    div_le_div₀ (by positivity) hnumA (by linarith) hsqA
  have hcm1 : Real.exp (-(s0 ^ 2 / (ℓ - s0))) / Real.sqrt (2 * ℓ + 2) ≤ 1 := by
    rw [div_le_one (by linarith)]
    have : Real.exp (-(s0 ^ 2 / (ℓ - s0))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ s0 ^ 2 / (ℓ - s0) := div_nonneg (by positivity) (by linarith)
      linarith
    linarith
  have hcmS0 : 0 ≤ Real.exp (-(S ^ 2 / (ℓmin - S))) / Real.sqrt (2 * L + 2) := by positivity
  -- the main term
  have hgr : (2 : ℝ) ^ L / 16 - r₀ * 2 ^ (L - T) ≤ (2 : ℝ) ^ L / 16 - r * 2 ^ (L - T) := by
    have : (r : ℝ) ≤ r₀ := by exact_mod_cast hr
    have := mul_le_mul_of_nonneg_right this (pow_pos (two_pos (α := ℝ)) (L - T)).le
    linarith
  have hEJ : 0 ≤ EJq L C c₄ := by unfold EJq; positivity
  have hpw : (2 : ℝ) ^ wc ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) hwc
  have ha : 0 ≤ 1 + 2 ^ q₀ * EJq L C c₄ := by positivity
  have hM1 := mul_le_mul hcmS (mul_le_mul_of_nonneg_left hgr (by norm_num : (0 : ℝ) ≤ 2))
    (by positivity) (le_trans hcmS0 hcmS)
  have hM2 : Real.exp (-(s0 ^ 2 / (ℓ - s0))) / Real.sqrt (2 * ℓ + 2) * (2 ^ wc * (1 + 2 ^ q₀ * EJq L C c₄)) ≤
      2 ^ w * (1 + 2 ^ q₀ * EJq L C c₄) := by
    calc _ ≤ 1 * (2 ^ wc * (1 + 2 ^ q₀ * EJq L C c₄)) :=
          mul_le_mul_of_nonneg_right hcm1 (by positivity)
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hpw ha
  -- the small-frequency errors
  have hf0 : 0 ≤ 4 * η + 2 / ((2 ^ L : ℕ) : ℝ) := by positivity
  have hE12 := E12q_mono (lam0 := L - μ) (q₀ := q₀) (K := K) hη hB hwl hℓL
  have hE3 := E3q_le (ℓ := ℓ) (K := K) (by omega) hK η
  have hE3' : (2 * Real.pi ^ 2 * η ^ 2 * ℓ * Real.exp 1 / K) ^ K ≤
      (2 * Real.pi ^ 2 * η ^ 2 * L * Real.exp 1 / K) ^ K := by
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 0 ≤ 2 * Real.pi ^ 2 * η ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓLR this) (Real.exp_pos 1).le
  have hE12a : 0 ≤ E12q (L - μ) wl ℓ q₀ K η B := by unfold E12q; positivity
  have hE3a : 0 ≤ E3q ℓ K η (Real.sqrt (8 * K / ℓ)) := by unfold E3q; positivity
  have hF : 4 * Real.pi * η * (2 * μ) * (6 * 2 ^ L) +
      2 ^ wc * (L + E12q (L - μ) wl ℓ q₀ K η B + L * Real.log 2) +
      4 * E3q ℓ K η (Real.sqrt (8 * K / ℓ)) * (2 ^ wc * (6 * 2 ^ L)) ≤
      4 * Real.pi * η * (2 * μ) * (6 * 2 ^ L) +
      2 ^ w * (L + E12q (L - μ) w L q₀ K η B + L * Real.log 2) +
      4 * (2 * Real.pi ^ 2 * η ^ 2 * L * Real.exp 1 / K) ^ K * (2 ^ w * (6 * 2 ^ L)) := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have t1 : 2 ^ wc * (L + E12q (L - μ) wl ℓ q₀ K η B + L * Real.log 2) ≤
        2 ^ w * (L + E12q (L - μ) w L q₀ K η B + L * Real.log 2) :=
      mul_le_mul hpw (by linarith) (by positivity) (by positivity)
    have t2 : 4 * E3q ℓ K η (Real.sqrt (8 * K / ℓ)) * (2 ^ wc * (6 * 2 ^ L)) ≤
        4 * (2 * Real.pi ^ 2 * η ^ 2 * L * Real.exp 1 / K) ^ K * (2 ^ w * (6 * 2 ^ L)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hpw (by positivity)) (by positivity)
        (by positivity)
    linarith
  have hFF := mul_le_mul_of_nonneg_left hF hf0
  -- the large frequencies and the tail
  have hEL : ELq L wc n c₁ K₁ η ≤ ELq L w n c₁ K₁ η := by
    unfold ELq
    apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) L]) hwc)
    have : (0 : ℝ) ≤ Real.log (n - 1 : ℕ) := Real.log_nonneg (by
      have : 1 ≤ n - 1 := by omega
      exact_mod_cast this)
    positivity
  have hEL0 : 0 ≤ ELq L wc n c₁ K₁ η := by
    unfold ELq
    have : (0 : ℝ) ≤ Real.log (n - 1 : ℕ) := Real.log_nonneg (by
      have : 1 ≤ n - 1 := by omega
      exact_mod_cast this)
    positivity
  have hEL' := mul_le_mul hpw hEL hEL0 (by positivity)
  have hexp : Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓ)) ≤ Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓmin)) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg (Real.pi * η)])
  have hT' := mul_le_mul hexp (mul_le_mul_of_nonneg_right hpw (by positivity : (0 : ℝ) ≤ 6 * 2 ^ L))
    (by positivity) (Real.exp_pos _).le
  linarith


/-- **The final inequality for one `L`, with the factor `E = exp(-Δ²/L)`** (Δ-version of `LBS_ge`; the errors must now be at most `0.0004 E 2^L/√L`). Original:: when the seven errors are each at most
`0.0004 · 2^L/√L`, the bound `LBS` is at least `2^L/(12√L)` plus the prime powers, for every
`3 ≤ n < 2^L`; `0.0866 - 7 · 0.0004 > 1/12`. -/
theorem LBSD_ge {L T w r₀ n μ q₀ K da : ℕ} {c₁ K₁ C c₄ K₂ CK B E : ℝ}
    (hT : 1024 * r₀ ≤ 2 ^ T) (hTL : T ≤ L) (hL : 1000 ≤ L)
    (hE0 : 0 ≤ E)
    (hδ : Real.exp (-1 / 500) * E ≤ Real.exp (-(((w + 2 * μ + da : ℕ) : ℝ) ^ 2 /
      (((L - 2 * μ - 2 * w : ℕ) : ℝ) - ((w + 2 * μ + da : ℕ) : ℝ)))))
    (hℓ : (L : ℝ) / 2 ≤ ((L - 2 * μ - 2 * w : ℕ) : ℝ))
    (hη0 : 0 ≤ etaF K₂ L) (hf5 : 2 / ((2 ^ L : ℕ) : ℝ) ≤ etaF K₂ L) (hf1 : 5 * etaF K₂ L ≤ 1)
    (hc₁ : 0 ≤ c₁) (hK₁ : 0 ≤ K₁) (ha : 4 * c₁ * etaF K₂ L ^ 2 ≤ 1)
    (hK₂ : (w : ℝ) + 6 ≤ 4 * c₁ * K₂ ^ 2 * Real.log 2)
    (hK : CK * Real.log L ≤ K) (hC1 : 4 * Real.pi ^ 2 * Real.exp 1 * K₂ ^ 2 ≤ CK)
    (hC2 : 2 ≤ CK * Real.log 2)
    (e1 : (2 : ℝ) ^ w * (1 + 2 ^ q₀ * EJq L C c₄) ≤ 0.0004 * (E * (2 ^ L / Real.sqrt L)))
    (e2 : 5 * etaF K₂ L * (4 * Real.pi * etaF K₂ L * (2 * μ) * (6 * 2 ^ L)) ≤
      0.0004 * (E * (2 ^ L / Real.sqrt L)))
    (e3 : (2 : ℝ) ^ w * (L + E12q (L - μ) w L q₀ K (etaF K₂ L) B + L * Real.log 2) ≤
      0.0004 * (E * (2 ^ L / Real.sqrt L)))
    (e4 : 24 * 2 ^ w * (2 ^ L * (L : ℝ) ^ (-(2 : ℝ))) ≤ 0.0004 * (E * (2 ^ L / Real.sqrt L)))
    (e5 : 2 ^ w * (3 ^ w * K₁) * (2 ^ L * (L : ℝ) ^ (-(2 : ℝ))) ≤ 0.0004 * (E * (2 ^ L / Real.sqrt L)))
    (e6 : 6 * 2 ^ w * (2 ^ L * (L : ℝ) ^ (-(Real.pi ^ 2 * K₂ ^ 2 / 2))) ≤
      0.0004 * (E * (2 ^ L / Real.sqrt L)))
    (e7 : Real.sqrt (2 ^ L) * L * L ≤ 0.0004 * (E * (2 ^ L / Real.sqrt L)))
    (hB : 0 ≤ B) (hn3 : 3 ≤ n) (hnX : n < 2 ^ L) :
    E * ((2 : ℝ) ^ L / (12 * Real.sqrt L)) +
        Real.sqrt (n - 1 : ℕ) * Nat.log 2 (n - 1) * Real.log (n - 1 : ℕ) ≤
      LBSD L T μ q₀ K w r₀ (L - 2 * μ - 2 * w) n da (etaF K₂ L) B c₁ K₁ C c₄ := by
  have hLR : (1000 : ℝ) ≤ L := by exact_mod_cast hL
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
  have hY : 0 ≤ (2 : ℝ) ^ L / Real.sqrt L := by positivity
  have hmain0 := main_term_lower (L := L) (T := T) (r₀ := r₀) (δ := 1 / 500) hT hTL hL
    (by norm_num) le_rfl
  have he500 : 1 - 1 / 500 ≤ Real.exp (-1 / 500) := by
    have := Real.add_one_le_exp (-1 / 500 : ℝ); linarith
  have hg0 : 0 ≤ 2 * ((2 : ℝ) ^ L / 16 - r₀ * 2 ^ (L - T)) := by
    have := main_term_lower (L := L) (T := T) (r₀ := r₀) (δ := 1 / 500) hT hTL hL
      (by norm_num) le_rfl
    have h0 : 0 ≤ 0.0866 * ((2 : ℝ) ^ L / Real.sqrt L) := by positivity
    have hs : 0 < Real.sqrt (2 * (L : ℝ) + 2) := Real.sqrt_pos.2 (by positivity)
    by_contra hneg
    push Not at hneg
    have : (1 - 1 / 500 : ℝ) / Real.sqrt (2 * L + 2) * (2 * ((2 : ℝ) ^ L / 16 - r₀ * 2 ^ (L - T)))
        < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    have : 0 < 0.0866 * ((2 : ℝ) ^ L / Real.sqrt L) := by positivity
    linarith
  have hmain : E * (0.0866 * ((2 : ℝ) ^ L / Real.sqrt L)) ≤
      Real.exp (-(((w + 2 * μ + da : ℕ) : ℝ) ^ 2 /
        (((L - 2 * μ - 2 * w : ℕ) : ℝ) - ((w + 2 * μ + da : ℕ) : ℝ)))) / Real.sqrt (2 * L + 2) *
        (2 * ((2 : ℝ) ^ L / 16 - r₀ * 2 ^ (L - T))) := by
    have hs : 0 < Real.sqrt (2 * (L : ℝ) + 2) := Real.sqrt_pos.2 (by positivity)
    calc E * (0.0866 * ((2 : ℝ) ^ L / Real.sqrt L))
        ≤ E * ((1 - 1 / 500) / Real.sqrt (2 * L + 2) * (2 * ((2 : ℝ) ^ L / 16 - r₀ * 2 ^ (L - T)))) :=
          mul_le_mul_of_nonneg_left hmain0 hE0
      _ = (1 - 1 / 500) * E / Real.sqrt (2 * L + 2) * (2 * ((2 : ℝ) ^ L / 16 - r₀ * 2 ^ (L - T))) := by
          ring
      _ ≤ Real.exp (-1 / 500) * E / Real.sqrt (2 * L + 2) *
            (2 * ((2 : ℝ) ^ L / 16 - r₀ * 2 ^ (L - T))) := by
          apply mul_le_mul_of_nonneg_right _ hg0
          apply div_le_div_of_nonneg_right _ hs.le
          exact mul_le_mul_of_nonneg_right he500 hE0
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hg0
          exact div_le_div_of_nonneg_right hδ hs.le
  have hE3 : (2 * Real.pi ^ 2 * etaF K₂ L ^ 2 * L * Real.exp 1 / K) ^ K ≤ (L : ℝ) ^ (-2 : ℝ) :=
    E3_small (by omega) hK hC1 hC2
  have hEL : ELq L w n c₁ K₁ (etaF K₂ L) ≤ 3 ^ w * K₁ * (2 ^ L * (L : ℝ) ^ (-2 : ℝ)) :=
    ELq_le (by omega) (by omega) hnX.le hc₁ hK₁ ha hK₂
  have hexp : Real.exp (-(Real.pi ^ 2 * etaF K₂ L ^ 2 * ((L - 2 * μ - 2 * w : ℕ) : ℝ))) ≤
      (L : ℝ) ^ (-(Real.pi ^ 2 * K₂ ^ 2 / 2)) := exp_tail_le (by omega) hℓ
  have hPP := PP_le (L := L) (by omega) hnX
  have hY12 : E * ((2 : ℝ) ^ L / (12 * Real.sqrt L)) = 1 / 12 * (E * (2 ^ L / Real.sqrt L)) := by
    field_simp
  unfold LBSD
  set η := etaF K₂ L
  set f := 4 * η + 2 / ((2 ^ L : ℕ) : ℝ)
  have hf5' : f ≤ 5 * η := by simp only [f]; linarith
  have hf1' : f ≤ 1 := by linarith
  set A2 := 4 * Real.pi * η * (2 * (μ : ℝ)) * (6 * 2 ^ L)
  set A3 := (2 : ℝ) ^ w * (L + E12q (L - μ) w L q₀ K η B + L * Real.log 2)
  set A4 := 4 * (2 * Real.pi ^ 2 * η ^ 2 * L * Real.exp 1 / K) ^ K * (2 ^ w * (6 * 2 ^ L))
  have hA2 : 0 ≤ A2 := by positivity
  have hE12 : 0 ≤ E12q (L - μ) w L q₀ K η B := by unfold E12q; positivity
  have hA3 : 0 ≤ A3 := by positivity
  have hA4 : 0 ≤ A4 := by positivity
  have t2 : f * A2 ≤ 5 * η * A2 := mul_le_mul_of_nonneg_right hf5' hA2
  have t3 : f * A3 ≤ A3 := mul_le_of_le_one_left hA3 hf1'
  have t4 : f * A4 ≤ A4 := mul_le_of_le_one_left hA4 hf1'
  have t4' : A4 ≤ 24 * 2 ^ w * (2 ^ L * (L : ℝ) ^ (-(2 : ℝ))) := by
    have := mul_le_mul_of_nonneg_right hE3 (by positivity : (0 : ℝ) ≤ 4 * (2 ^ w * (6 * 2 ^ L)))
    calc A4 = (2 * Real.pi ^ 2 * η ^ 2 * L * Real.exp 1 / K) ^ K * (4 * (2 ^ w * (6 * 2 ^ L))) := by
          simp only [A4]; ring
      _ ≤ (L : ℝ) ^ (-2 : ℝ) * (4 * (2 ^ w * (6 * 2 ^ L))) := this
      _ = _ := by ring
  have t5 : (2 : ℝ) ^ w * ELq L w n c₁ K₁ η ≤
      2 ^ w * (3 ^ w * K₁) * (2 ^ L * (L : ℝ) ^ (-(2 : ℝ))) := by
    have := mul_le_mul_of_nonneg_left hEL (by positivity : (0 : ℝ) ≤ 2 ^ w)
    calc _ ≤ _ := this
      _ = _ := by ring
  have t6 : Real.exp (-(Real.pi ^ 2 * η ^ 2 * ((L - 2 * μ - 2 * w : ℕ) : ℝ))) *
      (2 ^ w * (6 * 2 ^ L)) ≤
      6 * 2 ^ w * (2 ^ L * (L : ℝ) ^ (-(Real.pi ^ 2 * K₂ ^ 2 / 2))) := by
    have := mul_le_mul_of_nonneg_right hexp (by positivity : (0 : ℝ) ≤ 2 ^ w * (6 * 2 ^ L))
    calc _ ≤ _ := this
      _ = _ := by ring
  rw [hY12]
  nlinarith

/-! ### The errors, with the extra factor `L^{-1/4}` (change (4)) -/

open Filter Topology in
/-- From `f L ≤ ε 2^L/√L` to `f ≤ ε L^{-1/4} 2^L/√L`, `L ≥ 1`. -/
theorem le_q_of_mul_L {f ε : ℝ} {L : ℕ} (hL : 1 ≤ L) (hε : 0 ≤ ε)
    (h : f * L ≤ ε * (2 ^ L / Real.sqrt L)) :
    f ≤ ε * ((L : ℝ) ^ (-(1 / 4 : ℝ)) * (2 ^ L / Real.sqrt L)) := by
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hq : (L : ℝ)⁻¹ ≤ (L : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hLR (by norm_num)
  have hY : 0 ≤ ε * (2 ^ L / Real.sqrt L) := by positivity
  calc f = f * L * (L : ℝ)⁻¹ := by field_simp
    _ ≤ ε * (2 ^ L / Real.sqrt L) * (L : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ ε * (2 ^ L / Real.sqrt L) * (L : ℝ) ^ (-(1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hq hY
    _ = _ := by ring

open Filter Topology in
/-- `A 2^L L^{-p} ≤ ε L^{-1/4} 2^L/√L` eventually, for `p > 3/4`. -/
theorem errq_rpow {A ε p : ℝ} (hε : 0 < ε) (hp : 3 / 4 < p) :
    ∀ᶠ L : ℕ in atTop, A * (2 ^ L * (L : ℝ) ^ (-p)) ≤
      ε * ((L : ℝ) ^ (-(1 / 4 : ℝ)) * (2 ^ L / Real.sqrt L)) := by
  filter_upwards [err_rpow (A := A) hε (by linarith : 1 / 2 < p - 1 / 4), eventually_ge_atTop 1]
    with L h hL1
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have hsplit : (L : ℝ) ^ (-p) = (L : ℝ) ^ (-(p - 1 / 4)) * (L : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hL0]; ring_nf
  have hq : (0 : ℝ) ≤ (L : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  calc A * (2 ^ L * (L : ℝ) ^ (-p)) =
      A * (2 ^ L * (L : ℝ) ^ (-(p - 1 / 4))) * (L : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [hsplit]; ring
    _ ≤ ε * (2 ^ L / Real.sqrt L) * (L : ℝ) ^ (-(1 / 4 : ℝ)) := mul_le_mul_of_nonneg_right h hq
    _ = _ := by ring

open Filter Topology in
/-- The prime powers: `√(2^L) L L ≤ ε L^{-1/4} 2^L/√L` eventually. -/
theorem errq7 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, Real.sqrt (2 ^ L) * L * L ≤
      ε * ((L : ℝ) ^ (-(1 / 4 : ℝ)) * (2 ^ L / Real.sqrt L)) := by
  have hc : (0 : ℝ) < Real.log 2 / 5 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  filter_upwards [small_mu_X (m := fun _ => 0) (a := 0) (b := 0)
    (Eventually.of_forall fun L => by simp) 1 1 (Real.log 2 / 5) ε 3 zero_le_one zero_le_one hc hε,
    eventually_ge_atTop 1] with L h hL1
  apply le_q_of_mul_L hL1 hε.le
  obtain ⟨-, h2, -⟩ := X_facts hc.le le_rfl hL1
  have hexp : 1 ≤ Real.exp (1 * Real.log L ^ 2) := Real.one_le_exp (by positivity)
  refine le_trans ?_ h
  rw [pow_zero, mul_one, one_mul]
  have hL3 : (0 : ℝ) ≤ (L : ℝ) ^ 3 := by positivity
  calc Real.sqrt (2 ^ L) * L * L * L = (L : ℝ) ^ 3 * Real.sqrt (2 ^ L) := by ring
    _ ≤ (L : ℝ) ^ 3 * (2 ^ L * Real.exp (-(Real.log 2 / 5 * Real.sqrt L))) :=
        mul_le_mul_of_nonneg_left h2 hL3
    _ ≤ Real.exp (1 * Real.log L ^ 2) * ((L : ℝ) ^ 3 * (2 ^ L *
          Real.exp (-(Real.log 2 / 5 * Real.sqrt L)))) := le_mul_of_one_le_left (by positivity) hexp
    _ = _ := by ring

open Filter Topology in
/-- `E_a` with the factor `L^{-1/4}`. -/
theorem errq1 (w j : ℕ) {C c₄ c ε : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hc5 : c ≤ Real.log 2 / 5)
    (hc4 : c ≤ c₄ * Real.sqrt (Real.log 2 / 2)) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, (2 : ℝ) ^ w * (1 + 2 ^ ((muF w j L + 3) / 4) * EJq L C c₄) ≤
      ε * ((L : ℝ) ^ (-(1 / 4 : ℝ)) * (2 ^ L / Real.sqrt L)) := by
  filter_upwards [small_mu_X (m := fun L => (muF w j L + 3) / 4) (q_le_cubic w j)
    ((2 * C + 16) * 2 ^ w) 1 c ε 2 (by positivity) zero_le_one hc hε,
    eventually_ge_atTop 1] with L h hL1
  apply le_q_of_mul_L hL1 hε.le
  obtain ⟨h1, -, -⟩ := X_facts hc.le hc5 hL1
  have hEJ := EJq_le hC hc.le hc5 hc4 hL1
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hexp : 1 ≤ Real.exp (1 * Real.log L ^ 2) := Real.one_le_exp (by positivity)
  set E := Real.exp (-(c * Real.sqrt L))
  set X : ℝ := 2 ^ L
  set Q : ℝ := 2 ^ ((muF w j L + 3) / 4)
  have hQ : 1 ≤ Q := one_le_pow₀ (by norm_num)
  have k1 : (1 : ℝ) ≤ Q * L * (X * E) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hQ hLR) h1
  have k2 : Q * EJq L C c₄ ≤ Q * ((2 * C + 15) * L * (X * E)) :=
    mul_le_mul_of_nonneg_left hEJ (by positivity)
  have k3 : 1 + Q * EJq L C c₄ ≤ (2 * C + 16) * (Q * L * (X * E)) := by linarith
  have k4 : (2 * C + 16) * (Q * L * (X * E)) ≤
      (2 * C + 16) * (Q * L * (X * E)) * Real.exp (1 * Real.log L ^ 2) :=
    le_mul_of_one_le_right (by positivity) hexp
  calc (2 : ℝ) ^ w * (1 + Q * EJq L C c₄) * L
      ≤ 2 ^ w * ((2 * C + 16) * (Q * L * (X * E)) * Real.exp (1 * Real.log L ^ 2)) * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (k3.trans k4) (by positivity))
          (by positivity)
    _ = (2 * C + 16) * 2 ^ w * Q * Real.exp (1 * Real.log L ^ 2) * (L : ℝ) ^ 2 * X * E := by ring
    _ ≤ _ := h

open Filter Topology in
/-- `(log L)^r / L^{1/4} ≤ δ` eventually. -/
theorem eventually_logpow_div_quarter (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, Real.log L ^ r / (L : ℝ) ^ (1 / 4 : ℝ) ≤ δ := by
  filter_upwards [eventually_le_of_tendsto_zero (tendsto_logrpow_div_rpow r (s := 1 / 4)
    (by norm_num)) hδ] with L h
  rwa [Real.rpow_natCast] at h

open Filter Topology in
/-- `E_b` with the factor `L^{-1/4}`: `5η · 4πη · 2μ · 6 · 2^L ≤ ε L^{-1/4} 2^L/√L` eventually. -/
theorem errq2 (w j : ℕ) {K₂ ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, 5 * etaF K₂ L * (4 * Real.pi * etaF K₂ L * (2 * muF w j L) * (6 * 2 ^ L)) ≤
      ε * ((L : ℝ) ^ (-(1 / 4 : ℝ)) * (2 ^ L / Real.sqrt L)) := by
  set A : ℝ := 240 * Real.pi * K₂ ^ 2 * 8 ^ j * (w + 10) + 1 with hAdef
  have hA : 0 < A := by positivity
  filter_upwards [eventually_logpow_div_quarter 4 (by positivity : 0 < ε / A),
    eventually_logpow_div_quarter 1 (by positivity : 0 < ε / A), eventually_ge_atTop 1]
    with L h4 h1 hL1
  rw [pow_one] at h1
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hq : (0 : ℝ) < (L : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
  have hmu := muF_le w j hL1
  rw [div_le_iff₀ hq] at h4 h1
  -- `L^{-1/4}/√L = L^{1/4}/L`
  have hrw : (L : ℝ) ^ (-(1 / 4 : ℝ)) * (2 ^ L / Real.sqrt L) =
      (L : ℝ) ^ (1 / 4 : ℝ) * 2 ^ L / L := by
    have e1 : Real.sqrt L = (L : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow L
    have hs : 0 < (L : ℝ) ^ (1 / 2 : ℝ) := by positivity
    have key : (L : ℝ) ^ (-(1 / 4 : ℝ)) * L = (L : ℝ) ^ (1 / 4 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ) := by
      calc (L : ℝ) ^ (-(1 / 4 : ℝ)) * L = (L : ℝ) ^ (-(1 / 4 : ℝ)) * (L : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = (L : ℝ) ^ (1 / 4 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; norm_num
    rw [e1, mul_div_assoc', div_eq_div_iff hs.ne' hLpos.ne']
    linear_combination (2 ^ L : ℝ) * key
  have hη2 : etaF K₂ L ^ 2 = K₂ ^ 2 * (Real.log L / L) := by
    unfold etaF; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have heq : 5 * etaF K₂ L * (4 * Real.pi * etaF K₂ L * (2 * muF w j L) * (6 * 2 ^ L)) =
      240 * Real.pi * K₂ ^ 2 * (Real.log L * muF w j L) * 2 ^ L / L := by
    rw [show 5 * etaF K₂ L * (4 * Real.pi * etaF K₂ L * (2 * muF w j L) * (6 * 2 ^ L)) =
      240 * Real.pi * etaF K₂ L ^ 2 * muF w j L * 2 ^ L by ring, hη2]
    field_simp
  rw [heq, hrw]
  rw [show ε * ((L : ℝ) ^ (1 / 4 : ℝ) * 2 ^ L / L) = (ε * ((L : ℝ) ^ (1 / 4 : ℝ) * 2 ^ L)) / L by ring]
  apply div_le_div_of_nonneg_right _ hLpos.le
  have hk : Real.log L * muF w j L ≤ 8 ^ j * (Real.log L ^ 4 + (w + 9) * Real.log L) := by
    have := mul_le_mul_of_nonneg_left hmu hlog
    nlinarith
  have hk2 : Real.log L ^ 4 + (w + 9) * Real.log L ≤ (w + 10) * (ε / A * (L : ℝ) ^ (1 / 4 : ℝ)) := by
    have : ((w : ℝ) + 9) * Real.log L ≤ (w + 9) * (ε / A * (L : ℝ) ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have h8 : (0 : ℝ) ≤ 8 ^ j := by positivity
  have hX : (0 : ℝ) ≤ 2 ^ L := by positivity
  have hk3 : 240 * Real.pi * K₂ ^ 2 * (8 ^ j * ((w + 10) * (ε / A * (L : ℝ) ^ (1 / 4 : ℝ)))) ≤
      ε * (L : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show 240 * Real.pi * K₂ ^ 2 * (8 ^ j * ((w + 10) * (ε / A * (L : ℝ) ^ (1 / 4 : ℝ)))) =
      ((240 * Real.pi * K₂ ^ 2 * 8 ^ j * (w + 10)) / A) * (ε * (L : ℝ) ^ (1 / 4 : ℝ)) by ring]
    apply mul_le_of_le_one_left (by positivity)
    rw [div_le_one hA]; linarith
  have h0 : 0 ≤ 240 * Real.pi * K₂ ^ 2 := by positivity
  have hfin : 240 * Real.pi * K₂ ^ 2 * (Real.log L * muF w j L) ≤ ε * (L : ℝ) ^ (1 / 4 : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_left hk2 h8)) h0) hk3
  calc 240 * Real.pi * K₂ ^ 2 * (Real.log L * muF w j L) * 2 ^ L
      ≤ ε * (L : ℝ) ^ (1 / 4 : ℝ) * 2 ^ L := mul_le_mul_of_nonneg_right hfin hX
    _ = ε * ((L : ℝ) ^ (1 / 4 : ℝ) * 2 ^ L) := by ring

open Filter Topology in
/-- `E_c` with the factor `L^{-1/4}` (copy of `err3`): `2^w (L + E_{12} + L log 2) ≤ ε 2^L/√L` eventually, given `0 ≤ η ≤ 1`. -/
theorem errq3 (w j : ℕ) {C₂ C c₄ c CK K₂ ε : ℝ} (hC₂ : 0 ≤ C₂) (hC : 0 ≤ C) (hc : 0 < c)
    (hc5 : c ≤ Real.log 2 / 5) (hc4 : c ≤ c₄ * Real.sqrt (Real.log 2 / 2)) (hCK : 0 ≤ CK)
    (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, 0 ≤ etaF K₂ L → etaF K₂ L ≤ 1 →
      (2 : ℝ) ^ w * (L + E12q (L - muF w j L) w L ((muF w j L + 3) / 4) (KF CK L) (etaF K₂ L)
        (BF C₂ C c₄ L (muF w j L)) + L * Real.log 2) ≤
        ε * ((L : ℝ) ^ (-(1 / 4 : ℝ)) * (2 ^ L / Real.sqrt L)) := by
  set d : ℝ := 6 * CK + 12
  set A₁ : ℝ := C + 10 + 2 * C₂
  set Aβ : ℝ := 2 ^ w * 3 ^ w * (2 * CK + 5) * A₁ + 2 ^ (w + 1)
  set Aγ : ℝ := 2 ^ w * 3 ^ w * (2 * CK + 5) * (4 * C₂)
  filter_upwards [small_mu_X (m := fun L => (muF w j L + 3) / 4 + muF w j L) (qmu_le_cubic w j)
      Aβ d c (ε / 2) (w + 6) (by positivity) (by positivity) hc (by positivity),
    small_cubic_X (m := muF w j) (q := fun L => (muF w j L + 3) / 4)
      (Eventually.of_forall (muF_ge w j)) (Eventually.of_forall fun L => by omega)
      Aγ d (ε / 2) (w + 6) (by positivity) (by positivity) (by positivity),
    muF_small w j, eventually_ge_atTop 38] with L hβ hγ hs hL38 hη0 hη1
  have hL1 : 1 ≤ L := by omega
  apply le_q_of_mul_L hL1 hε.le
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hu := one_le_log_of_three_le (by omega : 3 ≤ L)
  have hμL : muF w j L ≤ L := by omega
  set μ := muF w j L
  set q := (μ + 3) / 4
  set K := KF CK L
  set η := etaF K₂ L
  set B := BF C₂ C c₄ L μ
  obtain ⟨h1, -, -⟩ := X_facts hc.le hc5 hL1
  have hK : (K : ℝ) ≤ CK * Real.log L + 2 := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ CK * Real.log L)
    simp only [K, KF]; push_cast; linarith
  have hB0 : 0 ≤ B := le_trans (by positivity) (le_max_of_le_left (le_max_left _ _))
  have hE12 := E12q_le (lam0 := L - μ) (w := w) (ℓ := L) (q₀ := q) (K := K) (L := L) hη0 hB0
    (Nat.sub_le _ _)
  have hPF := poly_factor_le (L := L) (w := w) (K := K) (lam0 := L - μ) hL38 hη0 hη1 hK hCK
    (Nat.sub_le _ _)
  have hB := BF_le hC₂ hC hc.le hc5 hc4 hL1 hμL
  set E := Real.exp (-(c * Real.sqrt L))
  set X : ℝ := 2 ^ L
  set M : ℝ := 2 ^ μ
  set Qq : ℝ := 2 ^ q
  set ed := Real.exp (d * Real.log L ^ 2)
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hQ1 : 1 ≤ Qq := one_le_pow₀ (by norm_num)
  have hed : 1 ≤ ed := Real.one_le_exp (by positivity)
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.2 (by positivity)
  set PF := ((L : ℝ) + 2) ^ w * (2 * K + 1) *
    max 1 (2 * Real.pi * (2 * η) * ((L : ℝ) * (((L - μ : ℕ) : ℝ) + 2))) ^ (2 * K)
  have hPF0 : 0 ≤ PF := by positivity
  -- `E₁₂ ≤ 2^q · PFb · Bb`
  have hE12' : E12q (L - μ) w L q K η B ≤ Qq * (3 ^ w * (2 * CK + 5) *
      ((L : ℝ) ^ (w + 1) * ed)) * ((C + 10 + 2 * C₂) * M * (L : ℝ) ^ 4 * X * E +
        4 * C₂ * (L : ℝ) ^ 4 * X / Real.sqrt M) := by
    calc E12q (L - μ) w L q K η B ≤ Qq * PF * B := by
          refine hE12.trans (le_of_eq ?_); simp only [PF, Qq]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hPF (by positivity)) hB hB0 (by positivity)
  have hT1 : (L : ℝ) ≤ Qq * M * ed * (L : ℝ) ^ (w + 5) * X * E := by
    have hLp : (L : ℝ) ≤ (L : ℝ) ^ (w + 5) := le_self_pow₀ hLR (by omega)
    have h2 : 1 ≤ Qq * M * ed * (X * E) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hQ1 hM1) hed) h1
    calc (L : ℝ) ≤ (L : ℝ) ^ (w + 5) := hLp
      _ ≤ (L : ℝ) ^ (w + 5) * (Qq * M * ed * (X * E)) :=
          le_mul_of_one_le_right (by positivity) h2
      _ = _ := by ring
  have hl2 := Real.log_two_lt_d9
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLlog : (L : ℝ) + L * Real.log 2 ≤ 2 * L := by nlinarith
  have hβ' : Aβ * (Qq * M) * ed * (L : ℝ) ^ (w + 6) * X * E ≤ ε / 2 * (X / Real.sqrt L) := by
    rw [← pow_add]; exact hβ
  have hexp : (2 : ℝ) ^ w * (Qq * (3 ^ w * (2 * CK + 5) * ((L : ℝ) ^ (w + 1) * ed)) *
      ((C + 10 + 2 * C₂) * M * (L : ℝ) ^ 4 * X * E + 4 * C₂ * (L : ℝ) ^ 4 * X / Real.sqrt M)) =
      (2 ^ w * 3 ^ w * (2 * CK + 5) * A₁) * (Qq * M * ed * (L : ℝ) ^ (w + 5) * X * E) +
        Aγ * Qq * ed * (L : ℝ) ^ (w + 5) * X / Real.sqrt M := by
    simp only [A₁, Aγ]; field_simp; ring
  have hE12w := mul_le_mul_of_nonneg_left hE12' (by positivity : (0 : ℝ) ≤ 2 ^ w)
  rw [hexp] at hE12w
  have hsplit : Aβ * (Qq * M) * ed * (L : ℝ) ^ (w + 5) * X * E =
      (2 ^ w * 3 ^ w * (2 * CK + 5) * A₁) * (Qq * M * ed * (L : ℝ) ^ (w + 5) * X * E) +
        2 ^ (w + 1) * (Qq * M * ed * (L : ℝ) ^ (w + 5) * X * E) := by simp only [Aβ]; ring
  have hw2 : (2 : ℝ) ^ w * (2 * L) ≤ 2 ^ (w + 1) * (Qq * M * ed * (L : ℝ) ^ (w + 5) * X * E) := by
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left hT1 (by positivity : (0 : ℝ) ≤ 2 ^ w * 2)
    linarith
  have hw1 := mul_le_mul_of_nonneg_left hLlog (by positivity : (0 : ℝ) ≤ 2 ^ w)
  set Z := Qq * M * ed * (L : ℝ) ^ (w + 5) * X * E
  set P1 := (2 : ℝ) ^ w * 3 ^ w * (2 * CK + 5) * A₁
  set Γ := Aγ * Qq * ed * (L : ℝ) ^ (w + 5) * X / Real.sqrt M
  have hG0 : (2 : ℝ) ^ w * (L + E12q (L - μ) w L q K η B + L * Real.log 2) ≤
      P1 * Z + Γ + 2 ^ (w + 1) * Z := by
    have e : (2 : ℝ) ^ w * (L + E12q (L - μ) w L q K η B + L * Real.log 2) =
        2 ^ w * (L + L * Real.log 2) + 2 ^ w * E12q (L - μ) w L q K η B := by ring
    rw [e]; linarith
  have hZL : (P1 * Z + 2 ^ (w + 1) * Z) * L = Aβ * (Qq * M) * ed * (L : ℝ) ^ (w + 6) * X * E := by
    rw [← hsplit]; ring
  have hγL : Γ * L = Aγ * Qq * ed * (L : ℝ) ^ (w + 6) * X / Real.sqrt M := by
    simp only [Γ]; ring
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  calc (2 : ℝ) ^ w * (L + E12q (L - μ) w L q K η B + L * Real.log 2) * L
      ≤ (P1 * Z + Γ + 2 ^ (w + 1) * Z) * L := mul_le_mul_of_nonneg_right hG0 hL0
    _ = (P1 * Z + 2 ^ (w + 1) * Z) * L + Γ * L := by ring
    _ ≤ ε / 2 * (X / Real.sqrt L) + ε / 2 * (X / Real.sqrt L) := by
        rw [hZL, hγL]; exact add_le_add hβ' hγ
    _ = ε * (X / Real.sqrt L) := by ring

open Filter Topology in
/-- **The main term is uniform in `|Δ| ≤ ½√(L ln L)`** (change (4)): eventually in `L`, for every
`d ≥ 0` with `d² ≤ L log L / 4`, `S = w + 2μ + d < ℓ_min = L - 2μ - 2w` and
`S²/(ℓ_min - S) ≤ d²/L + 1/500`. -/
theorem delta_uniform (w j : ℕ) : ∀ᶠ L : ℕ in atTop, ∀ d : ℕ,
    (d : ℝ) ^ 2 ≤ L * Real.log L / 4 →
      w + 2 * muF w j L + d < L - 2 * muF w j L - 2 * w ∧
      ((w + 2 * muF w j L + d : ℕ) : ℝ) ^ 2 /
          (((L - 2 * muF w j L - 2 * w : ℕ) : ℝ) - ((w + 2 * muF w j L + d : ℕ) : ℝ)) ≤
        (d : ℝ) ^ 2 / L + 1 / 500 := by
  set c : ℝ := 8 ^ j * (w + 10) with hc
  set c1 : ℝ := w + 2 * c with hc1
  set C : ℝ := c1 ^ 2 + 5 * c1 + 1 with hC
  have hc0 : 0 ≤ c := by positivity
  have hc10 : 0 ≤ c1 := by positivity
  have hC1 : 1 ≤ C := by nlinarith
  filter_upwards [eventually_logpow_div_sqrt 6 (by positivity : (0 : ℝ) < 1 / 500 / C),
    muF_small w j, eventually_ge_atTop 3] with L h6 hs hL3 d hd
  set μ := muF w j L
  have hL1 : 1 ≤ L := by omega
  have hLR : (3 : ℝ) ≤ L := by exact_mod_cast hL3
  have hLpos : (0 : ℝ) < L := by linarith
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 hLpos
  have hsL1 : 1 ≤ Real.sqrt L := Real.one_le_sqrt.2 (by linarith)
  set g := Real.log L with hg
  have hg1 : 1 ≤ g := one_le_log_of_three_le hL3
  have hg3 : 1 ≤ g ^ 3 := one_le_pow₀ hg1
  have hg34 : g ^ 3 ≤ g ^ 4 := pow_le_pow_right₀ hg1 (by norm_num)
  have hg46 : g ^ 4 ≤ g ^ 6 := pow_le_pow_right₀ hg1 (by norm_num)
  have hg26 : g ^ 2 ≤ g ^ 6 := pow_le_pow_right₀ hg1 (by norm_num)
  have hg36 : g ^ 3 ≤ g ^ 6 := pow_le_pow_right₀ hg1 (by norm_num)
  -- `μ ≤ c g³`, `a = w + 2μ ≤ c₁ g³`
  have hmu : (μ : ℝ) ≤ c * g ^ 3 := by
    have h := muF_le w j hL1
    have : g ^ 3 + w + 9 ≤ (w + 10) * g ^ 3 := by nlinarith
    calc (μ : ℝ) ≤ 8 ^ j * (g ^ 3 + w + 9) := h
      _ ≤ 8 ^ j * ((w + 10) * g ^ 3) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = c * g ^ 3 := by rw [hc]; ring
  have ha : (w : ℝ) + 2 * μ ≤ c1 * g ^ 3 := by
    have : (w : ℝ) ≤ w * g ^ 3 := le_mul_of_one_le_right (Nat.cast_nonneg _) hg3
    rw [hc1]; nlinarith
  have hm0 : (2 * μ + 2 * w : ℝ) ≤ 2 * c1 * g ^ 3 := by linarith
  -- `d ≤ √L g`
  have hdle : (d : ℝ) ≤ Real.sqrt L * g := by
    have h1 : (d : ℝ) ^ 2 ≤ (Real.sqrt L * g) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hLpos.le]
      have : L * g / 4 ≤ L * g ^ 2 := by nlinarith
      linarith
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num)).1 h1
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  -- the key bound `C g⁶ √L ≤ L/500`
  have hkey : C * (g ^ 6 * Real.sqrt L) ≤ L / 500 := by
    rw [div_le_iff₀ hsL] at h6
    have : C * g ^ 6 ≤ 1 / 500 * Real.sqrt L := by
      have := mul_le_mul_of_nonneg_left h6 (by linarith : (0 : ℝ) ≤ C)
      calc C * g ^ 6 ≤ C * (1 / 500 / C * Real.sqrt L) := this
        _ = 1 / 500 * Real.sqrt L := by field_simp
    calc C * (g ^ 6 * Real.sqrt L) = C * g ^ 6 * Real.sqrt L := by ring
      _ ≤ 1 / 500 * Real.sqrt L * Real.sqrt L := mul_le_mul_of_nonneg_right this hsL.le
      _ = L / 500 := by rw [mul_assoc, Real.mul_self_sqrt hLpos.le]; ring
  set a : ℝ := (w : ℝ) + 2 * μ
  set m : ℝ := (2 * μ + 2 * w : ℝ) + a + d
  have hgs : g ^ 6 ≤ g ^ 6 * Real.sqrt L := le_mul_of_one_le_right (by positivity) hsL1
  have hm : m ≤ C * (g ^ 6 * Real.sqrt L) := by
    have h1 : m ≤ 3 * c1 * g ^ 3 + Real.sqrt L * g := by simp only [m]; linarith
    have h2 : Real.sqrt L * g ≤ g ^ 6 * Real.sqrt L := by
      have : g ≤ g ^ 6 := le_trans (by nlinarith) hg26
      nlinarith
    have h3 : 3 * c1 * g ^ 3 ≤ 3 * c1 * (g ^ 6 * Real.sqrt L) := by
      apply mul_le_mul_of_nonneg_left (hg36.trans hgs) (by positivity)
    rw [hC]; nlinarith [sq_nonneg c1]
  have hmL : m < L := by linarith
  have hnat : w + 2 * μ + d < L - 2 * μ - 2 * w := by
    have : ((w + 2 * μ + d : ℕ) : ℝ) + ((2 * μ + 2 * w : ℕ) : ℝ) < L := by
      push_cast; simp only [m, a] at hmL; linarith
    have : w + 2 * μ + d + (2 * μ + 2 * w) < L := by exact_mod_cast this
    omega
  refine ⟨hnat, ?_⟩
  have hcast1 : ((L - 2 * μ - 2 * w : ℕ) : ℝ) = L - 2 * μ - 2 * w := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hcast2 : ((w + 2 * μ + d : ℕ) : ℝ) = a + d := by push_cast; simp only [a]
  rw [hcast1, hcast2]
  have hden : 0 < (L : ℝ) - 2 * μ - 2 * w - (a + d) := by simp only [m] at hmL; linarith
  rw [div_le_iff₀ hden]
  -- `(a+d)² ≤ (d²/L + δ)(L - m)`
  have hdm : (d : ℝ) ^ 2 * m / L ≤ g / 4 * m := by
    rw [div_le_iff₀ hLpos]
    have hm0' : 0 ≤ m := by simp only [m, a]; positivity
    nlinarith
  have ha0 : 0 ≤ a := by simp only [a]; positivity
  have hA2 : a ^ 2 ≤ c1 ^ 2 * (g ^ 6 * Real.sqrt L) := by
    have : a ^ 2 ≤ (c1 * g ^ 3) ^ 2 := pow_le_pow_left₀ ha0 ha 2
    have e : (c1 * g ^ 3) ^ 2 = c1 ^ 2 * g ^ 6 := by ring
    have : c1 ^ 2 * g ^ 6 ≤ c1 ^ 2 * (g ^ 6 * Real.sqrt L) :=
      mul_le_mul_of_nonneg_left hgs (sq_nonneg c1)
    linarith
  have hAD : 2 * a * d ≤ 2 * c1 * (g ^ 6 * Real.sqrt L) := by
    have : a * d ≤ c1 * g ^ 3 * (Real.sqrt L * g) := mul_le_mul ha hdle hd0 (by positivity)
    have : c1 * g ^ 3 * (Real.sqrt L * g) = c1 * (g ^ 4 * Real.sqrt L) := by ring
    have : c1 * (g ^ 4 * Real.sqrt L) ≤ c1 * (g ^ 6 * Real.sqrt L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg46 hsL.le) hc10
    linarith
  have hgm : (g / 4 + 1 / 500) * m ≤ (3 * c1 + 1) * (g ^ 6 * Real.sqrt L) := by
    have hm0' : 0 ≤ m := by simp only [m, a]; positivity
    have h1 : m ≤ 3 * c1 * g ^ 3 + Real.sqrt L * g := by simp only [m]; linarith
    have h2 : (g / 4 + 1 / 500) ≤ g := by linarith
    have h3 : (g / 4 + 1 / 500) * m ≤ g * (3 * c1 * g ^ 3 + Real.sqrt L * g) :=
      mul_le_mul h2 h1 hm0' (by linarith)
    have h4 : g * (3 * c1 * g ^ 3 + Real.sqrt L * g) = 3 * c1 * g ^ 4 + g ^ 2 * Real.sqrt L := by ring
    have h5 : 3 * c1 * g ^ 4 ≤ 3 * c1 * (g ^ 6 * Real.sqrt L) :=
      mul_le_mul_of_nonneg_left (hg46.trans hgs) (by positivity)
    have h6' : g ^ 2 * Real.sqrt L ≤ g ^ 6 * Real.sqrt L := mul_le_mul_of_nonneg_right hg26 hsL.le
    have e : (3 * c1 + 1) * (g ^ 6 * Real.sqrt L) =
        3 * c1 * (g ^ 6 * Real.sqrt L) + g ^ 6 * Real.sqrt L := by ring
    linarith
  have hexpand : ((d : ℝ) ^ 2 / L + 1 / 500) * ((L : ℝ) - 2 * μ - 2 * w - (a + d)) =
      (d : ℝ) ^ 2 - (d : ℝ) ^ 2 * m / L + 1 / 500 * (L - m) := by
    simp only [m]; field_simp; ring
  rw [hexpand]
  have : (a + d) ^ 2 = a ^ 2 + 2 * a * d + (d : ℝ) ^ 2 := by ring
  rw [this]
  have hCG : C * (g ^ 6 * Real.sqrt L) = c1 ^ 2 * (g ^ 6 * Real.sqrt L) +
      2 * c1 * (g ^ 6 * Real.sqrt L) + (3 * c1 + 1) * (g ^ 6 * Real.sqrt L) := by rw [hC]; ring
  have hsplitm : (g / 4 + 1 / 500) * m = g / 4 * m + 1 / 500 * m := by ring
  linarith

/-- `L^{-1/4} ≤ exp(-Δ²/L)` for `Δ² ≤ L log L / 4`. -/
theorem rpow_quarter_le_exp {L : ℕ} {x : ℝ} (hL : 1 ≤ L) (hx : x ^ 2 ≤ L * Real.log L / 4) :
    (L : ℝ) ^ (-(1 / 4 : ℝ)) ≤ Real.exp (-(x ^ 2 / L)) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  rw [Real.rpow_def_of_pos hLpos]
  apply Real.exp_le_exp.2
  have : x ^ 2 / L ≤ Real.log L / 4 := by
    rw [div_le_iff₀ hLpos]; linarith
  linarith

theorem le_E_of_q {x ε E Y q : ℝ} (hε : 0 ≤ ε) (hY : 0 ≤ Y) (h : x ≤ ε * (q * Y)) (hE : q ≤ E) :
    x ≤ ε * (E * Y) :=
  h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE hY) hε)

open Filter Topology in
/-- **Everything eventually in `L`, uniformly in `Δ`**, for one index `j` (Δ-version of
`eventually_final`). -/
theorem eventually_final_D {c₁ K₁ C₂ c₃ c₄ C : ℝ} (hc₁ : 0 < c₁) (hc₁1 : c₁ < 1) (hK₁ : 1 ≤ K₁)
    (hC₂ : 1 ≤ C₂) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄) (hC : 0 ≤ C) {r₀ T w : ℕ}
    (hT : 1024 * r₀ ≤ 2 ^ T) (hTw : T ≤ w) {K₂ CK : ℝ} (hK₂1 : 1 ≤ K₂)
    (hK₂ : (w : ℝ) + 6 ≤ 4 * c₁ * K₂ ^ 2 * Real.log 2)
    (hC1 : 4 * Real.pi ^ 2 * Real.exp 1 * K₂ ^ 2 ≤ CK) (hC2 : 2 ≤ CK * Real.log 2) (j : ℕ) :
    ∀ᶠ L : ℕ in atTop,
      4 * muF w j L + 4 * w + 2 ≤ L ∧ 1000 ≤ L ∧
      (2 : ℝ) ^ muF w j L ≤ Real.exp (c₃ * Real.sqrt (L * Real.log 2 / 2)) ∧
      2 * Real.pi * etaF K₂ L ≤ 1 ∧
      (∀ d : ℕ, (d : ℝ) ^ 2 ≤ L * Real.log L / 4 →
        w + 2 * muF w j L + d < L - 2 * muF w j L - 2 * w) ∧
      ∀ n, 3 ≤ n → n < 2 ^ L → ∀ Δ : ℤ, (Δ : ℝ) ^ 2 ≤ L * Real.log L / 4 →
        Real.exp (-((Δ : ℝ) ^ 2 / L)) * ((2 : ℝ) ^ L / (12 * Real.sqrt L)) +
            Real.sqrt (n - 1 : ℕ) * Nat.log 2 (n - 1) * Real.log (n - 1 : ℕ) ≤
          LBSD L T (muF w j L) ((muF w j L + 3) / 4) (KF CK L) w r₀ (L - 2 * muF w j L - 2 * w) n
            Δ.natAbs (etaF K₂ L) (BF C₂ C c₄ L (muF w j L)) c₁ K₁ C c₄ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := min (c₄ * Real.sqrt (Real.log 2 / 2)) (Real.log 2 / 5) with hcdef
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hc5 : c ≤ Real.log 2 / 5 := min_le_right _ _
  have hc4 : c ≤ c₄ * Real.sqrt (Real.log 2 / 2) := min_le_left _ _
  have hK₂0 : 0 ≤ K₂ := by linarith
  have hCK : 0 ≤ CK := le_trans (by positivity) hC1
  have hpi := Real.pi_gt_three
  have hp : 3 / 4 < Real.pi ^ 2 * K₂ ^ 2 / 2 := by
    have h1 : 1 ≤ K₂ ^ 2 := by nlinarith
    have h2 : 9 < Real.pi ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg Real.pi)
    linarith
  filter_upwards [muF_small w j, eventually_ge_atTop 1000, muF_exp w j hc₃,
    etaF_small hK₂0 (by norm_num : (0 : ℝ) < 1 / 32), delta_uniform w j,
    errq1 w j hC hc hc5 hc4 (by norm_num : (0 : ℝ) < 0.0004),
    errq2 w j (K₂ := K₂) (by norm_num : (0 : ℝ) < 0.0004),
    errq3 w j (C₂ := C₂) (C := C) (K₂ := K₂) (by linarith) hC hc hc5 hc4 hCK
      (by norm_num : (0 : ℝ) < 0.0004),
    errq_rpow (A := 24 * 2 ^ w) (by norm_num : (0 : ℝ) < 0.0004) (by norm_num : (3 : ℝ) / 4 < 2),
    errq_rpow (A := 2 ^ w * (3 ^ w * K₁)) (by norm_num : (0 : ℝ) < 0.0004)
      (by norm_num : (3 : ℝ) / 4 < 2),
    errq_rpow (A := 6 * 2 ^ w) (by norm_num : (0 : ℝ) < 0.0004) hp,
    errq7 (by norm_num : (0 : ℝ) < 0.0004)] with L hs h1000 hμexp hη hdu e1 e2 e3 e4 e5 e6 e7
  have hη0 : 0 ≤ etaF K₂ L := mul_nonneg hK₂0 (Real.sqrt_nonneg _)
  have hpi2 := Real.pi_lt_d2
  refine ⟨hs, h1000, hμexp, by nlinarith, fun d hd => (hdu d hd).1, fun n hn3 hnX Δ hΔ => ?_⟩
  have hL1 : 1 ≤ L := by omega
  set E := Real.exp (-((Δ : ℝ) ^ 2 / L)) with hEdef
  have hE := rpow_quarter_le_exp hL1 hΔ
  rw [← hEdef] at hE
  have hY : (0 : ℝ) ≤ 2 ^ L / Real.sqrt L := by positivity
  have hε : (0 : ℝ) ≤ 0.0004 := by norm_num
  have hdΔ : ((Δ.natAbs : ℕ) : ℝ) ^ 2 = (Δ : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  obtain ⟨-, hdl⟩ := hdu Δ.natAbs (by rw [hdΔ]; exact hΔ)
  rw [hdΔ] at hdl
  have hδ : Real.exp (-1 / 500) * E ≤ Real.exp (-(((w + 2 * muF w j L + Δ.natAbs : ℕ) : ℝ) ^ 2 /
      (((L - 2 * muF w j L - 2 * w : ℕ) : ℝ) - ((w + 2 * muF w j L + Δ.natAbs : ℕ) : ℝ)))) := by
    rw [hEdef, ← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith
  have hℓ : (L : ℝ) / 2 ≤ ((L - 2 * muF w j L - 2 * w : ℕ) : ℝ) := by
    have : L ≤ 2 * (L - 2 * muF w j L - 2 * w) := by omega
    have : (L : ℝ) ≤ ((2 * (L - 2 * muF w j L - 2 * w) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this ⊢
    linarith
  have hK : CK * Real.log L ≤ KF CK L := by
    unfold KF; push_cast; linarith [Nat.le_ceil (CK * Real.log L)]
  have hB0 : 0 ≤ BF C₂ C c₄ L (muF w j L) :=
    le_trans (by positivity) (le_max_of_le_left (le_max_left _ _))
  exact LBSD_ge hT (by omega) h1000 (Real.exp_pos _).le hδ hℓ hη0
    (two_div_le_etaF hK₂1 (by omega)) (by linarith)
    hc₁.le (by linarith) (by nlinarith) hK₂ hK hC1 hC2 (le_E_of_q hε hY e1 hE)
    (le_E_of_q hε hY e2 hE) (le_E_of_q hε hY (e3 hη0 (by linarith)) hE) (le_E_of_q hε hY e4 hE)
    (le_E_of_q hε hY e5 hE) (le_E_of_q hε hY e6 hE) (le_E_of_q hε hY e7 hE) hB0 hn3 hnX

open Classical Filter Topology in
/-- **Theorem R_Δ** (D5 §12, Theorem `thm:e19-fewruns`, label `thm:e19-fewruns`), from P1, P2 and
PNT2 (the inputs of Theorem R, `FewRunsTransfer`): for every `r₀ ≥ 1` there is `L₀` such that for
every `n` with `L ≥ L₀` binary digits and at most `r₀` runs, and every integer `Δ` with
`|Δ| ≤ ½√(L ln L)` and `n ∉ 𝓕_Δ`,
`Σ_{p < n prime, s(p) - s(n-p) = Δ} log p ≥ 2^L/(12√L) · exp(-Δ²/L)`.
`L₀` is existential (not explicit), as in the paper. -/
theorem theoremR_Delta (hP1 : P1) (hP2 : P2) (hPNT : PNT2) {r₀ : ℕ} (hr₀ : 1 ≤ r₀) :
    ∃ L₀ : ℕ, ∀ n : ℕ, L₀ ≤ n.size →
      ((range n.size).filter (fun k => IsRunStart n k)).card ≤ r₀ →
      ∀ Δ : ℤ, |(Δ : ℝ)| ≤ Real.sqrt (n.size * Real.log n.size) / 2 → ¬ InFDelta Δ n →
      (2 : ℝ) ^ n.size / (12 * Real.sqrt n.size) * Real.exp (-((Δ : ℝ) ^ 2) / n.size) ≤
        ∑ p ∈ (range n).filter (fun p => p.Prime ∧ (s p : ℤ) - s (n - p) = Δ), Real.log p := by
  obtain ⟨c₁, K₁, hc₁, hc₁1, hK₁, hP1K⟩ := hP1
  obtain ⟨C₂, hC₂, hP2K⟩ := hP2
  obtain ⟨c₃, c₄, C, hc₃, hc₄, hC, hPNTK⟩ := hPNT
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set T := Nat.clog 2 r₀ + 10 with hTdef
  set w := r₀ * T with hwdef
  have hT : 1024 * r₀ ≤ 2 ^ T := by
    have h1 := Nat.le_pow_clog (b := 2) (by norm_num) r₀
    calc 1024 * r₀ ≤ 1024 * 2 ^ Nat.clog 2 r₀ := by omega
      _ = 2 ^ T := by rw [hTdef, pow_add]; ring
  have hTw : T ≤ w := Nat.le_mul_of_pos_left _ (by omega)
  set K₂ := Real.sqrt ((w + 6) / (4 * c₁ * Real.log 2)) + 1 with hK₂def
  have hK₂1 : 1 ≤ K₂ := by have := Real.sqrt_nonneg ((w + 6) / (4 * c₁ * Real.log 2)); linarith
  have hK₂ : (w : ℝ) + 6 ≤ 4 * c₁ * K₂ ^ 2 * Real.log 2 := by
    have hx : 0 ≤ ((w : ℝ) + 6) / (4 * c₁ * Real.log 2) := by positivity
    have h1 : ((w : ℝ) + 6) / (4 * c₁ * Real.log 2) ≤ K₂ ^ 2 := by
      have hs := Real.sq_sqrt hx
      have h0 := Real.sqrt_nonneg (((w : ℝ) + 6) / (4 * c₁ * Real.log 2))
      nlinarith
    have hpos : 0 < 4 * c₁ * Real.log 2 := by positivity
    rw [div_le_iff₀ hpos] at h1
    linarith
  set CK := 4 * Real.pi ^ 2 * Real.exp 1 * K₂ ^ 2 + 2 / Real.log 2 with hCKdef
  have hC1 : 4 * Real.pi ^ 2 * Real.exp 1 * K₂ ^ 2 ≤ CK := by
    have : 0 ≤ 2 / Real.log 2 := by positivity
    linarith
  have hC2 : 2 ≤ CK * Real.log 2 := by
    have : 0 ≤ 4 * Real.pi ^ 2 * Real.exp 1 * K₂ ^ 2 * Real.log 2 := by positivity
    have e : CK * Real.log 2 = 4 * Real.pi ^ 2 * Real.exp 1 * K₂ ^ 2 * Real.log 2 + 2 := by
      rw [hCKdef]; field_simp
    linarith
  clear_value CK K₂ w T
  have hev : ∀ᶠ L : ℕ in atTop, ∀ j ∈ range r₀,
      4 * muF w j L + 4 * w + 2 ≤ L ∧ 1000 ≤ L ∧
      (2 : ℝ) ^ muF w j L ≤ Real.exp (c₃ * Real.sqrt (L * Real.log 2 / 2)) ∧
      2 * Real.pi * etaF K₂ L ≤ 1 ∧
      (∀ d : ℕ, (d : ℝ) ^ 2 ≤ L * Real.log L / 4 →
        w + 2 * muF w j L + d < L - 2 * muF w j L - 2 * w) ∧
      ∀ n, 3 ≤ n → n < 2 ^ L → ∀ Δ : ℤ, (Δ : ℝ) ^ 2 ≤ L * Real.log L / 4 →
        Real.exp (-((Δ : ℝ) ^ 2 / L)) * ((2 : ℝ) ^ L / (12 * Real.sqrt L)) +
            Real.sqrt (n - 1 : ℕ) * Nat.log 2 (n - 1) * Real.log (n - 1 : ℕ) ≤
          LBSD L T (muF w j L) ((muF w j L + 3) / 4) (KF CK L) w r₀ (L - 2 * muF w j L - 2 * w) n
            Δ.natAbs (etaF K₂ L) (BF C₂ C c₄ L (muF w j L)) c₁ K₁ C c₄ :=
    (eventually_all_finset (range r₀)).2 fun j _ =>
      eventually_final_D hc₁ hc₁1 hK₁ hC₂ hc₃ hc₄ hC hT hTw hK₂1 hK₂ hC1 hC2 j
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hev
  refine ⟨L₀, fun n hn hruns Δ hΔ hF => ?_⟩
  set L := n.size with hLdef
  have hgood := hL₀ L hn
  have hL1000 : 1000 ≤ L := (hgood 0 (mem_range.2 (by omega))).2.1
  obtain ⟨j, hj, hfree⟩ := choose_mu (n := n) (L := L) (T := T) (r₀ := r₀)
    (μ₀ := ⌈Real.log L ^ 3⌉₊ + w + 8) hruns (by omega) (by omega)
  obtain ⟨hs, -, hμexp, hη1, hSl, hfin⟩ := hgood j (mem_range.2 hj)
  set μ := muF w j L with hμdef
  have hμ8 := eight_le_muF w j L
  have hnX : n < 2 ^ L := Nat.lt_size_self n
  have hn3 : 3 ≤ n := by
    by_contra h
    have : n < 2 ^ 2 := by omega
    have := Nat.size_le.2 this
    omega
  -- the sets `W`, `W_low`, `I′`
  have hW : (Wset n L T).card ≤ w :=
    (card_W_le n L T).trans (by rw [hwdef]; exact Nat.mul_le_mul_right T hruns)
  have hWl : (Wlow n L T (L - μ)).card ≤ w :=
    (card_le_card (filter_subset _ _)).trans hW
  have hIge := card_Iset_ge (n := n) (L := L) (T := T) (μ := μ) (lam0 := L - μ) (Nat.sub_le _ _)
  have hIle : (Iset n T μ (L - μ)).card ≤ L := by
    have := card_le_card (filter_subset (fun j => ¬ InW n T j) (Ico μ (L - μ)))
    rw [Nat.card_Ico] at this
    exact this.trans (by omega)
  set ℓ := (Iset n T μ (L - μ)).card with hℓdef
  have hℓmin : L - 2 * μ - 2 * w ≤ ℓ := by omega
  have hℓ1 : 1 ≤ L - 2 * μ - 2 * w := by omega
  have hη0 : 0 ≤ etaF K₂ L := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hK1 : 1 ≤ KF CK L := by unfold KF; omega
  have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast (hℓ1.trans hℓmin)
  have ht : 0 < Real.sqrt (8 * (KF CK L : ℝ) / ℓ) := by
    apply Real.sqrt_pos.2
    have : (1 : ℝ) ≤ KF CK L := by exact_mod_cast hK1
    positivity
  -- the range of `Δ`
  have hL3 : 3 ≤ L := by omega
  have hLR3 : (3 : ℝ) ≤ L := by exact_mod_cast hL3
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hΔ2 : (Δ : ℝ) ^ 2 ≤ L * Real.log L / 4 := by
    have h0 : 0 ≤ (L : ℝ) * Real.log L := by positivity
    have h1 : (Δ : ℝ) ^ 2 ≤ (Real.sqrt (L * Real.log L) / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ 2
    rw [div_pow, Real.sq_sqrt h0] at h1
    linarith
  have hdΔ : ((Δ.natAbs : ℕ) : ℝ) ^ 2 = (Δ : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have hSl' := hSl Δ.natAbs (by rw [hdΔ]; exact hΔ2)
  have hbig : (Wset n L T).card + 2 * μ + Δ.natAbs < ℓ := by omega
  have hΔL : Δ.natAbs ≤ L := by omega
  -- `LBS ≤ LBR`
  have hg : 0 ≤ (2 : ℝ) ^ L / 16 - r₀ * 2 ^ (L - T) := by
    have h1 : ((1024 * r₀ : ℕ) : ℝ) ≤ ((2 ^ T : ℕ) : ℝ) := by exact_mod_cast hT
    push_cast at h1
    have h2 : (2 : ℝ) ^ L = 2 ^ T * 2 ^ (L - T) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [h2]
    have : (0 : ℝ) ≤ 2 ^ (L - T) := by positivity
    nlinarith
  have hB0 : 0 ≤ BF C₂ C c₄ L μ := le_trans (by positivity) (le_max_of_le_left (le_max_left _ _))
  have hLBS := LBSD_le_LBRD (da := Δ.natAbs) (L := L) (T := T) (μ := μ) (q₀ := (μ + 3) / 4) (K := KF CK L)
    (wc := (Wset n L T).card) (wl := (Wlow n L T (L - μ)).card) (w := w) (ℓ := ℓ)
    (ℓmin := L - 2 * μ - 2 * w) (r := ((range L).filter (fun k => IsRunStart n k)).card) (r₀ := r₀)
    (n := n) (η := etaF K₂ L) (B := BF C₂ C c₄ L μ) (c₁ := c₁) (K₁ := K₁) (C := C) (c₄ := c₄)
    hW hWl hℓ1 hℓmin hIle hruns hK1 hη0 hB0 (by linarith) hC (by omega) hSl' hg
  have hcore := theoremR_core_D hP1K (by linarith) hc₁.le hP2K (by linarith) hPNTK hC hc₃ hc₄.le
    (μ := μ) (q₀ := (μ + 3) / 4) (K := KF CK L) (η := etaF K₂ L)
    (t := Real.sqrt (8 * (KF CK L : ℝ) / ℓ)) hn3 hF hΔL (by omega) (by omega) (by omega)
    (by omega) (by omega) hfree hμexp hη0 hη1 ht hbig ((hfin n hn3 hnX Δ hΔ2).trans hLBS)
  rw [neg_div, mul_comm]
  exact hcore

end D5RDelta
end DigitSums

#print axioms DigitSums.D5RDelta.pattern_estimate_D
#print axioms DigitSums.D5RDelta.bound_fixed_n_D
#print axioms DigitSums.D5RDelta.theoremR_core_D
#print axioms DigitSums.D5RDelta.LBSD_le_LBRD
#print axioms DigitSums.D5RDelta.LBSD_ge
#print axioms DigitSums.D5RDelta.delta_uniform
#print axioms DigitSums.D5RDelta.eventually_final_D
#print axioms DigitSums.D5RDelta.theoremR_Delta
