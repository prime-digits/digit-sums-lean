import DigitSums.TheoremRPatterns

/-!
# Paper III, Theorem R: the pattern classes

Paper: `papers/paper-III-every-n/prime_plus_integer_every_n.tex`, Section `sec:fewruns`.

`Wset n L T` is the set `W` of collar positions below `L`; `key n L T u` records the digits of `u` at
`W` (a function `ℕ → ℕ`, zero off `W`), so two `u` lie in the same pattern class exactly when their
keys agree (`key_eq_iff`). Also here: the estimate for one pattern (`pattern_estimate`), the bound
for one `n` (`bound_fixed_n`), the choice of `μ` (`choose_mu`) and `primes_from_Lambda`.
-/

namespace DigitSums

open Finset ArithmeticFunction

open Classical in
/-- The collar positions `W` below `L`. -/
noncomputable def Wset (n L T : ℕ) : Finset ℕ := (range L).filter (fun j => InW n T j)

open Classical in
/-- The pattern of `u`: its digits at `W`. -/
noncomputable def key (n L T u : ℕ) : ℕ → ℕ := fun j => if j ∈ Wset n L T then bit u j else 0

theorem key_eq_iff {n L T u u' : ℕ} :
    key n L T u' = key n L T u ↔ ∀ j ∈ Wset n L T, bit u' j = bit u j := by
  constructor
  · intro h j hj
    have := congrFun h j
    simp only [key, if_pos hj] at this
    exact this
  · intro h
    funext j
    simp only [key]
    split_ifs with hj
    · exact h j hj
    · rfl

theorem key_agree {n L T u u' : ℕ} (h : key n L T u' = key n L T u) : AgreeW n L T u u' := by
  intro j hj hW
  have hjW : j ∈ Wset n L T := by
    classical
    simp only [Wset, mem_filter, mem_range]; exact ⟨hj, hW⟩
  exact key_eq_iff.1 h j hjW

theorem zero_mem_Wset {n L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) : 0 ∈ Wset n L T := by
  classical
  simp only [Wset, mem_filter, mem_range]
  exact ⟨by omega, 0, Or.inl rfl, le_rfl, by omega, fun i h1 h2 => by
    rw [show i = 0 by omega]⟩

theorem bit_zero_eq_mod (u : ℕ) : bit u 0 = u % 2 := by simp [bit]

/-- Members of the class of an odd `u₀` are odd. -/
theorem odd_of_key {n L T u u₀ : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) (hodd : u₀ % 2 = 1)
    (h : key n L T u = key n L T u₀) : u % 2 = 1 := by
  have := key_eq_iff.1 h 0 (zero_mem_Wset hL hT)
  rw [bit_zero_eq_mod, bit_zero_eq_mod] at this
  omega

/-- On the class of a good `u₀` (in `𝒞`, `u₀ ≤ n`), every `u < 2^L` is in `𝒞`, `u ≤ n`, and
`s(u) - s(n - u) = c₀ + 2 s(u)` with the constant of `u₀`. -/
theorem class_facts {n L T u u₀ : ℕ} (hT : 1 ≤ T) (hn : n < 2 ^ L) (hu : u < 2 ^ L)
    (hu₀ : u₀ < 2 ^ L) (hu₀n : u₀ ≤ n) (hC : InC n L T u₀) (h : key n L T u = key n L T u₀) :
    InC n L T u ∧ u ≤ n ∧ (s u : ℤ) - s (n - u) = (Aw n L T u₀ -
      2 * ∑ j ∈ Wset n L T, (bit u₀ j : ℤ) - (L - (Wset n L T).card : ℤ)) + 2 * s u := by
  classical
  have hag := key_agree h
  have hCu := InC_congr hT hC hag
  have hun : u ≤ n := (le_congr hn hu₀ hu hC hag).2 hu₀n
  refine ⟨hCu, hun, ?_⟩
  have hD := D_eq_const_add hn hu hun hCu
  rw [hD, A_congr hC hag]
  have hc := const_congr (L := L) hC hag
  simp only [Wset] at hc ⊢
  rw [hc]

/-! ### The positions: `W = {0} ∪ W_low ∪ W_top`, `I′`, `O` -/

open Classical in
/-- `W_low = W ∩ [1, λ₀)`. -/
noncomputable def Wlow (n L T lam0 : ℕ) : Finset ℕ :=
  (Wset n L T).filter (fun j => 1 ≤ j ∧ j < lam0)

open Classical in
/-- `W_top = W ∩ [L - q₀, L)`. -/
noncomputable def Wtop (n L T q₀ : ℕ) : Finset ℕ := (Wset n L T).filter (fun j => L - q₀ ≤ j)

open Classical in
/-- `I′ = [μ, λ₀) \ W`. -/
noncomputable def Iset (n T μ lam0 : ℕ) : Finset ℕ := (Ico μ lam0).filter (fun j => ¬ InW n T j)

/-- `O = [0, L) \ (W ∪ I′)`. -/
noncomputable def Oset (n L T μ lam0 : ℕ) : Finset ℕ := range L \ (Wset n L T ∪ Iset n T μ lam0)

theorem Iset_sub {n T μ lam0 : ℕ} (hμ : 1 ≤ μ) : Iset n T μ lam0 ⊆ Ico 1 lam0 := by
  classical
  intro j hj
  simp only [Iset, mem_filter, mem_Ico] at hj ⊢
  omega

theorem Wlow_sub {n L T lam0 : ℕ} : Wlow n L T lam0 ⊆ Ico 1 lam0 := by
  classical
  intro j hj
  simp only [Wlow, mem_filter, mem_Ico] at hj ⊢
  exact hj.2

theorem disjoint_Wlow_Iset {n L T μ lam0 : ℕ} : Disjoint (Wlow n L T lam0) (Iset n T μ lam0) := by
  classical
  rw [disjoint_left]
  intro j hj hj'
  simp only [Wlow, Wset, Iset, mem_filter] at hj hj'
  exact hj'.2 hj.1.2

theorem card_Oset_le {n L T μ lam0 : ℕ} (hlam : lam0 + μ = L) :
    (Oset n L T μ lam0).card ≤ 2 * μ := by
  classical
  have hsub : Oset n L T μ lam0 ⊆ range μ ∪ Ico lam0 L := by
    intro j hj
    simp only [Oset, mem_sdiff, mem_union, mem_range, Iset, mem_filter, mem_Ico, Wset] at hj ⊢
    by_contra h
    push Not at h
    exact hj.2 (Or.inr ⟨⟨by omega, by omega⟩, fun hW => hj.2 (Or.inl ⟨hj.1, hW⟩)⟩)
  calc (Oset n L T μ lam0).card ≤ (range μ ∪ Ico lam0 L).card := card_le_card hsub
    _ ≤ (range μ).card + (Ico lam0 L).card := card_union_le _ _
    _ = 2 * μ := by rw [card_range, Nat.card_Ico]; omega

/-- The partition `range L = W ∪ I′ ∪ O`. -/
theorem partition_WIO {n L T μ lam0 : ℕ} (hlam : lam0 ≤ L) :
    Wset n L T ∪ Iset n T μ lam0 ∪ Oset n L T μ lam0 = range L ∧
    Disjoint (Wset n L T) (Iset n T μ lam0) ∧ Disjoint (Wset n L T) (Oset n L T μ lam0) ∧
    Disjoint (Iset n T μ lam0) (Oset n L T μ lam0) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsub : Wset n L T ∪ Iset n T μ lam0 ⊆ range L := by
      intro j hj
      simp only [mem_union, Wset, Iset, mem_filter, mem_range, mem_Ico] at hj ⊢
      omega
    rw [Oset, union_sdiff_of_subset hsub]
  · rw [disjoint_left]
    intro j hj hj'
    simp only [Wset, Iset, mem_filter] at hj hj'
    exact hj'.2 hj.2
  · rw [Oset]; exact disjoint_sdiff_self_right.mono_left subset_union_left
  · rw [Oset]; exact disjoint_sdiff_self_right.mono_left subset_union_right

/-- The class of an odd `u₀` is described by the oddness bit, `W_low` and `W_top`, when every
collar lies low or at the top. -/
theorem key_iff_parts {n L T μ q₀ u u₀ : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) (hodd : u₀ % 2 = 1)
    (hsplit : ∀ j, InW n T j → j < L - μ ∨ L - q₀ ≤ j) :
    key n L T u = key n L T u₀ ↔ (u % 2 = 1 ∧ (∀ j ∈ Wlow n L T (L - μ), bit u j = bit u₀ j) ∧
      (∀ j ∈ Wtop n L T q₀, bit u j = bit u₀ j)) := by
  classical
  constructor
  · intro h
    have hag := key_eq_iff.1 h
    refine ⟨odd_of_key hL hT hodd h, fun j hj => hag j (mem_filter.1 hj).1,
      fun j hj => hag j (mem_filter.1 hj).1⟩
  · rintro ⟨h0, hlow, htop⟩
    rw [key_eq_iff]
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [bit_zero_eq_mod, bit_zero_eq_mod, h0, hodd]
    · have hW := (mem_filter.1 hj).2
      rcases hsplit j hW with hlo | hhi
      · exact hlow j (mem_filter.2 ⟨hj, hjpos, hlo⟩)
      · exact htop j (mem_filter.2 ⟨hj, hhi⟩)

theorem dnorm_ge_of_mem {y a : ℝ} (h1 : a ≤ y) (h2 : y ≤ 1 - a) : a ≤ dnorm y := by
  rcases le_or_gt a 0 with ha | ha
  · exact ha.trans (dnorm_nonneg y)
  unfold dnorm
  set r := round y
  rcases le_or_gt r 0 with hr | hr
  · have : (r : ℝ) ≤ 0 := by exact_mod_cast hr
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith

/-- The difference `s(u) - s(n - u)` as a function. -/
def Dfun (n u : ℕ) : ℤ := (s u : ℤ) - s (n - u)

open Classical in
/-- **The estimate for one pattern** (proof of Theorem R, "One pattern"): for the class of a good
`u₀` (odd, `u₀ ≤ n`, in `𝒞`, `s(u₀) - s(n - u₀)` even), with `κ = ℓ' - 2j`, the weighted number of
`u ≤ n - 1` in the class with `s(u) = s(n - u)` is at least
`M_ϖ 2^{-ℓ'} C(ℓ', j) - (E_S + E_L + M_ϖ e^{-π²η²ℓ'})`. -/
theorem pattern_estimate {c₁ K₁ : ℝ} (hP1 : P1K c₁ K₁) (hK₁ : 0 ≤ K₁) (hc₁ : 0 ≤ c₁)
    {n T μ q₀ : ℕ} (hn3 : 3 ≤ n) (hT : 1 ≤ T) (hμ1 : 1 ≤ μ) (hq0 : q₀ ≤ μ)
    (hμT : μ + T ≤ n.size)
    (hsplit : ∀ j, InW n T j → j < n.size - μ ∨ n.size - q₀ ≤ j)
    {B : ℝ} (hB : 0 ≤ B)
    (hTr : ∀ y x : ℕ, y ≤ x → x ≤ 2 ^ n.size → ∀ (F : ℕ → ℂ) (M : ℝ),
      HasExp (2 ^ (n.size - μ)) F M →
        ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * F u - (psiJ y x : ℂ) * EV (n.size - μ) F‖ ≤ M * B)
    {u₀ : ℕ} (hu₀n : u₀ ≤ n) (hodd : u₀ % 2 = 1) (hC : InC n n.size T u₀)
    (heven : Even (Dfun n u₀))
    {η t : ℝ} (hη : 0 ≤ η) (hη1 : 2 * Real.pi * η ≤ 1) (ht : 0 < t) (K : ℕ)
    (hbig : (Wset n n.size T).card + 2 * μ ≤ (Iset n T μ (n.size - μ)).card) :
    ∃ j, j ≤ (Iset n T μ (n.size - μ)).card ∧
      ((Iset n T μ (n.size - μ)).card ≤ 2 * j + 2 * ((Wset n n.size T).card + 2 * μ)) ∧
      (2 * j ≤ (Iset n T μ (n.size - μ)).card + 2 * ((Wset n n.size T).card + 2 * μ)) ∧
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
        if Dfun n u = 0 then Λ u else 0 := by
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
  have hc₀even : Even c₀ := by
    have h := (hcls u₀ hu₀X rfl).2
    rw [h] at heven
    obtain ⟨m, hm⟩ := heven
    exact ⟨m - s u₀, by linarith⟩
  have hbigZ : ((W.card : ℕ) : ℤ) + 2 * μ ≤ ℓ := by exact_mod_cast hbig
  obtain ⟨j, hjdef⟩ : ∃ j : ℕ, κ = ℓ - 2 * j := by
    obtain ⟨m, hm⟩ := hc₀even
    refine ⟨((ℓ - κ) / 2).toNat, ?_⟩
    have hdiv : (ℓ - κ) % 2 = 0 := by rw [hκ, hm]; omega
    have hnn : 0 ≤ (ℓ - κ) / 2 := by
      have := (abs_le.1 hκabs).2; omega
    rw [Int.toNat_of_nonneg hnn]
    omega
  have hjℓ : j ≤ ℓ := by
    have := (abs_le.1 hκabs).1
    omega
  refine ⟨j, hjℓ, ?_, ?_, ?_⟩
  · have := (abs_le.1 hκabs).2; omega
  · have := (abs_le.1 hκabs).1; omega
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
  have hDS : ∀ u ∈ S, Even (Dfun n u) ∧ |Dfun n u| < 2 * 2 ^ L := by
    intro u hu
    obtain ⟨huX, -, hk⟩ := hmemS u hu
    obtain ⟨hun, hD⟩ := hcls u huX hk
    refine ⟨?_, ?_⟩
    · rw [hD]; obtain ⟨m, hm⟩ := hc₀even; exact ⟨m + s u, by rw [hm]; ring⟩
    · have h1 := s_le_of_lt_two_pow huX
      have h2 := s_le_of_lt_two_pow (lt_of_le_of_lt (Nat.sub_le n u) hnX)
      have h3 : (L : ℤ) < 2 * 2 ^ L := by
        have := Nat.lt_two_pow_self (n := L); push_cast; exact_mod_cast (by omega : L < 2 * 2 ^ L)
      rw [Dfun, abs_lt]; constructor <;> push_cast <;> omega
  have hDdec : ∀ u ∈ S, (Dfun n u : ℝ) = (κ : ℝ) + 2 * Y u + 2 * σ u := by
    intro u hu
    obtain ⟨huX, -, hk⟩ := hmemS u hu
    obtain ⟨-, hD⟩ := hcls u huX hk
    have h := D_decomp huX hcover hWI hWO hIO hD
    have hW' : ∑ j ∈ W, (bit u j : ℝ) = ∑ j ∈ W, (bit u₀ j : ℝ) := by
      refine sum_congr rfl fun j hj => ?_
      rw [key_eq_iff.1 hk j hj]
    rw [h, hW', hκ]
    push_cast
    ring
  have hMv0 : 0 ≤ Mv := by
    rw [hMv]; exact mul_nonneg (by positivity) (sum_nonneg fun τ _ => psiJ_nonneg _ _)
  have hψS0 : 0 ≤ ∑ u ∈ S, Λ u := sum_nonneg fun _ _ => vonMangoldt_nonneg
  have hψT0 : 0 ≤ ∑ τ ∈ Tset, psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) :=
    sum_nonneg fun _ _ => psiJ_nonneg _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply pattern_count'' (M := 2 ^ L) hℓL hjℓ S (fun u => Λ u) (Dfun n) hDS hMv0 hη hη1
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
    have hglue := small_glue hSS (fun u => Λ u) (fun _ => vonMangoldt_nonneg) (κ := (κ : ℝ))
      (m := (O.card : ℝ)) (Y := Y) (σ := σ) (D := Dfun n) hDdec hσb α hsfc hrest
    have hz : ee (α * (κ : ℝ)) * (((1 / 2 ^ (Wlow n L T lam0).card *
        Real.cos (Real.pi * (2 * α)) ^ ℓ *
        ∑ τ ∈ Tset, psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) : ℝ)) : ℂ) =
        (Mv : ℂ) * (ee (α * ((ℓ : ℝ) - 2 * j)) * (Real.cos (2 * Real.pi * α) : ℂ) ^ ℓ) := by
      rw [show (κ : ℝ) = (ℓ : ℝ) - 2 * j by rw [hjdef]; push_cast; ring,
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
    have hLF := large_freq_class hP1 hK₁ hc₁ hF (D := Dfun n) (c := c₀) (x := n - 1)
      (fun u hu hFu => (hcls u (by rw [mem_Icc] at hu; omega)
        (by by_contra h; exact hFu (if_neg h))).2) hη
      (dnorm_ge_of_mem (by linarith) (by linarith)) (by omega)
    have hsum : ∑ u ∈ S, (((fun u => Λ u) u : ℝ) : ℂ) * ee (α * Dfun n u) =
        ∑ u ∈ Icc 1 (n - 1), (Λ u : ℂ) *
          (if key n L T u = key n L T u₀ then (1 : ℂ) else 0) * ee (α * Dfun n u) := by
      rw [hS, sum_filter]
      refine sum_congr rfl fun u _ => ?_
      split_ifs <;> simp
    rw [hsum]
    exact hLF

/-- The digits of `u < 2^m` are independent and uniform: `Σ_{u < 2^m} Π_{j ∈ S} f_j(ε_j(u)) =
2^{m - |S|} Π_{j ∈ S} (f_j(0) + f_j(1))` for `S ⊆ [0, m)`. -/
theorem sum_prod_bits {R : Type*} [CommSemiring R] (f : ℕ → ℕ → R) :
    ∀ (m : ℕ) (S : Finset ℕ), S ⊆ range m →
      ∑ u ∈ range (2 ^ m), ∏ j ∈ S, f j (bit u j) = 2 ^ (m - S.card) * ∏ j ∈ S, (f j 0 + f j 1) := by
  intro m
  induction m with
  | zero =>
    intro S hS
    have : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro j hj; have := hS hj; simp at this
    subst this; simp
  | succ m ih =>
    intro S hS
    have hb_lo : ∀ w < 2 ^ m, ∀ j < m, bit (2 ^ m + w) j = bit w j := by
      intro w _ j hj
      rw [show 2 ^ m + w = w + 2 ^ m * 1 by ring, bit_add_mul_lt hj]
    have hb_top0 : ∀ w < 2 ^ m, bit w m = 0 := by
      intro w hw
      have := bit_add_mul_ge (r := w) (q := 0) hw (le_refl m)
      simpa [bit] using this
    have hb_top1 : ∀ w < 2 ^ m, bit (2 ^ m + w) m = 1 := by
      intro w hw
      rw [show 2 ^ m + w = w + 2 ^ m * 1 by ring, bit_add_mul_ge hw (le_refl m)]
      simp [bit]
    rw [show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by rw [pow_succ]; ring, sum_range_add, ← sum_add_distrib]
    by_cases hm : m ∈ S
    · set S' := S.erase m with hS'
      have hS'sub : S' ⊆ range m := by
        intro j hj
        rw [hS', mem_erase] at hj
        have := hS hj.2
        rw [mem_range] at this ⊢; omega
      have hcard : S'.card + 1 = S.card := card_erase_add_one hm
      have hterm : ∀ w ∈ range (2 ^ m), ∏ j ∈ S, f j (bit w j) + ∏ j ∈ S, f j (bit (2 ^ m + w) j) =
          (f m 0 + f m 1) * ∏ j ∈ S', f j (bit w j) := by
        intro w hw
        rw [mem_range] at hw
        rw [← mul_prod_erase S _ hm, ← mul_prod_erase S _ hm, ← hS', hb_top0 w hw, hb_top1 w hw]
        have : ∏ j ∈ S', f j (bit (2 ^ m + w) j) = ∏ j ∈ S', f j (bit w j) := by
          refine prod_congr rfl fun j hj => ?_
          have := hS'sub hj
          rw [mem_range] at this
          rw [hb_lo w hw j this]
        rw [this]; ring
      rw [sum_congr rfl hterm, ← mul_sum, ih S' hS'sub, ← mul_prod_erase S _ hm, ← hS']
      rw [show m + 1 - S.card = m - S'.card by omega]
      ring
    · have hSsub : S ⊆ range m := by
        intro j hj
        have := hS hj
        rw [mem_range] at this ⊢
        have : j ≠ m := fun h => hm (h ▸ hj)
        omega
      have hterm : ∀ w ∈ range (2 ^ m), ∏ j ∈ S, f j (bit w j) +
          ∏ j ∈ S, f j (bit (2 ^ m + w) j) = 2 * ∏ j ∈ S, f j (bit w j) := by
        intro w hw
        rw [mem_range] at hw
        have : ∏ j ∈ S, f j (bit (2 ^ m + w) j) = ∏ j ∈ S, f j (bit w j) := by
          refine prod_congr rfl fun j hj => ?_
          have := hSsub hj
          rw [mem_range] at this
          rw [hb_lo w hw j this]
        rw [this]; ring
      have hcard : S.card ≤ m := by
        have := card_le_card hSsub
        simpa using this
      rw [sum_congr rfl hterm, ← mul_sum, ih S hSsub, show m + 1 - S.card = (m - S.card) + 1 by
        omega, pow_succ]
      ring

open Classical in
/-- `#{u < 2^m : ε_j(u) = β_j for j ∈ S} = 2^{m - |S|}` for `S ⊆ [0, m)`, `β_j ≤ 1`. -/
theorem card_prescribed {m : ℕ} {S : Finset ℕ} (hS : S ⊆ range m) (β : ℕ → ℕ) (hβ : ∀ j, β j ≤ 1) :
    ((range (2 ^ m)).filter (fun u => ∀ j ∈ S, bit u j = β j)).card = 2 ^ (m - S.card) := by
  have h := sum_prod_bits (R := ℕ) (fun j b => if b = β j then 1 else 0) m S hS
  have h1 : ∏ j ∈ S, ((if 0 = β j then 1 else 0) + (if 1 = β j then 1 else 0) : ℕ) = 1 := by
    apply prod_eq_one; intro j _
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hβ j) with h | h <;> rw [h] <;> simp
  rw [h1, mul_one] at h
  rw [card_eq_sum_ones, sum_filter, ← h]
  refine sum_congr rfl fun u _ => ?_
  rw [prod_boole]

open Classical in
/-- **Summing over the patterns**: the classes are disjoint, so the sum over the patterns of the
class sums is at most the whole sum (for non-negative terms). -/
theorem sum_classes_le {n L T : ℕ} (V : Finset (ℕ → ℕ)) (f : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u) :
    ∑ v ∈ V, ∑ u ∈ (Icc 1 (n - 1)).filter (fun u => key n L T u = v), f u ≤
      ∑ u ∈ Icc 1 (n - 1), f u := by
  have hmaps : ∀ u ∈ (Icc 1 (n - 1)).filter (fun u => key n L T u ∈ V), key n L T u ∈ V :=
    fun u hu => (mem_filter.1 hu).2
  have h := sum_fiberwise_of_maps_to hmaps f
  have hfib : ∀ v ∈ V, ((Icc 1 (n - 1)).filter (fun u => key n L T u ∈ V)).filter
      (fun u => key n L T u = v) = (Icc 1 (n - 1)).filter (fun u => key n L T u = v) := by
    intro v hv
    rw [filter_filter]
    congr 1; ext u
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨h ▸ hv, h⟩
  rw [sum_congr rfl fun v hv => by rw [hfib v hv]] at h
  rw [h]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun u _ _ => hf u)

open Classical in
/-- **The model mass of a pattern** (proof of Theorem R, "Summing over the patterns"):
`Σ_{τ ∼ ϖ} ψ(J_τ) ≥ 2^{L - |W_top|} - 1 - 2^{q₀} E_J` with `E_J = 2E₀ + L log 2`. -/
theorem sum_psiJ_lower {c₃ c₄ C : ℝ} (hPNT : PNT2K c₃ c₄ C) (hC : 0 ≤ C) (hc₃ : 0 < c₃)
    (hc₄ : 0 ≤ c₄) {L q₀ : ℕ} (hq : q₀ ≤ L)
    (hkq : (2 : ℝ) ^ 1 ≤ Real.exp (c₃ * Real.sqrt (L * Real.log 2 / 2)))
    {Wt : Finset ℕ} (hWt : ∀ j ∈ Wt, L - q₀ ≤ j ∧ j < L) (β : ℕ → ℕ) (hβ : ∀ j, β j ≤ 1) :
    (2 : ℝ) ^ (L - Wt.card) - 1 - 2 ^ q₀ * (2 * (C * 2 ^ L *
        Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) + 7 * Real.sqrt (2 ^ L)) +
        L * Real.log 2) ≤
      ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ => ∀ j ∈ Wt, bit τ (j - (L - q₀)) = β j),
        psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) := by
  set B := 2 ^ (L - q₀) with hBdef
  set EJ := 2 * (C * 2 ^ L * Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) +
    7 * Real.sqrt (2 ^ L)) + L * Real.log 2 with hEJ
  set Tset := (range (2 ^ q₀)).filter (fun τ => ∀ j ∈ Wt, bit τ (j - (L - q₀)) = β j) with hTset
  have hBpos : 0 < B := by positivity
  have hEJ0 : 0 ≤ EJ := by positivity
  have hX : 2 ^ L = B * 2 ^ q₀ := by rw [hBdef, ← pow_add, Nat.sub_add_cancel hq]
  have hJX : ∀ τ ∈ range (2 ^ q₀), (τ + 1) * B - 1 ≤ 2 ^ L := by
    intro τ hτ
    rw [mem_range] at hτ
    have : (τ + 1) * B ≤ 2 ^ L := by rw [hX, mul_comm (τ + 1)]; exact Nat.mul_le_mul_left _ hτ
    omega
  have hJyx : ∀ τ, τ * B - 1 ≤ (τ + 1) * B - 1 := fun τ => by
    have : τ * B ≤ (τ + 1) * B := Nat.mul_le_mul_right _ (Nat.le_succ τ)
    omega
  -- `ψ(J_τ) ≥ |J_τ| - E_J`
  have hψ : ∀ τ ∈ Tset, (((τ + 1) * B - 1 : ℕ) : ℝ) - ((τ * B - 1 : ℕ) : ℝ) - EJ ≤
      psiJ (τ * B - 1) ((τ + 1) * B - 1) := by
    intro τ hτ
    have h := psiJ_interval hPNT hC hc₃ hc₄ hkq (hJyx τ) (hJX τ (mem_filter.1 hτ).1)
    rw [abs_le] at h
    linarith [h.1]
  -- `Σ_{τ ∼ β} |J_τ| ≥ 2^{L - |Wt|} - 1`
  have hcount : (2 : ℝ) ^ (L - Wt.card) - 1 ≤
      ∑ τ ∈ Tset, ((((τ + 1) * B - 1 : ℕ) : ℝ) - ((τ * B - 1 : ℕ) : ℝ)) := by
    have hsub : Wt ⊆ range L := fun j hj => mem_range.2 (hWt j hj).2
    have hcp := card_prescribed hsub β hβ
    -- count the `u ∈ [1, 2^L)` with the prescribed top digits through the intervals `J_τ`
    have hsplit := sum_split_J hq (fun u => if ∀ j ∈ Wt, bit u j = β j then (1 : ℕ) else 0)
    have hτsum : ∀ τ ∈ range (2 ^ q₀), ∑ u ∈ Ioc (τ * B - 1) ((τ + 1) * B - 1),
        (if ∀ j ∈ Wt, bit u j = β j then (1 : ℕ) else 0) =
        if τ ∈ Tset then (τ + 1) * B - 1 - (τ * B - 1) else 0 := by
      intro τ hτ
      have hiff : ∀ u ∈ Ioc (τ * B - 1) ((τ + 1) * B - 1),
          (∀ j ∈ Wt, bit u j = β j) ↔ τ ∈ Tset := by
        intro u hu
        have hdiv := mem_J_div hu
        rw [hTset, mem_filter]
        constructor
        · intro h
          refine ⟨hτ, fun j hj => ?_⟩
          rw [← bit_of_J hdiv (hWt j hj).1]; exact h j hj
        · rintro ⟨-, h⟩ j hj
          rw [bit_of_J hdiv (hWt j hj).1]; exact h j hj
      by_cases hT : τ ∈ Tset
      · rw [if_pos hT, sum_congr rfl fun u hu => if_pos ((hiff u hu).2 hT), sum_const,
          Nat.card_Ioc, smul_eq_mul, mul_one]
      · rw [if_neg hT]
        exact sum_eq_zero fun u hu => if_neg (fun h => hT ((hiff u hu).1 h))
    have hsplit2 : ∑ u ∈ Ioc 0 (2 ^ L - 1), (if ∀ j ∈ Wt, bit u j = β j then (1 : ℕ) else 0) =
        ∑ τ ∈ Tset, ((τ + 1) * B - 1 - (τ * B - 1)) := by
      rw [hsplit, sum_congr rfl hτsum, ← sum_filter]
      congr 1; ext τ; simp only [mem_filter, hTset, mem_range]; tauto
    -- the left side: all `u < 2^L` with the digits, minus possibly `u = 0`
    have hleft : 2 ^ (L - Wt.card) ≤ ∑ u ∈ Ioc 0 (2 ^ L - 1),
        (if ∀ j ∈ Wt, bit u j = β j then (1 : ℕ) else 0) + 1 := by
      rw [← hcp, card_eq_sum_ones, sum_filter]
      have hr : range (2 ^ L) = insert 0 (Ioc 0 (2 ^ L - 1)) := by
        ext u; simp only [mem_range, mem_insert, mem_Ioc]
        have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
        omega
      rw [hr, sum_insert (by simp)]
      split_ifs <;> omega
    have hsplitR : ((∑ τ ∈ Tset, ((τ + 1) * B - 1 - (τ * B - 1)) : ℕ) : ℝ) =
        ∑ τ ∈ Tset, ((((τ + 1) * B - 1 : ℕ) : ℝ) - ((τ * B - 1 : ℕ) : ℝ)) := by
      push_cast
      refine sum_congr rfl fun τ _ => ?_
      rw [Nat.cast_sub (hJyx τ)]
    rw [← hsplitR]
    have : (2 ^ (L - Wt.card) : ℕ) ≤ ∑ τ ∈ Tset, ((τ + 1) * B - 1 - (τ * B - 1)) + 1 := by
      rw [← hsplit2]; exact hleft
    have hR : ((2 ^ (L - Wt.card) : ℕ) : ℝ) ≤ ((∑ τ ∈ Tset, ((τ + 1) * B - 1 - (τ * B - 1)) : ℕ) : ℝ) + 1 := by
      exact_mod_cast this
    push_cast at hR ⊢
    linarith
  have hcardT : (Tset.card : ℝ) ≤ 2 ^ q₀ := by
    have := card_le_card (filter_subset (fun τ => ∀ j ∈ Wt, bit τ (j - (L - q₀)) = β j)
      (range (2 ^ q₀)))
    rw [card_range] at this
    exact_mod_cast this
  calc (2 : ℝ) ^ (L - Wt.card) - 1 - 2 ^ q₀ * EJ
      ≤ ∑ τ ∈ Tset, ((((τ + 1) * B - 1 : ℕ) : ℝ) - ((τ * B - 1 : ℕ) : ℝ)) - Tset.card * EJ := by
        have := mul_le_mul_of_nonneg_right hcardT hEJ0
        linarith
    _ = ∑ τ ∈ Tset, ((((τ + 1) * B - 1 : ℕ) : ℝ) - ((τ * B - 1 : ℕ) : ℝ) - EJ) := by
        simp only [sum_sub_distrib, sum_const, nsmul_eq_mul]
    _ ≤ ∑ τ ∈ Tset, psiJ (τ * B - 1) ((τ + 1) * B - 1) := sum_le_sum hψ

open Classical in
/-- `|W| = 1 + |W_low| + |W_top|`: every collar position is `0`, low, or at the top. -/
theorem card_W_split {n L T μ q₀ : ℕ} (hL1 : 1 ≤ L) (hT1 : 1 ≤ T) (hμL : μ < L) (hq : q₀ ≤ μ)
    (hsplit : ∀ j, InW n T j → j < L - μ ∨ L - q₀ ≤ j) :
    (Wset n L T).card = 1 + (Wlow n L T (L - μ)).card + (Wtop n L T q₀).card := by
  have h0 : 0 ∈ Wset n L T := zero_mem_Wset hL1 hT1
  have hone : ∀ j ∈ Wset n L T, 1 = (if j = 0 then 1 else 0) + (if 1 ≤ j ∧ j < L - μ then 1 else 0) +
      (if L - q₀ ≤ j then 1 else 0) := by
    intro j hj
    have hW := (mem_filter.1 hj).2
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [if_pos rfl, if_neg (by omega), if_neg (by omega)]
    · rw [if_neg (by omega)]
      rcases hsplit j hW with h | h
      · rw [if_pos ⟨hjpos, h⟩, if_neg (by omega)]
      · rw [if_neg (by omega), if_pos h]
  rw [card_eq_sum_ones, sum_congr rfl hone, sum_add_distrib, sum_add_distrib, Wlow, Wtop,
    card_filter, card_filter, sum_ite_eq' (Wset n L T) 0 (fun _ => (1 : ℕ)), if_pos h0]

open Classical in
/-- A class has `2^{L - |W|}` members below `2^L`. -/
theorem card_class (n L T u₀ : ℕ) :
    ((range (2 ^ L)).filter (fun u => key n L T u = key n L T u₀)).card = 2 ^ (L - (Wset n L T).card) := by
  have hsub : Wset n L T ⊆ range L := fun j hj => (mem_filter.1 hj).1
  rw [← card_prescribed hsub (bit u₀) (bit_le_one u₀)]
  congr 1
  exact filter_congr fun u _ => key_eq_iff

open Classical in
/-- **The good `u` are the union of their classes**: with `G` the odd `u ≤ n` in `𝒞` with
`s(u) - s(n - u)` even, `#G = #V · 2^{L - |W|}` for the set `V` of their patterns. -/
theorem card_good_eq {n T : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T) :
    ((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u) ∧ InC n n.size T u)).card =
      (((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u) ∧ InC n n.size T u)).image
        (key n n.size T)).card * 2 ^ (n.size - (Wset n n.size T).card) := by
  set L := n.size
  set G := (range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u) ∧ InC n L T u) with hG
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

/-- `Σ_{τ < 2^{q₀}} ψ(J_τ) ≤ 6 · 2^L`. -/
theorem sum_psiJ_all_le {L q₀ : ℕ} (hq : q₀ ≤ L) :
    ∑ τ ∈ range (2 ^ q₀), psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) ≤ 6 * 2 ^ L := by
  have h := sum_split_J hq (fun u => Λ u)
  simp only [psiJ] at h ⊢
  rw [← h]
  calc ∑ u ∈ Ioc 0 (2 ^ L - 1), Λ u ≤ 6 * ((2 ^ L - 1 : ℕ) : ℝ) := sum_vonMangoldt_le_six _
    _ ≤ 6 * 2 ^ L := by
        have : ((2 ^ L - 1 : ℕ) : ℝ) ≤ 2 ^ L := by
          have : 2 ^ L - 1 ≤ 2 ^ L := Nat.sub_le _ _
          exact_mod_cast this
        linarith

/-- **Aggregation over the patterns**: per-pattern lower bounds `M_v c - (E_v + E + M_v e)` with
`M_v ≥ 0`, `c ≥ 0`, `e ≥ 0` add up. -/
theorem aggregate {α : Type*} (V : Finset α) (cls Mv Ev : α → ℝ) {c E e : ℝ}
    (hLB : ∀ v ∈ V, Mv v * c - (Ev v + E + Mv v * e) ≤ cls v) :
    c * ∑ v ∈ V, Mv v - ∑ v ∈ V, Ev v - V.card * E - e * ∑ v ∈ V, Mv v ≤ ∑ v ∈ V, cls v := by
  have h := sum_le_sum hLB
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul,
    ← sum_mul] at h
  linarith

/-! ### The bound for one `n` -/

/-- The error `2^{q₀} E_{12}` of the small frequencies (at `|θ| = 2η`). -/
noncomputable def E12q (lam0 wl ℓ q₀ K : ℕ) (η B : ℝ) : ℝ :=
  2 ^ q₀ * ((((lam0 : ℕ) : ℝ) + 2) ^ wl *
      (∑ k ∈ range (2 * K), (2 * Real.pi * (2 * η) * (ℓ * ((lam0 : ℕ) + 2))) ^ k / k.factorial) * B +
    (((lam0 : ℕ) : ℝ) + 2) ^ wl *
      ((2 * Real.pi * (2 * η) * (ℓ * ((lam0 : ℕ) + 2))) ^ (2 * K) / (2 * K).factorial) * B)

/-- The moment error `(2π·2η/t)^{2K} cosh(t/2)^ℓ`. -/
noncomputable def E3q (ℓ K : ℕ) (η t : ℝ) : ℝ := (2 * Real.pi * (2 * η) / t) ^ (2 * K) *
  Real.cosh (t / 2) ^ ℓ

/-- The large-frequency error of one pattern. -/
noncomputable def ELq (L wc n : ℕ) (c₁ K₁ η : ℝ) : ℝ := ((L : ℝ) + 2) ^ wc *
  (K₁ * Real.log (n - 1 : ℕ) ^ 4 * ((n - 1 : ℕ) : ℝ) ^ (1 - 4 * c₁ * η ^ 2))

/-- `E_J = 2E₀ + L log 2`. -/
noncomputable def EJq (L : ℕ) (C c₄ : ℝ) : ℝ := 2 * (C * 2 ^ L *
  Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) + 7 * Real.sqrt (2 ^ L)) + L * Real.log 2

open Classical in
/-- **Theorem R for one `n`** (the bound before the asymptotics): with `G` the good `u`, `V` their
patterns, `ℓ = |I′|`, `s₀ = |W| + 2μ` and `c_m = (1 - 2s₀(s₀+1)/ℓ)/√(2ℓ+2) ≥ 0`, the weighted
number of `u ≤ n - 1` with `s(u) = s(n - u)` is at least
`c_m (2|G| - |V|(1 + 2^{q₀}E_J)) - (4πη·2μ·6X + |V|(L + E₁₂ + L log 2) + 4E₃|V|·6X) - |V|E_L
  - e^{-π²η²ℓ}|V|·6X`, `X = 2^L`. -/
theorem bound_fixed_n {c₁ K₁ c₃ c₄ C : ℝ} (hP1 : P1K c₁ K₁) (hK₁ : 0 ≤ K₁) (hc₁ : 0 ≤ c₁)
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
    (hbig : (Wset n n.size T).card + 2 * μ ≤ (Iset n T μ (n.size - μ)).card)
    (hcm : 0 ≤ (1 - 2 * (((Wset n n.size T).card + 2 * μ : ℕ) : ℝ) *
        (((Wset n n.size T).card + 2 * μ : ℕ) + 1) / (Iset n T μ (n.size - μ)).card) /
        Real.sqrt (2 * (Iset n T μ (n.size - μ)).card + 2)) :
    (1 - 2 * (((Wset n n.size T).card + 2 * μ : ℕ) : ℝ) *
        (((Wset n n.size T).card + 2 * μ : ℕ) + 1) / (Iset n T μ (n.size - μ)).card) /
        Real.sqrt (2 * (Iset n T μ (n.size - μ)).card + 2) *
      (2 * ((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u) ∧
          InC n n.size T u)).card -
        (((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u) ∧
          InC n n.size T u)).image (key n n.size T)).card * (1 + 2 ^ q₀ * EJq n.size C c₄)) -
      (4 * η + 2 / ((2 ^ n.size : ℕ) : ℝ)) * (4 * Real.pi * η * (2 * μ) * (6 * 2 ^ n.size) +
        (((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u) ∧
          InC n n.size T u)).image (key n n.size T)).card *
          (n.size + E12q (n.size - μ) (Wlow n n.size T (n.size - μ)).card
            (Iset n T μ (n.size - μ)).card q₀ K η B + n.size * Real.log 2) +
        4 * E3q (Iset n T μ (n.size - μ)).card K η t *
          ((((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u) ∧
            InC n n.size T u)).image (key n n.size T)).card * (6 * 2 ^ n.size))) -
      (((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u) ∧
          InC n n.size T u)).image (key n n.size T)).card *
        ELq n.size (Wset n n.size T).card n c₁ K₁ η -
      Real.exp (-(Real.pi ^ 2 * η ^ 2 * (Iset n T μ (n.size - μ)).card)) *
        ((((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u) ∧
          InC n n.size T u)).image (key n n.size T)).card * (6 * 2 ^ n.size)) ≤
      ∑ u ∈ Icc 1 (n - 1), if Dfun n u = 0 then Λ u else 0 := by
  set L := n.size with hLdef
  set lam0 := L - μ with hlam0
  set W := Wset n L T with hW
  set I := Iset n T μ lam0 with hI
  set ℓ := I.card with hℓ
  set G := (range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even (Dfun n u) ∧ InC n L T u) with hG
  set V := G.image (key n L T) with hV
  set s₀ : ℕ := W.card + 2 * μ with hs₀
  set cm : ℝ := (1 - 2 * (s₀ : ℝ) * ((s₀ : ℝ) + 1) / ℓ) / Real.sqrt (2 * ℓ + 2) with hcmdef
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
      ∑ u ∈ (Icc 1 (n - 1)).filter (fun u => key n L T u = v), if Dfun n u = 0 then Λ u else 0 := by
    intro v hv
    obtain ⟨u₀, hu₀, rfl⟩ := mem_image.1 hv
    rw [hG, mem_filter, mem_range] at hu₀
    obtain ⟨hu₀n, hodd, heven, hC⟩ := hu₀
    obtain ⟨j, hjℓ, h1, h2, hest⟩ := pattern_estimate hP1 hK₁ hc₁ hn3 hT hμ1 hq0 hμT hsplit hB hTr
      (by omega) hodd hC heven hη hη1 ht K hbig
    have hkey : ∀ i ∈ Wtop n L T q₀, key n L T u₀ i = bit u₀ i := fun i hi => by
      unfold key
      exact if_pos (hWtopW i hi)
    have hTs : (range (2 ^ q₀)).filter (fun τ => ∀ i ∈ Wtop n L T q₀,
        bit τ (i - (L - q₀)) = key n L T u₀ i) = (range (2 ^ q₀)).filter (fun τ =>
          ∀ i ∈ Wtop n L T q₀, bit τ (i - (L - q₀)) = bit u₀ i) :=
      filter_congr fun τ _ => forall₂_congr fun i hi => by rw [hkey i hi]
    rw [hTs]
    have hml := model_lower (ℓ := ℓ) (j := j) (s := s₀) hℓ1 hjℓ h2 h1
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
  have hcardG := card_good_eq (n := n) (T := T) (by omega) hT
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
    (fun u => if Dfun n u = 0 then Λ u else 0) (fun u => by split_ifs; exacts [vonMangoldt_nonneg, le_rfl])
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

open Classical in
/-- **The choice of `μ`** (Section `sec:fr-param`): if `n` has at most `r₀` runs below `L` and
`μ₀ ≥ T`, some `μ = 8^t μ₀` with `t < r₀` has no run start `k ≥ 1` in the window
`L - μ < k + T`, `4k < 4L - μ`. -/
theorem choose_mu {n L T r₀ μ₀ : ℕ} (hr : ((range L).filter (fun k => IsRunStart n k)).card ≤ r₀)
    (hL : 1 ≤ L) (hμ₀ : T ≤ μ₀) :
    ∃ t < r₀, ∀ k, IsRunStart n k → 1 ≤ k →
      ¬ (L - 8 ^ t * μ₀ < k + T ∧ 4 * k < 4 * L - 8 ^ t * μ₀) := by
  set A := (range L).filter (fun k => IsRunStart n k ∧ 1 ≤ k) with hA
  have hA0 : 0 ∈ (range L).filter (fun k => IsRunStart n k) :=
    mem_filter.2 ⟨mem_range.2 hL, Or.inl rfl⟩
  have hAsub : A ⊆ ((range L).filter (fun k => IsRunStart n k)).erase 0 := by
    intro k hk
    rw [hA, mem_filter] at hk
    rw [mem_erase, mem_filter]
    exact ⟨by omega, hk.1, hk.2.1⟩
  have hAcard : A.card < r₀ := by
    have h1 := card_le_card hAsub
    rw [card_erase_of_mem hA0] at h1
    have : 1 ≤ ((range L).filter (fun k => IsRunStart n k)).card := card_pos.2 ⟨0, hA0⟩
    omega
  obtain ⟨t, ht, hmiss⟩ := exists_missed hAcard
    (fun t => {k | L - 8 ^ t * μ₀ < k + T ∧ 4 * k < 4 * L - 8 ^ t * μ₀}) (by
      intro t t' ht ht' hne
      rw [Set.disjoint_left]
      rintro k ⟨h1, h2⟩ ⟨h1', h2'⟩
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · -- `μ_{t'} ≥ 8 μ_t`
        have h8 : 8 * (8 ^ t * μ₀) ≤ 8 ^ t' * μ₀ := by
          rw [← mul_assoc, ← pow_succ']
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hlt)
        have hT8 : T ≤ 8 ^ t * μ₀ := hμ₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
        omega
      · have h8 : 8 * (8 ^ t' * μ₀) ≤ 8 ^ t * μ₀ := by
          rw [← mul_assoc, ← pow_succ']
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hlt)
        have hT8 : T ≤ 8 ^ t' * μ₀ := hμ₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
        omega)
  refine ⟨t, ht, fun k hk hk1 hwin => ?_⟩
  have hkL : k < L := by omega
  exact hmiss k (mem_filter.2 ⟨mem_range.2 hkL, hk, hk1⟩) hwin

/-- **From `Λ` to the primes**: the weighted count with `Λ` is at most the sum of `log p` over the
primes `p < n` with `s(p) = s(n - p)`, plus the contribution of the prime powers. -/
theorem primes_from_Lambda (n : ℕ) :
    ∑ u ∈ Icc 1 (n - 1), (if Dfun n u = 0 then Λ u else 0) ≤
      ∑ p ∈ (range n).filter (fun p => p.Prime ∧ s p = s (n - p)), Real.log p +
        ∑ u ∈ (Icc 1 (n - 1)).filter (fun u => ¬ u.Prime), Λ u := by
  classical
  rw [← sum_filter_add_sum_filter_not (Icc 1 (n - 1)) (fun u => u.Prime)]
  apply add_le_add
  · have hsub : ((Icc 1 (n - 1)).filter (fun u => u.Prime)).filter (fun u => Dfun n u = 0) ⊆
        (range n).filter (fun p => p.Prime ∧ s p = s (n - p)) := by
      intro u hu
      rw [mem_filter, mem_filter, mem_Icc] at hu
      obtain ⟨⟨⟨h1, h2⟩, hp⟩, hD⟩ := hu
      rw [mem_filter, mem_range]
      refine ⟨by omega, hp, ?_⟩
      unfold Dfun at hD; omega
    calc ∑ u ∈ (Icc 1 (n - 1)).filter (fun u => u.Prime), (if Dfun n u = 0 then Λ u else 0)
        = ∑ u ∈ ((Icc 1 (n - 1)).filter (fun u => u.Prime)).filter (fun u => Dfun n u = 0),
            Real.log u := by
          rw [← sum_filter]
          refine sum_congr rfl fun u hu => ?_
          rw [mem_filter, mem_filter] at hu
          exact vonMangoldt_apply_prime hu.1.2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => Real.log_natCast_nonneg u)
  · exact sum_le_sum fun u _ => by split_ifs; exacts [le_rfl, vonMangoldt_nonneg]

open Classical in
/-- At most `2^{|W|}` patterns. -/
theorem card_keys_le (n L T : ℕ) (G : Finset ℕ) :
    (G.image (key n L T)).card ≤ 2 ^ (Wset n L T).card := by
  have hsub : G.image (key n L T) ⊆ (Wset n L T).powerset.image
      (fun A : Finset ℕ => fun j => if j ∈ A then 1 else 0) := by
    intro v hv
    obtain ⟨u, -, rfl⟩ := mem_image.1 hv
    rw [mem_image]
    refine ⟨(Wset n L T).filter (fun j => bit u j = 1), mem_powerset.2 (filter_subset _ _), ?_⟩
    funext j
    simp only [key, mem_filter]
    by_cases hj : j ∈ Wset n L T
    · rw [if_pos hj]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (bit_le_one u j) with h | h
      · rw [if_neg (by rintro ⟨-, h'⟩; omega), h]
      · rw [if_pos ⟨hj, h⟩, h]
    · rw [if_neg hj, if_neg (fun h => hj h.1)]
  calc (G.image (key n L T)).card ≤ ((Wset n L T).powerset.image
        (fun A : Finset ℕ => fun j => if j ∈ A then 1 else 0)).card := card_le_card hsub
    _ ≤ (Wset n L T).powerset.card := card_image_le
    _ = 2 ^ (Wset n L T).card := card_powerset _

open Classical in
/-- `|I′| ≥ (λ₀ - μ) - |W|` (for `λ₀ ≤ L`). -/
theorem card_Iset_ge {n L T μ lam0 : ℕ} (hlam : lam0 ≤ L) :
    lam0 - μ ≤ (Iset n T μ lam0).card + (Wset n L T).card := by
  have h := card_filter_add_card_filter_not (s := Ico μ lam0) (fun j => ¬ InW n T j)
  rw [Nat.card_Ico] at h
  have hsub : (Ico μ lam0).filter (fun j => ¬ ¬ InW n T j) ⊆ Wset n L T := by
    intro j hj
    simp only [mem_filter, mem_Ico, not_not] at hj
    simp only [Wset, mem_filter, mem_range]
    exact ⟨by omega, hj.2⟩
  have := card_le_card hsub
  simp only [Iset]
  omega

end DigitSums

#print axioms DigitSums.class_facts
#print axioms DigitSums.odd_of_key
#print axioms DigitSums.pattern_estimate
#print axioms DigitSums.sum_psiJ_lower
#print axioms DigitSums.sum_classes_le
#print axioms DigitSums.card_prescribed
#print axioms DigitSums.card_W_split
#print axioms DigitSums.card_good_eq
#print axioms DigitSums.bound_fixed_n
#print axioms DigitSums.choose_mu
#print axioms DigitSums.primes_from_Lambda
#print axioms DigitSums.card_keys_le
#print axioms DigitSums.card_Iset_ge
