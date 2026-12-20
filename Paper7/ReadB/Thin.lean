/-
  ReadB/Thin.lean — paper §3 (sec:private), lem:thin: private terms on a dense set.
  The random thinning is formalised as an exact weighted average over kept sets
  (weights p^|K| (1-p)^|T\K|), via `Finset.prod_add`.
-/
import ReadB.Spec

open Finset

namespace ReadB

section Weights

variable {α : Type*} [DecidableEq α]

theorem ite_card_eq_one_eq_sum {S X : Finset α} (hX : X ⊆ S) :
    (if X.card = 1 then (1 : ℝ) else 0) = ∑ u ∈ S, if X = {u} then 1 else 0 := by
  by_cases h : X.card = 1
  · obtain ⟨a, rfl⟩ := card_eq_one.1 h
    rw [if_pos h]
    have ha : a ∈ S := hX (mem_singleton_self a)
    simp [Finset.singleton_inj, ha]
  · rw [if_neg h]; symm
    apply sum_eq_zero
    intro u _
    rw [if_neg]
    rintro rfl
    simp at h

/-- The weight of keeping exactly `K ⊆ T` when each element is kept with probability `p`. -/
noncomputable def keepWt (T K : Finset α) (p : ℝ) : ℝ := p ^ K.card * (1 - p) ^ (T \ K).card

theorem sum_keepWt (T : Finset α) (p : ℝ) : ∑ K ∈ T.powerset, keepWt T K p = 1 := by
  have h := prod_add (fun _ : α => p) (fun _ => 1 - p) T
  simp only [prod_const] at h
  unfold keepWt
  rw [← h]
  simp

theorem keepWt_pos (T K : Finset α) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : 0 < keepWt T K p := by
  unfold keepWt
  have : 0 < 1 - p := by linarith
  positivity

theorem sum_keepWt_singleton (T S : Finset α) (hS : S ⊆ T) {u : α} (hu : u ∈ S) (p : ℝ) :
    ∑ K ∈ T.powerset, keepWt T K p * (if K ∩ S = {u} then 1 else 0)
      = p * (1 - p) ^ (S.card - 1) := by
  classical
  let f : α → ℝ := fun t => if t ∈ S ∧ t ≠ u then 0 else p
  let g : α → ℝ := fun t => if t = u then 0 else 1 - p
  have hterm : ∀ K ∈ T.powerset, keepWt T K p * (if K ∩ S = {u} then 1 else 0)
      = (∏ t ∈ K, f t) * ∏ t ∈ T \ K, g t := by
    intro K _
    unfold keepWt
    by_cases hKS : K ∩ S = {u}
    · rw [if_pos hKS, mul_one]
      have hf : ∏ t ∈ K, f t = p ^ K.card := by
        rw [← prod_const]
        apply prod_congr rfl
        intro t ht
        have : ¬ (t ∈ S ∧ t ≠ u) := by
          rintro ⟨h1, h2⟩
          have : t ∈ K ∩ S := mem_inter.2 ⟨ht, h1⟩
          rw [hKS] at this
          exact h2 (mem_singleton.1 this)
        simp [f, this]
      have hg : ∏ t ∈ T \ K, g t = (1 - p) ^ (T \ K).card := by
        rw [← prod_const]
        apply prod_congr rfl
        intro t ht
        have : t ≠ u := by
          rintro rfl
          have : t ∈ K ∩ S := by rw [hKS]; exact mem_singleton_self _
          exact (mem_sdiff.1 ht).2 (mem_inter.1 this).1
        simp [g, this]
      rw [hf, hg]
    · rw [if_neg hKS, mul_zero]; symm
      by_cases huK : u ∈ K
      · have : ∃ t ∈ K, t ∈ S ∧ t ≠ u := by
          by_contra hne
          push Not at hne
          apply hKS
          ext t
          simp only [mem_inter, mem_singleton]
          constructor
          · rintro ⟨h1, h2⟩; exact hne t h1 h2
          · rintro rfl; exact ⟨huK, hu⟩
        obtain ⟨t, htK, htS, htu⟩ := this
        apply mul_eq_zero_of_left
        apply prod_eq_zero htK
        simp [f, htS, htu]
      · apply mul_eq_zero_of_right
        apply prod_eq_zero (i := u) (mem_sdiff.2 ⟨hS hu, huK⟩)
        simp [g]
  rw [sum_congr rfl hterm, ← prod_add]
  have hfg : ∀ t ∈ T, f t + g t = if t = u then p else if t ∈ S then 1 - p else 1 := by
    intro t _
    by_cases h1 : t = u
    · subst h1; simp [f, g]
    · by_cases h2 : t ∈ S <;> simp [f, g, h1, h2]
  rw [prod_congr rfl hfg, ← prod_sdiff hS]
  have hout : ∏ t ∈ T \ S, (if t = u then p else if t ∈ S then 1 - p else 1) = 1 := by
    apply prod_eq_one
    intro t ht
    have h2 : t ∉ S := (mem_sdiff.1 ht).2
    have h1 : t ≠ u := fun h => h2 (h ▸ hu)
    simp [h1, h2]
  rw [hout, one_mul, ← mul_prod_erase S _ hu, if_pos rfl]
  congr 1
  rw [← card_erase_of_mem hu, ← prod_const]
  apply prod_congr rfl
  intro t ht
  have h1 : t ≠ u := ne_of_mem_erase ht
  simp [h1, mem_of_mem_erase ht]

/-- Weighted probability that exactly one element of `S` is kept: `|S| p (1-p)^{|S|-1}`. -/
theorem sum_keepWt_exactly_one (T S : Finset α) (hS : S ⊆ T) (p : ℝ) :
    ∑ K ∈ T.powerset, keepWt T K p * (if (K ∩ S).card = 1 then 1 else 0)
      = S.card * (p * (1 - p) ^ (S.card - 1)) := by
  calc _ = ∑ K ∈ T.powerset, ∑ u ∈ S, keepWt T K p * (if K ∩ S = {u} then 1 else 0) := by
        apply sum_congr rfl
        intro K _
        rw [ite_card_eq_one_eq_sum inter_subset_right, mul_sum]
    _ = ∑ u ∈ S, ∑ K ∈ T.powerset, keepWt T K p * (if K ∩ S = {u} then 1 else 0) := sum_comm
    _ = ∑ _u ∈ S, p * (1 - p) ^ (S.card - 1) :=
        sum_congr rfl fun u hu => sum_keepWt_singleton T S hS hu p
    _ = _ := by simp

end Weights

/-- `(1 - 1/(2B))^{N-1} N/(2B) ≥ 1/8` for `B ≤ N < 2B`. -/
theorem one_eighth_le {N B : ℕ} (hB : 1 ≤ B) (h1 : B ≤ N) (h2 : N < 2 * B) :
    (1 : ℝ) / 8 ≤ N * ((1 / (2 * B : ℝ)) * (1 - 1 / (2 * B : ℝ)) ^ (N - 1)) := by
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB
  set p : ℝ := 1 / (2 * B : ℝ) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 / 2 := by
    rw [hp, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  -- N p ≥ 1/2
  have hNp : (1 : ℝ) / 2 ≤ N * p := by
    rw [hp, mul_one_div, le_div_iff₀ (by positivity)]
    have : (B : ℝ) ≤ N := by exact_mod_cast h1
    linarith
  -- (1-p)^{N-1} ≥ (1-p)^{2B-1} ≥ e^{-1}
  set m : ℕ := 2 * B - 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hmr : (m : ℝ) = 2 * B - 1 := by
    rw [hm, Nat.cast_sub (by omega)]; push_cast; ring
  have hmono : (1 - p) ^ m ≤ (1 - p) ^ (N - 1) :=
    pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
  have hbase : 1 - p = m / (m + 1) := by
    rw [hmr, hp]; field_simp; ring
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hexp : Real.exp (-1) ≤ (1 - p) ^ m := by
    -- (1 + 1/m)^m ≤ e
    have h := Real.add_one_le_exp (1 / (m : ℝ))
    have hpow : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
      calc (1 + 1 / (m : ℝ)) ^ m = (1 / (m : ℝ) + 1) ^ m := by ring
        _ ≤ Real.exp (1 / (m : ℝ)) ^ m := pow_le_pow_left₀ (by positivity) h m
        _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; field_simp
    have hinv : (1 - p) ^ m = ((1 + 1 / (m : ℝ)) ^ m)⁻¹ := by
      rw [hbase, ← inv_pow]; congr 1; field_simp
    rw [hinv, Real.exp_neg]
    exact inv_anti₀ (by positivity) hpow
  have he : (1 : ℝ) / 4 ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    have := Real.exp_one_lt_d9
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    linarith
  have hq : (1 : ℝ) / 4 ≤ (1 - p) ^ (N - 1) := he.trans (hexp.trans hmono)
  calc (1 : ℝ) / 8 = 1 / 2 * (1 / 4) := by norm_num
    _ ≤ (N * p) * (1 - p) ^ (N - 1) := mul_le_mul hNp hq (by norm_num) (by positivity)
    _ = _ := by ring

/-! ### lem:thin -/

/-- Satisfied terms of `F` at `x`. -/
noncomputable def satTerms {n : ℕ} (F : DNF n) (x : Word n) : Finset (Term n) := by
  classical exact F.filter fun t => t.Sat x

/-- A satisfied term is determined by its tested set, so at most `2^n` terms are satisfied. -/
theorem card_satTerms_le {n : ℕ} (F : DNF n) (x : Word n) : (satTerms F x).card ≤ 2 ^ n := by
  classical
  have hinj : Set.InjOn Term.tested (satTerms F x : Set (Term n)) := by
    intro t ht t' ht' heq
    simp only [satTerms, coe_filter, Set.mem_setOf_eq] at ht ht'
    have key : ∀ s : Term n, s.Sat x → ∀ l : Lit n, l ∈ s ↔ l.var ∈ s.tested ∧ x l.var = l.val := by
      intro s hs l
      constructor
      · intro hl; exact ⟨mem_image_of_mem _ hl, hs l hl⟩
      · rintro ⟨hv, hx⟩
        obtain ⟨l', hl', hv'⟩ := mem_image.1 hv
        have : l' = l := by
          cases l; cases l'
          simp only at hv'
          subst hv'
          have := hs _ hl'
          simp only [Lit.holds] at this hx
          rw [← this, ← hx]
        rwa [← this]
    ext l
    rw [key t ht.2, key t' ht'.2, heq]
  calc (satTerms F x).card = ((satTerms F x).image Term.tested).card :=
        (card_image_of_injOn hinj).symm
    _ ≤ (univ : Finset (Finset (Fin n))).card := card_le_univ _
    _ = 2 ^ n := by simp

/-- **lem:thin.** There are `E ⊆ ∩F` with `|E| ≥ (8(n+1))^{-k} |∩F|` and maps
`t_j : E → F_j` with `x ⊨ t_j(x)`, private on `E`. -/
theorem thin {n k : ℕ} (F : Fin k → DNF n) :
    ∃ (E : Finset (Word n)) (t : Fin k → Word n → Term n),
      E ⊆ inter F ∧ ((8 * (n + 1) : ℝ) ^ k)⁻¹ * (inter F).card ≤ E.card ∧
      (∀ x ∈ E, ∀ j, t j x ∈ F j ∧ (t j x).Sat x) ∧
      (∀ x ∈ E, ∀ y ∈ E, ∀ j, (t j x).Sat y → t j y = t j x) := by
  classical
  -- Step 1: dyadic classes
  let cls : Word n → (Fin k → Fin (n + 1)) := fun x j =>
    ⟨min (Nat.log 2 (satTerms (F j) x).card) n, by omega⟩
  obtain ⟨b, -, hb⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := inter F) (t := (univ : Finset (Fin k → Fin (n + 1)))) (f := cls)
    (b := (((n + 1 : ℝ)) ^ k)⁻¹ * (inter F).card) (fun _ _ => mem_univ _) univ_nonempty (by
      rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul])
  set F' := (inter F).filter fun x => cls x = b with hF'
  -- For x ∈ F', B_j ≤ N_j(x) < 2 B_j with B_j = 2^{b_j}
  have hdy : ∀ x ∈ F', ∀ j, 2 ^ (b j : ℕ) ≤ (satTerms (F j) x).card ∧
      (satTerms (F j) x).card < 2 * 2 ^ (b j : ℕ) := by
    intro x hx j
    simp only [hF', mem_filter] at hx
    obtain ⟨hxF, hcls⟩ := hx
    have hpos : (satTerms (F j) x).card ≠ 0 := by
      simp only [inter, mem_filter, mem_univ, true_and] at hxF
      obtain ⟨t, ht, hs⟩ := hxF j
      exact card_ne_zero.2 ⟨t, by simp [satTerms, ht, hs]⟩
    have hle : Nat.log 2 (satTerms (F j) x).card ≤ n := by
      have := Nat.log_mono_right (b := 2) (card_satTerms_le (F j) x)
      rwa [Nat.log_pow (by norm_num)] at this
    have hbj : (b j : ℕ) = Nat.log 2 (satTerms (F j) x).card := by
      rw [← hcls]; simp [cls, hle]
    rw [hbj]
    exact ⟨Nat.pow_log_le_self 2 hpos, by
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (satTerms (F j) x).card
      rw [pow_succ] at this; linarith⟩
  -- Step 2: weighted average over kept sets
  let p : Fin k → ℝ := fun j => 1 / (2 * 2 ^ (b j : ℕ) : ℝ)
  have hp0 : ∀ j, 0 < p j := fun j => by positivity
  have hp1 : ∀ j, p j < 1 := fun j => by
    simp only [p]
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ (b j : ℕ) := one_le_pow₀ (by norm_num)
    linarith
  let 𝒦 := Fintype.piFinset fun j => (F j).powerset
  let W : (Fin k → Finset (Term n)) → ℝ := fun K => ∏ j, keepWt (F j) (K j) (p j)
  let good : (Fin k → Finset (Term n)) → Word n → Prop := fun K x =>
    ∀ j, ((K j) ∩ satTerms (F j) x).card = 1
  let cnt : (Fin k → Finset (Term n)) → ℝ := fun K => ((F'.filter (good K)).card : ℝ)
  have hWsum : ∑ K ∈ 𝒦, W K = 1 := by
    simp only [𝒦, W]
    rw [← prod_univ_sum (t := fun j => (F j).powerset) (f := fun j K => keepWt (F j) K (p j))]
    exact prod_eq_one fun j _ => sum_keepWt _ _
  have havg : ((8 : ℝ) ^ k)⁻¹ * F'.card ≤ ∑ K ∈ 𝒦, W K * cnt K := by
    have hswap : ∑ K ∈ 𝒦, W K * cnt K
        = ∑ x ∈ F', ∏ j, ∑ K ∈ (F j).powerset,
            keepWt (F j) K (p j) * (if (K ∩ satTerms (F j) x).card = 1 then 1 else 0) := by
      have hc : ∀ K, cnt K = ∑ x ∈ F', if good K x then (1 : ℝ) else 0 := fun K => by
        simp only [cnt]; rw [natCast_card_filter]
      simp only [hc, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [prod_univ_sum]
      apply sum_congr rfl
      intro K _
      simp only [W, good]
      by_cases hg : ∀ j, ((K j) ∩ satTerms (F j) x).card = 1
      · rw [if_pos hg, mul_one]
        apply prod_congr rfl
        intro j _
        rw [if_pos (hg j), mul_one]
      · rw [if_neg hg, mul_zero]
        push Not at hg
        obtain ⟨j, hj⟩ := hg
        symm
        apply prod_eq_zero (mem_univ j)
        rw [if_neg hj, mul_zero]
    rw [hswap]
    have hx1 : ∀ x ∈ F', ((8 : ℝ) ^ k)⁻¹ ≤ ∏ j, ∑ K ∈ (F j).powerset,
        keepWt (F j) K (p j) * (if (K ∩ satTerms (F j) x).card = 1 then 1 else 0) := by
      intro x hx
      have hsub : ∀ j, satTerms (F j) x ⊆ F j := fun j => filter_subset _ _
      rw [prod_congr rfl fun j _ => sum_keepWt_exactly_one (F j) (satTerms (F j) x) (hsub j) (p j)]
      have hfac : ∀ j ∈ (univ : Finset (Fin k)), (1 : ℝ) / 8 ≤
          (satTerms (F j) x).card * (p j * (1 - p j) ^ ((satTerms (F j) x).card - 1)) := by
        intro j _
        obtain ⟨h1, h2⟩ := hdy x hx j
        have := one_eighth_le (B := 2 ^ (b j : ℕ)) Nat.one_le_two_pow h1 h2
        simpa [p] using this
      calc ((8 : ℝ) ^ k)⁻¹ = ∏ _j : Fin k, (1 : ℝ) / 8 := by simp [prod_const]
        _ ≤ _ := by
          apply prod_le_prod₀
          · intro j _; norm_num
          · exact hfac
    calc ((8 : ℝ) ^ k)⁻¹ * F'.card = ∑ _x ∈ F', ((8 : ℝ) ^ k)⁻¹ := by simp [mul_comm]
      _ ≤ _ := sum_le_sum hx1
  -- some K achieves the average
  obtain ⟨K, hK𝒦, hKcnt⟩ : ∃ K ∈ 𝒦, ((8 : ℝ) ^ k)⁻¹ * F'.card ≤ cnt K := by
    by_contra hcon
    push Not at hcon
    have hW0 : ∀ K ∈ 𝒦, 0 < W K := fun K _ =>
      prod_pos fun j _ => keepWt_pos _ _ (hp0 j) (hp1 j)
    have hne : 𝒦.Nonempty := ⟨fun _ => ∅, by simp [𝒦]⟩
    have : ∑ K ∈ 𝒦, W K * cnt K < ∑ K ∈ 𝒦, W K * (((8 : ℝ) ^ k)⁻¹ * F'.card) :=
      sum_lt_sum_of_nonempty hne fun K hK => mul_lt_mul_of_pos_left (hcon K hK) (hW0 K hK)
    rw [← sum_mul, hWsum, one_mul] at this
    linarith
  -- Step 3: E and the private maps
  set E := F'.filter (good K) with hE
  have hKsub : ∀ j, K j ⊆ F j := fun j => mem_powerset.1 (Fintype.mem_piFinset.1 hK𝒦 j)
  let t : Fin k → Word n → Term n := fun j x =>
    if h : ((K j) ∩ satTerms (F j) x).card = 1 then (card_eq_one.1 h).choose else ∅
  have ht : ∀ x ∈ E, ∀ j, (K j) ∩ satTerms (F j) x = {t j x} := by
    intro x hx j
    have hg : ((K j) ∩ satTerms (F j) x).card = 1 := (mem_filter.1 hx).2 j
    simp only [t, dif_pos hg]
    exact (card_eq_one.1 hg).choose_spec
  refine ⟨E, t, fun x hx => (mem_filter.1 (mem_filter.1 hx).1).1, ?_, ?_, ?_⟩
  · -- density
    have h1 : ((n + 1 : ℝ) ^ k)⁻¹ * (inter F).card ≤ F'.card := hb
    calc ((8 * (n + 1) : ℝ) ^ k)⁻¹ * (inter F).card
        = ((8 : ℝ) ^ k)⁻¹ * (((n + 1 : ℝ) ^ k)⁻¹ * (inter F).card) := by
          rw [mul_pow, mul_inv]; ring
      _ ≤ ((8 : ℝ) ^ k)⁻¹ * F'.card := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ E.card := hKcnt
  · intro x hx j
    have hmem : t j x ∈ (K j) ∩ satTerms (F j) x := by rw [ht x hx j]; exact mem_singleton_self _
    obtain ⟨h1, h2⟩ := mem_inter.1 hmem
    exact ⟨hKsub j h1, (mem_filter.1 h2).2⟩
  · intro x hx y hy j hsat
    have hmem : t j x ∈ (K j) ∩ satTerms (F j) x := by rw [ht x hx j]; exact mem_singleton_self _
    have h1 := (mem_inter.1 hmem).1
    have : t j x ∈ (K j) ∩ satTerms (F j) y :=
      mem_inter.2 ⟨h1, mem_filter.2 ⟨hKsub j h1, hsat⟩⟩
    rw [ht y hy j] at this
    exact (mem_singleton.1 this).symm

end ReadB
