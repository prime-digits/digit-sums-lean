import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.ProgressionSplit
import DigitSums.H1.PrimesInRange
import DigitSums.H1.Spec

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace LowerBlockAux

/-- The progression sum over `n ∈ [⌈N⌉, ⌊2N⌋]`, `lo ≤ n ≤ hi`, `n ≡ c (mod m)`. -/
def T (f : ℕ → ℂ) (N ξ lo hi : ℝ) (c m : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
    if lo ≤ n ∧ (n : ℝ) ≤ hi ∧ n ≡ c [MOD m] then f n * Spec.e (ξ * n) else 0

lemma norm_e (y : ℝ) : ‖Spec.e y‖ = 1 := by
  unfold Spec.e
  rw [show (2 * Real.pi * Complex.I * (y : ℂ)) = ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Splitting a class mod `q` into classes mod `p q`. -/
lemma split (f : ℕ → ℂ) (N ξ lo hi : ℝ) (p q a : ℕ) (hp : 0 < p) (hq : 0 < q) :
    T f N ξ lo hi a q =
      ∑ c ∈ (Finset.range (p * q)).filter (fun c => c ≡ a [MOD q]), T f N ξ lo hi c (p * q) := by
  unfold T
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  have hpq : 0 < p * q := Nat.mul_pos hp hq
  by_cases h : n ≡ a [MOD q]
  · have hmem : n % (p * q) ∈ (Finset.range (p * q)).filter (fun c => c ≡ a [MOD q]) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ hpq, ?_⟩
      have : n % (p * q) ≡ n [MOD q] :=
        Nat.ModEq.of_mul_left p (Nat.mod_modEq n (p * q))
      exact this.trans h
    rw [Finset.sum_eq_single_of_mem _ hmem]
    · have h1 : n ≡ n % (p * q) [MOD p * q] := (Nat.mod_modEq n (p * q)).symm
      simp only [h, h1, and_true]
    · intro c hc hne
      simp only [Finset.mem_filter, Finset.mem_range] at hc
      have : ¬ n ≡ c [MOD p * q] := by
        intro hnc
        apply hne
        have := hnc.symm
        unfold Nat.ModEq at this
        rw [Nat.mod_eq_of_lt hc.1] at this
        exact this
      simp [this]
  · have hl : ∀ c ∈ (Finset.range (p * q)).filter (fun c => c ≡ a [MOD q]),
        (if lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ hi ∧ n ≡ c [MOD p * q] then f n * Spec.e (ξ * n) else 0)
          = 0 := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_range] at hc
      have : ¬ n ≡ c [MOD p * q] := by
        intro hnc
        exact h ((Nat.ModEq.of_mul_left p hnc).trans hc.2)
      simp [this]
    rw [Finset.sum_eq_zero hl]
    simp [h]

/-- At most `p` classes mod `p q` lie above a class mod `q`. -/
lemma card_lift_le (p q a : ℕ) (hq : 0 < q) :
    ((Finset.range (p * q)).filter (fun c => c ≡ a [MOD q])).card ≤ p := by
  have := Finset.card_le_card_of_injOn (fun c => c / q)
    (t := Finset.range p) (s := (Finset.range (p * q)).filter (fun c => c ≡ a [MOD q]))
    (by
      intro c hc
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hc
      simp only [Finset.coe_range, Set.mem_Iio]
      exact (Nat.div_lt_iff_lt_mul hq).2 hc.1)
    (by
      intro c hc c' hc' heq
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hc hc'
      have hm : c % q = c' % q := hc.2.trans hc'.2.symm
      simp only at heq
      rw [← Nat.div_add_mod c q, ← Nat.div_add_mod c' q, heq, hm])
  simpa using this

/-- Counting an arithmetic progression in an interval. -/
lemma card_prog_le (A B c m : ℕ) (hm : 0 < m) (hAB : A ≤ B) :
    (((Finset.Icc A B).filter (fun n => n ≡ c [MOD m])).card : ℝ) ≤
      ((B : ℝ) - A) / m + 2 := by
  have hinj := Finset.card_le_card_of_injOn (fun n => n / m)
    (t := Finset.Icc (A / m) (B / m)) (s := (Finset.Icc A B).filter (fun n => n ≡ c [MOD m]))
    (by
      intro n hn
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hn
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨Nat.div_le_div_right hn.1.1, Nat.div_le_div_right hn.1.2⟩)
    (by
      intro n hn n' hn' heq
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hn hn'
      have hmm : n % m = n' % m := hn.2.trans hn'.2.symm
      simp only at heq
      rw [← Nat.div_add_mod n m, ← Nat.div_add_mod n' m, heq, hmm])
  rw [Nat.card_Icc] at hinj
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hB : ((B / m : ℕ) : ℝ) ≤ (B : ℝ) / m := Nat.cast_div_le
  have hA : (A : ℝ) / m - 1 ≤ ((A / m : ℕ) : ℝ) := by
    have h1 : A < m * (A / m + 1) := by
      have := Nat.lt_div_mul_add (a := A) hm
      linarith [Nat.mul_comm m (A / m)]
    have h2 : (A : ℝ) < m * ((A / m : ℕ) + 1) := by exact_mod_cast h1
    rw [div_sub_one hmR.ne', div_le_iff₀ hmR]
    nlinarith
  have hcast : ((B / m + 1 - A / m : ℕ) : ℝ) = (B / m : ℕ) + 1 - (A / m : ℕ) := by
    have hle : A / m ≤ B / m + 1 := (Nat.div_le_div_right hAB).trans (Nat.le_succ _)
    rw [Nat.cast_sub hle]; push_cast; ring
  have : ((B : ℝ) - A) / m = (B : ℝ) / m - (A : ℝ) / m := sub_div _ _ _
  calc (((Finset.Icc A B).filter (fun n => n ≡ c [MOD m])).card : ℝ)
      ≤ ((B / m + 1 - A / m : ℕ) : ℝ) := by exact_mod_cast hinj
    _ = _ := hcast
    _ ≤ _ := by rw [this]; linarith

lemma norm_T_le (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (N ξ lo hi : ℝ) (hN : 2 ≤ N) (c m : ℕ)
    (hm : 0 < m) : ‖T f N ξ lo hi c m‖ ≤ N / m + 2 := by
  unfold T
  have hAB : ⌈N⌉₊ ≤ ⌊2 * N⌋₊ := by
    apply Nat.le_floor
    have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ N by linarith)
    linarith
  calc _ ≤ ∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
        ‖if lo ≤ n ∧ (n : ℝ) ≤ hi ∧ n ≡ c [MOD m] then f n * Spec.e (ξ * n) else 0‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊, (if n ≡ c [MOD m] then (1:ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro n _
        split_ifs with h1 h2 h2
        · rw [norm_mul, norm_e, mul_one]; exact hf n
        · exact absurd h1.2.2 h2
        · simp
        · simp
    _ = (((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n => n ≡ c [MOD m])).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one]
    _ ≤ ((⌊2 * N⌋₊ : ℝ) - ⌈N⌉₊) / m + 2 := card_prog_le _ _ _ _ hm hAB
    _ ≤ N / m + 2 := by
        have hmR : (0:ℝ) < m := by exact_mod_cast hm
        have h1 : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
        have h2 : N ≤ (⌈N⌉₊ : ℝ) := Nat.le_ceil N
        gcongr
        linarith

lemma per_pq (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (N ξ lo hi : ℝ) (hN : 2 ≤ N) (p q a : ℕ)
    (hp : p.Prime) (hq : 1 ≤ q) (ha : Nat.Coprime a q) (V : ℝ) (hV0 : 0 ≤ V)
    (hV : ∀ c, c < p * q → Nat.Coprime c (p * q) → ‖T f N ξ lo hi c (p * q)‖ ≤ V) :
    ‖T f N ξ lo hi a q‖ ≤ p * V + (N / (p * q : ℕ) + 2) := by
  have hp0 : 0 < p := hp.pos
  have hq0 : 0 < q := hq
  have hpq : 0 < p * q := Nat.mul_pos hp0 hq0
  rw [split f N ξ lo hi p q a hp0 hq0]
  set s := (Finset.range (p * q)).filter (fun c => c ≡ a [MOD q])
  rw [← Finset.sum_filter_add_sum_filter_not s (fun c => Nat.Coprime c (p * q))]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ c ∈ s.filter (fun c => Nat.Coprime c (p * q)), V := by
          apply Finset.sum_le_sum
          intro c hc
          simp only [s, Finset.mem_filter, Finset.mem_range] at hc
          exact hV c hc.1.1 hc.2
      _ = ((s.filter (fun c => Nat.Coprime c (p * q))).card : ℝ) * V := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p : ℝ) * V := by
          gcongr
          exact_mod_cast (Finset.card_filter_le _ _).trans (card_lift_le p q a hq0)
  · refine (norm_sum_le _ _).trans ?_
    have hcard : (s.filter (fun c => ¬ Nat.Coprime c (p * q))).card ≤ 1 := by
      simp only [s, Finset.filter_filter]
      exact split_nonunit_le_one p q a hp hq ha
    calc _ ≤ ∑ c ∈ s.filter (fun c => ¬ Nat.Coprime c (p * q)), (N / (p * q : ℕ) + 2) := by
          apply Finset.sum_le_sum
          intro c _
          exact norm_T_le f hf N ξ lo hi hN c (p * q) hpq
      _ = ((s.filter (fun c => ¬ Nat.Coprime c (p * q))).card : ℝ) * (N / (p * q : ℕ) + 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (N / (p * q : ℕ) + 2) := by
          gcongr
          exact_mod_cast hcard
      _ = _ := one_mul _

lemma choice (f : ℕ → ℂ) (N ξ B : ℝ) (M P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p)
    (Lq Uq : ℕ → ℝ) (hLU : ∀ q, N ≤ Lq q ∧ Uq q ≤ 2 * N)
    (H : ∀ (a' : ℕ → ℕ), (∀ m, Nat.Coprime (a' m) m) → ∀ (L' U' : ℕ → ℝ),
      (∀ m, N ≤ L' m ∧ U' m ≤ 2 * N) →
      ∑ m ∈ M, ‖T f N ξ (L' m) (U' m) (a' m) m‖ ≤ B) :
    ∃ V : ℕ → ℝ, (∀ m, 0 ≤ V m) ∧ ∑ m ∈ M, V m ≤ B ∧
      ∀ p ∈ P, ∀ q c : ℕ, c < p * q → Nat.Coprime c (p * q) →
        ‖T f N ξ (Lq q) (Uq q) c (p * q)‖ ≤ V (p * q) := by
  classical
  let cand : ℕ → Finset (ℕ × ℕ) := fun m =>
    ((Finset.range m) ×ˢ P).filter (fun x => Nat.Coprime x.1 m ∧ x.2 ∣ m)
  let g : ℕ → ℕ × ℕ → ℝ := fun m x => ‖T f N ξ (Lq (m / x.2)) (Uq (m / x.2)) x.1 m‖
  let sel : ℕ → ℕ × ℕ := fun m =>
    if h : (cand m).Nonempty then Classical.choose (Finset.exists_max_image _ (g m) h) else (1, 1)
  have hsel : ∀ m, Nat.Coprime (sel m).1 m := by
    intro m
    by_cases h : (cand m).Nonempty
    · have hs : sel m ∈ cand m := by
        show (if h : (cand m).Nonempty then _ else _) ∈ cand m
        rw [dif_pos h]
        exact (Classical.choose_spec (Finset.exists_max_image _ (g m) h)).1
      simp only [cand, Finset.mem_filter] at hs
      exact hs.2.1
    · show Nat.Coprime (if h : (cand m).Nonempty then _ else (1, 1)).1 m
      rw [dif_neg h]
      exact Nat.coprime_one_left m
  have hmax : ∀ m, ∀ x ∈ cand m, g m x ≤ g m (sel m) := by
    intro m x hx
    have h : (cand m).Nonempty := ⟨x, hx⟩
    show g m x ≤ g m (if h : (cand m).Nonempty then _ else _)
    rw [dif_pos h]
    exact (Classical.choose_spec (Finset.exists_max_image _ (g m) h)).2 x hx
  refine ⟨fun m => g m (sel m), fun m => norm_nonneg _, ?_, ?_⟩
  · exact H (fun m => (sel m).1) hsel (fun m => Lq (m / (sel m).2)) (fun m => Uq (m / (sel m).2))
      (fun m => hLU _)
  · intro p hp q c hc hcop
    have hx : (c, p) ∈ cand (p * q) := by
      simp only [cand, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hc, hp⟩, hcop, Dvd.intro q rfl⟩
    have := hmax (p * q) (c, p) hx
    simp only [g, Nat.mul_div_cancel_left q (hP p hp)] at this
    exact this

/-- The primes `p ∈ (⌊L⌋, ⌊4L⌋]`. -/
def PL (L : ℝ) : Finset ℕ := (Finset.Ioc ⌊L⌋₊ ⌊4 * L⌋₊).filter (fun p : ℕ => p.Prime)

lemma mem_PL {L : ℝ} (hL : 0 ≤ L) {p : ℕ} (hp : p ∈ PL L) :
    p.Prime ∧ L < (p : ℝ) ∧ (p : ℝ) ≤ 4 * L := by
  simp only [PL, Finset.mem_filter, Finset.mem_Ioc] at hp
  refine ⟨hp.2, ?_, ?_⟩
  · exact (Nat.floor_lt hL).1 hp.1.1
  · exact (Nat.le_floor_iff (by linarith)).1 hp.1.2

lemma rcount (L X : ℝ) (hL : 1 < L) (m : ℕ) (hm : 1 ≤ m) (hmX : (m : ℝ) ≤ X) :
    (((PL L).filter (· ∣ m)).card : ℝ) ≤ Real.log X / Real.log L := by
  set S := (PL L).filter (· ∣ m)
  have hdvd : ∏ p ∈ S, p ∣ m := by
    apply Finset.prod_primes_dvd
    · intro a ha
      simp only [S, PL, Finset.mem_filter] at ha
      exact ha.1.2.prime
    · intro a ha
      simp only [S, Finset.mem_filter] at ha
      exact ha.2
  have hle : ∏ p ∈ S, p ≤ m := Nat.le_of_dvd hm hdvd
  have hpow : L ^ S.card ≤ ((∏ p ∈ S, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by linarith) (fun p hp => by
      simp only [S, Finset.mem_filter] at hp
      exact (mem_PL (by linarith) hp.1).2.1.le)
  have hLX : L ^ S.card ≤ X := hpow.trans ((by exact_mod_cast hle : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ m).trans hmX)
  have hlogL : 0 < Real.log L := Real.log_pos hL
  have hLpos : 0 < L ^ S.card := by positivity
  have := Real.log_le_log hLpos hLX
  rw [Real.log_pow] at this
  rw [le_div_iff₀ hlogL]
  exact this

lemma fiber_sum (D P M : Finset ℕ) (V : ℕ → ℝ) (hV0 : ∀ m, 0 ≤ V m) (hP : ∀ p ∈ P, 0 < p)
    (hmaps : ∀ q ∈ D, ∀ p ∈ P, p * q ∈ M) (R : ℝ)
    (hR : ∀ m ∈ M, ((P.filter (· ∣ m)).card : ℝ) ≤ R) :
    ∑ q ∈ D, ∑ p ∈ P, V (p * q) ≤ R * ∑ m ∈ M, V m := by
  classical
  rw [← Finset.sum_product' D P (fun q p => V (p * q))]
  rw [← Finset.sum_fiberwise_of_maps_to (s := D ×ˢ P) (t := M) (g := fun x => x.2 * x.1)
    (by intro x hx; simp only [Finset.mem_product] at hx; exact hmaps _ hx.1 _ hx.2)]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  have hfib : ∑ x ∈ (D ×ˢ P).filter (fun x => x.2 * x.1 = m), V (x.2 * x.1) =
      (((D ×ˢ P).filter (fun x => x.2 * x.1 = m)).card : ℝ) * V m := by
    rw [Finset.sum_congr rfl (g := fun _ => V m), Finset.sum_const, nsmul_eq_mul]
    intro x hx
    simp only [Finset.mem_filter] at hx
    rw [hx.2]
  rw [hfib]
  have hcard : ((D ×ˢ P).filter (fun x => x.2 * x.1 = m)).card ≤ (P.filter (· ∣ m)).card := by
    apply Finset.card_le_card_of_injOn (fun x => x.2)
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hx
      simp only [Finset.coe_filter, Set.mem_ofPred_eq]
      exact ⟨hx.1.2, ⟨x.1, hx.2.symm⟩⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hx hy
      simp only at hxy
      have h1 : x.2 * x.1 = x.2 * y.1 := by rw [hx.2]; rw [hxy, hy.2]
      have h2 := Nat.eq_of_mul_eq_mul_left (hP _ hx.1.2) h1
      exact Prod.ext h2 hxy
  calc (((D ×ˢ P).filter (fun x => x.2 * x.1 = m)).card : ℝ) * V m
      ≤ ((P.filter (· ∣ m)).card : ℝ) * V m := by
        gcongr
        · exact hV0 m
      _ ≤ R * V m := by gcongr; exacts [hV0 m, hR m hm]

lemma primes_lower : ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 10 ^ 8 ≤ L →
    4 * L ≤ K * Real.log L * ((PL L).card : ℝ) := by
  obtain ⟨c, L0, hc, hpr⟩ := primes_in_range
  have hlog8 : 0 < Real.log (10 ^ 8 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨4 / c + 4 * |L0| / Real.log (10 ^ 8 : ℝ), by positivity, ?_⟩
  intro L hL
  have hL1 : (1:ℝ) < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos hL1
  have hlogLge : Real.log (10 ^ 8 : ℝ) ≤ Real.log L := Real.log_le_log (by norm_num) hL
  -- at least one prime (Bertrand)
  have hone : (1:ℝ) ≤ ((PL L).card : ℝ) := by
    have hn0 : ⌊L⌋₊ ≠ 0 := by
      have : (1:ℕ) ≤ ⌊L⌋₊ := Nat.le_floor (by push_cast; linarith)
      omega
    obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊L⌋₊ hn0
    have hmem : p ∈ PL L := by
      simp only [PL, Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨h1, h2.trans ?_⟩, hp⟩
      apply Nat.le_floor
      push_cast
      have := Nat.floor_le (show (0:ℝ) ≤ L by linarith)
      linarith
    have : 1 ≤ (PL L).card := Finset.card_pos.2 ⟨p, hmem⟩
    exact_mod_cast this
  have hcard0 : (0:ℝ) ≤ ((PL L).card : ℝ) := by positivity
  by_cases hL0 : L0 ≤ L
  · have h : c * L / Real.log L ≤ ((PL L).card : ℝ) := hpr L hL0
    -- c L / log L ≤ card
    have h' : c * L ≤ Real.log L * ((PL L).card : ℝ) := by
      rw [div_le_iff₀ hlogL] at h; linarith
    have : 4 * L ≤ 4 / c * Real.log L * ((PL L).card : ℝ) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc]
      nlinarith
    have hextra : 0 ≤ 4 * |L0| / Real.log (10 ^ 8 : ℝ) * Real.log L * ((PL L).card : ℝ) := by
      positivity
    nlinarith
  · push Not at hL0
    have h1 : 4 * L ≤ 4 * |L0| := by linarith [le_abs_self L0]
    have h2 : 4 * |L0| ≤ 4 * |L0| / Real.log (10 ^ 8 : ℝ) * Real.log L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog8]
      have : 0 ≤ 4 * |L0| := by positivity
      nlinarith
    have h3 : 4 * |L0| / Real.log (10 ^ 8 : ℝ) * Real.log L ≤
        4 * |L0| / Real.log (10 ^ 8 : ℝ) * Real.log L * ((PL L).card : ℝ) := by
      have : 0 ≤ 4 * |L0| / Real.log (10 ^ 8 : ℝ) * Real.log L := by positivity
      nlinarith
    have hextra : 0 ≤ 4 / c * Real.log L * ((PL L).card : ℝ) := by positivity
    nlinarith

lemma card_dyadic_le (Q : ℝ) (hQ : 1 ≤ Q) : ((Spec.dyadic Q).card : ℝ) ≤ 2 * Q := by
  unfold Spec.dyadic
  rw [Nat.card_Ioc]
  have hle : ⌊Q⌋₊ ≤ ⌊2 * Q⌋₊ := Nat.floor_le_floor (by linarith)
  rw [Nat.cast_sub hle]
  have h1 : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
  have h2 : Q < (⌊Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Q
  linarith

end LowerBlockAux

open LowerBlockAux in
theorem lower_block : ∃ C : ℝ, ∀ (f : ℕ → ℂ), (∀ n, ‖f n‖ ≤ 1) →
    ∀ (N Q' L ξ B : ℝ), 2 ≤ N → 1 ≤ Q' → 10 ^ 8 ≤ L →
    (∀ (a' : ℕ → ℕ), (∀ m, Nat.Coprime (a' m) m) → ∀ (L' U' : ℕ → ℝ), (∀ m, N ≤ L' m ∧ U' m ≤ 2 * N) →
      ∑ m ∈ Finset.Ioc ⌊Q' * L⌋₊ ⌊8 * Q' * L⌋₊,
        ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
            if L' m ≤ n ∧ (n : ℝ) ≤ U' m ∧ n ≡ a' m [MOD m] then f n * Spec.e (ξ * n) else 0‖ ≤ B) →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → ∀ (Lq Uq : ℕ → ℝ), (∀ q, N ≤ Lq q ∧ Uq q ≤ 2 * N) →
      Spec.SfChoice f N Q' ξ a Lq Uq
        ≤ C * Real.log L * (1 + Real.log (8 * Q' * L) / Real.log L) * B + C * (N / L + Q') := by
  obtain ⟨K, hK0, hK⟩ := primes_lower
  refine ⟨K + 4, ?_⟩
  intro f hf N Q' L ξ B hN hQ hL H a ha Lq Uq hLU
  set D := Spec.dyadic Q' with hD
  set P := PL L with hPdef
  set M := Finset.Ioc ⌊Q' * L⌋₊ ⌊8 * Q' * L⌋₊ with hM
  have hL1 : (1:ℝ) < L := by linarith
  have hL0 : (0:ℝ) < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos hL1
  have hP : ∀ p ∈ P, 0 < p := fun p hp => (mem_PL hL0.le hp).1.pos
  have H' : ∀ (a' : ℕ → ℕ), (∀ m, Nat.Coprime (a' m) m) → ∀ (L' U' : ℕ → ℝ),
      (∀ m, N ≤ L' m ∧ U' m ≤ 2 * N) →
      ∑ m ∈ M, ‖T f N ξ (L' m) (U' m) (a' m) m‖ ≤ B := fun a' ha' L' U' hLU' =>
    H a' ha' L' U' hLU'
  obtain ⟨V, hV0, hVsum, hV⟩ := choice f N ξ B M P hP Lq Uq hLU H'
  -- B ≥ 0
  have hB0 : 0 ≤ B := by
    have := H' (fun _ => 1) (fun m => Nat.coprime_one_left m) (fun _ => N) (fun _ => 2 * N)
      (fun _ => ⟨le_refl _, le_refl _⟩)
    exact le_trans (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) this
  set R := 1 + Real.log (8 * Q' * L) / Real.log L with hRdef
  have h8 : (1:ℝ) ≤ 8 * Q' * L := by nlinarith
  have hR0 : 0 ≤ R := by
    have : 0 ≤ Real.log (8 * Q' * L) / Real.log L :=
      div_nonneg (Real.log_nonneg h8) hlogL.le
    linarith
  have hmemD : ∀ q ∈ D, Q' < (q : ℝ) ∧ (q : ℝ) ≤ 2 * Q' ∧ 1 ≤ q := by
    intro q hq
    simp only [hD, Spec.dyadic, Finset.mem_Ioc] at hq
    refine ⟨(Nat.floor_lt (by linarith)).1 hq.1, (Nat.le_floor_iff (by linarith)).1 hq.2, ?_⟩
    have : (1:ℕ) ≤ ⌊Q'⌋₊ := Nat.le_floor (by push_cast; linarith)
    omega
  have hmaps : ∀ q ∈ D, ∀ p ∈ P, p * q ∈ M := by
    intro q hq p hp
    obtain ⟨hq1, hq2, _⟩ := hmemD q hq
    obtain ⟨_, hp1, hp2⟩ := mem_PL hL0.le hp
    simp only [hM, Finset.mem_Ioc]
    constructor
    · apply (Nat.floor_lt (by positivity)).2
      push_cast
      have : Q' * L < (q : ℝ) * p := mul_lt_mul'' hq1 hp1 (by linarith) (by linarith)
      linarith
    · apply Nat.le_floor
      push_cast
      have : (p : ℝ) * q ≤ 4 * L * (2 * Q') :=
        mul_le_mul hp2 hq2 (by positivity) (by linarith)
      linarith
  have hRb : ∀ m ∈ M, ((P.filter (· ∣ m)).card : ℝ) ≤ R := by
    intro m hm
    simp only [hM, Finset.mem_Ioc] at hm
    have hm1 : 1 ≤ m := by omega
    have hmX : (m : ℝ) ≤ 8 * Q' * L := (Nat.le_floor_iff (by linarith)).1 hm.2
    have := rcount L (8 * Q' * L) hL1 m hm1 hmX
    linarith
  have hfib := fiber_sum D P M V hV0 hP hmaps R hRb
  have hVV : ∑ q ∈ D, ∑ p ∈ P, V (p * q) ≤ R * B :=
    hfib.trans (mul_le_mul_of_nonneg_left hVsum hR0)
  -- per (q,p) bound
  set c0 := N / (L * Q') + 2 with hc0
  have hper : ∀ q ∈ D, ∀ p ∈ P,
      ‖T f N ξ (Lq q) (Uq q) (a q) q‖ ≤ 4 * L * V (p * q) + c0 := by
    intro q hq p hp
    obtain ⟨hq1, _, hq1'⟩ := hmemD q hq
    obtain ⟨hpr, hp1, hp2⟩ := mem_PL hL0.le hp
    have := per_pq f hf N ξ (Lq q) (Uq q) hN p q (a q) hpr hq1' (ha q) (V (p * q)) (hV0 _)
      (fun c hc hcop => hV p hp q c hc hcop)
    refine this.trans ?_
    have h1 : (p : ℝ) * V (p * q) ≤ 4 * L * V (p * q) :=
      mul_le_mul_of_nonneg_right hp2 (hV0 _)
    have h2 : N / ((p * q : ℕ) : ℝ) ≤ N / (L * Q') := by
      apply div_le_div_of_nonneg_left (by linarith) (by positivity)
      push_cast
      exact (mul_lt_mul'' hp1 hq1 (by linarith) (by linarith)).le
    simp only [hc0]
    linarith
  set π' := ((P.card : ℕ) : ℝ) with hπ
  have hπ1 : 0 < π' := by
    have h := hK L hL
    change 4 * L ≤ K * Real.log L * π' at h
    have hcard0 : (0:ℝ) ≤ π' := by positivity
    rcases hcard0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h; linarith
    · exact h0
  have hsumq : ∀ q ∈ D, π' * ‖T f N ξ (Lq q) (Uq q) (a q) q‖ ≤
      4 * L * ∑ p ∈ P, V (p * q) + π' * c0 := by
    intro q hq
    have := Finset.sum_le_sum (hper q hq)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum] at this
    linarith
  have hS : Spec.SfChoice f N Q' ξ a Lq Uq = ∑ q ∈ D, ‖T f N ξ (Lq q) (Uq q) (a q) q‖ := rfl
  have htot : π' * Spec.SfChoice f N Q' ξ a Lq Uq ≤
      4 * L * (R * B) + π' * (D.card * c0) := by
    have := Finset.sum_le_sum hsumq
    have e1 : ∑ q ∈ D, π' * ‖T f N ξ (Lq q) (Uq q) (a q) q‖ =
        π' * ∑ q ∈ D, ‖T f N ξ (Lq q) (Uq q) (a q) q‖ := (Finset.mul_sum _ _ _).symm
    have e2 : ∑ q ∈ D, (4 * L * ∑ p ∈ P, V (p * q) + π' * c0) =
        4 * L * ∑ q ∈ D, ∑ p ∈ P, V (p * q) + π' * (D.card * c0) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    rw [e1, e2] at this
    rw [hS]
    have h4 : 4 * L * ∑ q ∈ D, ∑ p ∈ P, V (p * q) ≤ 4 * L * (R * B) :=
      mul_le_mul_of_nonneg_left hVV (by linarith)
    linarith
  have hDc : (D.card : ℝ) * c0 ≤ 2 * N / L + 4 * Q' := by
    have hD2 := card_dyadic_le Q' hQ
    have hc0nn : 0 ≤ c0 := by simp only [hc0]; positivity
    have : (D.card : ℝ) * c0 ≤ 2 * Q' * c0 := mul_le_mul_of_nonneg_right hD2 hc0nn
    have h3 : 2 * Q' * c0 = 2 * N / L + 4 * Q' := by
      simp only [hc0]; field_simp; ring
    linarith
  have hKL : 4 * L ≤ K * Real.log L * π' := hK L hL
  have hRB : 0 ≤ R * B := mul_nonneg hR0 hB0
  -- 4 L R B ≤ K log L π' R B
  have h5 : 4 * L * (R * B) ≤ π' * (K * Real.log L * R * B) := by
    have := mul_le_mul_of_nonneg_right hKL hRB
    nlinarith
  have h6 : π' * Spec.SfChoice f N Q' ξ a Lq Uq ≤
      π' * (K * Real.log L * R * B + (2 * N / L + 4 * Q')) := by
    have := mul_le_mul_of_nonneg_left hDc hπ1.le
    nlinarith
  have h7 := le_of_mul_le_mul_left h6 hπ1
  have hlogRB : 0 ≤ Real.log L * R * B := by positivity
  have hNL : 0 ≤ N / L := by positivity
  have h8' : K * Real.log L * R * B ≤ (K + 4) * Real.log L * R * B := by nlinarith
  have h9 : 2 * N / L + 4 * Q' ≤ (K + 4) * (N / L + Q') := by
    have : 2 * N / L = 2 * (N / L) := by ring
    nlinarith
  linarith


end DigitSums.H1
