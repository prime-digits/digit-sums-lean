import Mathlib
import DigitSums.H4P.Resonant
open Polynomial Finset Filter
open H4L.Spec (sb e IsWeight)
namespace H4P.Spec

/-!
# `H4P.ResPrimes`: the resonant law for the prime count (`cor:res`, primes)

`res_primes_of_PNTAP`: `H4P.Spec.res_primes` from the prime number theorem in arithmetic
progressions to a fixed modulus with error `O_A(x (log x)^{-A})` (the hypothesis `PNTAPError`).
`res_primes_limit`: the limit form, unconditionally, from Mathlib's
`Nat.isEquivalent_card_prime_modEq` and `Nat.isEquivalent_primeCounting`.

Route: with `g = gcd(m, b − 1)`,
`#{p ≤ X : s_b(P(p)) ≡ a (m)} = (g/m) #{p ≤ X : s_b(P(p)) ≡ a (g)} + O(X^{1−c})` (weighted
`fourier_part`, weight `primeInd`), `s_b(P(p)) ≡ P(p) (g)` for large `p`, and
`#{p ≤ X : P(p) ≡ a (g)} = Σ_{r < g, (r,g)=1, P(r) ≡ a (g)} π(X; g, r) + O(g)`.
-/

/-- `π(X; q, r) = #{p ≤ X prime : p ≡ r (mod q)}`. -/
noncomputable def piAP (q r X : ℕ) : ℕ :=
  ((Icc 1 X).filter (fun p : ℕ => p.Prime ∧ p % q = r % q)).card

/-- `{r < g : (r, g) = 1, P(r) ≡ a (mod g)}` (its card is `resCountUnit`). -/
noncomputable def unitRes (Pz : ℤ → ℤ) (a : ℤ) (g : ℕ) : Finset ℕ :=
  (range g).filter (fun r : ℕ => Nat.Coprime r g ∧ Pz r ≡ a [ZMOD g])

lemma card_unitRes (Pz : ℤ → ℤ) (a : ℤ) (g : ℕ) :
    (unitRes Pz a g).card = resCountUnit Pz a g := rfl

/-- weighted version of `term_small_nonint`. -/
lemma term_small_nonint_w (w : H4.Spec.Weight) (hfn : ∀ n, ‖(w.f n : ℂ)‖ ≤ 1) (b : ℕ)
    (P : ℤ[X]) (hw : H4.GLBound w b P) (m : ℕ) (a : ℤ)
    (j : ℕ) (hj : ∀ z : ℤ, ((b : ℝ) - 1) * ((j : ℝ) / m) ≠ z) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ C : ℝ, ∀ N : ℕ,
      ‖∑ n ∈ range N, (w.f n : ℂ) * H4.Spec.e
          ((j : ℝ) * ((((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) - a : ℤ) : ℝ)) / m)‖
        ≤ C * ((N : ℝ) + 1) ^ (1 - c) := by
  obtain ⟨c, hc, C, N₀, h⟩ := hw ((j : ℝ) / m) hj 0
  set f : ℕ → ℂ := fun n => (w.f n : ℂ) * H4.Spec.e (((j : ℝ) / m)
      * (H4.Spec.sb b (P.eval (n : ℤ)) : ℝ)
      + (Polynomial.C (-((j : ℝ) * a / m))).eval (n : ℝ)) with hf_def
  have hf : ∀ n, ‖f n‖ ≤ 1 := by
    intro n; simp only [f, norm_mul, H4.norm_e, mul_one]; exact hfn n
  obtain ⟨c', hc', C', hC'⟩ := H4.dyadic_to_range f hf c C hc N₀ (by
    intro N hN a₁ a' ha ha'
    exact h N hN a₁ a' ha ha' _ (by simp))
  have key : ∀ n : ℕ, (w.f n : ℂ) * H4.Spec.e
        ((j : ℝ) * ((((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) - a : ℤ) : ℝ)) / m) = f n := by
    intro n; simp only [f]; congr 2; simp only [Polynomial.eval_C]; push_cast; ring
  refine ⟨min c' 1, lt_min hc' one_pos, min_le_right _ _, max C' 0, fun N => ?_⟩
  rw [sum_congr rfl (fun n _ => key n)]
  refine (hC' N).trans ?_
  have hx : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hexp : (N + 1 : ℝ) ^ (1 - c') ≤ ((N : ℝ) + 1) ^ (1 - min c' 1) :=
    Real.rpow_le_rpow_of_exponent_le hx (by have := min_le_left c' 1; linarith)
  calc C' * ((N : ℝ) + 1) ^ (1 - c') ≤ max C' 0 * ((N : ℝ) + 1) ^ (1 - c') :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C' 0 * ((N : ℝ) + 1) ^ (1 - min c' 1) :=
        mul_le_mul_of_nonneg_left hexp (le_max_right _ _)

/-- the weighted resonant reduction:
`|Σ_{n<N} w(n) 1[s_b(P(n)) ≡ a (m)] − (g/m) Σ_{n<N} w(n) 1[s_b(P(n)) ≡ a (g)]| ≤ C (N+1)^{1−c}`. -/
theorem fourier_part_w (w : H4.Spec.Weight) (hfn : ∀ n, ‖(w.f n : ℂ)‖ ≤ 1) (b : ℕ)
    (hb : 2 ≤ b) (P : ℤ[X]) (hw : H4.GLBound w b P) (m : ℕ) (hm : 1 ≤ m) (a : ℤ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |(∑ n ∈ range N, w.f n *
            (if ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD m]) then (1 : ℝ) else 0))
        - (Nat.gcd m (b - 1) : ℝ) / m * (∑ n ∈ range N, w.f n *
            (if ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD (Nat.gcd m (b - 1))])
              then (1 : ℝ) else 0))|
        ≤ C * ((N : ℝ) + 1) ^ (1 - c) := by
  set g := Nat.gcd m (b - 1) with hgdef
  set q := m / g with hqdef
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hmq : m = g * q := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m (b - 1))).symm
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, mul_zero] at hmq; omega
    · exact h
  set J := (range m).filter (fun j => ¬ q ∣ j) with hJ
  set E : ℕ → ℕ → ℂ := fun j n => H4.Spec.e
      ((j : ℝ) * ((((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) - a : ℤ) : ℝ)) / m) with hE
  set S : ℕ → ℕ → ℂ := fun j N => ∑ n ∈ range N, (w.f n : ℂ) * E j n with hS
  obtain ⟨c, hc, hc1, C, hC0, hC⟩ := uniform_terms S J (fun j hj => by
    have hj' := (mem_filter.1 hj).2
    exact term_small_nonint_w w hfn b P hw m a j
      (fun z => nonres_not_int b m hm j hj' z (by omega)))
  refine ⟨c, hc, hc1, C, hC0, fun N => ?_⟩
  have hind : ∀ (p : Prop) [Decidable p],
      (((if p then (1 : ℝ) else 0) : ℝ) : ℂ) = if p then (1 : ℂ) else 0 := by
    intro p _; split_ifs <;> simp
  set Im : ℕ → ℂ := fun n => if ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD m])
      then (1 : ℂ) else 0 with hIm
  set Ig : ℕ → ℂ := fun n => if ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD g])
      then (1 : ℂ) else 0 with hIg
  have hsplit : ∀ n, Im n = ((g : ℂ) / m) * Ig n + (1 / (m : ℂ)) * ∑ j ∈ J, E j n := by
    intro n; exact res_split m g q hg0 hq1 hmq _ a
  have hterm : ∀ n, (w.f n : ℂ) * Im n
      = ((g : ℂ) / m) * ((w.f n : ℂ) * Ig n) + (1 / (m : ℂ)) * ∑ j ∈ J, (w.f n : ℂ) * E j n := by
    intro n; rw [hsplit n, ← mul_sum]; ring
  have key : (((∑ n ∈ range N, w.f n *
            (if ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD m]) then (1 : ℝ) else 0))
        - (g : ℝ) / m * (∑ n ∈ range N, w.f n *
            (if ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD g])
              then (1 : ℝ) else 0)) : ℝ) : ℂ)
      = (1 / (m : ℂ)) * ∑ j ∈ J, S j N := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sum]
    simp only [Complex.ofReal_mul, hind]
    change ∑ n ∈ range N, (w.f n : ℂ) * Im n - _ * ∑ n ∈ range N, (w.f n : ℂ) * Ig n = _
    rw [sum_congr rfl (fun n _ => hterm n), sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
    simp only [S]
    push_cast
    ring
  have hnorm : ‖∑ j ∈ J, S j N‖ ≤ m * (C * ((N : ℝ) + 1) ^ (1 - c)) := by
    refine (norm_sum_le _ _).trans ?_
    have hJm : (J.card : ℝ) ≤ m := by
      have : J.card ≤ m := (card_filter_le _ _).trans (by simp)
      exact_mod_cast this
    calc ∑ j ∈ J, ‖S j N‖ ≤ ∑ j ∈ J, C * ((N : ℝ) + 1) ^ (1 - c) :=
          sum_le_sum (fun j hj => hC j hj N)
      _ = J.card * (C * ((N : ℝ) + 1) ^ (1 - c)) := by simp
      _ ≤ m * (C * ((N : ℝ) + 1) ^ (1 - c)) :=
          mul_le_mul_of_nonneg_right hJm (by positivity)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, key, norm_mul]
  have h1m : ‖(1 / (m : ℂ))‖ = 1 / (m : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [h1m]
  have hm1 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  calc 1 / (m : ℝ) * ‖∑ j ∈ J, S j N‖ ≤ 1 / (m : ℝ) * (m * (C * ((N : ℝ) + 1) ^ (1 - c))) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = C * ((N : ℝ) + 1) ^ (1 - c) := by field_simp

/-- `Σ_{n ∈ s} 1_prime(n) 1[Q n] = #{n ∈ s : n prime, Q n}`. -/
lemma sum_primeInd (s : Finset ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    ∑ n ∈ s, (H4.Spec.Weight.primeInd).f n * (if Q n then (1 : ℝ) else 0)
      = ((s.filter (fun n => n.Prime ∧ Q n)).card : ℝ) := by
  rw [Finset.card_filter]; push_cast
  apply Finset.sum_congr rfl; intro n _
  by_cases hn : n.Prime <;> by_cases hq : Q n <;> simp [H4.Spec.Weight.f, hn, hq]

lemma range_prime_filter (X : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    (range (X + 1)).filter (fun n => n.Prime ∧ Q n) = (Icc 1 X).filter (fun n => n.Prime ∧ Q n) := by
  ext n; simp only [mem_filter, mem_range, mem_Icc]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2.one_lt.le, by omega⟩, h2, h3⟩
  · rintro ⟨⟨_, h1⟩, h2, h3⟩; exact ⟨by omega, h2, h3⟩

/-- for large `n`, `s_b(P(n)) ≡ a (g)` iff `P(n) ≡ a (g)` (`g ∣ b − 1`): prime counts over any
finite set differ by at most a constant. -/
lemma sb_count_close_prime (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (g : ℕ) (hg : g ∣ b - 1) (a : ℤ) :
    ∃ n₀ : ℕ, ∀ s : Finset ℕ,
      |((s.filter (fun n : ℕ => n.Prime ∧
            ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD g]))).card : ℝ)
        - ((s.filter (fun n : ℕ => n.Prime ∧ P.eval (n : ℤ) ≡ a [ZMOD g])).card : ℝ)| ≤ n₀ := by
  obtain ⟨n₀, hn₀⟩ := eventually_eval_nonneg P hd hlead
  refine ⟨n₀, fun s => ?_⟩
  have hiff : ∀ n : ℕ, n₀ ≤ n → (((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD g]) ↔
      (P.eval (n : ℤ) ≡ a [ZMOD g])) := by
    intro n hn
    have h0 := hn₀ n hn
    have h1 := H4.digitsSum_modEq b hb (P.eval (n : ℤ)).toNat
    have h2 : ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ)) ≡ P.eval (n : ℤ) [ZMOD (b - 1 : ℕ)] := by
      have := (Int.natCast_modEq_iff).2 h1
      rw [Int.toNat_of_nonneg h0] at this
      exact this
    have h3 : ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ)) ≡ P.eval (n : ℤ) [ZMOD g] :=
      h2.of_dvd (Int.natCast_dvd_natCast.2 hg)
    exact ⟨fun h => h3.symm.trans h, fun h => h3.trans h⟩
  set F1 := s.filter (fun n : ℕ => n.Prime ∧ ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD g]))
  set F2 := s.filter (fun n : ℕ => n.Prime ∧ P.eval (n : ℤ) ≡ a [ZMOD g])
  have hsub1 : F1 ⊆ F2 ∪ range n₀ := by
    intro n hn
    simp only [F1, F2, mem_filter, mem_union, mem_range] at hn ⊢
    by_cases h : n < n₀
    · exact Or.inr h
    · exact Or.inl ⟨hn.1, hn.2.1, (hiff n (by omega)).1 hn.2.2⟩
  have hsub2 : F2 ⊆ F1 ∪ range n₀ := by
    intro n hn
    simp only [F1, F2, mem_filter, mem_union, mem_range] at hn ⊢
    by_cases h : n < n₀
    · exact Or.inr h
    · exact Or.inl ⟨hn.1, hn.2.1, (hiff n (by omega)).2 hn.2.2⟩
  have c1 : F1.card ≤ F2.card + n₀ :=
    (card_le_card hsub1).trans ((card_union_le _ _).trans (by simp))
  have c2 : F2.card ≤ F1.card + n₀ :=
    (card_le_card hsub2).trans ((card_union_le _ _).trans (by simp))
  have c1' : (F1.card : ℝ) ≤ F2.card + n₀ := by exact_mod_cast c1
  have c2' : (F2.card : ℝ) ≤ F1.card + n₀ := by exact_mod_cast c2
  rw [abs_le]; constructor <;> linarith

/-- `#{p ≤ X : P(p) ≡ a (g)} = Σ_{r < g, (r,g)=1, P(r) ≡ a (g)} π(X; g, r) + O(g)`. -/
lemma prime_split (P : ℤ[X]) (g : ℕ) (hg : 1 ≤ g) (a : ℤ) (X : ℕ) :
    |(((Icc 1 X).filter (fun n : ℕ => n.Prime ∧ P.eval (n : ℤ) ≡ a [ZMOD g])).card : ℝ)
      - ∑ r ∈ unitRes (fun n => P.eval n) a g, (piAP g r X : ℝ)| ≤ g := by
  classical
  set R := unitRes (fun n => P.eval n) a g with hR
  set S := (Icc 1 X).filter (fun n : ℕ => n.Prime ∧ P.eval (n : ℤ) ≡ a [ZMOD g]) with hSdef
  set T := S.filter (fun n => Nat.Coprime n g) with hTdef
  have hmod : ∀ n : ℕ, P.eval ((n % g : ℕ) : ℤ) ≡ P.eval (n : ℤ) [ZMOD g] := by
    intro n
    have hnm : ((n % g : ℕ) : ℤ) ≡ (n : ℤ) [ZMOD g] := by
      rw [Int.natCast_modEq_iff]; exact Nat.mod_modEq n g
    exact (Int.modEq_iff_dvd.2 (dvd_trans (Int.modEq_iff_dvd.1 hnm)
      (Polynomial.sub_dvd_eval_sub _ _ P)))
  have hcopmod : ∀ n, Nat.Coprime (n % g) g ↔ Nat.Coprime n g := by
    intro n; unfold Nat.Coprime; rw [← Nat.gcd_rec, Nat.gcd_comm]
  have hmaps : Set.MapsTo (fun n => n % g) (T : Set ℕ) (R : Set ℕ) := by
    intro n hn
    have hn' := mem_coe.1 hn
    simp only [hTdef, hSdef, mem_filter] at hn'
    refine mem_coe.2 ?_
    simp only [hR, unitRes, mem_filter, mem_range]
    have hn := hn'
    exact ⟨Nat.mod_lt _ (by omega), (hcopmod n).2 hn.2, (hmod n).trans hn.1.2.2⟩
  have hT : (T.card : ℝ) = ∑ r ∈ R, (piAP g r X : ℝ) := by
    rw [card_eq_sum_card_fiberwise hmaps]; push_cast
    apply sum_congr rfl; intro r hr
    simp only [hR, unitRes, mem_filter, mem_range] at hr
    unfold piAP; congr 2
    ext n; simp only [hTdef, hSdef, mem_filter, mem_Icc, Nat.mod_eq_of_lt hr.1]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1, h2.1, h4⟩
    · rintro ⟨h1, h2, h4⟩
      refine ⟨⟨⟨h1, h2, ?_⟩, ?_⟩, h4⟩
      · have := hmod n; rw [h4] at this; exact this.symm.trans hr.2.2
      · exact (hcopmod n).1 (h4 ▸ hr.2.1)
  have hU : (S.filter (fun n => ¬ Nat.Coprime n g)).card ≤ g := by
    have hsub : S.filter (fun n => ¬ Nat.Coprime n g) ⊆ Icc 1 g := by
      intro n hn
      simp only [hSdef, mem_filter, mem_Icc] at hn
      have hdvd : n ∣ g := by
        by_contra h; exact hn.2 ((Nat.Prime.coprime_iff_not_dvd hn.1.2.1).2 h)
      exact mem_Icc.2 ⟨hn.1.1.1, Nat.le_of_dvd (by omega) hdvd⟩
    calc _ ≤ (Icc 1 g).card := card_le_card hsub
      _ = g := by simp
  have hST := card_filter_add_card_filter_not (s := S) (fun n => Nat.Coprime n g)
  have hST' : (S.card : ℝ) = T.card + (S.filter (fun n => ¬ Nat.Coprime n g)).card := by
    rw [hTdef]; exact_mod_cast hST.symm
  have hU' : ((S.filter (fun n => ¬ Nat.Coprime n g)).card : ℝ) ≤ g := by exact_mod_cast hU
  rw [← hT, hST', abs_le]
  constructor <;> linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (S.filter (fun n => ¬ Nat.Coprime n g)).card)]

/-- the deterministic core: `#{p ≤ X : s_b(P(p)) ≡ a (m)} = (g/m) Σ_{r ∈ unitRes} π(X; g, r)
+ O(X^{1−c})`, unconditionally. -/
theorem prime_core (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 2 ≤ m) (a : ℤ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℕ,
      |(cntPrime b m (fun n => P.eval n) a (X : ℝ) : ℝ)
        - (Nat.gcd m (b - 1) : ℝ) / m * ∑ r ∈ unitRes (fun n => P.eval n) a (Nat.gcd m (b - 1)),
            (piAP (Nat.gcd m (b - 1)) r X : ℝ)|
        ≤ K * (((X + 1 : ℕ) : ℝ) + 1) ^ (1 - c) := by
  set g := Nat.gcd m (b - 1) with hgdef
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgm : g ≤ m := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left m (b - 1))
  obtain ⟨c, hc, hc1, C, hC0, hC⟩ := fourier_part_w .primeInd
    (H4.weight_norm_le _ (Or.inr rfl)) b hb P (glbound_all b hb P hd hlead .primeInd) m
    (by omega) a
  obtain ⟨n₀, hn₀⟩ := sb_count_close_prime b hb P hd hlead g (Nat.gcd_dvd_right m (b - 1)) a
  refine ⟨c, hc, hc1, C + n₀ + g, by positivity, fun X => ?_⟩
  have e1 := hC (X + 1)
  rw [sum_primeInd, sum_primeInd, range_prime_filter, range_prime_filter, ← hgdef] at e1
  have hcnt : (cntPrime b m (fun n => P.eval n) a (X : ℝ) : ℝ)
      = (((Icc 1 X).filter (fun n : ℕ => n.Prime ∧
            ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD m]))).card : ℝ) := by
    unfold cntPrime; rw [Nat.floor_natCast]; rfl
  rw [hcnt]
  have e2 := hn₀ (Icc 1 X)
  have e3 := prime_split P g hg0 a X
  set A := (((Icc 1 X).filter (fun n : ℕ => n.Prime ∧
            ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD m]))).card : ℝ) with hA
  set B := (((Icc 1 X).filter (fun n : ℕ => n.Prime ∧
            ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD g]))).card : ℝ) with hB
  set Cc := (((Icc 1 X).filter (fun n : ℕ => n.Prime ∧ P.eval (n : ℤ) ≡ a [ZMOD g])).card : ℝ)
    with hCc
  set Sr := ∑ r ∈ unitRes (fun n => P.eval n) a g, (piAP g r X : ℝ) with hSr
  set W := (((X + 1 : ℕ) : ℝ) + 1) ^ (1 - c) with hW
  have hW1 : 1 ≤ W := Real.one_le_rpow (by push_cast; linarith [(Nat.cast_nonneg X : (0:ℝ) ≤ X)])
    (by linarith)
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hgmR : (g : ℝ) ≤ m := by exact_mod_cast hgm
  have hgm1 : (g : ℝ) / m ≤ 1 := (div_le_one hmR).2 hgmR
  have hgm0 : 0 ≤ (g : ℝ) / m := by positivity
  have hdec : A - (g : ℝ) / m * Sr
      = (A - (g : ℝ) / m * B) + (g : ℝ) / m * (B - Cc) + (g : ℝ) / m * (Cc - Sr) := by ring
  have b2 : |(g : ℝ) / m * (B - Cc)| ≤ n₀ := by
    rw [abs_mul, abs_of_nonneg hgm0]
    calc (g : ℝ) / m * |B - Cc| ≤ 1 * n₀ := mul_le_mul hgm1 e2 (abs_nonneg _) zero_le_one
      _ = n₀ := one_mul _
  have b3 : |(g : ℝ) / m * (Cc - Sr)| ≤ g := by
    rw [abs_mul, abs_of_nonneg hgm0]
    calc (g : ℝ) / m * |Cc - Sr| ≤ 1 * g := mul_le_mul hgm1 e3 (abs_nonneg _) zero_le_one
      _ = g := one_mul _
  have h5 := abs_add_le ((A - (g : ℝ) / m * B) + (g : ℝ) / m * (B - Cc))
    ((g : ℝ) / m * (Cc - Sr))
  have h6 := abs_add_le (A - (g : ℝ) / m * B) ((g : ℝ) / m * (B - Cc))
  rw [hdec]
  have hn0 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
  have hg0' : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  nlinarith

/-- `x^{1−c} ≤ (A/c)^A · x / (log x)^A` for `x > 1`, `c, A > 0`. -/
lemma rpow_le_div_log_rpow (x : ℝ) (hx : 1 < x) (c A : ℝ) (hc : 0 < c) (hA : 0 < A) :
    x ^ (1 - c) ≤ (A / c) ^ A * x / Real.log x ^ A := by
  have hl : 0 < Real.log x := Real.log_pos hx
  have hx0 : 0 < x := by linarith
  have hε : 0 < c / A := div_pos hc hA
  have h1 : Real.log x ≤ x ^ (c / A) / (c / A) := Real.log_le_rpow_div hx0.le hε
  have h2 : Real.log x ^ A ≤ (x ^ (c / A) / (c / A)) ^ A := Real.rpow_le_rpow hl.le h1 hA.le
  have h3 : (x ^ (c / A) / (c / A)) ^ A = (A / c) ^ A * x ^ c := by
    rw [Real.div_rpow (by positivity) hε.le, ← Real.rpow_mul hx0.le, div_mul_cancel₀ _ hA.ne']
    rw [show (A / c) = (c / A)⁻¹ by rw [inv_div], Real.inv_rpow hε.le, div_eq_mul_inv, mul_comm]
  have hlA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hl A
  rw [le_div_iff₀ hlA]
  calc x ^ (1 - c) * Real.log x ^ A ≤ x ^ (1 - c) * ((A / c) ^ A * x ^ c) := by
        rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (A / c) ^ A * x := by
        rw [mul_left_comm, ← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]

/-- PNT in arithmetic progressions to a fixed modulus, with error `O_A(x (log x)^{-A})`
(KNOWN: de la Vallée Poussin; not in this Mathlib). -/
def PNTAPError : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ r : ℕ, Nat.Coprime r q → ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |(((Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % q = r % q)).card : ℝ)
        - (Nat.primeCounting ⌊x⌋₊ : ℝ) / Nat.totient q| ≤ C * x / Real.log x ^ A

/-- the main term of `res_primes` is `(g/m) Σ_{r ∈ unitRes} π(x)/φ(g)`. -/
lemma main_term_eq (Pz : ℤ → ℤ) (a : ℤ) (g m : ℕ) (hg : 1 ≤ g) (y : ℝ) :
    y * g / (m * Nat.totient g) * resCountUnit Pz a g
      = (g : ℝ) / m * ∑ _r ∈ unitRes Pz a g, y / Nat.totient g := by
  rw [← card_unitRes, sum_const, nsmul_eq_mul]
  have hφ : (Nat.totient g : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (by omega)).ne'
  by_cases hm : (m : ℝ) = 0
  · simp [hm]
  · field_simp

/-- `H4P.Spec.res_primes` from the PNT in arithmetic progressions with error
`O_A(x (log x)^{-A})` (PROVED, conditional on the classical `PNTAPError`, no axiom). -/
theorem res_primes_of_PNTAP (hAP : PNTAPError) : type_of% @H4P.Spec.res_primes := by
  intro b hb P hd hlead m hm a A hA
  set g := Nat.gcd m (b - 1) with hgdef
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨c, hc, hc1, K, hK0, hK⟩ := prime_core b hb P hd hlead m hm a
  rw [← hgdef] at hK
  set R := unitRes (fun n => P.eval n) a g with hR
  have hAPr : ∀ r ∈ R, ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |(piAP g r ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) / Nat.totient g|
        ≤ C * x / Real.log x ^ A := by
    intro r hr
    exact hAP g hg0 r (mem_filter.1 hr).2.1 A hA
  choose! Cr hCr using hAPr
  refine ⟨2 * K * (A / c) ^ A + (g : ℝ) / m * ∑ r ∈ R, Cr r, fun x hx => ?_⟩
  set X := ⌊x⌋₊ with hXdef
  have hfl : cntPrime b m (fun n => P.eval n) a x
      = cntPrime b m (fun n => P.eval n) a (X : ℝ) := by
    unfold cntPrime; rw [Nat.floor_natCast]
  rw [hfl, main_term_eq _ a g m hg0]
  set E : ℝ := x / Real.log x ^ A with hE
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hE0 : 0 < E := div_pos (by linarith) (Real.rpow_pos_of_pos hl A)
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hgm0 : 0 ≤ (g : ℝ) / m := by positivity
  -- the core error
  have e1 : |(cntPrime b m (fun n => P.eval n) a (X : ℝ) : ℝ)
      - (g : ℝ) / m * ∑ r ∈ R, (piAP g r X : ℝ)| ≤ 2 * K * (A / c) ^ A * E := by
    refine (hK X).trans ?_
    have hp := floor_pow_le x hx c hc.le hc1
    have hq := rpow_le_div_log_rpow x (by linarith) c A hc hA
    calc K * (((X + 1 : ℕ) : ℝ) + 1) ^ (1 - c) ≤ K * (2 * x ^ (1 - c)) :=
          mul_le_mul_of_nonneg_left hp hK0
      _ ≤ K * (2 * ((A / c) ^ A * x / Real.log x ^ A)) :=
          mul_le_mul_of_nonneg_left (by linarith) hK0
      _ = 2 * K * (A / c) ^ A * E := by rw [hE]; ring
  -- the progression errors
  have e2 : |(g : ℝ) / m * ∑ r ∈ R, ((piAP g r X : ℝ)
      - (Nat.primeCounting X : ℝ) / Nat.totient g)| ≤ (g : ℝ) / m * ∑ r ∈ R, Cr r * E := by
    rw [abs_mul, abs_of_nonneg hgm0]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)) hgm0
    intro r hr
    have := hCr r hr x hx
    rw [hE, ← mul_div_assoc]; exact this
  have hdec : (cntPrime b m (fun n => P.eval n) a (X : ℝ) : ℝ)
      - (g : ℝ) / m * ∑ r ∈ R, (Nat.primeCounting X : ℝ) / Nat.totient g
      = ((cntPrime b m (fun n => P.eval n) a (X : ℝ) : ℝ)
          - (g : ℝ) / m * ∑ r ∈ R, (piAP g r X : ℝ))
        + (g : ℝ) / m * ∑ r ∈ R, ((piAP g r X : ℝ)
          - (Nat.primeCounting X : ℝ) / Nat.totient g) := by
    rw [sum_sub_distrib]; ring
  rw [hdec]
  refine (abs_add_le _ _).trans ?_
  have : (2 * K * (A / c) ^ A + (g : ℝ) / m * ∑ r ∈ R, Cr r) * x / Real.log x ^ A
      = 2 * K * (A / c) ^ A * E + (g : ℝ) / m * ∑ r ∈ R, Cr r * E := by
    rw [hE, ← sum_mul]; ring
  rw [this]
  linarith

/-! ## The limit form, unconditionally (Mathlib's PNT in arithmetic progressions) -/

/-- `π(X; g, r)/π(X) → 1/φ(g)` for `(r, g) = 1` (from `Nat.isEquivalent_card_prime_modEq` and
`Nat.isEquivalent_primeCounting`). -/
lemma tendsto_piAP_div (g r : ℕ) (hg : 1 ≤ g) (hcop : Nat.Coprime r g) :
    Tendsto (fun X : ℕ => (piAP g r X : ℝ) / Nat.primeCounting X) atTop
      (nhds ((Nat.totient g : ℝ)⁻¹)) := by
  have : NeZero g := ⟨by omega⟩
  have hφ : (Nat.totient g : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (by omega)).ne'
  have h := (Nat.isEquivalent_card_prime_modEq hcop).div Nat.isEquivalent_primeCounting
  have hc : Tendsto ((fun x : ℝ => x / (Nat.totient g * Real.log x)) / fun x => x / Real.log x)
      atTop (nhds ((Nat.totient g : ℝ)⁻¹)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    have hl : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    have hx0 : x ≠ 0 := (by linarith : (0 : ℝ) < x).ne'
    simp only [Pi.div_apply]; field_simp
  have h2 := (h.symm.tendsto_nhds hc).comp tendsto_natCast_atTop_atTop
  refine h2.congr' (Eventually.of_forall fun X => ?_)
  simp only [Function.comp_apply, Pi.div_apply, Nat.floor_natCast]
  congr 3

/-- `π(X) log X / X → 1` (`Nat.isEquivalent_primeCounting`). -/
lemma tendsto_pi_mul_log :
    Tendsto (fun X : ℕ => (Nat.primeCounting X : ℝ) * Real.log X / X) atTop (nhds 1) := by
  have h := Nat.isEquivalent_primeCounting.div
    (Asymptotics.IsEquivalent.refl (u := fun x : ℝ => x / Real.log x) (l := atTop))
  have hc : Tendsto ((fun x : ℝ => x / Real.log x) / fun x => x / Real.log x) atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    have hl : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    have hx0 : x ≠ 0 := (by linarith : (0 : ℝ) < x).ne'
    simp only [Pi.div_apply]; field_simp
  have h2 := (h.symm.tendsto_nhds hc).comp tendsto_natCast_atTop_atTop
  refine h2.congr' (Eventually.of_forall fun X => ?_)
  simp only [Function.comp_apply, Pi.div_apply, Nat.floor_natCast]
  rw [div_div_eq_mul_div]

lemma one_le_primeCounting (X : ℕ) (hX : 2 ≤ X) : (1 : ℝ) ≤ Nat.primeCounting X := by
  have : 1 ≤ Nat.primeCounting X := by
    rw [primeCounting_eq_card]
    exact card_pos.2 ⟨2, mem_filter.2 ⟨mem_range.2 (by omega), Nat.prime_two⟩⟩
  exact_mod_cast this

/-- `cor:res`, prime count, limit form: `#{p ≤ x : s_b(P(p)) ≡ a (m)}/π(x) → (g/(m φ(g)))
#{r mod g : (r, g) = 1, P(r) ≡ a (g)}`, every `d ≥ 1`, every `m ≥ 2`, `P ∈ ℤ[x]` (PROVED,
unconditionally). -/
theorem res_primes_limit (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 2 ≤ m) (a : ℤ) :
    Tendsto (fun x : ℕ => (cntPrime b m (fun n => P.eval n) a (x : ℝ) : ℝ) / Nat.primeCounting x)
      atTop (nhds ((Nat.gcd m (b - 1) : ℝ) / (m * Nat.totient (Nat.gcd m (b - 1)))
        * resCountUnit (fun n => P.eval n) a (Nat.gcd m (b - 1)))) := by
  set g := Nat.gcd m (b - 1) with hgdef
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨c, hc, hc1, K, hK0, hK⟩ := prime_core b hb P hd hlead m hm a
  rw [← hgdef] at hK
  set R := unitRes (fun n => P.eval n) a g with hR
  have hmain : Tendsto (fun X : ℕ => (g : ℝ) / m * ∑ r ∈ R,
      (piAP g r X : ℝ) / Nat.primeCounting X) atTop
      (nhds ((g : ℝ) / m * ∑ r ∈ R, (Nat.totient g : ℝ)⁻¹)) :=
    (tendsto_finsetSum R (fun r hr => tendsto_piAP_div g r hg0 (mem_filter.1 hr).2.1)).const_mul _
  set K' : ℝ := K * 2 * (2 / c) ^ (2 : ℝ) with hK'
  have hB : Tendsto (fun X : ℕ => K' * (Real.log X)⁻¹
      * ((Nat.primeCounting X : ℝ) * Real.log X / X)⁻¹) atTop (nhds (K' * 0 * 1⁻¹)) := by
    refine (tendsto_const_nhds.mul ?_).mul (tendsto_pi_mul_log.inv₀ one_ne_zero)
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  rw [mul_zero, zero_mul] at hB
  have herr : Tendsto (fun X : ℕ => (cntPrime b m (fun n => P.eval n) a (X : ℝ) : ℝ)
      / Nat.primeCounting X - (g : ℝ) / m * ∑ r ∈ R, (piAP g r X : ℝ) / Nat.primeCounting X)
      atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hB
    filter_upwards [eventually_ge_atTop 2] with X hX
    have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
    have hπ := one_le_primeCounting X hX
    have hl : 0 < Real.log X := Real.log_pos (by linarith)
    rw [Real.norm_eq_abs, ← sum_div, mul_div_assoc', ← sub_div, abs_div,
      abs_of_pos (by linarith : (0 : ℝ) < Nat.primeCounting X)]
    have hp := floor_pow_le (X : ℝ) hX2 c hc.le hc1
    rw [Nat.floor_natCast] at hp
    have hq := rpow_le_div_log_rpow (X : ℝ) (by linarith) c 2 hc two_pos
    have h1 : |(cntPrime b m (fun n => P.eval n) a (X : ℝ) : ℝ)
        - (g : ℝ) / m * ∑ r ∈ R, (piAP g r X : ℝ)| ≤ K' * X / Real.log X ^ (2 : ℝ) := by
      refine (hK X).trans ?_
      calc K * (((X + 1 : ℕ) : ℝ) + 1) ^ (1 - c) ≤ K * (2 * (X : ℝ) ^ (1 - c)) :=
            mul_le_mul_of_nonneg_left hp hK0
        _ ≤ K * (2 * ((2 / c) ^ (2 : ℝ) * X / Real.log X ^ (2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) hK0
        _ = K' * X / Real.log X ^ (2 : ℝ) := by rw [hK']; ring
    calc _ ≤ (K' * X / Real.log X ^ (2 : ℝ)) / Nat.primeCounting X :=
          div_le_div_of_nonneg_right h1 (by linarith)
      _ = K' * (Real.log X)⁻¹ * ((Nat.primeCounting X : ℝ) * Real.log X / X)⁻¹ := by
          have hX0 : (X : ℝ) ≠ 0 := by positivity
          have hπ0 : (Nat.primeCounting X : ℝ) ≠ 0 := by positivity
          rw [Real.rpow_two]; field_simp
  have hlim : (g : ℝ) / (m * Nat.totient g) * resCountUnit (fun n => P.eval n) a g
      = (g : ℝ) / m * ∑ r ∈ R, (Nat.totient g : ℝ)⁻¹ := by
    have hφ : (Nat.totient g : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.2 hg0).ne'
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    rw [sum_const, nsmul_eq_mul, hR, card_unitRes]; field_simp
  rw [hlim]
  have := herr.add hmain
  rw [zero_add] at this
  refine this.congr' (Eventually.of_forall fun X => ?_)
  simp only; ring

end H4P.Spec

#print axioms H4P.Spec.res_primes_of_PNTAP
#print axioms H4P.Spec.res_primes_limit
#print axioms H4P.Spec.prime_core
