import Mathlib
import DigitSums.H4P.Rates
open Polynomial Finset Filter
open H4L.Spec (sb e IsWeight)

/-!
# `H4P.Rational`: gap M3 of `SPEC-DIFF.md` (integer-valued `P ∈ ℚ[X]`)

Added beside `H4P/Spec.lean` and `H4P/Rates.lean` (neither edited).

* `exists_int_shift`: for integer-valued `P` with common denominator `D` and `r : ℕ`, an
  integer polynomial `Q_r` with `Q_r(v) = P(D v + r)`, same degree, positive leading coefficient.
* `transfer_Q`: the general transfer of an integer-count law from `ℤ[X]` (main term
  `x/m · #{r < g : Q(r) ≡ a (g)}`) to integer-valued `P ∈ ℚ[X]` (main term
  `x/(m D) · #{r < D g : P(r) ≡ a (g)}`), power-saving errors.
* `res_coprime_int_Q`, `res_coprime_full`: the integer half of `res_coprime` for `ℚ[X]`, and the
  full `res_coprime`.
* `res_integers_of_Z`: `res_integers` from the `ℤ[X]` resonant law (as a hypothesis).
-/

namespace H4P.Spec

/-- `P(D X + r)` has integer coefficients when `P` is integer-valued with common denominator `D`. -/
lemma exists_int_shift_map (P : ℚ[X]) (hP : IntValued P) (D : ℕ) (hD : IsCommonDenom D P)
    (r : ℕ) : ∃ Q : ℤ[X], Q.map (Int.castRingHom ℚ) = P.comp (C (D : ℚ) * X + C (r : ℚ)) := by
  obtain ⟨hD1, hDc⟩ := hD
  have hlift : C (D : ℚ) * P ∈ lifts (Int.castRingHom ℚ) := by
    rw [lifts_iff_coeff_lifts]; intro n
    obtain ⟨z, hz⟩ := hDc n
    exact ⟨z, by simp [hz]⟩
  obtain ⟨Pz, hPz⟩ := (mem_lifts _).1 hlift
  obtain ⟨k, hk⟩ := hP r
  set Lz : ℤ[X] := C (D : ℤ) * X + C (r : ℤ) with hLz
  have hdvd := sub_dvd_eval_sub Lz (C (r : ℤ)) (Pz.map C)
  have h1 : (Pz.map C).eval Lz = Pz.comp Lz := by rw [eval_map]; rfl
  have h2 : (Pz.map C).eval (C (r : ℤ)) = C (Pz.eval (r : ℤ)) := by
    rw [eval_map, eval₂_at_apply]
  have h3 : Lz - C (r : ℤ) = C (D : ℤ) * X := by simp [Lz]
  rw [h1, h2, h3] at hdvd
  obtain ⟨U, hU⟩ := hdvd
  have hPr : ((Pz.eval (r : ℤ) : ℤ) : ℚ) = (D : ℚ) * k := by
    have := eval_intCast_map (Int.castRingHom ℚ) Pz (r : ℤ)
    rw [hPz] at this
    simp only [eq_intCast, Int.cast_id] at this
    rw [← this, eval_mul, eval_C, hk]
  have hmap := congrArg (Polynomial.map (Int.castRingHom ℚ)) hU
  rw [Polynomial.map_sub, map_comp, hPz, Polynomial.map_C, Polynomial.map_mul,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X] at hmap
  have hLmap : Lz.map (Int.castRingHom ℚ) = C (D : ℚ) * X + C (r : ℚ) := by
    simp [Lz]
  rw [hLmap, mul_comp, C_comp] at hmap
  simp only [eq_intCast] at hmap
  rw [hPr] at hmap
  refine ⟨C k + X * U, ?_⟩
  have hD0 : (C (D : ℚ) : ℚ[X]) ≠ 0 := by
    rw [Ne, C_eq_zero]; exact_mod_cast (show D ≠ 0 by omega)
  apply mul_left_cancel₀ hD0
  have : C (D : ℚ) * P.comp (C (D : ℚ) * X + C (r : ℚ)) =
      C ((D : ℚ) * k) + C ((D : ℤ) : ℚ) * X * U.map (Int.castRingHom ℚ) := by
    rw [← hmap]; ring
  rw [this]
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  simp only [eq_intCast, C_mul]
  push_cast
  ring

/-- Part 1: the integer polynomial `Q_r(v) = P(D v + r)`, same degree, positive leading
coefficient. -/
theorem exists_int_shift (P : ℚ[X]) (hP : IntValued P) (D : ℕ) (hD : IsCommonDenom D P)
    (hlead : 0 < P.leadingCoeff) (r : ℕ) :
    ∃ Q : ℤ[X], (∀ v : ℤ, ((Q.eval v : ℤ) : ℚ) = P.eval ((D : ℚ) * v + r)) ∧
      Q.natDegree = P.natDegree ∧ 0 < Q.leadingCoeff := by
  obtain ⟨Q, hQ⟩ := exists_int_shift_map P hP D hD r
  have hinj : Function.Injective (Int.castRingHom ℚ) := RingHom.injective_int _
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by have := hD.1; omega)
  refine ⟨Q, fun v => ?_, ?_, ?_⟩
  · have := eval_intCast_map (Int.castRingHom ℚ) Q v
    rw [hQ, eval_comp] at this
    simp only [eq_intCast, Int.cast_id] at this
    rw [← this]; simp
  · rw [← natDegree_map_eq_of_injective hinj, hQ, natDegree_comp, natDegree_linear hD0, mul_one]
  · have h := leadingCoeff_map_of_injective hinj Q
    rw [hQ, leadingCoeff_comp (by rw [natDegree_linear hD0]; exact one_ne_zero),
      leadingCoeff_linear hD0] at h
    simp only [eq_intCast] at h
    have : (0 : ℚ) < (Q.leadingCoeff : ℚ) := by
      rw [← h]; exact mul_pos hlead (pow_pos (by exact_mod_cast
        (show 0 < D by have := hD.1; omega)) _)
    exact_mod_cast this

/-! ## Counting lemmas -/

/-- splitting `[0, D K)` into the `D` progressions `D v + r`, `v < K`. -/
lemma card_filter_range_mul (p : ℕ → Prop) [DecidablePred p] (D K : ℕ) :
    ((range (D * K)).filter p).card
      = ∑ r ∈ range D, ((range K).filter (fun v => p (D * v + r))).card := by
  simp only [card_filter]
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [sum_range_succ (n := K)]
    rw [sum_add_distrib]

/-- one exponent for finitely many power-saving bounds (in a real variable `y ≥ 2`). -/
lemma uniform_bounds (F : ℕ → ℝ → ℝ) (s : Finset ℕ)
    (h : ∀ r ∈ s, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y → |F r y| ≤ C * y ^ (1 - c)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ r ∈ s, ∀ y : ℝ, 2 ≤ y → |F r y| ≤ C * y ^ (1 - c) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, 0, le_rfl, by simp⟩
  | insert j s hj ih =>
    obtain ⟨c₁, hc₁, hc₁1, C₁, hC₁0, h₁⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    obtain ⟨c₂, hc₂, C₂, h₂⟩ := h j (mem_insert_self j s)
    refine ⟨min c₁ c₂, lt_min hc₁ hc₂, (min_le_left _ _).trans hc₁1, max C₁ C₂,
      le_max_of_le_left hC₁0, ?_⟩
    intro i hi y hy
    have hy1 : (1 : ℝ) ≤ y := by linarith
    have hmono : ∀ c, min c₁ c₂ ≤ c → y ^ (1 - c) ≤ y ^ (1 - min c₁ c₂) :=
      fun c hc => Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
    have hM : 0 ≤ max C₁ C₂ := le_max_of_le_left hC₁0
    have hpos : ∀ c : ℝ, 0 ≤ y ^ (1 - c) := fun c => Real.rpow_nonneg (show (0 : ℝ) ≤ y by linarith) _
    rcases mem_insert.1 hi with rfl | hi
    · calc |F i y| ≤ C₂ * y ^ (1 - c₂) := h₂ y hy
        _ ≤ max C₁ C₂ * y ^ (1 - c₂) := mul_le_mul_of_nonneg_right (le_max_right _ _) (hpos _)
        _ ≤ max C₁ C₂ * y ^ (1 - min c₁ c₂) :=
          mul_le_mul_of_nonneg_left (hmono _ (min_le_right _ _)) hM
    · calc |F i y| ≤ C₁ * y ^ (1 - c₁) := h₁ i hi y hy
        _ ≤ max C₁ C₂ * y ^ (1 - min c₁ c₂) :=
          mul_le_mul (le_max_left _ _) (hmono _ (min_le_left _ _)) (hpos _) hM

/-- `#{v < K : q v}` against `cntInt` at `K`: they differ by at most `1`. -/
lemma card_range_vs_cntInt (b m : ℕ) (Pz : ℤ → ℤ) (a : ℤ) (K : ℕ) :
    |(((range K).filter (fun v : ℕ => (sb b (Pz v) : ℤ) ≡ a [ZMOD m])).card : ℝ)
        - (cntInt b m Pz a (K : ℝ) : ℝ)| ≤ 1 := by
  classical
  rw [cntInt_nat b m Pz a K (fun v : ℕ => (sb b (Pz v) : ℤ) ≡ a [ZMOD m]) (fun _ => Iff.rfl)]
  rw [card_filter, card_filter, sum_range_succ]
  push_cast
  rw [abs_le]
  constructor <;> split_ifs <;> norm_num

/-! ## Part 2: the transfer from `ℤ[X]` counts to integer-valued `P ∈ ℚ[X]` -/

/-- General transfer (gap M3). If every `Q ∈ ℤ[X]` of the degree of `P` with positive leading
coefficient satisfies the integer-count law with main term `x/m · #{r < g : Q(r) ≡ a (g)}` and a
power-saving error, then the integer-valued `P ∈ ℚ[X]` (common denominator `D`) satisfies the
law of `cor:res` with main term `x/(m D) · #{r < D g : P(r) ≡ a (g)}` and a power-saving error. -/
theorem transfer_Q (b m g : ℕ) (hm : 1 ≤ m) (a : ℤ) (P : ℚ[X]) (hP : IntValued P)
    (hlead : 0 < P.leadingCoeff) (D : ℕ) (hD : IsCommonDenom D P)
    (hZ : ∀ Q : ℤ[X], Q.natDegree = P.natDegree → 0 < Q.leadingCoeff →
      ∃ c' : ℝ, 0 < c' ∧ ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
        |(cntInt b m (fun n => Q.eval n) a x : ℝ)
            - x / m * resCount (fun n => Q.eval n) a g g| ≤ C * x ^ (1 - c')) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |(cntInt b m (evalZ P) a x : ℝ) - x / (m * D) * resCount (evalZ P) a g (D * g)|
        ≤ C * x ^ (1 - c') := by
  classical
  have hD1 : 1 ≤ D := hD.1
  choose Q hQeval hQdeg hQlead using exists_int_shift P hP D hD hlead
  have hval : ∀ r v : ℕ, evalZ P ((D * v + r : ℕ) : ℤ) = (Q r).eval (v : ℤ) := by
    intro r v
    unfold evalZ
    rw [show ((((D * v + r : ℕ) : ℤ)) : ℚ) = (D : ℚ) * ((v : ℤ) : ℚ) + r by push_cast; ring,
      ← hQeval r v, Int.floor_intCast]
  obtain ⟨c, hc, hc1, C, hC0, hC⟩ := uniform_bounds
    (fun r y => (cntInt b m (fun n => (Q r).eval n) a y : ℝ)
      - y / m * resCount (fun n => (Q r).eval n) a g g) (range D)
    (fun r _ => hZ (Q r) (hQdeg r) (hQlead r))
  refine ⟨c, hc, D * C + (3 * D + 2 * D * g + 1), fun x hx => ?_⟩
  set X := ⌊x⌋₊ with hXdef
  set K := X / D with hKdef
  have hXx : (X : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxX : x < (X : ℝ) + 1 := Nat.lt_floor_add_one x
  have hdiv : D * K + X % D = X := Nat.div_add_mod X D
  have hmod : X % D < D := Nat.mod_lt X (by omega)
  have hxp1 : 1 ≤ x ^ (1 - c) := Real.one_le_rpow (by linarith) (by linarith)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  -- the count of `P`
  have hfl : cntInt b m (evalZ P) a x = cntInt b m (evalZ P) a (X : ℝ) := by
    unfold cntInt; rw [Nat.floor_natCast]
  have hcnt := cntInt_nat b m (evalZ P) a X
    (fun n : ℕ => (sb b (evalZ P n) : ℤ) ≡ a [ZMOD m]) (fun _ => Iff.rfl)
  rw [← hfl] at hcnt
  have hsplit : ((range (X + 1)).filter (fun n : ℕ => (sb b (evalZ P n) : ℤ) ≡ a [ZMOD m])).card
      = ((range (D * K)).filter (fun n : ℕ => (sb b (evalZ P n) : ℤ) ≡ a [ZMOD m])).card
      + ((range (X % D + 1)).filter
          (fun j : ℕ => (sb b (evalZ P ((D * K + j : ℕ) : ℤ)) : ℤ) ≡ a [ZMOD m])).card := by
    simp only [card_filter]
    rw [show X + 1 = D * K + (X % D + 1) by omega, sum_range_add]
  have hT : (((range (X % D + 1)).filter
      (fun j : ℕ => (sb b (evalZ P ((D * K + j : ℕ) : ℤ)) : ℤ) ≡ a [ZMOD m])).card : ℝ) ≤ D := by
    have := card_filter_le (range (X % D + 1))
      (fun j : ℕ => (sb b (evalZ P ((D * K + j : ℕ) : ℤ)) : ℤ) ≡ a [ZMOD m])
    rw [card_range] at this
    exact_mod_cast (show _ ≤ D by omega)
  have hmain : ((range (D * K)).filter (fun n : ℕ => (sb b (evalZ P n) : ℤ) ≡ a [ZMOD m])).card
      = ∑ r ∈ range D, ((range K).filter
          (fun v : ℕ => (sb b ((Q r).eval (v : ℤ)) : ℤ) ≡ a [ZMOD m])).card := by
    rw [card_filter_range_mul]
    refine sum_congr rfl (fun r _ => congrArg card (filter_congr (fun v _ => ?_)))
    rw [hval]
  have hres : resCount (evalZ P) a g (D * g)
      = ∑ r ∈ range D, resCount (fun n => (Q r).eval n) a g g := by
    unfold resCount
    rw [card_filter_range_mul]
    refine sum_congr rfl (fun r _ => congrArg card (filter_congr (fun v _ => ?_)))
    rw [hval]
  have hR : ∀ r, (resCount (fun n => (Q r).eval n) a g g : ℝ) ≤ g := by
    intro r; unfold resCount
    have := card_filter_le (range g) (fun v : ℕ => (Q r).eval (v : ℤ) ≡ a [ZMOD g])
    rw [card_range] at this; exact_mod_cast this
  have hKx : (K : ℝ) ≤ x := le_trans (by exact_mod_cast Nat.div_le_self X D) hXx
  have hpos : 0 ≤ C * x ^ (1 - c) := by positivity
  have hper : ∀ r ∈ range D, |(((range K).filter
        (fun v : ℕ => (sb b ((Q r).eval (v : ℤ)) : ℤ) ≡ a [ZMOD m])).card : ℝ)
      - K / m * resCount (fun n => (Q r).eval n) a g g| ≤ C * x ^ (1 - c) + (1 + g) := by
    intro r hr
    have hR0 : (0 : ℝ) ≤ resCount (fun n => (Q r).eval n) a g g := Nat.cast_nonneg _
    by_cases hK2 : 2 ≤ K
    · have h1 : |(cntInt b m (fun n => (Q r).eval n) a (K : ℝ) : ℝ)
          - (K : ℝ) / m * resCount (fun n => (Q r).eval n) a g g| ≤ C * (K : ℝ) ^ (1 - c) :=
        hC r hr (K : ℝ) (by exact_mod_cast hK2)
      have h2 : |(((range K).filter
          (fun v : ℕ => (sb b ((Q r).eval (v : ℤ)) : ℤ) ≡ a [ZMOD m])).card : ℝ)
          - (cntInt b m (fun n => (Q r).eval n) a (K : ℝ) : ℝ)| ≤ 1 :=
        card_range_vs_cntInt b m (fun n => (Q r).eval n) a K
      have h3 : (K : ℝ) ^ (1 - c) ≤ x ^ (1 - c) :=
        Real.rpow_le_rpow (by positivity) hKx (by linarith)
      have h4 : C * (K : ℝ) ^ (1 - c) ≤ C * x ^ (1 - c) := mul_le_mul_of_nonneg_left h3 hC0
      have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · have hK1 : K ≤ 1 := by omega
      have hcard : (((range K).filter
          (fun v : ℕ => (sb b ((Q r).eval (v : ℤ)) : ℤ) ≡ a [ZMOD m])).card : ℝ) ≤ 1 := by
        have := card_filter_le (range K)
          (fun v : ℕ => (sb b ((Q r).eval (v : ℤ)) : ℤ) ≡ a [ZMOD m])
        rw [card_range] at this
        exact_mod_cast (show _ ≤ 1 by omega)
      have hKm : (K : ℝ) / m ≤ 1 := by
        rw [div_le_one hm0]
        exact_mod_cast (show K ≤ m by omega)
      have hmain0 : 0 ≤ (K : ℝ) / m * resCount (fun n => (Q r).eval n) a g g := by positivity
      have hmain1 : (K : ℝ) / m * resCount (fun n => (Q r).eval n) a g g ≤ g :=
        calc _ ≤ 1 * (resCount (fun n => (Q r).eval n) a g g : ℝ) :=
              mul_le_mul_of_nonneg_right hKm hR0
          _ ≤ g := by rw [one_mul]; exact hR r
      have hc0 : (0 : ℝ) ≤ (((range K).filter
          (fun v : ℕ => (sb b ((Q r).eval (v : ℤ)) : ℤ) ≡ a [ZMOD m])).card : ℝ) :=
        Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith
  set A : ℝ := ∑ r ∈ range D, (((range K).filter
      (fun v : ℕ => (sb b ((Q r).eval (v : ℤ)) : ℤ) ≡ a [ZMOD m])).card : ℝ) with hA
  set B : ℝ := ∑ r ∈ range D, (resCount (fun n => (Q r).eval n) a g g : ℝ) with hB
  have hB0 : 0 ≤ B := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hBle : B ≤ D * g := by
    calc B ≤ ∑ r ∈ range D, (g : ℝ) := sum_le_sum (fun r _ => hR r)
      _ = D * g := by simp
  have hErr : |A - K / m * B| ≤ D * (C * x ^ (1 - c) + (1 + g)) := by
    rw [hA, hB, mul_sum, ← sum_sub_distrib]
    calc _ ≤ ∑ r ∈ range D, |(((range K).filter
            (fun v : ℕ => (sb b ((Q r).eval (v : ℤ)) : ℤ) ≡ a [ZMOD m])).card : ℝ)
            - K / m * resCount (fun n => (Q r).eval n) a g g| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ range D, (C * x ^ (1 - c) + (1 + g)) := sum_le_sum hper
      _ = D * (C * x ^ (1 - c) + (1 + g)) := by rw [sum_const, card_range, nsmul_eq_mul]
  have hKD : |(K : ℝ) / m - x / (m * D)| ≤ 1 := by
    have hD0 : (0 : ℝ) < D := by linarith
    have e1 : (K : ℝ) / m - x / (m * D) = (D * K - x) / (m * D) := by
      field_simp
    have hlo : (D : ℝ) * K ≤ x := by
      have : ((D * K : ℕ) : ℝ) ≤ X := by exact_mod_cast (show D * K ≤ X by omega)
      push_cast at this; linarith
    have hhi : x < (D : ℝ) * K + D := by
      have : (X : ℝ) + 1 ≤ ((D * K + D : ℕ) : ℝ) := by
        exact_mod_cast (show X + 1 ≤ D * K + D by omega)
      push_cast at this; linarith
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hmD : (D : ℝ) ≤ m * D := by
      have := mul_le_mul_of_nonneg_right hm1 hD0.le; linarith
    rw [e1, abs_div, abs_of_pos (show (0 : ℝ) < m * D by positivity),
      div_le_one (show (0 : ℝ) < m * D by positivity), abs_le]
    constructor <;> linarith
  have hBterm : |((K : ℝ) / m - x / (m * D)) * B| ≤ D * g := by
    rw [abs_mul, abs_of_nonneg hB0]
    calc _ ≤ 1 * B := mul_le_mul_of_nonneg_right hKD hB0
      _ ≤ D * g := by rw [one_mul]; exact hBle
  rw [hcnt, hsplit, Nat.cast_add, hmain, hres, Nat.cast_sum, Nat.cast_sum, ← hA, ← hB]
  set T : ℝ := (((range (X % D + 1)).filter
      (fun j : ℕ => (sb b (evalZ P ((D * K + j : ℕ) : ℤ)) : ℤ) ≡ a [ZMOD m])).card : ℝ) with hTdef
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  set i0 : ℝ := if (sb b (evalZ P ((0 : ℕ) : ℤ)) : ℤ) ≡ a [ZMOD m] then 1 else 0 with hi0
  have hi : 0 ≤ i0 ∧ i0 ≤ 1 := by simp only [hi0]; split_ifs <;> norm_num
  have key : A + T - i0 - x / (m * D) * B
      = (A - K / m * B) + ((K : ℝ) / m - x / (m * D)) * B + T - i0 := by ring
  rw [key]
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hDg : 0 ≤ (D : ℝ) * g := by positivity
  have hfin : (D : ℝ) * (C * x ^ (1 - c) + (1 + g)) + D * g + D + 1
      ≤ (D * C + (3 * D + 2 * D * g + 1)) * x ^ (1 - c) := by
    have : (2 * D + 2 * D * g + 1 : ℝ) ≤ (3 * D + 2 * D * g + 1) * x ^ (1 - c) := by
      nlinarith
    nlinarith
  rw [abs_le] at hErr hBterm ⊢
  constructor <;> linarith [hErr.1, hErr.2, hBterm.1, hBterm.2, hi.1, hi.2]

/-- every `P ∈ ℚ[X]` has a common denominator (the product of the denominators of its
coefficients). -/
lemma exists_commonDenom (P : ℚ[X]) : ∃ D : ℕ, IsCommonDenom D P := by
  refine ⟨∏ i ∈ range (P.natDegree + 1), (P.coeff i).den, ?_, fun i => ?_⟩
  · exact Finset.prod_pos (fun i _ => Nat.pos_of_ne_zero (P.coeff i).den_nz)
  · by_cases hi : i ∈ range (P.natDegree + 1)
    · refine ⟨(P.coeff i).num * ∏ j ∈ (range (P.natDegree + 1)).erase i, ((P.coeff j).den : ℤ),
        ?_⟩
      rw [← Finset.mul_prod_erase _ _ hi]
      push_cast
      calc ((P.coeff i).den * ∏ j ∈ (range (P.natDegree + 1)).erase i, ((P.coeff j).den : ℚ))
            * P.coeff i
          = (P.coeff i * (P.coeff i).den)
              * ∏ j ∈ (range (P.natDegree + 1)).erase i, ((P.coeff j).den : ℚ) := by ring
        _ = _ := by rw [Rat.mul_den_eq_num]
    · have : P.coeff i = 0 :=
        coeff_eq_zero_of_natDegree_lt (by simp only [mem_range] at hi; omega)
      exact ⟨0, by simp [this]⟩

/-- `#{r < L : Q(r) ≡ a (mod 1)} = L`. -/
lemma resCount_one (Pz : ℤ → ℤ) (a : ℤ) (L : ℕ) : resCount Pz a 1 L = L := by
  unfold resCount
  rw [filter_true_of_mem (fun r _ => by simp [Int.ModEq]), card_range]

/-- Gap M3, `g = 1`: the integer half of `res_coprime` for integer-valued `P ∈ ℚ[X]`, with a
power-saving error (from `res_coprime_int_rate` and `transfer_Q`). -/
theorem res_coprime_int_Q (b : ℕ) (hb : 2 ≤ b) (m : ℕ) (hm : 2 ≤ m)
    (hcop : Nat.Coprime m (b - 1)) (a : ℤ) (P : ℚ[X]) (hP : IntValued P)
    (hd : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |(cntInt b m (evalZ P) a x : ℝ) - x / m| ≤ C * x ^ (1 - c') := by
  obtain ⟨D, hD⟩ := exists_commonDenom P
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by have := hD.1; omega)
  obtain ⟨c, hc, C, hC⟩ := transfer_Q b m 1 (by omega) a P hP hlead D hD
    (fun Q hQd hQl => by
      obtain ⟨c, hc, C, hC⟩ := res_coprime_int_rate b hb Q (hQd ▸ hd) hQl m hm hcop a
      refine ⟨c, hc, C, fun x hx => ?_⟩
      rw [resCount_one]; push_cast; rw [mul_one]; exact hC x hx)
  refine ⟨c, hc, C, fun x hx => ?_⟩
  have h := hC x hx
  rw [resCount_one, mul_one] at h
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have : x / (m * D) * (D : ℕ) = x / m := by field_simp
  rwa [this] at h

/-- Gap M3, resonant case: the `ℤ[X]` resonant law (the statement `res_integers_Z` being proved
separately, here a hypothesis for the fixed `b, m, a`) gives `res_integers` for every
integer-valued `P ∈ ℚ[X]` and every common denominator `D`. -/
theorem res_integers_of_Z (b : ℕ) (m : ℕ) (hm : 2 ≤ m) (a : ℤ)
    (hZ : ∀ Q : ℤ[X], 1 ≤ Q.natDegree → 0 < Q.leadingCoeff →
      ∃ c' : ℝ, 0 < c' ∧ ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
        |(cntInt b m (fun n => Q.eval n) a x : ℝ)
            - x / m * resCount (fun n => Q.eval n) a (Nat.gcd m (b - 1)) (Nat.gcd m (b - 1))|
          ≤ C * x ^ (1 - c'))
    (P : ℚ[X]) (hP : IntValued P) (hd : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (D : ℕ) (hD : IsCommonDenom D P) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |(cntInt b m (evalZ P) a x : ℝ)
          - x / (m * D) * resCount (evalZ P) a (Nat.gcd m (b - 1)) (D * Nat.gcd m (b - 1))|
        ≤ C * x ^ (1 - c') :=
  transfer_Q b m (Nat.gcd m (b - 1)) (by omega) a P hP hlead D hD
    (fun Q hQd hQl => hZ Q (hQd ▸ hd) hQl)

/-- the full `H4P.Spec.res_coprime` (both halves, integer-valued `P ∈ ℚ[X]` for the integer
count), from `res_coprime_int_Q` and `res_coprime_Z`. -/
theorem res_coprime_full (b : ℕ) (hb : 2 ≤ b) (m : ℕ) (hm : 2 ≤ m)
    (hcop : Nat.Coprime m (b - 1)) (a : ℤ) :
    (∀ P : ℚ[X], IntValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
      ∃ c' : ℝ, 0 < c' ∧ ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
        |(cntInt b m (evalZ P) a x : ℝ) - x / m| ≤ C * x ^ (1 - c')) ∧
    (∀ P : ℤ[X], 1 ≤ P.natDegree → 0 < P.leadingCoeff →
      ∃ c' : ℝ, 0 < c' ∧ ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
        |(cntPrime b m (fun n => P.eval n) a x : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) / m|
          ≤ C * x ^ (1 - c')) :=
  ⟨fun P hP hd hlead => res_coprime_int_Q b hb m hm hcop a P hP hd hlead,
   (res_coprime_Z b hb m hm hcop a).2⟩

end H4P.Spec

#print axioms H4P.Spec.exists_int_shift
#print axioms H4P.Spec.transfer_Q
#print axioms H4P.Spec.res_coprime_int_Q
#print axioms H4P.Spec.res_integers_of_Z
#print axioms H4P.Spec.res_coprime_full
