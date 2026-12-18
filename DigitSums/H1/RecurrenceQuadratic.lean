import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.RecurrenceLinear

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace RecurrenceQuadraticAux

open RecurrenceLinearAux

/-- The linear recurrence lemma with explicit, weak hypotheses (`X > 2T`, `24 T E ≤ 1`). -/
lemma lin_gen (X E T β c x0 : ℝ) (hT : 1 ≤ T) (hE : 0 ≤ E) (hX2T : 2 * T < X)
    (hTE : 24 * T * E ≤ 1) (S : Finset ℤ)
    (hS : ∀ x ∈ S, x0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ x0 + X ∧ Spec.dnint (β * x + c) ≤ E)
    (hcard : X / T ≤ (S.card : ℝ)) :
    ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ 2 * T ∧ Spec.dnint (r * β) ≤ 24 * T ^ 2 * E / X := by
  have hTpos : 0 < T := by linarith
  have hXpos : 0 < X := by linarith
  have hEsmall : E < 1/4 := by nlinarith
  obtain ⟨x, hx, y, hy, hxy, hyx⟩ :=
    gap_exists X T x0 hTpos hX2T S (fun z hz => ⟨(hS z hz).1, (hS z hz).2.1⟩) hcard
  set r : ℕ := (y - x).toNat with hr_def
  have hrZ : (r:ℤ) = y - x := Int.toNat_of_nonneg (by linarith)
  have hrR : (r:ℝ) = (y:ℝ) - x := by
    have : ((r:ℤ):ℝ) = ((y - x : ℤ) : ℝ) := by rw [hrZ]
    push_cast at this; exact this
  have hr1 : 1 ≤ r := by omega
  have hr2T : (r:ℝ) ≤ 2 * T := by rw [hrR]; exact hyx.le
  have hu2 : Spec.dnint (r * β) ≤ 2 * E := by
    have : (r:ℝ) * β = (β * y + c) - (β * x + c) := by rw [hrR]; ring
    rw [this]
    have := dnint_sub_le (β * y + c) (β * x + c)
    linarith [(hS x hx).2.2, (hS y hy).2.2]
  refine ⟨r, hr1, hr2T, ?_⟩
  rcases (dnint_nonneg ((r:ℝ) * β)).lt_or_eq with hu | hu
  · have hb := card_bound X E β c x0 r hr1 hu hu2 hEsmall hXpos.le S hS
    set u := Spec.dnint ((r:ℝ) * β)
    have h12 : 12 * E * X ≤ X / (2 * T) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h3 : X / (2 * T) ≤ 6 * r * E / u := by
      have : X / T = 2 * (X / (2 * T)) := by field_simp
      linarith
    have h4 : X * u ≤ 6 * r * E * (2 * T) :=
      (div_le_div_iff₀ (by positivity) hu).mp h3
    rw [le_div_iff₀ hXpos]
    have h5 : (r:ℝ) * (T * E) ≤ 2 * T * (T * E) :=
      mul_le_mul_of_nonneg_right hr2T (by positivity)
    nlinarith
  · rw [← hu]; positivity

/-- Pair counting: `|S|² ≤ ∑_h #{x ∈ S : x + h ∈ S}`. -/
lemma pair_sum (S : Finset ℤ) (L : ℤ) (hL : ∀ x ∈ S, ∀ y ∈ S, y - x ∈ Icc (-L) L) :
    (S.card : ℝ) ^ 2 ≤ ∑ h ∈ Icc (-L) L, ((S.filter (fun x => x + h ∈ S)).card : ℝ) := by
  have hmap : ((S ×ˢ S : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).MapsTo (fun p => p.2 - p.1)
      (Icc (-L) L : Finset ℤ) := by
    intro p hp
    simp only [coe_product, Set.mem_prod, mem_coe] at hp
    exact hL _ hp.1 _ hp.2
  have h1 := card_eq_sum_card_fiberwise hmap
  rw [card_product] at h1
  have h2 : ∀ h ∈ Icc (-L) L, #{p ∈ S ×ˢ S | p.2 - p.1 = h}
      ≤ #(S.filter (fun x => x + h ∈ S)) := by
    intro h _
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      have hp' := mem_filter.mp hp
      have hm := mem_product.mp hp'.1
      refine mem_filter.mpr ⟨hm.1, ?_⟩
      rw [show p.1 + h = p.2 by omega]; exact hm.2
    · intro p hp q hq hpq
      have hp' := (mem_filter.mp hp).2
      have hq' := (mem_filter.mp hq).2
      apply Prod.ext hpq
      omega
  have h3 : S.card * S.card ≤ ∑ h ∈ Icc (-L) L, #(S.filter (fun x => x + h ∈ S)) := by
    rw [h1]; exact sum_le_sum h2
  rw [sq]; exact_mod_cast h3

/-- Many indices carry a large summand. -/
lemma many_good (I : Finset ℤ) (a : ℤ → ℝ) (N θ : ℝ) (hN : 0 < N) (hθ0 : 0 ≤ θ)
    (ha : ∀ h ∈ I, a h ≤ N)
    (hsum : N ^ 2 ≤ ∑ h ∈ I, a h) (hθ : (I.card : ℝ) * θ ≤ N ^ 2 / 2) :
    N / 2 ≤ ((I.filter (fun h => θ ≤ a h)).card : ℝ) := by
  rw [← sum_filter_add_sum_filter_not I (fun h => θ ≤ a h)] at hsum
  have h1 : ∑ h ∈ I.filter (fun h => θ ≤ a h), a h
      ≤ ((I.filter (fun h => θ ≤ a h)).card : ℝ) * N := by
    have := sum_le_card_nsmul (I.filter (fun h => θ ≤ a h)) a N
      (fun h hh => ha h (mem_filter.mp hh).1)
    simpa using this
  have h2 : ∑ h ∈ I.filter (fun h => ¬ θ ≤ a h), a h ≤ (I.card : ℝ) * θ := by
    calc _ ≤ ((I.filter (fun h => ¬ θ ≤ a h)).card : ℝ) * θ := by
          have := sum_le_card_nsmul (I.filter (fun h => ¬ θ ≤ a h)) a θ
            (fun h hh => (not_le.mp (mem_filter.mp hh).2).le)
          simpa using this
      _ ≤ (I.card : ℝ) * θ := by
          apply mul_le_mul_of_nonneg_right _ hθ0
          exact_mod_cast card_filter_le I (fun h => ¬ θ ≤ a h)
  nlinarith

end RecurrenceQuadraticAux

open RecurrenceLinearAux RecurrenceQuadraticAux in
theorem rec_quadratic : ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
    ∀ (X E T β γ c x0 : ℝ), 2 ≤ T → 0 < E → C * T ^ 6 ≤ X → C * T ^ 6 ≤ E⁻¹ →
    ∀ S : Finset ℤ,
      (∀ x ∈ S, x0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ x0 + X ∧ Spec.dnint (β * x ^ 2 + γ * x + c) ≤ E) →
      X / T ≤ (S.card : ℝ) →
      ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ C' * T ^ 6 ∧ Spec.dnint (k * β) ≤ C' * T ^ 12 * E / X ^ 2 := by
  refine ⟨10000, 100000000, by norm_num, by norm_num, ?_⟩
  intro X E T β γ c x0 hT hE hX hEinv S hS hcard
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have pw : ∀ n m : ℕ, n ≤ m → T ^ n ≤ T ^ m := fun n m h => pow_le_pow_right₀ hT1 h
  have hT16 := pw 1 6 (by norm_num)
  have hT26 := pw 2 6 (by norm_num)
  have hT36 := pw 3 6 (by norm_num)
  have hT56 := pw 5 6 (by norm_num)
  have hT1012 := pw 10 12 (by norm_num)
  have hT01 := pw 0 1 (by norm_num)
  simp only [pow_one, pow_zero] at hT16 hT01
  have hPE : 10000 * T ^ 6 * E ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hEinv hE.le
    rwa [inv_mul_cancel₀ hE.ne'] at this
  have hT6pos : 0 < T ^ 6 := by positivity
  have hXpos : 0 < X := by nlinarith
  have hX1 : 1 ≤ X := by nlinarith
  -- N = |S|
  set N : ℝ := (S.card : ℝ) with hNdef
  have hXT : 0 < X / T := by positivity
  have hNpos : 0 < N := lt_of_lt_of_le hXT hcard
  -- differences
  set L : ℤ := ⌊X⌋ with hLdef
  have hLX : (L : ℝ) ≤ X := Int.floor_le X
  have hL0 : 0 ≤ L := Int.floor_nonneg.mpr hXpos.le
  have hLdiff : ∀ x ∈ S, ∀ y ∈ S, y - x ∈ Icc (-L) L := by
    intro x hx y hy
    obtain ⟨hx1, hx2, _⟩ := hS x hx
    obtain ⟨hy1, hy2, _⟩ := hS y hy
    rw [mem_Icc]
    constructor
    · have : x - y ≤ L := Int.le_floor.mpr (by push_cast; linarith)
      linarith
    · exact Int.le_floor.mpr (by push_cast; linarith)
  have hpair := pair_sum S L hLdiff
  set I : Finset ℤ := Icc (-L) L with hIdef
  have hIcard : (I.card : ℝ) ≤ 3 * X := by
    have : I.card = (L + 1 - -L).toNat := Int.card_Icc _ _
    have h2 : ((L + 1 - -L).toNat : ℤ) = 2 * L + 1 := by
      rw [Int.toNat_of_nonneg (by linarith)]; ring
    have h3 : ((I.card : ℕ) : ℝ) = 2 * (L:ℝ) + 1 := by
      rw [this]; exact_mod_cast h2
    rw [h3]; linarith
  set θ : ℝ := X / (6 * T ^ 2) with hθdef
  have hθ0 : 0 ≤ θ := by positivity
  have hθ : (I.card : ℝ) * θ ≤ N ^ 2 / 2 := by
    have hN2 : (X / T) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hXT.le hcard 2
    have e1 : (3 * X) * θ = (X / T) ^ 2 / 2 := by rw [hθdef]; field_simp; ring
    calc (I.card : ℝ) * θ ≤ (3 * X) * θ := mul_le_mul_of_nonneg_right hIcard hθ0
      _ = (X / T) ^ 2 / 2 := e1
      _ ≤ N ^ 2 / 2 := by linarith
  set a : ℤ → ℝ := fun h => ((S.filter (fun x => x + h ∈ S)).card : ℝ) with hadef
  have ha : ∀ h ∈ I, a h ≤ N := by
    intro h _
    simp only [hadef, hNdef]
    exact_mod_cast card_filter_le _ _
  have hG := many_good I a N θ hNpos hθ0 ha hpair hθ
  set G : Finset ℤ := I.filter (fun h => θ ≤ a h) with hGdef
  -- step 1: linear lemma in x for each good difference h
  have step1 : ∀ h : ℤ, ∃ r : ℕ, h ∈ G → (1 ≤ r ∧ (r:ℝ) ≤ 12 * T ^ 2 ∧
      Spec.dnint (r * (2 * (h:ℝ) * β)) ≤ 1728 * T ^ 4 * E / X) := by
    intro h
    by_cases hh : h ∈ G
    · have hhG := mem_filter.mp hh
      have hS' : ∀ x ∈ S.filter (fun x => x + h ∈ S), x0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ x0 + X ∧
          Spec.dnint ((2 * (h:ℝ) * β) * x + (β * h ^ 2 + γ * h)) ≤ 2 * E := by
        intro x hx
        have hx' := mem_filter.mp hx
        obtain ⟨h1, h2, h3⟩ := hS x hx'.1
        obtain ⟨_, _, h4⟩ := hS (x + h) hx'.2
        refine ⟨h1, h2, ?_⟩
        have e : (2 * (h:ℝ) * β) * x + (β * h ^ 2 + γ * h)
            = (β * ((x + h : ℤ) : ℝ) ^ 2 + γ * ((x + h : ℤ) : ℝ) + c)
              - (β * (x : ℝ) ^ 2 + γ * x + c) := by push_cast; ring
        rw [e]
        have := dnint_sub_le (β * ((x + h : ℤ) : ℝ) ^ 2 + γ * ((x + h : ℤ) : ℝ) + c)
          (β * (x : ℝ) ^ 2 + γ * x + c)
        linarith
      have hc' : X / (6 * T ^ 2) ≤ ((S.filter (fun x => x + h ∈ S)).card : ℝ) := hhG.2
      have c1 : 1 ≤ 6 * T ^ 2 := by nlinarith
      have c2 : 2 * (6 * T ^ 2) < X := by nlinarith
      have c3 : 24 * (6 * T ^ 2) * (2 * E) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hT26 hE.le
        nlinarith
      obtain ⟨r, h1, h2, h3⟩ := lin_gen X (2 * E) (6 * T ^ 2) (2 * (h:ℝ) * β)
        (β * h ^ 2 + γ * h) x0 c1 (by positivity) c2 c3 _ hS' hc'
      refine ⟨r, fun _ => ⟨h1, by linarith, ?_⟩⟩
      have e2 : 24 * (6 * T ^ 2) ^ 2 * (2 * E) / X = 1728 * T ^ 4 * E / X := by ring
      rw [← e2]; exact h3
    · exact ⟨1, fun h' => absurd h' hh⟩
  choose r hr using step1
  -- step 2: pigeonhole the multiplier
  set M : ℕ := ⌊12 * T ^ 2⌋₊ with hMdef
  have hM1 : 1 ≤ M := Nat.le_floor (by push_cast; nlinarith)
  have hMle : (M : ℝ) ≤ 12 * T ^ 2 := Nat.floor_le (by positivity)
  have hmaps : ∀ h ∈ G, r h ∈ Icc 1 M := by
    intro h hh
    obtain ⟨h1, h2, _⟩ := hr h hh
    exact mem_Icc.mpr ⟨h1, Nat.le_floor h2⟩
  have hne : (Icc 1 M).Nonempty := ⟨1, mem_Icc.mpr ⟨le_refl _, hM1⟩⟩
  have hb : (Icc 1 M).card • (X / (24 * T ^ 3)) ≤ (G.card : ℝ) := by
    rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    have e : 12 * T ^ 2 * (X / (24 * T ^ 3)) = X / T / 2 := by field_simp; ring
    calc (M : ℝ) * (X / (24 * T ^ 3)) ≤ 12 * T ^ 2 * (X / (24 * T ^ 3)) :=
          mul_le_mul_of_nonneg_right hMle (by positivity)
      _ = X / T / 2 := e
      _ ≤ N / 2 := by linarith
      _ ≤ G.card := hG
  obtain ⟨k, hkM, hkH⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hne hb
  have hk := mem_Icc.mp hkM
  have hkR : (k : ℝ) ≤ 12 * T ^ 2 := le_trans (by exact_mod_cast hk.2) hMle
  set H : Finset ℤ := G.filter (fun h => r h = k) with hHdef
  -- step 3: linear lemma in h
  set E2 : ℝ := 1728 * T ^ 4 * E / X with hE2def
  have hSH : ∀ h ∈ H, -X ≤ (h : ℝ) ∧ (h : ℝ) ≤ -X + 2 * X ∧
      Spec.dnint ((2 * (k:ℝ) * β) * h + 0) ≤ E2 := by
    intro h hh
    have hh' := mem_filter.mp hh
    have hI := (mem_filter.mp hh'.1).1
    have hIc := mem_Icc.mp hI
    have b1 : ((-L : ℤ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast hIc.1
    have b2 : (h : ℝ) ≤ (L : ℝ) := by exact_mod_cast hIc.2
    push_cast at b1
    refine ⟨by linarith, by linarith, ?_⟩
    obtain ⟨_, _, h3⟩ := hr h hh'.1
    rw [hh'.2] at h3
    have e : (2 * (k:ℝ) * β) * h + 0 = (k:ℝ) * (2 * (h:ℝ) * β) := by ring
    rw [e]; exact h3
  have hHc : 2 * X / (48 * T ^ 3) ≤ (H.card : ℝ) := by
    have e : 2 * X / (48 * T ^ 3) = X / (24 * T ^ 3) := by field_simp; ring
    rw [e]; exact hkH
  have d1 : 1 ≤ 48 * T ^ 3 := by nlinarith
  have d2 : 2 * (48 * T ^ 3) < 2 * X := by nlinarith
  have d3 : 24 * (48 * T ^ 3) * E2 ≤ 1 := by
    have key : 1990656 * T ^ 7 * E ≤ X := by
      have h7 : T ^ 7 * E = T * (T ^ 6 * E) := by ring
      have h8 : T * (T ^ 6 * E) ≤ T * (1 / 10000) :=
        mul_le_mul_of_nonneg_left (by linarith) hTpos.le
      nlinarith
    rw [show 24 * (48 * T ^ 3) * E2 = (1990656 * T ^ 7 * E) / X by rw [hE2def]; ring]
    exact (div_le_one hXpos).mpr key
  obtain ⟨r', hr1, hr2, hr3⟩ := lin_gen (2 * X) E2 (48 * T ^ 3) (2 * (k:ℝ) * β) 0 (-X)
    d1 (by positivity) d2 d3 H hSH hHc
  refine ⟨r' * (2 * k), ?_, ?_, ?_⟩
  · have := Nat.mul_le_mul hr1 (show 1 ≤ 2 * k by omega)
    simpa using this
  · push_cast
    have h1 : (r' : ℝ) * (2 * k) ≤ (96 * T ^ 3) * (2 * (12 * T ^ 2)) := by
      apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h2 : (96 * T ^ 3) * (2 * (12 * T ^ 2)) = 2304 * T ^ 5 := by ring
    nlinarith
  · have e : ((r' * (2 * k) : ℕ) : ℝ) * β = (r' : ℝ) * (2 * (k:ℝ) * β) := by push_cast; ring
    rw [e]
    refine le_trans hr3 ?_
    have e2 : 24 * (48 * T ^ 3) ^ 2 * E2 / (2 * X) = 47775744 * T ^ 10 * E / X ^ 2 := by
      rw [hE2def]; field_simp; ring
    rw [e2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 := mul_le_mul_of_nonneg_right hT1012 hE.le
    have h2 : 0 ≤ T ^ 12 * E := by positivity
    linarith

end DigitSums.H1
