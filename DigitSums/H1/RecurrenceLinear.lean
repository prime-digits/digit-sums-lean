import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace RecurrenceLinearAux

lemma dnint_le_abs_sub (a : ℝ) (n : ℤ) : Spec.dnint a ≤ |a - n| := by
  unfold Spec.dnint; exact round_le a n

lemma dnint_nonneg (a : ℝ) : 0 ≤ Spec.dnint a := by
  unfold Spec.dnint; exact abs_nonneg _

lemma dnint_sub_le (a b : ℝ) : Spec.dnint (a - b) ≤ Spec.dnint a + Spec.dnint b := by
  calc Spec.dnint (a - b) ≤ |(a - b) - ((round a - round b : ℤ) : ℝ)| := dnint_le_abs_sub _ _
    _ = |(a - round a) - (b - round b)| := by congr 1; push_cast; ring
    _ ≤ |a - round a| + |b - round b| := abs_sub _ _
    _ = Spec.dnint a + Spec.dnint b := rfl

/-- Two hits in the same class mod `r` at distance at most `r/(2u)` are at index distance
at most `2E/u`. -/
lemma close_of_same_window (β c E : ℝ) (r : ℕ) (hr : 1 ≤ r)
    (hE : E < 1/4) (x y m : ℤ) (hm : y - x = r * m)
    (hx : Spec.dnint (β * x + c) ≤ E) (hy : Spec.dnint (β * y + c) ≤ E)
    (hu : 0 < Spec.dnint (r * β))
    (hxy : |((y:ℝ) - x)| ≤ r / (2 * Spec.dnint (r * β))) :
    |(m:ℝ)| * Spec.dnint (r * β) ≤ 2 * E := by
  set u := Spec.dnint (r * β) with hu_def
  have hrpos : (0:ℝ) < r := by exact_mod_cast hr
  have hmr : ((y:ℝ) - x) = r * m := by exact_mod_cast hm
  have hmu : |(m:ℝ)| * u ≤ 1/2 := by
    have h1 : |(y:ℝ) - x| = r * |(m:ℝ)| := by rw [hmr, abs_mul, abs_of_pos hrpos]
    rw [h1, le_div_iff₀ (by positivity)] at hxy
    have h2 : (r:ℝ) * (2 * (|(m:ℝ)| * u)) ≤ r * 1 := by linarith
    have h3 := le_of_mul_le_mul_left h2 hrpos
    linarith
  set N := round ((r:ℝ) * β)
  set n1 := round (β * x + c)
  set n2 := round (β * y + c)
  have hud : u = |(r:ℝ) * β - N| := rfl
  have hxd : Spec.dnint (β * x + c) = |β * x + c - n1| := rfl
  have hyd : Spec.dnint (β * y + c) = |β * y + c - n2| := rfl
  have hI : (((n2 - n1 - m * N : ℤ)) : ℝ)
      = m * ((r:ℝ) * β - N) - ((β * y + c) - n2) + ((β * x + c) - n1) := by
    push_cast
    linear_combination β * hmr
  have habs : |(((n2 - n1 - m * N : ℤ)) : ℝ)| < 1 := by
    rw [hI]
    calc |(m:ℝ) * ((r:ℝ) * β - N) - ((β * y + c) - n2) + ((β * x + c) - n1)|
        ≤ |(m:ℝ) * ((r:ℝ) * β - N) - ((β * y + c) - n2)| + |(β * x + c) - n1| := abs_add_le _ _
      _ ≤ |(m:ℝ) * ((r:ℝ) * β - N)| + |(β * y + c) - n2| + |(β * x + c) - n1| := by
          gcongr; exact abs_sub _ _
      _ = |(m:ℝ)| * u + Spec.dnint (β * y + c) + Spec.dnint (β * x + c) := by
          rw [abs_mul, hud, hxd, hyd]
      _ < 1 := by linarith
  have hI0 : (n2 - n1 - m * N : ℤ) = 0 := by
    have : |(n2 - n1 - m * N : ℤ)| < 1 := by exact_mod_cast habs
    exact Int.abs_lt_one_iff.mp this
  have hI0' : (((n2 - n1 - m * N : ℤ)) : ℝ) = 0 := by rw [hI0]; simp
  rw [hI] at hI0'
  have hmv : (m:ℝ) * ((r:ℝ) * β - N) = ((β * y + c) - n2) - ((β * x + c) - n1) := by linarith
  calc |(m:ℝ)| * u = |(m:ℝ) * ((r:ℝ) * β - N)| := by rw [abs_mul, hud]
    _ = |((β * y + c) - n2) - ((β * x + c) - n1)| := by rw [hmv]
    _ ≤ |(β * y + c) - n2| + |(β * x + c) - n1| := abs_sub _ _
    _ ≤ 2 * E := by rw [← hxd, ← hyd]; linarith

/-- Counting bound for hits when `0 < u = ‖rβ‖ ≤ 2E`. -/
lemma card_bound (X E β c x0 : ℝ) (r : ℕ) (hr : 1 ≤ r) (hu : 0 < Spec.dnint (r * β))
    (hu2 : Spec.dnint (r * β) ≤ 2 * E) (hE : E < 1/4) (hX : 0 ≤ X)
    (S : Finset ℤ)
    (hS : ∀ x ∈ S, x0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ x0 + X ∧ Spec.dnint (β * x + c) ≤ E) :
    (S.card : ℝ) ≤ 12 * E * X + 6 * r * E / Spec.dnint (r * β) := by
  set u := Spec.dnint (r * β) with hu_def
  have hrpos : (0:ℝ) < r := by exact_mod_cast hr
  have hrposZ : (0:ℤ) < r := by exact_mod_cast hr
  have hEpos : 0 < E := by linarith
  set ℓ : ℝ := r / (2 * u) with hℓ
  have hℓpos : 0 < ℓ := by positivity
  set K : ℤ := ⌊X / ℓ⌋ with hK
  set M : ℤ := ⌊2 * E / u⌋ with hM
  have hA1 : 1 ≤ 2 * E / u := by rw [le_div_iff₀ hu]; linarith
  have hM0 : 0 ≤ M := Int.floor_nonneg.mpr (by linarith)
  have hK0 : 0 ≤ K := Int.floor_nonneg.mpr (by positivity)
  let f : ℤ → ℤ × ℤ := fun x => (⌊((x:ℝ) - x0) / ℓ⌋, x % (r:ℤ))
  let t : Finset (ℤ × ℤ) := (Icc 0 K) ×ˢ (Ico 0 (r:ℤ))
  have hmaps : ∀ a ∈ S, f a ∈ t := by
    intro a ha
    obtain ⟨h1, h2, _⟩ := hS a ha
    simp only [t, f, mem_product, mem_Icc, mem_Ico]
    refine ⟨⟨Int.floor_nonneg.mpr (div_nonneg (by linarith) hℓpos.le), ?_⟩,
      Int.emod_nonneg _ hrposZ.ne', Int.emod_lt_of_pos _ hrposZ⟩
    exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hℓpos.le)
  have hfib : ∀ b ∈ t, #{a ∈ S | f a = b} ≤ (2 * M + 1).toNat := by
    intro b _
    set F := S.filter (fun a => f a = b) with hF
    rcases F.eq_empty_or_nonempty with hFe | ⟨x1, hx1⟩
    · rw [hFe]; simp
    have hx1' := (mem_filter.mp hx1)
    have key : ∀ y ∈ F, (r:ℤ) ∣ y - x1 ∧ (y - x1) / r ∈ Icc (-M) M := by
      intro y hy
      have hy' := mem_filter.mp hy
      have hfe : f y = f x1 := by rw [hy'.2, hx1'.2]
      simp only [f, Prod.mk.injEq] at hfe
      have hdvd : (r:ℤ) ∣ y - x1 := Int.ModEq.dvd hfe.2.symm
      refine ⟨hdvd, ?_⟩
      set m := (y - x1) / r
      have hm : y - x1 = r * m := (Int.mul_ediv_cancel' hdvd).symm
      have hwin : |((y:ℝ) - x1)| ≤ r / (2 * u) := by
        have h := Int.abs_sub_lt_one_of_floor_eq_floor hfe.1
        have : ((y:ℝ) - x0) / ℓ - ((x1:ℝ) - x0) / ℓ = ((y:ℝ) - x1) / ℓ := by ring
        rw [this, abs_div, abs_of_pos hℓpos, div_lt_one hℓpos] at h
        exact h.le
      have hcl := close_of_same_window β c E r hr hE x1 y m hm (hS x1 hx1'.1).2.2
        (hS y hy'.1).2.2 hu hwin
      have hmle : |(m:ℝ)| ≤ 2 * E / u := by rw [le_div_iff₀ hu]; exact hcl
      have hmM : |m| ≤ M := by
        apply Int.le_floor.mpr; push_cast; exact hmle
      rw [mem_Icc]; constructor <;> [linarith [neg_abs_le m]; linarith [le_abs_self m]]
    have hinj : Set.InjOn (fun y : ℤ => (y - x1) / (r:ℤ)) (F : Set ℤ) := by
      intro y1 hy1 y2 hy2 heq
      have e1 := Int.mul_ediv_cancel' (key y1 hy1).1
      have e2 := Int.mul_ediv_cancel' (key y2 hy2).1
      simp only at heq
      rw [heq] at e1
      linarith
    have hle := card_le_card_of_injOn (fun y : ℤ => (y - x1) / (r:ℤ))
      (t := Icc (-M) M) (fun y hy => (key y hy).2) hinj
    rw [Int.card_Icc] at hle
    have : M + 1 - -M = 2 * M + 1 := by ring
    rw [this] at hle
    exact hle
  have hcard := card_le_mul_card_image_of_maps_to hmaps _ hfib
  have htcard : #t = (K + 1).toNat * r := by
    simp only [t, card_product, Int.card_Icc, Int.card_Ico, sub_zero, sub_neg_eq_add]
    congr 1
  rw [htcard] at hcard
  have hcardR : (S.card : ℝ) ≤ ((2 * M + 1 : ℤ) : ℝ) * (((K + 1 : ℤ) : ℝ) * r) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hcard
    have c1 : (((2 * M + 1).toNat : ℕ) : ℝ) = ((2 * M + 1 : ℤ) : ℝ) := by
      have : (((2 * M + 1).toNat : ℕ) : ℤ) = 2 * M + 1 := Int.toNat_of_nonneg (by linarith)
      exact_mod_cast this
    have c2 : (((K + 1).toNat : ℕ) : ℝ) = ((K + 1 : ℤ) : ℝ) := by
      have : (((K + 1).toNat : ℕ) : ℤ) = K + 1 := Int.toNat_of_nonneg (by linarith)
      exact_mod_cast this
    rw [Nat.cast_mul, Nat.cast_mul, c1, c2] at h
    exact h
  have hMle : (M:ℝ) ≤ 2 * E / u := Int.floor_le _
  have hKle : (K:ℝ) ≤ X / ℓ := Int.floor_le _
  have hXl : X / ℓ = 2 * u * X / r := by rw [hℓ]; field_simp
  push_cast at hcardR
  have hM0R : (0:ℝ) ≤ M := by exact_mod_cast hM0
  have hK0R : (0:ℝ) ≤ K := by exact_mod_cast hK0
  have step1 : ((2:ℝ) * M + 1) * ((K + 1) * r) ≤ (3 * (2 * E / u)) * ((X / ℓ + 1) * r) := by
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · linarith
    · apply mul_le_mul_of_nonneg_right _ hrpos.le; linarith
  have step2 : (3 * (2 * E / u)) * ((X / ℓ + 1) * r) = 12 * E * X + 6 * r * E / u := by
    rw [hXl]; field_simp; ring
  linarith

/-- Pigeonhole: two hits at distance less than `2T`. -/
lemma gap_exists (X T x0 : ℝ) (hT : 0 < T) (hX : 2 * T < X) (S : Finset ℤ)
    (hS : ∀ x ∈ S, x0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ x0 + X) (hcard : X / T ≤ (S.card : ℝ)) :
    ∃ x ∈ S, ∃ y ∈ S, x < y ∧ ((y:ℝ) - x) < 2 * T := by
  set K : ℤ := ⌊X / (2 * T)⌋ with hK
  have hK0 : 0 ≤ K := Int.floor_nonneg.mpr (div_nonneg (by linarith) (by linarith))
  let g : ℤ → ℤ := fun x => ⌊((x:ℝ) - x0) / (2 * T)⌋
  have hmaps : Set.MapsTo g (S : Set ℤ) (Icc 0 K : Finset ℤ) := by
    intro a ha
    obtain ⟨h1, h2⟩ := hS a ha
    simp only [g, coe_Icc, Set.mem_Icc]
    exact ⟨Int.floor_nonneg.mpr (div_nonneg (by linarith) (by positivity)),
      Int.floor_mono (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩
  have hlt : #(Icc 0 K) < #S := by
    rw [Int.card_Icc, sub_zero]
    have h1 : ((K + 1).toNat : ℝ) = (K:ℝ) + 1 := by
      have : ((K + 1).toNat : ℤ) = K + 1 := Int.toNat_of_nonneg (by linarith)
      exact_mod_cast this
    have h2 : (K:ℝ) ≤ X / (2 * T) := Int.floor_le _
    have h3 : X / (2 * T) + 1 < X / T := by
      have : X / T = 2 * (X / (2 * T)) := by field_simp
      rw [this]
      have : 1 < X / (2 * T) := by rw [lt_div_iff₀ (by positivity)]; linarith
      linarith
    have : ((K + 1).toNat : ℝ) < (S.card : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨x, hx, y, hy, hne, hxy⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have h := Int.abs_sub_lt_one_of_floor_eq_floor hxy
  have : ((x:ℝ) - x0) / (2 * T) - ((y:ℝ) - x0) / (2 * T) = ((x:ℝ) - y) / (2 * T) := by ring
  rw [this, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * T), div_lt_one (by positivity)] at h
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact ⟨x, hx, y, hy, hl, by rw [abs_sub_comm] at h; exact lt_of_le_of_lt (le_abs_self _) h⟩
  · exact ⟨y, hy, x, hx, hl, lt_of_le_of_lt (le_abs_self _) h⟩

end RecurrenceLinearAux

open RecurrenceLinearAux in
theorem rec_linear : ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
    ∀ (X E T β c x0 : ℝ), 2 ≤ T → 0 < E → C * T ^ 6 ≤ X → C * T ^ 6 ≤ E⁻¹ →
    ∀ S : Finset ℤ, (∀ x ∈ S, x0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ x0 + X ∧ Spec.dnint (β * x + c) ≤ E) →
      X / T ≤ (S.card : ℝ) →
      ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ C' * T ∧ Spec.dnint (k * β) ≤ C' * T ^ 2 * E / X := by
  refine ⟨100, 100, by norm_num, by norm_num, ?_⟩
  intro X E T β c x0 hT hE hX hEinv S hS hcard
  have hTpos : 0 < T := by linarith
  have hT5 : (1:ℝ) ≤ T ^ 5 := one_le_pow₀ (by linarith)
  have hT6 : T ≤ T ^ 6 := by
    have : T ^ 6 = T * T ^ 5 := by ring
    rw [this]; nlinarith
  have hP : 64 ≤ T ^ 6 := by
    have : (2:ℝ) ^ 6 ≤ T ^ 6 := pow_le_pow_left₀ (by norm_num) hT 6
    norm_num at this; linarith
  have hPE : 100 * T ^ 6 * E ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hEinv hE.le
    rwa [inv_mul_cancel₀ hE.ne'] at this
  have hEsmall : E < 1/4 := by nlinarith
  have hTE : 24 * T * E ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hT6 hE.le
    nlinarith
  have hXpos : 0 < X := by nlinarith
  have hX2T : 2 * T < X := by nlinarith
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
  refine ⟨r, hr1, by nlinarith, ?_⟩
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

end DigitSums.H1
