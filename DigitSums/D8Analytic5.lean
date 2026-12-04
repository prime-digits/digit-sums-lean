import Mathlib
import DigitSums.D8Analytic4

/-!
# D8: the discrete Wiener-norm bounds of collar peeling (work package A4)

Paper: `papers/D8-central-without-note/central_without_the_note.tex`.

* Part 1: the discrete Fourier coefficients and the Wiener norm `W N f = Σ_{h<N} |f̂(h)|` on
  `ℤ/N`; `W (2^L) = D8Analytic4.wiener L` (`wiener_eq`). Linearity, Fourier inversion and
  submultiplicativity (`W_mul_le`).
* Part 2: the Wiener norm of a periodic interval indicator `1[x mod 2^w ∈ [α, α+m)]` on `ℤ/2^L`
  is at most `1 + w` (`W_interval`) — the "Dirichlet-kernel bound" of the proof of
  `pvmb-lem:collar_peel`.
* Part 3: the borrow chain `Φ(k, c, M)(x) = (-1)^{Σ_{1 ≤ m < M} c_{k+m}}` (`Phi`), its run-by-run
  decomposition, and the bound `W(Φ) ≤ (L²)^{T+1}` (`W_Phi_le`).
* Part 4: the two named hypotheses of `D8Analytic4` are proved: `collarPeelWiener`
  (`D8Analytic4.CollarPeelWiener`, pvmb-lem:collar_peel) and `collarPeelWienerDouble`
  (`D8Analytic4.CollarPeelWienerDouble`, pvcc-lem:double-collar).
-/

set_option autoImplicit false

namespace DigitSums.D8Analytic5

open Finset DigitSums.ClassicalIneq

/-! ## Part 1: Fourier coefficients and the Wiener norm on `ℤ/N` -/

/-- `f̂(h) = (1/N) Σ_{x<N} f(x) e(-hx/N)`. -/
noncomputable def coef (N : ℕ) (f : ℕ → ℂ) (h : ℕ) : ℂ :=
  (1 / (N : ℂ)) * ∑ x ∈ range N, f x * eC (-((h : ℝ) * x / N))

/-- The discrete Wiener norm `‖f‖_{A(ℤ/N)} = Σ_{h<N} |f̂(h)|`. -/
noncomputable def W (N : ℕ) (f : ℕ → ℂ) : ℝ := ∑ h ∈ range N, ‖coef N f h‖

theorem wiener_eq (L : ℕ) (f : ℕ → ℂ) : D8Analytic4.wiener L f = W (2 ^ L) f := by
  unfold D8Analytic4.wiener W coef; push_cast; rfl

theorem W_nonneg (N : ℕ) (f : ℕ → ℂ) : 0 ≤ W N f :=
  sum_nonneg (fun _ _ => norm_nonneg _)

theorem coef_congr (N : ℕ) {f g : ℕ → ℂ} (hfg : ∀ x < N, f x = g x) (h : ℕ) :
    coef N f h = coef N g h := by
  unfold coef; congr 1
  exact sum_congr rfl (fun x hx => by rw [hfg x (mem_range.1 hx)])

theorem W_congr (N : ℕ) {f g : ℕ → ℂ} (hfg : ∀ x < N, f x = g x) : W N f = W N g := by
  unfold W; exact sum_congr rfl (fun h _ => by rw [coef_congr N hfg])

theorem coef_sum {ι : Type*} (S : Finset ι) (N : ℕ) (F : ι → ℕ → ℂ) (h : ℕ) :
    coef N (fun x => ∑ j ∈ S, F j x) h = ∑ j ∈ S, coef N (F j) h := by
  unfold coef
  simp only [sum_mul]
  rw [sum_comm, mul_sum]

theorem W_sum {ι : Type*} (S : Finset ι) (N : ℕ) (F : ι → ℕ → ℂ) :
    W N (fun x => ∑ j ∈ S, F j x) ≤ ∑ j ∈ S, W N (F j) := by
  unfold W
  simp_rw [coef_sum]
  calc ∑ h ∈ range N, ‖∑ j ∈ S, coef N (F j) h‖
      ≤ ∑ h ∈ range N, ∑ j ∈ S, ‖coef N (F j) h‖ := sum_le_sum (fun h _ => norm_sum_le _ _)
    _ = _ := sum_comm

theorem W_add (N : ℕ) (f g : ℕ → ℂ) : W N (fun x => f x + g x) ≤ W N f + W N g := by
  have := W_sum (range 2) N (fun j => if j = 0 then f else g)
  simpa [sum_range_succ] using this

theorem coef_smul (N : ℕ) (c : ℂ) (f : ℕ → ℂ) (h : ℕ) :
    coef N (fun x => c * f x) h = c * coef N f h := by
  unfold coef
  simp only [mul_assoc, ← mul_sum]
  ring

theorem W_smul (N : ℕ) (c : ℂ) (f : ℕ → ℂ) : W N (fun x => c * f x) = ‖c‖ * W N f := by
  unfold W
  simp_rw [coef_smul, norm_mul]
  rw [mul_sum]

/-- Orthogonality: `(1/N) Σ_{x<N} e(mx/N) = 1[N ∣ m]`. -/
theorem orth' (N : ℕ) (hN : 1 ≤ N) (m : ℤ) :
    (1 / (N : ℂ)) * ∑ x ∈ range N, eC (m * x / N) = if (N : ℤ) ∣ m then 1 else 0 := by
  rw [D8Analytic.orth N hN m]
  have : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  split_ifs
  · field_simp
  · field_simp; simp

theorem not_dvd_sub {N x y : ℕ} (hx : x < N) (hy : y < N) (hne : x ≠ y) :
    ¬ (N : ℤ) ∣ ((x : ℤ) - y) := by
  intro hd
  have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
  omega

/-- Fourier inversion on `ℤ/N`. -/
theorem inversion (N : ℕ) (hN : 1 ≤ N) (f : ℕ → ℂ) (x : ℕ) (hx : x < N) :
    ∑ k ∈ range N, coef N f k * eC ((k : ℝ) * x / N) = f x := by
  have h1 : ∀ k ∈ range N, coef N f k * eC ((k : ℝ) * x / N) =
      ∑ y ∈ range N, f y * ((1 / (N : ℂ)) * eC ((((x : ℤ) - y : ℤ) : ℝ) * k / N)) := by
    intro k _
    unfold coef
    rw [mul_sum, sum_mul]
    refine sum_congr rfl (fun y _ => ?_)
    have he : eC (-((k : ℝ) * y / N)) * eC ((k : ℝ) * x / N) =
        eC ((((x : ℤ) - y : ℤ) : ℝ) * k / N) := by
      rw [← eC_add]; congr 1; push_cast; ring
    rw [← he]; ring
  rw [sum_congr rfl h1, sum_comm]
  simp_rw [← mul_sum]
  simp_rw [orth' N hN]
  rw [sum_eq_single x]
  · simp
  · intro y hy hne
    rw [if_neg (not_dvd_sub hx (mem_range.1 hy) (Ne.symm hne))]; simp
  · intro h; exact absurd (mem_range.2 hx) h

/-- The Fourier coefficient of a product (a convolution). -/
theorem coef_mul (N : ℕ) (hN : 1 ≤ N) (f g : ℕ → ℂ) (h : ℕ) :
    coef N (fun x => f x * g x) h = ∑ k ∈ range N, ∑ m ∈ range N,
      coef N f k * coef N g m * (if (N : ℤ) ∣ ((k : ℤ) + m - h) then 1 else 0) := by
  have hx : ∀ x ∈ range N, f x * g x * eC (-((h : ℝ) * x / N)) =
      ∑ k ∈ range N, ∑ m ∈ range N, coef N f k * coef N g m *
        eC ((((k : ℤ) + m - h : ℤ) : ℝ) * x / N) := by
    intro x hxN
    rw [← inversion N hN f x (mem_range.1 hxN), ← inversion N hN g x (mem_range.1 hxN),
      sum_mul_sum, sum_mul]
    refine sum_congr rfl (fun k _ => ?_)
    rw [sum_mul]
    refine sum_congr rfl (fun m _ => ?_)
    have he : eC ((k : ℝ) * x / N) * eC ((m : ℝ) * x / N) * eC (-((h : ℝ) * x / N)) =
        eC ((((k : ℤ) + m - h : ℤ) : ℝ) * x / N) := by
      rw [← eC_add, ← eC_add]; congr 1; push_cast; ring
    rw [← he]; ring
  conv_lhs => unfold coef
  rw [sum_congr rfl hx, sum_comm, mul_sum]
  refine sum_congr rfl (fun k _ => ?_)
  rw [sum_comm, mul_sum]
  refine sum_congr rfl (fun m _ => ?_)
  rw [← mul_sum, ← orth' N hN]
  ring

theorem card_dvd_le_one (N : ℕ) (a : ℤ) :
    #((range N).filter (fun h : ℕ => (N : ℤ) ∣ (a - h))) ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  simp only [mem_filter, mem_range] at hx hy
  by_contra hne
  have hd : (N : ℤ) ∣ ((y : ℤ) - x) := by
    have := dvd_sub hx.2 hy.2
    rwa [show a - (x : ℤ) - (a - y) = y - x by ring] at this
  exact not_dvd_sub hy.1 hx.1 (Ne.symm hne) hd

/-- Submultiplicativity of the discrete Wiener norm. -/
theorem W_mul_le (N : ℕ) (hN : 1 ≤ N) (f g : ℕ → ℂ) :
    W N (fun x => f x * g x) ≤ W N f * W N g := by
  unfold W
  simp_rw [coef_mul N hN]
  calc ∑ h ∈ range N, ‖∑ k ∈ range N, ∑ m ∈ range N,
        coef N f k * coef N g m * (if (N : ℤ) ∣ ((k : ℤ) + m - h) then 1 else 0)‖
      ≤ ∑ h ∈ range N, ∑ k ∈ range N, ∑ m ∈ range N,
        ‖coef N f k‖ * ‖coef N g m‖ * (if (N : ℤ) ∣ ((k : ℤ) + m - h) then 1 else 0) := by
        refine sum_le_sum (fun h _ => (norm_sum_le _ _).trans (sum_le_sum (fun k _ =>
          (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl (fun m _ => ?_))))))
        rw [norm_mul, norm_mul]; split_ifs <;> simp
    _ = ∑ k ∈ range N, ∑ m ∈ range N, ‖coef N f k‖ * ‖coef N g m‖ *
        ∑ h ∈ range N, (if (N : ℤ) ∣ ((k : ℤ) + m - h) then (1 : ℝ) else 0) := by
        rw [sum_comm]; refine sum_congr rfl (fun k _ => ?_)
        rw [sum_comm]; refine sum_congr rfl (fun m _ => ?_)
        rw [mul_sum]
    _ ≤ ∑ k ∈ range N, ∑ m ∈ range N, ‖coef N f k‖ * ‖coef N g m‖ * 1 := by
        refine sum_le_sum (fun k _ => sum_le_sum (fun m _ => ?_))
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [sum_boole]
        exact_mod_cast card_dvd_le_one N ((k : ℤ) + m)
    _ = _ := by rw [sum_mul_sum]; simp


/-! ## Part 2: the Wiener norm of a periodic interval indicator -/

theorem harmonic_pow_two (w : ℕ) : ∑ i ∈ Ico (1 : ℕ) (2 ^ w), (1 : ℝ) / (i : ℝ) ≤ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [← sum_Ico_consecutive _ (Nat.one_le_two_pow (n := w))
      (show 2 ^ w ≤ 2 ^ (w + 1) from Nat.pow_le_pow_right (by norm_num) (by omega))]
    have hc : 2 ^ (w + 1) - 2 ^ w = 2 ^ w := by rw [pow_succ]; omega
    have h2 : ∑ i ∈ Ico (2 ^ w : ℕ) (2 ^ (w + 1)), (1 : ℝ) / (i : ℝ) ≤ 1 := by
      calc ∑ i ∈ Ico (2 ^ w : ℕ) (2 ^ (w + 1)), (1 : ℝ) / (i : ℝ)
          ≤ ∑ i ∈ Ico (2 ^ w : ℕ) (2 ^ (w + 1)), (1 : ℝ) / 2 ^ w := by
            refine sum_le_sum (fun i hi => ?_)
            have hi' := (mem_Ico.1 hi).1
            have : (2 : ℝ) ^ w ≤ i := by exact_mod_cast hi'
            exact one_div_le_one_div_of_le (by positivity) this
        _ = 1 := by
            rw [sum_const, Nat.card_Ico, hc, nsmul_eq_mul]; push_cast; field_simp
    push_cast; linarith

theorem dn_neg_ge (t : ℝ) : t ≤ dn (-t) ∨ 1 - t ≤ dn (-t) := by
  unfold dn
  have h : |-t - (round (-t) : ℝ)| = |t - ((-round (-t) : ℤ) : ℝ)| := by
    rw [← abs_neg]; push_cast; ring_nf
  rw [h]
  rcases le_or_gt (-round (-t)) 0 with hz | hz
  · left
    have : ((-round (-t) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hz
    calc t ≤ t - ((-round (-t) : ℤ) : ℝ) := by linarith
      _ ≤ _ := le_abs_self _
  · right
    have : (1 : ℝ) ≤ ((-round (-t) : ℤ) : ℝ) := by exact_mod_cast hz
    calc 1 - t ≤ -(t - ((-round (-t) : ℤ) : ℝ)) := by linarith
      _ ≤ _ := neg_le_abs _

theorem norm_sum_Ico_eC_le (θ : ℝ) (hθ : 0 < dn θ) (a m : ℕ) :
    ‖∑ o ∈ Ico a (a + m), eC (o * θ)‖ ≤ 1 / (2 * dn θ) := by
  have h := norm_sum_eC_le θ hθ (a : ℤ) ((a + m : ℕ) : ℤ)
  have hconv : ∑ o ∈ Ico a (a + m), eC ((o : ℝ) * θ) =
      ∑ x ∈ Ico (a : ℤ) ((a + m : ℕ) : ℤ), eC ((x : ℝ) * θ) := by
    apply Finset.sum_nbij' (fun o : ℕ => (o : ℤ)) (fun x : ℤ => x.toNat)
    · intro o ho; simp only [mem_Ico] at ho ⊢; omega
    · intro x hx; simp only [mem_Ico] at hx ⊢; omega
    · intro o _; simp
    · intro x hx; simp only [mem_Ico] at hx; omega
    · intro o _; simp
  rw [hconv]; exact h

/-- **Dirichlet-kernel bound.** For `w ≤ L` and `α + m ≤ 2^w`, the indicator of
`{x : x mod 2^w ∈ [α, α+m)}` has discrete Wiener norm at most `1 + w` on `ℤ/2^L`. -/
theorem W_interval (L w α m : ℕ) (hw : w ≤ L) (hαm : α + m ≤ 2 ^ w) :
    W (2 ^ L) (fun x => if α ≤ x % 2 ^ w ∧ x % 2 ^ w < α + m then 1 else 0) ≤ 1 + w := by
  set f : ℕ → ℂ := fun x => if α ≤ x % 2 ^ w ∧ x % 2 ^ w < α + m then 1 else 0 with hf
  set M := 2 ^ w with hM
  set R := 2 ^ (L - w) with hR
  have hMpos : 1 ≤ M := Nat.one_le_two_pow
  have hRpos : 1 ≤ R := Nat.one_le_two_pow
  have hN : 2 ^ L = M * R := by rw [hM, hR, ← pow_add]; congr 1; omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hRr : (0 : ℝ) < R := by exact_mod_cast hRpos
  -- the Fourier coefficients
  have hcoef : ∀ h : ℕ, coef (2 ^ L) f h = (if (R : ℤ) ∣ (h : ℤ) then 1 else 0) *
      ((1 / (M : ℂ)) * ∑ o ∈ range M, f o * eC (-((h : ℝ) * o / ((M * R : ℕ) : ℝ)))) := by
    intro h
    unfold coef
    rw [hN, D8Analytic4.sum_range_mul_split M _ R]
    have hterm : ∀ i ∈ range R, ∑ o ∈ range M, f (o + M * i) *
        eC (-((h : ℝ) * ((o + M * i : ℕ) : ℝ) / ((M * R : ℕ) : ℝ))) =
        (∑ o ∈ range M, f o * eC (-((h : ℝ) * o / ((M * R : ℕ) : ℝ)))) *
          eC (((-(h : ℤ) : ℤ) : ℝ) * i / R) := by
      intro i _
      rw [sum_mul]
      refine sum_congr rfl (fun o ho => ?_)
      have hfo : f (o + M * i) = f o := by
        simp only [hf]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.1 ho)]
      rw [hfo, mul_assoc, ← eC_add]
      congr 2
      push_cast
      field_simp
      ring
    rw [sum_congr rfl hterm, ← mul_sum, D8Analytic.orth R hRpos]
    by_cases hd : (R : ℤ) ∣ (h : ℤ)
    · have hd' : (R : ℤ) ∣ -(h : ℤ) := (dvd_neg).2 hd
      rw [if_pos hd', if_pos hd]
      have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
      push_cast
      field_simp
    · have hd' : ¬ (R : ℤ) ∣ -(h : ℤ) := fun h' => hd ((dvd_neg).1 h')
      rw [if_neg hd', if_neg hd]
      simp
  -- only the frequencies `R i` survive
  have hW : W (2 ^ L) f = ∑ i ∈ range M, ‖coef (2 ^ L) f (R * i)‖ := by
    unfold W
    rw [show range (2 ^ L) = range (R * M) by rw [hN, mul_comm],
      D8Analytic4.sum_range_mul_split R _ M]
    refine sum_congr rfl (fun i _ => ?_)
    rw [sum_eq_single 0]
    · simp
    · intro o ho hne
      rw [hcoef, if_neg, zero_mul, norm_zero]
      intro hd
      have hd2 : R ∣ o + R * i := by exact_mod_cast hd
      have hd3 : R ∣ o := (Nat.dvd_add_right (dvd_mul_right R i)).1 (by rwa [add_comm] at hd2)
      exact hne (Nat.eq_zero_of_dvd_of_lt hd3 (mem_range.1 ho))
    · intro h; exact absurd (mem_range.2 (by omega)) h
  -- the surviving coefficients
  have hval : ∀ i : ℕ, coef (2 ^ L) f (R * i) =
      (1 / (M : ℂ)) * ∑ o ∈ Ico α (α + m), eC (o * (-((i : ℝ) / M))) := by
    intro i
    rw [hcoef, if_pos (by exact_mod_cast dvd_mul_right R i), one_mul]
    congr 1
    rw [← sum_filter_add_sum_filter_not (range M) (fun o => α ≤ o ∧ o < α + m)]
    have hfil : (range M).filter (fun o => α ≤ o ∧ o < α + m) = Ico α (α + m) := by
      ext o; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [hfil]
    have h0 : ∑ o ∈ (range M).filter (fun o => ¬ (α ≤ o ∧ o < α + m)),
        f o * eC (-(((R * i : ℕ) : ℝ) * o / ((M * R : ℕ) : ℝ))) = 0 := by
      refine sum_eq_zero (fun o ho => ?_)
      simp only [mem_filter, mem_range] at ho
      simp only [hf, Nat.mod_eq_of_lt ho.1, if_neg ho.2, zero_mul]
    rw [h0, add_zero]
    refine sum_congr rfl (fun o ho => ?_)
    have ho' := mem_Ico.1 ho
    have hoM : o < M := by omega
    simp only [hf, Nat.mod_eq_of_lt hoM, if_pos ho', one_mul]
    congr 1
    push_cast
    field_simp
  have hb0 : ‖coef (2 ^ L) f (R * 0)‖ ≤ 1 := by
    rw [hval]
    simp only [CharP.cast_eq_zero, zero_div, neg_zero, mul_zero, eC_zero, sum_const,
      Nat.card_Ico, add_tsub_cancel_left, nsmul_eq_mul, mul_one, norm_mul]
    rw [norm_div, norm_one, Complex.norm_natCast, Complex.norm_natCast]
    have : (m : ℝ) ≤ M := by exact_mod_cast (show m ≤ M by omega)
    rw [div_mul_eq_mul_div, one_mul, div_le_one hMr]; exact this
  have hbi : ∀ i ∈ Ico 1 M, ‖coef (2 ^ L) f (R * i)‖ ≤
      1 / (2 * (i : ℝ)) + 1 / (2 * ((M : ℝ) - i)) := by
    intro i hi
    have hi' := mem_Ico.1 hi
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi'.1
    have hiM : (i : ℝ) + 1 ≤ M := by exact_mod_cast hi'.2
    rw [hval, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    set t : ℝ := (i : ℝ) / M with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := by rw [ht, div_lt_one hMr]; linarith
    have hpos1 : 0 < 2 * (i : ℝ) := by positivity
    have hpos2 : 0 < 2 * ((M : ℝ) - i) := by linarith
    have hA : 0 ≤ 1 / (2 * (i : ℝ)) := by positivity
    have hB : 0 ≤ 1 / (2 * ((M : ℝ) - i)) := by positivity
    rcases dn_neg_ge t with hd | hd
    · have hdpos : 0 < dn (-t) := by linarith
      have h1 := norm_sum_Ico_eC_le (-t) hdpos α m
      have h2 : 1 / (2 * dn (-t)) ≤ 1 / (2 * t) := one_div_le_one_div_of_le (by positivity) (by linarith)
      have h3 : 1 / (M : ℝ) * (1 / (2 * t)) = 1 / (2 * (i : ℝ)) := by
        rw [ht]; field_simp
      calc 1 / (M : ℝ) * ‖∑ o ∈ Ico α (α + m), eC (o * -t)‖ ≤ 1 / (M : ℝ) * (1 / (2 * t)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
        _ ≤ _ := by rw [h3]; linarith
    · have hdpos : 0 < dn (-t) := by linarith
      have h1 := norm_sum_Ico_eC_le (-t) hdpos α m
      have h2 : 1 / (2 * dn (-t)) ≤ 1 / (2 * (1 - t)) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have h3 : 1 / (M : ℝ) * (1 / (2 * (1 - t))) = 1 / (2 * ((M : ℝ) - i)) := by
        rw [ht]; field_simp
      calc 1 / (M : ℝ) * ‖∑ o ∈ Ico α (α + m), eC (o * -t)‖ ≤ 1 / (M : ℝ) * (1 / (2 * (1 - t))) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
        _ ≤ _ := by rw [h3]; linarith
  have hrefl : ∑ i ∈ Ico 1 M, 1 / (2 * ((M : ℝ) - i)) = ∑ i ∈ Ico 1 M, 1 / (2 * (i : ℝ)) := by
    have := sum_Ico_reflect (fun j : ℕ => 1 / (2 * (j : ℝ))) 1 (n := M) (m := M) (by omega)
    rw [show M + 1 - M = 1 by omega, show M + 1 - 1 = M by omega] at this
    rw [← this]
    refine sum_congr rfl (fun j hj => ?_)
    have := (mem_Ico.1 hj).2
    rw [Nat.cast_sub (by omega)]
  have hH := harmonic_pow_two w
  rw [hW, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < M)]
  calc ‖coef (2 ^ L) f (R * 0)‖ + ∑ i ∈ Ico (0 + 1) M, ‖coef (2 ^ L) f (R * i)‖
      ≤ 1 + ∑ i ∈ Ico 1 M, (1 / (2 * (i : ℝ)) + 1 / (2 * ((M : ℝ) - i))) :=
        add_le_add hb0 (sum_le_sum hbi)
    _ = 1 + ∑ i ∈ Ico 1 M, (1 : ℝ) / i := by
        rw [sum_add_distrib, hrefl, ← two_mul, mul_sum]
        congr 1; refine sum_congr rfl (fun i hi => ?_)
        have : (0 : ℝ) < i := by exact_mod_cast (mem_Ico.1 hi).1
        field_simp
    _ ≤ 1 + w := by linarith


theorem W_one (L : ℕ) : W (2 ^ L) (fun _ => 1) ≤ 1 := by
  have h := W_interval L 0 0 1 (Nat.zero_le _) (by norm_num)
  rw [W_congr (2 ^ L) (g := fun x => if 0 ≤ x % 2 ^ 0 ∧ x % 2 ^ 0 < 0 + 1 then 1 else 0)
    (fun x _ => by simp [Nat.mod_one])]
  simpa using h

/-- A dyadic block indicator `1[⌊x/2^k⌋ mod 2^w = p]` (`p < 2^w`, `k + w ≤ L`) has Wiener norm
at most `1 + k + w` on `ℤ/2^L`. -/
theorem W_block (L k w p : ℕ) (hp : p < 2 ^ w) (hkw : k + w ≤ L) :
    W (2 ^ L) (fun x => if (x / 2 ^ k) % 2 ^ w = p then 1 else 0) ≤ 1 + (k + w : ℕ) := by
  have hα : p * 2 ^ k + 2 ^ k ≤ 2 ^ (k + w) := by
    rw [pow_add, show p * 2 ^ k + 2 ^ k = (p + 1) * 2 ^ k by ring, mul_comm (2 ^ k)]
    exact Nat.mul_le_mul_right _ hp
  have h := W_interval L (k + w) (p * 2 ^ k) (2 ^ k) hkw hα
  rw [W_congr (2 ^ L) (g := fun x => if p * 2 ^ k ≤ x % 2 ^ (k + w) ∧
    x % 2 ^ (k + w) < p * 2 ^ k + 2 ^ k then 1 else 0) (fun x _ => ?_)]
  · exact h
  · have hk : 0 < 2 ^ k := by positivity
    have key : (x / 2 ^ k) % 2 ^ w = x % 2 ^ (k + w) / 2 ^ k := by
      rw [pow_add, Nat.mod_mul_right_div_self]
    have hiff : (x / 2 ^ k) % 2 ^ w = p ↔
        (p * 2 ^ k ≤ x % 2 ^ (k + w) ∧ x % 2 ^ (k + w) < p * 2 ^ k + 2 ^ k) := by
      rw [key]
      constructor
      · intro he
        refine ⟨(Nat.le_div_iff_mul_le hk).1 he.ge, ?_⟩
        have := (Nat.div_lt_iff_lt_mul hk).1 (show x % 2 ^ (k + w) / 2 ^ k < p + 1 by omega)
        linarith [this, show (p + 1) * 2 ^ k = p * 2 ^ k + 2 ^ k by ring]
      · rintro ⟨h1, h2⟩
        have a1 := (Nat.le_div_iff_mul_le hk).2 h1
        have a2 := (Nat.div_lt_iff_lt_mul hk).2
          (show x % 2 ^ (k + w) < (p + 1) * 2 ^ k by linarith [show (p + 1) * 2 ^ k = p * 2 ^ k + 2 ^ k by ring])
        omega
    by_cases hc : (x / 2 ^ k) % 2 ^ w = p
    · rw [if_pos hc, if_pos (hiff.1 hc)]
    · rw [if_neg hc, if_neg (fun h' => hc (hiff.2 h'))]

/-! ## Part 3: the borrow chain and its run-by-run decomposition -/

open DigitSums.D8Coverage in
/-- The borrow chain `Φ(k, c, M)(x) = (-1)^{Σ_{1 ≤ m < M} c_{k+m}}`, where `c_k = c` and
`c_{j+1} = 1[x_j + c_j > n_j]` (`D8Coverage.cf`). `F_hi = Φ(b, 1-d, L-b)`,
`F_mid = Φ(b₂, 1-d₂, a₁'-b₂)`. -/
def Phi (n k c M x : ℕ) : ℂ := (((-1 : ℤ) ^ (∑ m ∈ Ico 1 M, D8Coverage.cf n x k c m) : ℤ) : ℂ)

theorem cf_shift (n x k c ℓ : ℕ) : ∀ m,
    D8Coverage.cf n x k c (ℓ + m) = D8Coverage.cf n x (k + ℓ) (D8Coverage.cf n x k c ℓ) m
  | 0 => rfl
  | m + 1 => by
    show D8Coverage.cf n x k c (ℓ + m + 1) = _
    simp only [D8Coverage.cf]
    rw [cf_shift n x k c ℓ m, show k + (ℓ + m) = k + ℓ + m by ring]

theorem sum_cf_split (n x k c ℓ M : ℕ) (hℓ : ℓ + 1 ≤ M) :
    ∑ m ∈ Ico 1 M, D8Coverage.cf n x k c m = ∑ m ∈ Ico 1 (ℓ + 1), D8Coverage.cf n x k c m +
      ∑ m ∈ Ico 1 (M - ℓ), D8Coverage.cf n x (k + ℓ) (D8Coverage.cf n x k c ℓ) m := by
  rw [← sum_Ico_consecutive _ (by omega : 1 ≤ ℓ + 1) hℓ]
  congr 1
  rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, show M - ℓ - 1 = M - (ℓ + 1) by omega]
  refine sum_congr rfl (fun r _ => ?_)
  rw [← cf_shift, show ℓ + (1 + r) = ℓ + 1 + r by ring]

theorem Phi_split (n x k c ℓ M : ℕ) (hℓ : ℓ + 1 ≤ M) :
    Phi n k c M x = (((-1 : ℤ) ^ (∑ m ∈ Ico 1 (ℓ + 1), D8Coverage.cf n x k c m) : ℤ) : ℂ) *
      Phi n (k + ℓ) (D8Coverage.cf n x k c ℓ) (M - ℓ) x := by
  unfold Phi; rw [sum_cf_split n x k c ℓ M hℓ, pow_add]; push_cast; ring

theorem Phi_le_one (n k c M x : ℕ) (hM : M ≤ 1) : Phi n k c M x = 1 := by
  unfold Phi; rw [Ico_eq_empty_of_le hM]; simp

theorem cf_locked {n x k c ℓ : ℕ} (h : ∀ i < ℓ, bit n (k + i) ≠ c) :
    ∀ m ≤ ℓ, D8Coverage.cf n x k c m = c
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [D8Coverage.cf]
    rw [cf_locked h m (by omega), if_neg (Ne.symm (h m (by omega)))]

theorem cf_active {n x k e ℓ : ℕ} (he : e ≤ 1) (h : ∀ i < ℓ, bit n (k + i) = e) :
    ∀ m ≤ ℓ, D8Coverage.cf n x k e m = if (∀ i < m, bit x (k + i) = e) then e else 1 - e
  | 0, _ => by simp [D8Coverage.cf]
  | m + 1, hm => by
    simp only [D8Coverage.cf]
    rw [cf_active he h m (by omega)]
    have hb := bit_le_one x (k + m)
    by_cases hI : ∀ i < m, bit x (k + i) = e
    · rw [if_pos hI, if_pos (h m (by omega)).symm]
      by_cases hx : bit x (k + m) = e
      · rw [if_pos (fun i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
          · exact hI i hi
          · rw [hi]; exact hx)]; exact hx
      · rw [if_neg (fun h' => hx (h' m (by omega)))]; omega
    · rw [if_neg hI, if_neg (by have := h m (by omega); omega), if_neg (fun h' => hI (fun i hi => h' i (by omega)))]


theorem pat_all {e : ℕ} (he : e ≤ 1) :
    ∀ (j y : ℕ), (∀ i < j, bit y i = e) ↔ y % 2 ^ j = e * (2 ^ j - 1)
  | 0, y => by simp [Nat.mod_one]
  | j + 1, y => by
    have hmod : y % 2 ^ (j + 1) = y % 2 + 2 * (y / 2 % 2 ^ j) := by
      rw [pow_succ', Nat.mod_mul]
    have ih := pat_all he j (y / 2)
    have hsh : ∀ i, bit (y / 2) i = bit y (1 + i) := fun i => by
      have := bit_div_two_pow y 1 i; simpa using this
    have hb0 : bit y 0 = y % 2 := by simp [bit]
    have hP : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := pow_succ' 2 j
    have hy2 : y % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hq : y / 2 % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
    constructor
    · intro hall
      have h0 := hall 0 (by omega)
      have h1 : (y / 2) % 2 ^ j = e * (2 ^ j - 1) :=
        ih.1 (fun i hi => by rw [hsh, add_comm]; exact hall (i + 1) (by omega))
      rw [hmod, h1, ← hb0, h0, hpow]
      interval_cases e <;> omega
    · intro hy i hi
      rw [hmod, hpow] at hy
      have hA : y % 2 = e ∧ y / 2 % 2 ^ j = e * (2 ^ j - 1) := by
        interval_cases e <;> omega
      rcases i with _ | i
      · rw [hb0]; exact hA.1
      · have := ih.2 hA.2 i (by omega); rw [hsh, add_comm] at this; exact this

theorem pat_D {e : ℕ} (he : e ≤ 1) (j y : ℕ) :
    ((∀ i < j, bit y i = e) ∧ bit y j ≠ e) ↔
      y % 2 ^ (j + 1) = e * (2 ^ j - 1) + (1 - e) * 2 ^ j := by
  rw [pat_all he j y]
  have hmod : y % 2 ^ (j + 1) = y % 2 ^ j + 2 ^ j * (y / 2 ^ j % 2) := by
    rw [pow_succ, Nat.mod_mul]
  have hbit : bit y j = y / 2 ^ j % 2 := rfl
  rw [hmod, hbit]
  have hr : y % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
  have hb : y / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hP : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  generalize y % 2 ^ j = r at *
  generalize y / 2 ^ j % 2 = b at *
  generalize 2 ^ j = P at *
  interval_cases e <;> interval_cases b <;> omega

/-- `D_j(x) = 1[x_{k+i} = e for i < j, x_{k+j} ≠ e]`: the first deviation from `e` inside the
run is at `k + j`. -/
def Dj (k e j x : ℕ) : ℂ := if (∀ i < j, bit x (k + i) = e) ∧ bit x (k + j) ≠ e then 1 else 0

/-- `I_ℓ(x) = 1[x_{k+i} = e for i < ℓ]`. -/
def Fl (k e ℓ x : ℕ) : ℂ := if ∀ i < ℓ, bit x (k + i) = e then 1 else 0

/-- The sign of the run factor when the first deviation is at `k + j` (`j = ℓ`: none). -/
def sig (e ℓ j : ℕ) : ℂ :=
  (((-1 : ℤ) ^ (∑ m ∈ Ico 1 (ℓ + 1), if m ≤ j then e else 1 - e) : ℤ) : ℂ)

theorem norm_sig (e ℓ j : ℕ) : ‖sig e ℓ j‖ = 1 := by
  unfold sig; push_cast; rw [norm_pow, norm_neg, norm_one, one_pow]

theorem W_Dj {L k e j : ℕ} (he : e ≤ 1) (hkj : k + j + 2 ≤ L) : W (2 ^ L) (Dj k e j) ≤ L := by
  have hp : e * (2 ^ j - 1) + (1 - e) * 2 ^ j < 2 ^ (j + 1) := by
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    rw [pow_succ]; interval_cases e <;> omega
  have h := W_block L k (j + 1) _ hp (by omega)
  rw [W_congr (2 ^ L) (g := fun x => if (x / 2 ^ k) % 2 ^ (j + 1) =
    e * (2 ^ j - 1) + (1 - e) * 2 ^ j then 1 else 0) (fun x _ => ?_)]
  · refine h.trans ?_
    have : ((k + (j + 1) : ℕ) : ℝ) + 1 ≤ L := by exact_mod_cast (by omega : k + (j + 1) + 1 ≤ L)
    linarith
  · unfold Dj
    have hiff := pat_D he j (x / 2 ^ k)
    simp only [bit_div_two_pow] at hiff
    by_cases hc : (∀ i < j, bit x (k + i) = e) ∧ bit x (k + j) ≠ e
    · rw [if_pos hc, if_pos (hiff.1 hc)]
    · rw [if_neg hc, if_neg (fun h' => hc (hiff.2 h'))]

theorem W_Fl {L k e ℓ : ℕ} (he : e ≤ 1) (hkl : k + ℓ + 1 ≤ L) : W (2 ^ L) (Fl k e ℓ) ≤ L := by
  have hp : e * (2 ^ ℓ - 1) < 2 ^ ℓ := by
    have : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    interval_cases e <;> omega
  have h := W_block L k ℓ _ hp (by omega)
  rw [W_congr (2 ^ L) (g := fun x => if (x / 2 ^ k) % 2 ^ ℓ = e * (2 ^ ℓ - 1) then 1 else 0)
    (fun x _ => ?_)]
  · refine h.trans ?_
    have : ((k + ℓ : ℕ) : ℝ) + 1 ≤ L := by exact_mod_cast hkl
    linarith
  · unfold Fl
    have hiff := pat_all he ℓ (x / 2 ^ k)
    simp only [bit_div_two_pow] at hiff
    by_cases hc : ∀ i < ℓ, bit x (k + i) = e
    · rw [if_pos hc, if_pos (hiff.1 hc)]
    · rw [if_neg hc, if_neg (fun h' => hc (hiff.2 h'))]

/-- **Run decomposition.** On a run `[k, k+ℓ)` of `n` of digit `e`, entered with borrow `e`,
the chain splits by the position of the first digit of `x` that differs from `e`. -/
theorem run_decomp {n k e ℓ M : ℕ} (he : e ≤ 1) (h : ∀ i < ℓ, bit n (k + i) = e)
    (hℓ : ℓ + 1 ≤ M) (x : ℕ) :
    Phi n k e M x = ∑ j ∈ range ℓ, sig e ℓ j * (Dj k e j x * Phi n (k + ℓ) (1 - e) (M - ℓ) x) +
      sig e ℓ ℓ * (Fl k e ℓ x * Phi n (k + ℓ) e (M - ℓ) x) := by
  rw [Phi_split n x k e ℓ M hℓ]
  have hcf := cf_active (x := x) he h
  by_cases hI : ∀ i < ℓ, bit x (k + i) = e
  · have hS : ∑ m ∈ Ico 1 (ℓ + 1), D8Coverage.cf n x k e m =
        ∑ m ∈ Ico 1 (ℓ + 1), if m ≤ ℓ then e else 1 - e := by
      refine sum_congr rfl (fun m hm => ?_)
      have hm' := mem_Ico.1 hm
      rw [hcf m (by omega), if_pos (fun i hi => hI i (by omega)), if_pos (by omega)]
    have hD : ∀ j ∈ range ℓ, Dj k e j x = 0 := by
      intro j hj; unfold Dj; rw [if_neg]; rintro ⟨_, h2⟩; exact h2 (hI j (mem_range.1 hj))
    have hz : ∑ j ∈ range ℓ, sig e ℓ j * (Dj k e j x * Phi n (k + ℓ) (1 - e) (M - ℓ) x) = 0 :=
      sum_eq_zero (fun j hj => by rw [hD j hj]; ring)
    rw [hS, hcf ℓ le_rfl, if_pos hI, hz]
    unfold Fl sig; rw [if_pos hI]; ring
  · have hex : ∃ j, j < ℓ ∧ bit x (k + j) ≠ e := by
      by_contra hne; push_neg at hne; exact hI hne
    classical
    have hK := Nat.find_spec hex
    have hKmin' : ∀ i < Nat.find hex, ¬ (i < ℓ ∧ bit x (k + i) ≠ e) :=
      fun i hi => Nat.find_min hex hi
    set K := Nat.find hex
    have hKmin : ∀ i < K, bit x (k + i) = e := fun i hi => by
      have := hKmin' i hi; push_neg at this; exact this (by omega)
    have hIm : ∀ m ≤ ℓ, ((∀ i < m, bit x (k + i) = e) ↔ m ≤ K) := by
      intro m _; constructor
      · intro hall; by_contra hc; push_neg at hc; exact hK.2 (hall K hc)
      · intro hmK i hi; exact hKmin i (by omega)
    have hS : ∑ m ∈ Ico 1 (ℓ + 1), D8Coverage.cf n x k e m =
        ∑ m ∈ Ico 1 (ℓ + 1), if m ≤ K then e else 1 - e := by
      refine sum_congr rfl (fun m hm => ?_)
      have hm' := mem_Ico.1 hm
      rw [hcf m (by omega)]
      by_cases hmK : m ≤ K
      · rw [if_pos ((hIm m (by omega)).2 hmK), if_pos hmK]
      · rw [if_neg (fun h' => hmK ((hIm m (by omega)).1 h')), if_neg hmK]
    have hD : ∀ j ∈ range ℓ, Dj k e j x = if j = K then 1 else 0 := by
      intro j _; unfold Dj
      by_cases hjK : j = K
      · subst hjK; rw [if_pos rfl, if_pos ⟨hKmin, hK.2⟩]
      · rw [if_neg hjK, if_neg]; rintro ⟨h1, h2⟩
        rcases lt_or_gt_of_ne hjK with hlt | hgt
        · exact h2 (hKmin j hlt)
        · exact hK.2 (h1 K hgt)
    have hsum : ∑ j ∈ range ℓ, sig e ℓ j * (Dj k e j x * Phi n (k + ℓ) (1 - e) (M - ℓ) x) =
        ∑ j ∈ range ℓ, sig e ℓ j * ((if j = K then 1 else 0) * Phi n (k + ℓ) (1 - e) (M - ℓ) x) :=
      sum_congr rfl (fun j hj => by rw [hD j hj])
    have hsing : ∑ j ∈ range ℓ, sig e ℓ j *
        ((if j = K then 1 else 0) * Phi n (k + ℓ) (1 - e) (M - ℓ) x) =
        sig e ℓ K * Phi n (k + ℓ) (1 - e) (M - ℓ) x := by
      rw [sum_eq_single K]
      · rw [if_pos rfl, one_mul]
      · intro j _ hjK; rw [if_neg hjK]; ring
      · intro hK'; exact absurd (mem_range.2 hK.1) hK'
    rw [hS, hcf ℓ le_rfl, if_neg hI, hsum, hsing]
    unfold Fl sig; rw [if_neg hI]; ring


theorem norm_sign_int (z : ℕ) : ‖(((-1 : ℤ) ^ z : ℤ) : ℂ)‖ = 1 := by
  push_cast; rw [norm_pow, norm_neg, norm_one, one_pow]

/-- A run entered with the borrow `e = n_k` (the "active" state): the run factor has Wiener
norm at most `(ℓ + 1) L ≤ L²`. -/
theorem W_run_active {n k e ℓ M L : ℕ} (he : e ≤ 1) (h : ∀ i < ℓ, bit n (k + i) = e)
    (hℓ : ℓ + 1 ≤ M) (hkM : k + M ≤ L) (B : ℝ)
    (hB0 : W (2 ^ L) (Phi n (k + ℓ) e (M - ℓ)) ≤ B)
    (hB1 : W (2 ^ L) (Phi n (k + ℓ) (1 - e) (M - ℓ)) ≤ B) :
    W (2 ^ L) (Phi n k e M) ≤ (L : ℝ) ^ 2 * B := by
  have hN : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hB : 0 ≤ B := (W_nonneg _ _).trans hB0
  have hfun : Phi n k e M = fun x =>
      ∑ j ∈ range ℓ, sig e ℓ j * (Dj k e j x * Phi n (k + ℓ) (1 - e) (M - ℓ) x) +
      sig e ℓ ℓ * (Fl k e ℓ x * Phi n (k + ℓ) e (M - ℓ) x) := funext (run_decomp he h hℓ)
  rw [hfun]
  have hD : ∀ j ∈ range ℓ, W (2 ^ L)
      (fun x => sig e ℓ j * (Dj k e j x * Phi n (k + ℓ) (1 - e) (M - ℓ) x)) ≤ L * B := by
    intro j hj
    rw [W_smul, norm_sig, one_mul]
    refine (W_mul_le _ hN _ _).trans ?_
    have := W_Dj (L := L) (k := k) (j := j) he (by have := mem_range.1 hj; omega)
    exact mul_le_mul this hB1 (W_nonneg _ _) (by positivity)
  have hF : W (2 ^ L) (fun x => sig e ℓ ℓ * (Fl k e ℓ x * Phi n (k + ℓ) e (M - ℓ) x)) ≤
      L * B := by
    rw [W_smul, norm_sig, one_mul]
    refine (W_mul_le _ hN _ _).trans ?_
    exact mul_le_mul (W_Fl (L := L) he (by omega)) hB0 (W_nonneg _ _) (by positivity)
  have hl : ((ℓ : ℝ) + 1) ≤ L := by exact_mod_cast (by omega : ℓ + 1 ≤ L)
  have hsum := W_sum (range ℓ) (2 ^ L)
    (fun j x => sig e ℓ j * (Dj k e j x * Phi n (k + ℓ) (1 - e) (M - ℓ) x))
  calc W (2 ^ L) _ ≤ W (2 ^ L) (fun x => ∑ j ∈ range ℓ,
          sig e ℓ j * (Dj k e j x * Phi n (k + ℓ) (1 - e) (M - ℓ) x)) +
        W (2 ^ L) (fun x => sig e ℓ ℓ * (Fl k e ℓ x * Phi n (k + ℓ) e (M - ℓ) x)) :=
        W_add _ _ _
    _ ≤ ∑ j ∈ range ℓ, (L : ℝ) * B + L * B := add_le_add (hsum.trans (sum_le_sum hD)) hF
    _ = ((ℓ : ℝ) + 1) * (L * B) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ L * (L * B) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = (L : ℝ) ^ 2 * B := by ring

/-- A run entered with the borrow `c ≠ n_k` (the absorbing state): the borrow stays `c`. -/
theorem W_run_locked {n k c ℓ M L : ℕ} (h : ∀ i < ℓ, bit n (k + i) ≠ c) (hℓ : ℓ + 1 ≤ M) :
    W (2 ^ L) (Phi n k c M) = W (2 ^ L) (Phi n (k + ℓ) c (M - ℓ)) := by
  have hfun : Phi n k c M = fun x =>
      (((-1 : ℤ) ^ (∑ m ∈ Ico 1 (ℓ + 1), c) : ℤ) : ℂ) * Phi n (k + ℓ) c (M - ℓ) x := by
    funext x
    rw [Phi_split n x k c ℓ M hℓ, cf_locked h ℓ le_rfl,
      sum_congr rfl (fun m hm => cf_locked (x := x) h m (by have := mem_Ico.1 hm; omega))]
  rw [hfun, W_smul, norm_sign_int, one_mul]

/-- The transitions `j ∈ [k, k+M-2)` of `n` (`n_j ≠ n_{j+1}`): those inside the digit window
`[k, k+M-1)` that `Φ(k, c, M)` reads. -/
def Tr (n k M : ℕ) : ℕ := #((Ico k (k + M - 2)).filter (fun j => bit n j ≠ bit n (j + 1)))

/-- **Wiener norm of the borrow chain.** For `1 ≤ L`, `c ≤ 1`, `k + M ≤ L`:
`‖Φ(k, c, M)‖_{A(ℤ/2^L)} ≤ (L²)^{T+1}`, `T` the number of transitions of `n` that `Φ` reads. -/
theorem W_Phi_le (n L : ℕ) (hL : 1 ≤ L) : ∀ M k c, c ≤ 1 → k + M ≤ L →
    W (2 ^ L) (Phi n k c M) ≤ ((L : ℝ) ^ 2) ^ (Tr n k M + 1) := by
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro k c hc hkM
  by_cases hM : M ≤ 1
  · rw [W_congr _ (g := fun _ => 1) (fun x _ => Phi_le_one n k c M x hM)]
    exact (W_one L).trans (one_le_pow₀ hL2)
  push_neg at hM
  classical
  set e := bit n k with he_def
  have he : e ≤ 1 := bit_le_one n k
  have hex : ∃ ℓ, 1 ≤ ℓ ∧ (ℓ = M - 1 ∨ bit n (k + ℓ) ≠ e) := ⟨M - 1, by omega, Or.inl rfl⟩
  have hspec := Nat.find_spec hex
  have hmin : ∀ i < Nat.find hex, ¬ (1 ≤ i ∧ (i = M - 1 ∨ bit n (k + i) ≠ e)) :=
    fun i hi => Nat.find_min hex hi
  have hℓM : Nat.find hex ≤ M - 1 := Nat.find_min' hex ⟨by omega, Or.inl rfl⟩
  set ℓ := Nat.find hex
  have hrun : ∀ i < ℓ, bit n (k + i) = e := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; simp [he_def]
    · have := hmin i hi
      by_contra hne
      exact this ⟨hpos, Or.inr hne⟩
  have hℓ1 : ℓ + 1 ≤ M := by omega
  have hrest : ∀ c', c' ≤ 1 → W (2 ^ L) (Phi n (k + ℓ) c' (M - ℓ)) ≤
      if ℓ = M - 1 then 1 else ((L : ℝ) ^ 2) ^ (Tr n (k + ℓ) (M - ℓ) + 1) := by
    intro c' hc'
    split_ifs with hl
    · rw [W_congr _ (g := fun _ => 1) (fun x _ => Phi_le_one n _ c' _ x (by omega))]
      exact W_one L
    · exact ih (M - ℓ) (by omega) (k + ℓ) c' hc' (by omega)
  have hBnn : 0 ≤ (if ℓ = M - 1 then (1 : ℝ) else ((L : ℝ) ^ 2) ^ (Tr n (k + ℓ) (M - ℓ) + 1)) := by
    split_ifs <;> positivity
  have hstep : W (2 ^ L) (Phi n k c M) ≤ (L : ℝ) ^ 2 *
      (if ℓ = M - 1 then 1 else ((L : ℝ) ^ 2) ^ (Tr n (k + ℓ) (M - ℓ) + 1)) := by
    by_cases hce : c = e
    · rw [hce]; exact W_run_active he hrun hℓ1 hkM _ (hrest e he) (hrest (1 - e) (by omega))
    · rw [W_run_locked (fun i hi => by rw [hrun i hi]; exact Ne.symm hce) hℓ1]
      exact (hrest c hc).trans (le_mul_of_one_le_left hBnn hL2)
  refine hstep.trans ?_
  split_ifs with hl
  · rw [mul_one]; exact le_self_pow₀ hL2 (by omega)
  · have hb : bit n (k + ℓ) ≠ e := by
      rcases hspec.2 with h' | h'
      · exact absurd h' hl
      · exact h'
    have h1 : bit n (k + ℓ - 1) = e := by
      have := hrun (ℓ - 1) (by omega); rwa [show k + (ℓ - 1) = k + ℓ - 1 by omega] at this
    have hT : Tr n (k + ℓ) (M - ℓ) + 1 ≤ Tr n k M := by
      unfold Tr
      have hsub : insert (k + ℓ - 1) ((Ico (k + ℓ) (k + ℓ + (M - ℓ) - 2)).filter
          (fun j => bit n j ≠ bit n (j + 1))) ⊆
          (Ico k (k + M - 2)).filter (fun j => bit n j ≠ bit n (j + 1)) := by
        intro j hj
        rw [mem_insert] at hj
        rcases hj with rfl | hj
        · rw [mem_filter, mem_Ico]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [show k + ℓ - 1 + 1 = k + ℓ by omega, h1]; exact Ne.symm hb
        · rw [mem_filter, mem_Ico] at hj ⊢; exact ⟨⟨by omega, by omega⟩, hj.2⟩
      have hnot : k + ℓ - 1 ∉ (Ico (k + ℓ) (k + ℓ + (M - ℓ) - 2)).filter
          (fun j => bit n j ≠ bit n (j + 1)) := by
        rw [mem_filter, mem_Ico]; omega
      have := card_le_card hsub
      rw [card_insert_of_notMem hnot] at this
      exact this
    rw [← pow_succ']
    exact pow_le_pow_right₀ hL2 (by omega)


/-! ## Part 4: the Wiener-norm bounds of `pvmb-lem:collar_peel` and `pvcc-lem:double-collar` -/

theorem Fhi_eq_Phi (n L b d x : ℕ) :
    ((D8Coverage.Fhi n L b d x : ℤ) : ℂ) = Phi n b (1 - d) (L - b) x := rfl

theorem Fmid_eq_Phi (n b₂ d₂ a₁' x : ℕ) :
    ((D8Coverage.Fmid n b₂ d₂ a₁' x : ℤ) : ℂ) = Phi n b₂ (1 - d₂) (a₁' - b₂) x := rfl

/-- `Tr` counts a subset of the transitions counted by `D8Coverage.Tj` (the 6.3–6.4 count
`T(n; [k, b'))`). -/
theorem Tr_le_Tj (n L k b' : ℕ) (hb' : b' ≤ L) : Tr n k (b' - k) ≤ D8Coverage.Tj n L k b' := by
  unfold Tr D8Coverage.Tj
  refine card_le_card (fun j hj => ?_)
  rw [mem_filter, mem_Ico] at hj
  rw [mem_filter, mem_range]
  refine ⟨by omega, by exact_mod_cast hj.1.1, ?_, hj.2⟩
  exact_mod_cast (show j + 1 < b' by omega)

theorem W_Fhi_le (n L b d : ℕ) (hbL : b < L) :
    W (2 ^ L) (fun x => ((D8Coverage.Fhi n L b d x : ℤ) : ℂ)) ≤
      ((L : ℝ) ^ 2) ^ (D8Coverage.Tj n L b L + 1) := by
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    nlinarith
  simp_rw [Fhi_eq_Phi]
  refine (W_Phi_le n L (by omega) (L - b) b (1 - d) (by omega) (by omega)).trans ?_
  exact pow_le_pow_right₀ hL2 (by have := Tr_le_Tj n L b L le_rfl; omega)

theorem W_Fmid_le (n L b₂ d₂ a₁' : ℕ) (h1 : b₂ < a₁') (h2 : a₁' ≤ L) :
    W (2 ^ L) (fun x => ((D8Coverage.Fmid n b₂ d₂ a₁' x : ℤ) : ℂ)) ≤
      ((L : ℝ) ^ 2) ^ (D8Coverage.Tj n L b₂ a₁' + 1) := by
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    nlinarith
  simp_rw [Fmid_eq_Phi]
  refine (W_Phi_le n L (by omega) (a₁' - b₂) b₂ (1 - d₂) (by omega) (by omega)).trans ?_
  exact pow_le_pow_right₀ hL2 (by have := Tr_le_Tj n L b₂ a₁' h2; omega)

theorem sq_pow_le (L T S : ℕ) :
    ((L : ℝ) ^ 2) ^ S ≤ 2 ^ T * (2 * (L : ℝ) ^ 2) ^ S := by
  have h0 : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
  calc ((L : ℝ) ^ 2) ^ S ≤ (2 * (L : ℝ) ^ 2) ^ S :=
        pow_le_pow_left₀ h0 (by linarith) S
    _ ≤ 2 ^ T * (2 * (L : ℝ) ^ 2) ^ S :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

/-- **Lemma `pvmb-lem:collar_peel`, the Wiener-norm bound** (stronger form).
Paper: D8, Lemma \ref{pvmb-lem:collar_peel} (label `pvmb-lem:collar_peel`).
For every `n < 2^L`, `b < L` and run digit `d`,
`‖F_hi(⌊·/2^b⌋)‖_{A(ℤ/2^L)} ≤ (L²)^{T_top + 1}`, `T_top = T(n; [b, L))` (6.3–6.4 count).
This is stronger than the printed `2^{T_top} (2L²)^{T_top+1}`. The run hypothesis on `[a, b)`
and `n ≥ 2^{L-1}` are not needed. The proof does not use the printed decomposition into interval
indicators of modulus `2^{v_i}` (which is wrong for runs of length `≥ 4`, report A2); each run
factor is instead written through the position of the first digit of `x` that leaves the
borrow's state, a combination of `ℓ + 1` dyadic block indicators of Wiener norm `≤ L` each. -/
theorem collar_peel_wiener (n L b d : ℕ) (hbL : b < L) :
    D8Analytic4.wiener L (fun x => (D8Coverage.Fhi n L b d x : ℂ)) ≤
      ((L : ℝ) ^ 2) ^ (D8Coverage.Tj n L b L + 1) := by
  rw [wiener_eq]; exact W_Fhi_le n L b d hbL

/-- The named hypothesis `D8Analytic4.CollarPeelWiener` (the printed bound of
`pvmb-lem:collar_peel`) holds. -/
theorem collarPeelWiener : D8Analytic4.CollarPeelWiener := by
  intro n L b d hbL _
  exact (collar_peel_wiener n L b d hbL).trans (sq_pow_le L _ _)

/-- **Lemma `pvcc-lem:double-collar`, the Wiener-norm bound** (stronger form).
Paper: D8, Lemma \ref{pvcc-lem:double-collar} (label `pvcc-lem:double-collar`).
For `b₂ < a₁' ≤ b₁ < L`: `‖F_hi F_mid‖_{A(ℤ/2^L)} ≤ (L²)^{T_top + T_mid + 2}`, with
`T_top = T(n; [b₁, L))`, `T_mid = T(n; [b₂, a₁'))`; stronger than the printed
`2^{T_top+T_mid} (2L²)^{T_top+T_mid+2}`. The proof is the paper's: the bound for each factor,
then submultiplicativity (`W_mul_le`). -/
theorem double_collar_wiener (n L b₁ d₁ b₂ d₂ a₁' : ℕ) (h1 : b₂ < a₁') (h2 : a₁' ≤ b₁)
    (h3 : b₁ < L) :
    D8Analytic4.wiener L (fun x => (D8Coverage.Fhi n L b₁ d₁ x * D8Coverage.Fmid n b₂ d₂ a₁' x : ℂ)) ≤
      ((L : ℝ) ^ 2) ^ (D8Coverage.Tj n L b₁ L + D8Coverage.Tj n L b₂ a₁' + 2) := by
  rw [wiener_eq]
  have hN : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hmul := W_mul_le (2 ^ L) hN (fun x => ((D8Coverage.Fhi n L b₁ d₁ x : ℤ) : ℂ))
    (fun x => ((D8Coverage.Fmid n b₂ d₂ a₁' x : ℤ) : ℂ))
  have hA := W_Fhi_le n L b₁ d₁ h3
  have hB := W_Fmid_le n L b₂ d₂ a₁' h1 (by omega)
  calc W (2 ^ L) (fun x => (D8Coverage.Fhi n L b₁ d₁ x * D8Coverage.Fmid n b₂ d₂ a₁' x : ℂ))
      = W (2 ^ L) (fun x => ((D8Coverage.Fhi n L b₁ d₁ x : ℤ) : ℂ) *
          ((D8Coverage.Fmid n b₂ d₂ a₁' x : ℤ) : ℂ)) := by
        congr 1
    _ ≤ _ := hmul
    _ ≤ ((L : ℝ) ^ 2) ^ (D8Coverage.Tj n L b₁ L + 1) *
          ((L : ℝ) ^ 2) ^ (D8Coverage.Tj n L b₂ a₁' + 1) :=
        mul_le_mul hA hB (W_nonneg _ _) (by positivity)
    _ = _ := by rw [← pow_add]; ring_nf

/-- The named hypothesis `D8Analytic4.CollarPeelWienerDouble` (the printed bound of
`pvcc-lem:double-collar`) holds. -/
theorem collarPeelWienerDouble : D8Analytic4.CollarPeelWienerDouble := by
  intro n L b₁ d₁ b₂ d₂ a₁' h1 h2 h3 _
  exact (double_collar_wiener n L b₁ d₁ b₂ d₂ a₁' h1 h2 h3).trans (sq_pow_le L _ _)


/-! ## Part 5: the chain as an average over `Y` (the abstract half of the `Γ` identification)

The proof of `lem:wgW` reads the digits of `Y` upwards in blocks; the state evolves
deterministically. Here: for any list of blocks, the chain value `D8Analytic.chain` equals the
average over `Y < Π B` of `e(total phase) · g(final state)`, where block `i` reads the mixed-radix
digit `Y_i` of `Y`. What is not done: the description of
`α Σ_j σ_j [s_λ(Y+H_j) - s_{Q*}(n-Y-H_j)]` as such a total phase (the carry/borrow transducer). -/

open D8Analytic in
/-- Final state after reading `Y` block by block. -/
def runOut {σ : Type} : List (Blk σ) → σ → ℕ → σ
  | [], s, _ => s
  | b :: bs, s, Y => runOut bs (b.out s (Y % b.B)) (Y / b.B)

open D8Analytic in
/-- Total phase after reading `Y` block by block. -/
noncomputable def runPhase {σ : Type} : List (Blk σ) → σ → ℕ → ℝ
  | [], _, _ => 0
  | b :: bs, s, Y => b.φ s (Y % b.B) + runPhase bs (b.out s (Y % b.B)) (Y / b.B)

open D8Analytic in
/-- Number of digit strings of the whole chain, `Π B`. -/
def size {σ : Type} : List (Blk σ) → ℕ
  | [] => 1
  | b :: bs => b.B * size bs

open D8Analytic in
theorem size_pos {σ : Type} : ∀ (bs : List (Blk σ)), (∀ b ∈ bs, 1 ≤ b.B) → 0 < size bs
  | [], _ => by simp [size]
  | b :: bs, h => by
    simp only [size]
    exact Nat.mul_pos (h b List.mem_cons_self) (size_pos bs (fun b' hb' => h b' (List.mem_cons_of_mem _ hb')))

open D8Analytic in
/-- **The chain is the average over `Y`.** `chain bs g s = E_{Y < Π B} e(Φ(Y)) g(state(Y))`.
Paper: D8, proof of Lemma \ref{lem:wgW} (label `lem:wgW`), "reading the digits of `Y` upwards,
the state evolves deterministically, and `v_{i+1} = T_i v_i`", in abstract form. -/
theorem chain_eq_avg {σ : Type} (g : σ → ℂ) : ∀ (bs : List (Blk σ)), (∀ b ∈ bs, 1 ≤ b.B) →
    ∀ s, chain bs g s = ((1 / size bs : ℝ) : ℂ) *
      ∑ Y ∈ range (size bs), eC (runPhase bs s Y) * g (runOut bs s Y)
  | [], _, s => by simp [chain, size, runPhase, runOut, eC_zero]
  | b :: bs, h, s => by
    have hb : 1 ≤ b.B := h b List.mem_cons_self
    have hbs : ∀ b' ∈ bs, 1 ≤ b'.B := fun b' hb' => h b' (List.mem_cons_of_mem _ hb')
    have hS := size_pos bs hbs
    simp only [chain, size, runPhase, runOut]
    conv_rhs => rw [D8Analytic4.sum_range_mul_split (β := ℂ) b.B _ (size bs), sum_comm, mul_sum]
    conv_lhs => rw [mul_sum]
    have hBr : (b.B : ℝ) ≠ 0 := by exact_mod_cast (show b.B ≠ 0 by omega)
    have hSr : (size bs : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
    refine sum_congr rfl (fun o ho => ?_)
    have hoB := mem_range.1 ho
    rw [chain_eq_avg g bs hbs (b.out s o)]
    simp only [mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    have h1 : (o + b.B * i) % b.B = o := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hoB]
    have h2 : (o + b.B * i) / b.B = i := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hoB, zero_add]
    rw [h1, h2, eC_add]
    push_cast
    field_simp

open D8Analytic in
/-- Corollary: for `Γ` presented as such an average, `|Γ| ≤ Π β` under the column bounds
of `D8Analytic.chain_bound` (so `D8Analytic.lem_wgW` applies to it). -/
theorem avg_bound {σ : Type} [DecidableEq σ] (β : Blk σ → ℝ) (g : σ → ℂ) (hg : ∀ s, ‖g s‖ ≤ 1)
    (bs : List (Blk σ)) (hB : ∀ b ∈ bs, 1 ≤ b.B)
    (hb : ∀ b ∈ bs, 0 ≤ β b ∧ ∀ s, colNorm b s ≤ β b) (s : σ) :
    ‖((1 / size bs : ℝ) : ℂ) * ∑ Y ∈ range (size bs), eC (runPhase bs s Y) * g (runOut bs s Y)‖ ≤
      (bs.map β).prod := by
  rw [← chain_eq_avg g bs hB s]; exact chain_bound β g hg bs hb s

end DigitSums.D8Analytic5

#print axioms DigitSums.D8Analytic5.wiener_eq
#print axioms DigitSums.D8Analytic5.inversion
#print axioms DigitSums.D8Analytic5.W_mul_le
#print axioms DigitSums.D8Analytic5.W_interval
#print axioms DigitSums.D8Analytic5.W_block
#print axioms DigitSums.D8Analytic5.run_decomp
#print axioms DigitSums.D8Analytic5.W_Phi_le
#print axioms DigitSums.D8Analytic5.collar_peel_wiener
#print axioms DigitSums.D8Analytic5.collarPeelWiener
#print axioms DigitSums.D8Analytic5.double_collar_wiener
#print axioms DigitSums.D8Analytic5.collarPeelWienerDouble
#print axioms DigitSums.D8Analytic5.chain_eq_avg
#print axioms DigitSums.D8Analytic5.avg_bound
