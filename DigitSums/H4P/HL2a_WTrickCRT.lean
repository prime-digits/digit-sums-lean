import DigitSums.H4P.HL_KDiff
import DigitSums.H4P.HL_MuPhiTail
import DigitSums.H4P.SpecHL

/-!
# HL2a_WTrickCRT — blueprint node T4, exact arithmetic part (the `W`-trick: CRT count,
# Cauchy–Schwarz cancellation, second moment of `𝔖_{d,w}`, `P_j ∈ ℤ[m]`)

Paper: `notes/duet/inputs-h4-paper/H4-reframed-v3-r10362.tex` (v3), Section 3, lines 281–300:

> Fix `k ∈ {2,…,d}` and `w ≥ d+2`. Split `x ≡ b (mod W)` and `h ≡ r (mod W)`. Only admissible
> pairs `(b, r) mod W` with `(b + r^j, W) = 1` for all `0 ≤ j ≤ d` contribute […]. For each
> `r mod W`, the number of admissible `b mod W` is
> `W ∏_{p≤w}(1 - ν_p(r)/p) = φ(W)^{d+1} W^{-d} 𝔖_{d,w}(r)`. Applying Cauchy–Schwarz over the
> admissible `b mod W` inside the `x`-sum yields exact cancellation of `(W/φ(W))^{2(d+1)}` […]
> `P_j(m) = ((Wm + r)^j - r^j)/W ∈ ℤ[m]` […]. Since `W^{-1} ∑_{r mod W} 𝔖_{d,w}(r)^2 ≪_d 1`
> uniformly in `w`, […].

Reading choices: R0 of `SpecHL` (slot `0` has shift `0`, so "`b + r^j`" at `j = 0` is `b`);
`W = primorial w = ∏_{p ≤ w} p`; `𝔖_{d,w}(r)` (not defined in the paper, which defines only
`𝔖_{d,W}` with a tail over `p > w`) is read as the truncated product
`𝔖_{d,w}(r) = ∏_{p≤w} (1 - ν_p(r)/p)/(1 - 1/p)^{d+1}` (`SdLoc`), the only reading under which the
displayed equality holds.

What is PROVED here (complete proofs):
* `sum_range_prod_primes` (CRT): for a finite set `S` of primes and functions `f_p` periodic mod
  `p`, `∑_{n < ∏_{p∈S} p} ∏_{p∈S} f_p(n) = ∏_{p∈S} ∑_{n<p} f_p(n)`.
* `card_good_mod_p`: `#{b mod p : p ∤ b + r^j ∀ j ≤ d} = p - ν_p(r)`.
* `card_admSet`: `#{b mod W admissible} = ∏_{p≤w} (p - ν_p(r))`, and `card_admSet_real`: this
  equals `W ∏_{p≤w}(1 - ν_p(r)/p)` and `φ(W)^{d+1} W^{-d} 𝔖_{d,w}(r)` (`totient_primorial`:
  `φ(W) = ∏_{p≤w}(p-1)`).
* `cs_cancel`: for any complex `A_b`, with `κ = (W/φ(W))^{d+1}/W`,
  `|κ ∑_{b adm} A_b|^2 ≤ 𝔖_{d,w}(r)^2 · (#adm)^{-1} ∑_{b adm} |A_b|^2` — the exact cancellation
  `κ^2 (#adm)^2 = 𝔖_{d,w}(r)^2` (`kappa_mul_card`).
* `shift_split`: `x + h^j = W(x' + P_j(m)) + (b + r^j)` for `x = Wx' + b`, `h = Wm + r`, with
  `P_j = Pk W r j` of `HL_KDiff` (`W · P_j(m) = (Wm+r)^j - r^j`, so `P_j ∈ ℤ[m]`).
* `SdLoc_sq_mean_le`: there is `C = C(d)` with `W^{-1} ∑_{r<W} 𝔖_{d,w}(r)^2 ≤ C` for every `w`
  (uniformly in `w`); explicitly `C = 4^{4(d+1)^2} exp(2K)`, `K = (d+1)^2(2d+1)`.
-/

open Finset

namespace H4P.HL2a

open H4P.SpecHL

/-! ### (A) The Chinese remainder theorem for sums of products -/

theorem sum_range_mul_coprime {R : Type*} [CommSemiring R] (q Q : ℕ) (hco : Nat.Coprime q Q)
    (hq : 0 < q) (hQ : 0 < Q) (u v : ℕ → R) (hu : ∀ n, u n = u (n % q))
    (hv : ∀ n, v n = v (n % Q)) :
    ∑ n ∈ range (q * Q), u n * v n = (∑ n ∈ range q, u n) * ∑ n ∈ range Q, v n := by
  rw [sum_mul_sum, ← sum_product']
  refine sum_nbij' (fun n => (n % q, n % Q)) (fun p => (Nat.chineseRemainder hco p.1 p.2 : ℕ))
    ?_ ?_ ?_ ?_ ?_
  · intro n _
    exact mem_product.2 ⟨mem_range.2 (Nat.mod_lt _ hq), mem_range.2 (Nat.mod_lt _ hQ)⟩
  · intro p _
    exact mem_range.2 (Nat.chineseRemainder_lt_mul hco _ _ hq.ne' hQ.ne')
  · intro n hn
    have h1 := Nat.chineseRemainder_modEq_unique hco (z := n) (a := n % q) (b := n % Q)
      (Nat.mod_modEq n q).symm (Nat.mod_modEq n Q).symm
    have h2 := Nat.chineseRemainder_lt_mul hco (n % q) (n % Q) hq.ne' hQ.ne'
    unfold Nat.ModEq at h1
    rw [Nat.mod_eq_of_lt (mem_range.1 hn), Nat.mod_eq_of_lt h2] at h1
    exact h1.symm
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    have c := (Nat.chineseRemainder hco p.1 p.2).2
    refine Prod.ext ?_ ?_
    · show (Nat.chineseRemainder hco p.1 p.2 : ℕ) % q = p.1
      rw [c.1, Nat.mod_eq_of_lt (mem_range.1 h1)]
    · show (Nat.chineseRemainder hco p.1 p.2 : ℕ) % Q = p.2
      rw [c.2, Nat.mod_eq_of_lt (mem_range.1 h2)]
  · intro n _
    rw [hu n, hv n]

/-- **CRT for products over a set of primes.** -/
theorem sum_range_prod_primes {R : Type*} [CommSemiring R] (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (f : ℕ → ℕ → R) (hf : ∀ p ∈ S, ∀ n, f p n = f p (n % p)) :
    ∑ n ∈ range (∏ p ∈ S, p), ∏ p ∈ S, f p n = ∏ p ∈ S, ∑ n ∈ range p, f p n := by
  induction S using Finset.induction with
  | empty => simp
  | insert q S hq ih =>
    have hSp : ∀ p ∈ S, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have hqp : q.Prime := hS q (mem_insert_self _ _)
    have hco : Nat.Coprime q (∏ p ∈ S, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      refine (Nat.coprime_primes hqp (hSp p hp)).2 ?_
      rintro rfl; exact hq hp
    have hQ : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hSp p hp).pos
    simp_rw [prod_insert hq]
    rw [sum_range_mul_coprime q _ hco hqp.pos hQ (f q) (fun n => ∏ p ∈ S, f p n)
      (hf q (mem_insert_self _ _)) ?_]
    · rw [ih hSp fun p hp => hf p (mem_insert_of_mem hp)]
    · intro n
      refine prod_congr rfl fun p hp => ?_
      rw [hf p (mem_insert_of_mem hp) n, hf p (mem_insert_of_mem hp) (n % ∏ p ∈ S, p),
        Nat.mod_mod_of_dvd n (dvd_prod_of_mem _ hp)]

/-! ### (B) The local count -/

/-- `ν_p(r) ≤ p`. -/
theorem nu_le (d r p : ℕ) [NeZero p] : nu d r p ≤ p := by
  unfold nu
  exact (card_le_univ _).trans (by simp)

theorem card_filter_range_eq_zmod (p : ℕ) [NeZero p] (P : ZMod p → Prop) [DecidablePred P] :
    ((range p).filter (fun b : ℕ => P (b : ZMod p))).card = (univ.filter P).card := by
  refine card_nbij' (fun b => (b : ZMod p)) (fun z => z.val) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hb ⊢
    exact hb.2
  · intro z hz
    simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hz ⊢
    refine ⟨mem_range.2 (ZMod.val_lt z), ?_⟩
    rw [ZMod.natCast_zmod_val]; exact hz
  · intro b hb
    simp only [coe_filter, Set.mem_setOf_eq] at hb
    show ((b : ZMod p)).val = b
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.1 hb.1)]
  · intro z _; exact ZMod.natCast_zmod_val z

/-- **Local count.** `#{b mod p : p ∤ b + r^j for all 0 ≤ j ≤ d} = p - ν_p(r)` (R0). -/
theorem card_good_mod_p (d r p : ℕ) (hp : p.Prime) :
    ((range p).filter (fun b => ∀ j ∈ range (d + 1), ¬ p ∣ b + shift r j)).card =
      p - nu d r p := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  set T : Finset (ZMod p) := (range (d + 1)).image (fun j => ((shift r j : ℕ) : ZMod p)) with hT
  have hmem : ∀ b : ℕ, (b : ZMod p) ∈ T.image Neg.neg ↔ ∃ j ∈ range (d + 1), p ∣ b + shift r j := by
    intro b
    simp only [hT, mem_image]
    constructor
    · rintro ⟨z, ⟨j, hj, rfl⟩, hz⟩
      refine ⟨j, hj, ?_⟩
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ← hz]
      simp
    · rintro ⟨j, hj, hd⟩
      refine ⟨_, ⟨j, hj, rfl⟩, ?_⟩
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add] at hd
      exact neg_eq_of_add_eq_zero_left hd
  have h1 : ((range p).filter (fun b => ∀ j ∈ range (d + 1), ¬ p ∣ b + shift r j)) =
      ((range p).filter (fun b : ℕ => (b : ZMod p) ∉ T.image Neg.neg)) := by
    refine filter_congr fun b _ => ?_
    rw [hmem]
    push_neg
    rfl
  rw [h1, card_filter_range_eq_zmod p (fun z => z ∉ T.image Neg.neg)]
  rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _),
    card_univ, ZMod.card, card_image_of_injective _ neg_injective]
  rfl

/-! ### (C) The admissible count -/

/-- The primes `p ≤ w`. -/
def primesUpTo (w : ℕ) : Finset ℕ := (range (w + 1)).filter Nat.Prime

theorem primorial_eq (w : ℕ) : primorial w = ∏ p ∈ primesUpTo w, p := rfl

theorem primesUpTo_prime {w p : ℕ} (hp : p ∈ primesUpTo w) : p.Prime := (mem_filter.1 hp).2

theorem primorial_pos (w : ℕ) : 0 < primorial w :=
  prod_pos fun p hp => (primesUpTo_prime hp).pos

/-- The admissible residues `b mod W`: `(b + r^j, W) = 1` for all `0 ≤ j ≤ d` (R0). -/
def admSet (d w r : ℕ) : Finset ℕ :=
  (range (primorial w)).filter
    (fun b => ∀ j ∈ range (d + 1), Nat.Coprime (b + shift r j) (primorial w))

theorem coprime_primorial_iff (n w : ℕ) :
    Nat.Coprime n (primorial w) ↔ ∀ p ∈ primesUpTo w, ¬ p ∣ n := by
  rw [primorial_eq, Nat.coprime_prod_right_iff]
  refine forall₂_congr fun p hp => ?_
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (primesUpTo_prime hp)]

/-- **The CRT count (v3 line 289).** `#{b mod W admissible for r} = ∏_{p≤w} (p - ν_p(r))`. -/
theorem card_admSet (d w r : ℕ) :
    (admSet d w r).card = ∏ p ∈ primesUpTo w, (p - nu d r p) := by
  rw [admSet, card_filter]
  have h1 : ∀ b ∈ range (primorial w),
      (if ∀ j ∈ range (d + 1), Nat.Coprime (b + shift r j) (primorial w) then 1 else 0) =
        ∏ p ∈ primesUpTo w, (if ∀ j ∈ range (d + 1), ¬ p ∣ b + shift r j then 1 else 0) := by
    intro b _
    rw [prod_boole]
    congr 1
    apply propext
    simp only [coprime_primorial_iff]
    exact ⟨fun h p hp j hj => h j hj p hp, fun h j hj p hp => h p hp j hj⟩
  rw [sum_congr rfl h1, primorial_eq,
    sum_range_prod_primes (primesUpTo w) (fun p hp => primesUpTo_prime hp)]
  · refine prod_congr rfl fun p hp => ?_
    rw [← card_good_mod_p d r p (primesUpTo_prime hp), card_filter]
  · intro p hp n
    have hp' := primesUpTo_prime hp
    congr 1
    apply propext
    refine forall₂_congr fun j _ => ?_
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod]

/-- `φ(W) = ∏_{p≤w} (p - 1)`. -/
theorem totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction with
  | empty => simp
  | insert q S hq ih =>
    have hSp : ∀ p ∈ S, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have hqp : q.Prime := hS q (mem_insert_self _ _)
    have hco : Nat.Coprime q (∏ p ∈ S, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      refine (Nat.coprime_primes hqp (hSp p hp)).2 ?_
      rintro rfl; exact hq hp
    rw [prod_insert hq, prod_insert hq, Nat.totient_mul hco, Nat.totient_prime hqp, ih hSp]

theorem totient_primorial (w : ℕ) : Nat.totient (primorial w) = ∏ p ∈ primesUpTo w, (p - 1) :=
  totient_prod_primes _ fun p hp => primesUpTo_prime hp

/-- The truncated singular series `𝔖_{d,w}(r) = ∏_{p≤w} (1-ν_p(r)/p)/(1-1/p)^{d+1}`. -/
noncomputable def SdLoc (d w r : ℕ) : ℝ :=
  ∏ p ∈ primesUpTo w, (1 - (nu d r p : ℝ) / p) / (1 - 1 / (p : ℝ)) ^ (d + 1)

/-- **v3 line 289, both equalities.** `#adm = W ∏_{p≤w}(1 - ν_p(r)/p) = φ(W)^{d+1} W^{-d} 𝔖_{d,w}(r)`. -/
theorem card_admSet_real (d w r : ℕ) :
    ((admSet d w r).card : ℝ) = (primorial w : ℝ) * ∏ p ∈ primesUpTo w, (1 - (nu d r p : ℝ) / p) ∧
      ((admSet d w r).card : ℝ) =
        (Nat.totient (primorial w) : ℝ) ^ (d + 1) * ((primorial w : ℝ) ^ d)⁻¹ * SdLoc d w r := by
  have hfac : ∀ p ∈ primesUpTo w, (((p - nu d r p : ℕ) : ℝ)) = (p : ℝ) * (1 - (nu d r p : ℝ) / p) := by
    intro p hp
    have hp := primesUpTo_prime hp
    haveI : NeZero p := ⟨hp.ne_zero⟩
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [Nat.cast_sub (nu_le d r p)]
    field_simp
  have hc : ((admSet d w r).card : ℝ) = ∏ p ∈ primesUpTo w, (p : ℝ) * (1 - (nu d r p : ℝ) / p) := by
    rw [card_admSet, Nat.cast_prod]; exact prod_congr rfl hfac
  refine ⟨by rw [hc, prod_mul_distrib, primorial_eq, Nat.cast_prod], ?_⟩
  rw [hc, totient_primorial, primorial_eq, SdLoc, Nat.cast_prod, Nat.cast_prod, ← prod_pow,
    ← prod_pow, ← prod_inv_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hp := primesUpTo_prime hp
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le]; simp
  have hp1' : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  rw [hp1]
  have : (1 - 1 / (p : ℝ)) = ((p : ℝ) - 1) / p := by field_simp
  rw [this, div_pow]
  field_simp
  ring

/-! ### (D) Cauchy–Schwarz with exact cancellation -/

theorem totient_primorial_pos (w : ℕ) : 0 < Nat.totient (primorial w) :=
  Nat.totient_pos.2 (primorial_pos w)

/-- `κ · #adm = 𝔖_{d,w}(r)` with `κ = (W/φ(W))^{d+1}/W`. -/
theorem kappa_mul_card (d w r : ℕ) :
    ((primorial w : ℝ) / Nat.totient (primorial w)) ^ (d + 1) / primorial w *
      (admSet d w r).card = SdLoc d w r := by
  rw [(card_admSet_real d w r).2]
  have hW : (primorial w : ℝ) ≠ 0 := by exact_mod_cast (primorial_pos w).ne'
  have hφ : (Nat.totient (primorial w) : ℝ) ≠ 0 := by exact_mod_cast (totient_primorial_pos w).ne'
  rw [div_pow]
  field_simp
  ring

/-- **Exact cancellation (v3 lines 289–292).** For any complex numbers `A_b`,
`|κ ∑_{b adm} A_b|^2 ≤ 𝔖_{d,w}(r)^2 · (#adm)^{-1} ∑_{b adm} |A_b|^2`,
`κ = (W/φ(W))^{d+1}/W`. -/
theorem cs_cancel (d w r : ℕ) (A : ℕ → ℂ) :
    ‖((((primorial w : ℝ) / Nat.totient (primorial w)) ^ (d + 1) / primorial w : ℝ) : ℂ) *
        ∑ b ∈ admSet d w r, A b‖ ^ 2 ≤
      SdLoc d w r ^ 2 * (((admSet d w r).card : ℝ)⁻¹ * ∑ b ∈ admSet d w r, ‖A b‖ ^ 2) := by
  set κ : ℝ := ((primorial w : ℝ) / Nat.totient (primorial w)) ^ (d + 1) / primorial w with hκ
  set B := admSet d w r
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ0, mul_pow]
  have hCS : ‖∑ b ∈ B, A b‖ ^ 2 ≤ (B.card : ℝ) * ∑ b ∈ B, ‖A b‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    exact sq_sum_le_card_mul_sum_sq
  rw [← kappa_mul_card d w r, ← hκ]
  by_cases hB : (B.card : ℝ) = 0
  · have : B = ∅ := by exact_mod_cast card_eq_zero.1 (by exact_mod_cast hB)
    simp [this]
  · calc κ ^ 2 * ‖∑ b ∈ B, A b‖ ^ 2 ≤ κ ^ 2 * ((B.card : ℝ) * ∑ b ∈ B, ‖A b‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
      _ = (κ * B.card) ^ 2 * ((B.card : ℝ)⁻¹ * ∑ b ∈ B, ‖A b‖ ^ 2) := by
          field_simp

/-! ### (E) `P_j ∈ ℤ[m]` and the splitting of `x + h^j` -/

/-- **v3 lines 286–290.** For `x = W x' + b`, `h = W m + r`:
`x + h^j = W (x' + P_j(m)) + (b + r^j)` (R0 at `j = 0`), with `P_j = Pk W r j ∈ ℤ[m]`. -/
theorem shift_split (W r b x' m : ℤ) (j : ℕ) :
    (W * x' + b) + (if j = 0 then 0 else (W * m + r) ^ j) =
      W * (x' + H4P.HL.Pk W r j m) + (b + if j = 0 then 0 else r ^ j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [H4P.HL.Pk, H4P.HL.PkCoeff]
  · rw [if_neg hj.ne', if_neg hj.ne', mul_add, H4P.HL.W_mul_Pk]; ring

/-! ### (F) The second moment of `𝔖_{d,w}`, uniformly in `w` -/

theorem shift_cast_mod (r j p : ℕ) :
    ((shift (r % p) j : ℕ) : ZMod p) = ((shift r j : ℕ) : ZMod p) := by
  unfold shift
  split_ifs
  · rfl
  · push_cast; rw [ZMod.natCast_mod]

theorem nu_mod (d r p : ℕ) : nu d (r % p) p = nu d r p := by
  unfold nu
  congr 1
  exact image_congr fun j _ => shift_cast_mod r j p

/-- `n ≤ #image + #(colliding pairs)`. -/
theorem le_card_image_add_collisions {α : Type*} [DecidableEq α] (f : ℕ → α) (n : ℕ) :
    n ≤ ((range n).image f).card +
      ∑ j ∈ range n, ∑ i ∈ range j, (if f i = f j then 1 else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_add_one, image_insert, sum_insert notMem_range_self]
    by_cases hmem : f n ∈ (range n).image f
    · rw [insert_eq_of_mem hmem]
      obtain ⟨i, hi, hfi⟩ := mem_image.1 hmem
      have : 1 ≤ ∑ i ∈ range n, (if f i = f n then 1 else 0) := by
        calc 1 = (if f i = f n then 1 else 0) := by rw [if_pos hfi]
          _ ≤ ∑ i ∈ range n, (if f i = f n then 1 else 0) :=
            single_le_sum (f := fun i => if f i = f n then 1 else 0) (fun _ _ => Nat.zero_le _) hi
      omega
    · rw [card_insert_of_notMem hmem]
      omega

/-- In a finite field, `z^j = z^i` (`i < j`) and `z^j = 0` have at most `j` solutions. -/
theorem card_pow_eq_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] (i j : ℕ) (hij : i < j)
    (c : F → F) (hc : c = (fun z => z ^ i) ∨ c = (fun _ => 0)) :
    (univ.filter (fun z : F => z ^ j = c z)).card ≤ j := by
  set Q : Polynomial F := Polynomial.X ^ j - (if c = (fun _ => 0) then 0 else Polynomial.X ^ i)
    with hQ
  have hdeg : Q.natDegree = j := by
    rw [hQ]
    split_ifs
    · simp
    · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hij]
  have hQ0 : Q ≠ 0 := by
    intro h0
    have : Q.natDegree = 0 := by rw [h0]; simp
    omega
  calc (univ.filter (fun z : F => z ^ j = c z)).card ≤ Q.roots.toFinset.card := by
        refine card_le_card fun z hz => ?_
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0, Polynomial.IsRoot, hQ]
        have hz' := (mem_filter.1 hz).2
        rcases hc with rfl | rfl
        · split_ifs with h
          · have := congrFun h z; simp [hz', this]
          · simp [hz']
        · simp [hz']
    _ ≤ Multiset.card Q.roots := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ = j := hdeg

/-- The number of `r mod p` with a collision between slots `i < j ≤ d` is at most `d`. -/
theorem card_collide_le (d p i j : ℕ) (hp : p.Prime) (hij : i < j) (hj : j ≤ d) :
    ((range p).filter (fun r => ((shift r i : ℕ) : ZMod p) = ((shift r j : ℕ) : ZMod p))).card
      ≤ d := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hj0 : j ≠ 0 := by omega
  have h1 : ((range p).filter (fun r => ((shift r i : ℕ) : ZMod p) = ((shift r j : ℕ) : ZMod p))) =
      ((range p).filter (fun r : ℕ => (r : ZMod p) ^ j =
        (if i = 0 then (fun _ => (0 : ZMod p)) else (fun z => z ^ i)) (r : ZMod p))) := by
    refine filter_congr fun r _ => ?_
    unfold shift
    rw [if_neg hj0]
    split_ifs with hi <;> push_cast <;> exact eq_comm
  rw [h1, card_filter_range_eq_zmod p (fun z => z ^ j =
        (if i = 0 then (fun _ => (0 : ZMod p)) else (fun z => z ^ i)) z)]
  refine (card_pow_eq_le i j hij _ ?_).trans hj
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- `∑_{r<p} ν_p(r) ≥ p(d+1) - (d+1)^2 d`. -/
theorem sum_nu_ge (d p : ℕ) (hp : p.Prime) :
    (p : ℝ) * (d + 1) - (d + 1) ^ 2 * d ≤ ∑ r ∈ range p, (nu d r p : ℝ) := by
  have hpt : ∀ r, (d + 1 : ℝ) ≤ nu d r p + ∑ j ∈ range (d + 1), ∑ i ∈ range j,
      (if ((shift r i : ℕ) : ZMod p) = ((shift r j : ℕ) : ZMod p) then (1 : ℝ) else 0) := by
    intro r
    have := le_card_image_add_collisions (fun j => ((shift r j : ℕ) : ZMod p)) (d + 1)
    have h2 : ((d + 1 : ℕ) : ℝ) ≤ ((nu d r p + ∑ j ∈ range (d + 1), ∑ i ∈ range j,
        (if ((shift r i : ℕ) : ZMod p) = ((shift r j : ℕ) : ZMod p) then 1 else 0) : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h2
    simpa using h2
  have hsum : ∑ r ∈ range p, ∑ j ∈ range (d + 1), ∑ i ∈ range j,
      (if ((shift r i : ℕ) : ZMod p) = ((shift r j : ℕ) : ZMod p) then (1 : ℝ) else 0) ≤
        (d + 1) ^ 2 * d := by
    rw [sum_comm]
    calc ∑ j ∈ range (d + 1), ∑ r ∈ range p, ∑ i ∈ range j,
          (if ((shift r i : ℕ) : ZMod p) = ((shift r j : ℕ) : ZMod p) then (1 : ℝ) else 0)
        ≤ ∑ j ∈ range (d + 1), ∑ i ∈ range j, (d : ℝ) := by
          refine sum_le_sum fun j hj => ?_
          rw [sum_comm]
          refine sum_le_sum fun i hi => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast card_collide_le d p i j hp (mem_range.1 hi)
            (Nat.lt_succ_iff.1 (mem_range.1 hj))
      _ ≤ ∑ j ∈ range (d + 1), ((d + 1 : ℝ) * d) := by
          refine sum_le_sum fun j hj => ?_
          rw [sum_const, card_range, nsmul_eq_mul]
          have : (j : ℝ) ≤ d + 1 := by
            have := mem_range.1 hj; exact_mod_cast this.le
          exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
      _ = (d + 1) ^ 2 * d := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have := sum_le_sum (fun r (_ : r ∈ range p) => hpt r)
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib] at this
  linarith

/-- `ν_p(r) ≤ d + 1`. -/
theorem nu_le_succ (d r p : ℕ) : nu d r p ≤ d + 1 := by
  unfold nu
  exact card_image_le.trans (by simp)

/-- The local factor of the second moment. -/
noncomputable def Eloc (d p : ℕ) : ℝ :=
  (1 / (p : ℝ)) * ∑ r ∈ range p, ((1 - (nu d r p : ℝ) / p) / (1 - 1 / (p : ℝ)) ^ (d + 1)) ^ 2

theorem one_sub_nu_div_mem (d r p : ℕ) (hp : p.Prime) :
    0 ≤ 1 - (nu d r p : ℝ) / p ∧ 1 - (nu d r p : ℝ) / p ≤ 1 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h := nu_le d r p
  constructor
  · rw [sub_nonneg, div_le_one hp0]; exact_mod_cast h
  · have : 0 ≤ (nu d r p : ℝ) / p := by positivity
    linarith

theorem Eloc_nonneg (d p : ℕ) (hp : p.Prime) : 0 ≤ Eloc d p := by
  unfold Eloc
  have : (0 : ℝ) ≤ 1 / p := by positivity
  positivity

/-- `E_p ≤ 4^{d+1}` for every prime. -/
theorem Eloc_le_four_pow (d p : ℕ) (hp : p.Prime) : Eloc d p ≤ 4 ^ (d + 1) := by
  unfold Eloc
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hx : (1 : ℝ) / 2 ≤ 1 - 1 / (p : ℝ) := by
    rw [le_sub_comm, div_le_iff₀ hp0]; linarith
  have hx0 : (0 : ℝ) < 1 - 1 / (p : ℝ) := by linarith
  have hterm : ∀ r ∈ range p,
      ((1 - (nu d r p : ℝ) / p) / (1 - 1 / (p : ℝ)) ^ (d + 1)) ^ 2 ≤ 4 ^ (d + 1) := by
    intro r _
    obtain ⟨h0, h1⟩ := one_sub_nu_div_mem d r p hp
    rw [div_pow, ← pow_mul]
    have hden : (1 / 4 : ℝ) ^ (d + 1) ≤ (1 - 1 / (p : ℝ)) ^ ((d + 1) * 2) := by
      rw [mul_comm, pow_mul]
      refine pow_le_pow_left₀ (by norm_num) ?_ _
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    calc (1 - (nu d r p : ℝ) / p) ^ 2 ≤ 1 := by
          rw [sq]; exact mul_le_one₀ h1 h0 h1
      _ = 4 ^ (d + 1) * (1 / 4) ^ (d + 1) := by rw [← mul_pow]; norm_num
      _ ≤ 4 ^ (d + 1) * (1 - 1 / (p : ℝ)) ^ ((d + 1) * 2) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
  calc (1 / (p : ℝ)) * ∑ r ∈ range p, ((1 - (nu d r p : ℝ) / p) / (1 - 1 / (p : ℝ)) ^ (d + 1)) ^ 2
      ≤ (1 / (p : ℝ)) * ∑ _r ∈ range p, (4 : ℝ) ^ (d + 1) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)
    _ = 4 ^ (d + 1) := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp

/-- `E_p ≤ 1 + 2K/p^2` for `p ≥ 4(d+1)`, `K = (d+1)^2 (2d + 1)`. -/
theorem Eloc_le_one_add (d p : ℕ) (hp : p.Prime) (hpd : 4 * (d + 1) ≤ p) :
    Eloc d p ≤ 1 + 2 * (((d : ℝ) + 1) ^ 2 * (2 * d + 1)) / (p : ℝ) ^ 2 := by
  unfold Eloc
  set n : ℝ := (d : ℝ) + 1 with hn
  set K : ℝ := n ^ 2 * (2 * d + 1) with hK
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpd' : 4 * n ≤ (p : ℝ) := by rw [hn]; exact_mod_cast hpd
  set x : ℝ := 1 / (p : ℝ) with hx
  have hx0 : 0 < x := by positivity
  have hnx : 2 * n * x ≤ 1 / 2 := by
    rw [hx, mul_one_div, div_le_iff₀ hp0]; nlinarith
  have hnpos : 0 < n := by rw [hn]; positivity
  -- the numerator
  have hnum : ∑ r ∈ range p, (1 - (nu d r p : ℝ) / p) ^ 2 ≤ (p : ℝ) - 2 * n + K / p := by
    have hS1 := sum_nu_ge d p hp
    have hS2 : ∑ r ∈ range p, (nu d r p : ℝ) ^ 2 ≤ p * n ^ 2 := by
      calc ∑ r ∈ range p, (nu d r p : ℝ) ^ 2 ≤ ∑ _r ∈ range p, n ^ 2 := by
            refine sum_le_sum fun r _ => ?_
            have : (nu d r p : ℝ) ≤ n := by rw [hn]; exact_mod_cast nu_le_succ d r p
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
        _ = p * n ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]
    have hexp : ∑ r ∈ range p, (1 - (nu d r p : ℝ) / p) ^ 2 =
        p - (2 / p) * ∑ r ∈ range p, (nu d r p : ℝ) +
          (1 / (p : ℝ) ^ 2) * ∑ r ∈ range p, (nu d r p : ℝ) ^ 2 := by
      have hr : ∀ r ∈ range p, (1 - (nu d r p : ℝ) / p) ^ 2 =
          1 - (2 / (p : ℝ)) * (nu d r p : ℝ) + (1 / (p : ℝ) ^ 2) * (nu d r p : ℝ) ^ 2 := by
        intro r _; field_simp; ring
      rw [sum_congr rfl hr, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const,
        card_range, nsmul_eq_mul, mul_one]
    rw [hexp]
    have h2 : (2 / (p : ℝ)) * ((p : ℝ) * (d + 1) - (d + 1) ^ 2 * d) ≤
        (2 / p) * ∑ r ∈ range p, (nu d r p : ℝ) :=
      mul_le_mul_of_nonneg_left hS1 (by positivity)
    have h3 : (1 / (p : ℝ) ^ 2) * ∑ r ∈ range p, (nu d r p : ℝ) ^ 2 ≤ (1 / (p : ℝ) ^ 2) * (p * n ^ 2) :=
      mul_le_mul_of_nonneg_left hS2 (by positivity)
    have h4 : (p : ℝ) - (2 / p) * ((p : ℝ) * (d + 1) - (d + 1) ^ 2 * d) + (1 / (p : ℝ) ^ 2) * (p * n ^ 2)
        = (p : ℝ) - 2 * n + K / p := by
      rw [hK, hn]; field_simp; ring
    linarith
  -- the denominator (Bernoulli)
  have hden : 1 - 2 * n * x ≤ (1 - x) ^ (2 * (d + 1)) := by
    have := one_add_mul_le_pow (a := -x) (by linarith [show x ≤ 1 by rw [hx]; rw [div_le_one hp0]; linarith]) (2 * (d + 1))
    push_cast at this
    rw [← sub_eq_add_neg] at this
    rw [hn]; linarith
  have hden_pos : (0 : ℝ) < 1 - 2 * n * x := by linarith
  have hterm : ∑ r ∈ range p, ((1 - (nu d r p : ℝ) / p) / (1 - 1 / (p : ℝ)) ^ (d + 1)) ^ 2 =
      (∑ r ∈ range p, (1 - (nu d r p : ℝ) / p) ^ 2) / (1 - x) ^ (2 * (d + 1)) := by
    rw [sum_div]; refine sum_congr rfl fun r _ => ?_
    rw [div_pow, ← pow_mul, mul_comm (d + 1) 2]
  rw [hterm]
  have hnum' : x * ∑ r ∈ range p, (1 - (nu d r p : ℝ) / p) ^ 2 ≤ 1 - 2 * n * x + K * x ^ 2 := by
    have : x * ((p : ℝ) - 2 * n + K / p) = 1 - 2 * n * x + K * x ^ 2 := by
      rw [hx]; field_simp
    rw [← this]; exact mul_le_mul_of_nonneg_left hnum hx0.le
  have hnum_nonneg : 0 ≤ 1 - 2 * n * x + K * x ^ 2 := by
    have : 0 ≤ K * x ^ 2 := by rw [hK]; positivity
    linarith
  calc x * ((∑ r ∈ range p, (1 - (nu d r p : ℝ) / p) ^ 2) / (1 - x) ^ (2 * (d + 1)))
      = (x * ∑ r ∈ range p, (1 - (nu d r p : ℝ) / p) ^ 2) / (1 - x) ^ (2 * (d + 1)) := by ring
    _ ≤ (1 - 2 * n * x + K * x ^ 2) / (1 - x) ^ (2 * (d + 1)) :=
        div_le_div_of_nonneg_right hnum' (by linarith)
    _ ≤ (1 - 2 * n * x + K * x ^ 2) / (1 - 2 * n * x) :=
        div_le_div_of_nonneg_left hnum_nonneg hden_pos hden
    _ = 1 + K * x ^ 2 / (1 - 2 * n * x) := by field_simp
    _ ≤ 1 + 2 * K * x ^ 2 := by
        have hK0 : 0 ≤ K * x ^ 2 := by rw [hK]; positivity
        have : K * x ^ 2 / (1 - 2 * n * x) ≤ 2 * K * x ^ 2 := by
          rw [div_le_iff₀ hden_pos]; nlinarith
        linarith
    _ = 1 + 2 * K / (p : ℝ) ^ 2 := by rw [hx]; field_simp

/-- The mean of `𝔖_{d,w}^2` factors over the primes `p ≤ w`. -/
theorem SdLoc_sq_mean_eq (d w : ℕ) :
    (1 / (primorial w : ℝ)) * ∑ r ∈ range (primorial w), SdLoc d w r ^ 2 =
      ∏ p ∈ primesUpTo w, Eloc d p := by
  have h1 : ∀ r, SdLoc d w r ^ 2 = ∏ p ∈ primesUpTo w,
      ((1 - (nu d r p : ℝ) / p) / (1 - 1 / (p : ℝ)) ^ (d + 1)) ^ 2 := by
    intro r; rw [SdLoc, prod_pow]
  simp_rw [h1]
  rw [primorial_eq, sum_range_prod_primes (primesUpTo w) (fun p hp => primesUpTo_prime hp)
    (fun p r => ((1 - (nu d r p : ℝ) / p) / (1 - 1 / (p : ℝ)) ^ (d + 1)) ^ 2)]
  · unfold Eloc
    rw [Nat.cast_prod, one_div, ← prod_inv_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [one_div]
  · intro p _ n; rw [nu_mod]

/-- **Second moment (v3 line 299).** `W^{-1} ∑_{r<W} 𝔖_{d,w}(r)^2 ≤ C(d)` for every `w`. -/
theorem SdLoc_sq_mean_le (d : ℕ) :
    ∃ C : ℝ, ∀ w : ℕ, (1 / (primorial w : ℝ)) * ∑ r ∈ range (primorial w), SdLoc d w r ^ 2 ≤ C := by
  set K : ℝ := ((d : ℝ) + 1) ^ 2 * (2 * d + 1) with hK
  refine ⟨((4 : ℝ) ^ (d + 1)) ^ (4 * (d + 1)) * Real.exp (2 * K), fun w => ?_⟩
  rw [SdLoc_sq_mean_eq, ← prod_filter_mul_prod_filter_not (primesUpTo w) (fun p => p < 4 * (d + 1))]
  have hsmall : ∏ p ∈ (primesUpTo w).filter (fun p => p < 4 * (d + 1)), Eloc d p ≤
      ((4 : ℝ) ^ (d + 1)) ^ (4 * (d + 1)) := by
    calc ∏ p ∈ (primesUpTo w).filter (fun p => p < 4 * (d + 1)), Eloc d p
        ≤ ∏ _p ∈ (primesUpTo w).filter (fun p => p < 4 * (d + 1)), (4 : ℝ) ^ (d + 1) :=
          prod_le_prod₀ (fun p hp => Eloc_nonneg d p (primesUpTo_prime (mem_filter.1 hp).1))
            fun p hp => Eloc_le_four_pow d p (primesUpTo_prime (mem_filter.1 hp).1)
      _ = ((4 : ℝ) ^ (d + 1)) ^ ((primesUpTo w).filter (fun p => p < 4 * (d + 1))).card :=
          prod_const _
      _ ≤ ((4 : ℝ) ^ (d + 1)) ^ (4 * (d + 1)) := by
          refine pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) ?_
          calc ((primesUpTo w).filter (fun p => p < 4 * (d + 1))).card
              ≤ (range (4 * (d + 1))).card :=
                card_le_card fun p hp => mem_range.2 (mem_filter.1 hp).2
            _ = 4 * (d + 1) := card_range _
  have hlarge : ∏ p ∈ (primesUpTo w).filter (fun p => ¬ p < 4 * (d + 1)), Eloc d p ≤
      Real.exp (2 * K) := by
    set S := (primesUpTo w).filter (fun p => ¬ p < 4 * (d + 1))
    calc ∏ p ∈ S, Eloc d p ≤ ∏ p ∈ S, (1 + |2 * K / (p : ℝ) ^ 2|) := by
          refine prod_le_prod₀ (fun p hp => Eloc_nonneg d p (primesUpTo_prime (mem_filter.1 hp).1))
            fun p hp => ?_
          have hp := mem_filter.1 hp
          rw [abs_of_nonneg (by rw [hK]; positivity)]
          exact Eloc_le_one_add d p (primesUpTo_prime hp.1) (by omega)
      _ ≤ Real.exp (∑ p ∈ S, |2 * K / (p : ℝ) ^ 2|) := by
          rw [Real.exp_sum]
          exact prod_le_prod₀ (fun p _ => by positivity)
            fun p _ => by linarith [Real.add_one_le_exp |2 * K / (p : ℝ) ^ 2|]
      _ ≤ Real.exp (2 * K) := by
          refine Real.exp_le_exp.2 ?_
          have hK0 : 0 ≤ 2 * K := by rw [hK]; positivity
          calc ∑ p ∈ S, |2 * K / (p : ℝ) ^ 2| = 2 * K * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 := by
                rw [mul_sum]; refine sum_congr rfl fun p _ => ?_
                rw [abs_of_nonneg (by positivity)]; ring
            _ ≤ 2 * K * ∑ n ∈ Icc 2 w, (1 : ℝ) / (n : ℝ) ^ 2 := by
                refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) hK0
                · intro p hp
                  have hp' := mem_filter.1 hp
                  have hpp := primesUpTo_prime hp'.1
                  have := mem_range.1 (mem_filter.1 hp'.1).1
                  exact mem_Icc.2 ⟨hpp.two_le, by omega⟩
                · intro _ _ _; positivity
            _ ≤ 2 * K * 1 := mul_le_mul_of_nonneg_left (H4P.HL.sum_inv_sq_le_one w) hK0
            _ = 2 * K := mul_one _
  exact mul_le_mul hsmall hlarge (prod_nonneg fun p hp =>
    Eloc_nonneg d p (primesUpTo_prime (mem_filter.1 hp).1)) (by positivity)

end H4P.HL2a

#print axioms H4P.HL2a.sum_range_prod_primes
#print axioms H4P.HL2a.card_good_mod_p
#print axioms H4P.HL2a.card_admSet
#print axioms H4P.HL2a.card_admSet_real
#print axioms H4P.HL2a.kappa_mul_card
#print axioms H4P.HL2a.cs_cancel
#print axioms H4P.HL2a.shift_split
#print axioms H4P.HL2a.SdLoc_sq_mean_le
