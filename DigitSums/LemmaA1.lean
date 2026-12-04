import DigitSums.ParityCarries

/-!
# Paper III, Lemma A, part (A1): the carry property with constant 3

Paper: `papers/paper-III-every-n/prime_plus_integer_every_n.tex`, Section `sec:A`, Lemma A (A1).

Fix `Q`, `n` and `α`; `R(x) = (n - x) mod 2^Q` (`RQ`), `f(u) = e(α [s(u) - s(R(u))])` (`fA`) and
`f_σ(u) = f(u mod 2^σ)`. (A1): for all `κ ≥ 0` and `λ > ρ ≥ 0`, at most `3 · 2^{λ-ρ}` integers
`ℓ ∈ [0, 2^λ)` admit `k₁, k₂ ∈ [0, 2^κ)` with
`f(ℓ 2^κ + k₁ + k₂) conj f(ℓ 2^κ + k₁) ≠ f_{κ+ρ}(ℓ 2^κ + k₁ + k₂) conj f_{κ+ρ}(ℓ 2^κ + k₁)`
(`lemmaA1`). The paper assumes `0 ≤ n < 2^Q` (and `Q ≥ 1`); the proof here needs neither.

The proof is the paper's: discard the `ℓ` with `ℓ ≡ -1`, `ℓ ≡ N'` or `ℓ ≡ N' - 1 (mod 2^ρ)`,
`N' = ⌊n/2^κ⌋`; for the others, with `w = ℓ 2^κ + k₁` and `w' = w mod 2^σ`, `σ = κ + ρ`, the
differences `D(w + k₂) - D(w)` and `D(w' + k₂) - D(w')`, `D = s - s ∘ R`, are equal (`DQ_shift`):
the high part of `w` does not interact with `+ k₂`, and if `σ < Q` the number
`P = R(w) mod 2^σ = R(w') mod 2^σ` is at least `2^κ > k₂` (`P_ge`), so `R(w + k₂) = R(w) - k₂`
changes only the lowest `σ` bits (`RQ_add`). Part (A2) of Lemma A is in `LemmaA2.lean`.
-/

namespace DigitSums

open Finset

/-- `R(x) = (n - x) mod 2^Q`. -/
def RQ (Q n x : ℕ) : ℕ := (((n : ℤ) - x) % 2 ^ Q).toNat

/-- `D(u) = s(u) - s((n - u) mod 2^Q)`. -/
def DQ (Q n u : ℕ) : ℤ := (s u : ℤ) - s (RQ Q n u)

/-- `f(u) = e(α [s(u) - s((n - u) mod 2^Q)])`. -/
noncomputable def fA (Q n : ℕ) (α : ℝ) (u : ℕ) : ℂ := ee (α * DQ Q n u)

theorem RQ_cast (Q n x : ℕ) : (RQ Q n x : ℤ) = ((n : ℤ) - x) % 2 ^ Q := by
  unfold RQ; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

/-- `R` depends only on its argument modulo `2^Q`. -/
theorem RQ_congr {Q n x y : ℕ} (h : x % 2 ^ Q = y % 2 ^ Q) : RQ Q n x = RQ Q n y := by
  have hc : ((x : ℤ)) % 2 ^ Q = (y : ℤ) % 2 ^ Q := by exact_mod_cast h
  apply Nat.cast_injective (R := ℤ)
  simp only [RQ_cast]
  rw [Int.sub_emod, hc, ← Int.sub_emod]

/-- For `σ ≤ Q`, `R_Q(z) mod 2^σ = R_σ(z)`. -/
theorem RQ_mod {Q σ n z : ℕ} (hσ : σ ≤ Q) : RQ Q n z % 2 ^ σ = RQ σ n z := by
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [RQ_cast, RQ_cast, Int.emod_emod_of_dvd _ (pow_dvd_pow 2 hσ)]

/-- If `k ≤ R(z) mod 2^σ`, then `R(z + k) = R(z) - k`, and the digit sums change
only in the lowest `σ` bits. -/
theorem RQ_add {Q σ n z k : ℕ} (hk : k ≤ RQ Q n z % 2 ^ σ) :
    RQ Q n (z + k) = RQ Q n z - k ∧
      (s (RQ Q n z) : ℤ) - s (RQ Q n (z + k)) =
        (s (RQ Q n z % 2 ^ σ) : ℤ) - s (RQ Q n z % 2 ^ σ - k) := by
  set r := RQ Q n z with hr
  have hkr : k ≤ r := hk.trans (Nat.mod_le _ _)
  have h1 : RQ Q n (z + k) = r - k := by
    apply Nat.cast_injective (R := ℤ)
    rw [RQ_cast, Nat.cast_sub hkr, hr, RQ_cast]
    have hq : ((n : ℤ) - z) % 2 ^ Q + 2 ^ Q * (((n : ℤ) - z) / 2 ^ Q) = (n : ℤ) - z := by
      have := Int.emod_add_ediv_mul ((n : ℤ) - z) (2 ^ Q)
      rw [mul_comm] at this; exact this
    have hlt : ((n : ℤ) - z) % 2 ^ Q < 2 ^ Q := Int.emod_lt_of_pos _ (by positivity)
    have hkz : (k : ℤ) ≤ ((n : ℤ) - z) % 2 ^ Q := by
      have := RQ_cast Q n z; rw [← hr] at this; rw [← this]; exact_mod_cast hkr
    rw [show (n : ℤ) - ↑(z + k) = (((n : ℤ) - z) % 2 ^ Q - k) + 2 ^ Q * (((n : ℤ) - z) / 2 ^ Q) by
      push_cast; linarith, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by linarith) (by linarith)
  refine ⟨h1, ?_⟩
  rw [h1]
  have hP := Nat.mod_lt r (show 0 < 2 ^ σ by positivity)
  have e1 : r = r % 2 ^ σ + 2 ^ σ * (r / 2 ^ σ) := by rw [add_comm, Nat.div_add_mod]
  have e2 : r - k = (r % 2 ^ σ - k) + 2 ^ σ * (r / 2 ^ σ) := by omega
  have s1 := s_add_two_pow_mul hP (r / 2 ^ σ)
  have s2 := s_add_two_pow_mul (show r % 2 ^ σ - k < 2 ^ σ by omega) (r / 2 ^ σ)
  rw [← e1] at s1
  rw [← e2] at s2
  rw [s1, s2]; push_cast; ring

/-- `(ℓ K + k₁) mod (K M) = (ℓ mod M) K + k₁` for `k₁ < K`. -/
theorem mul_add_mod_mul {ℓ K M k₁ : ℕ} (hM : 0 < M) (hk₁ : k₁ < K) :
    (ℓ * K + k₁) % (K * M) = (ℓ % M) * K + k₁ ∧
      ℓ * K + k₁ = (ℓ % M) * K + k₁ + K * M * (ℓ / M) := by
  have hl := Nat.mod_add_div ℓ M
  have hlt : (ℓ % M) * K + k₁ < K * M := by
    have h1 : ℓ % M + 1 ≤ M := Nat.mod_lt _ hM
    have h2 : (ℓ % M + 1) * K ≤ M * K := Nat.mul_le_mul_right K h1
    rw [add_mul, one_mul] at h2
    rw [mul_comm K M]; omega
  have e : ℓ * K + k₁ = (ℓ % M) * K + k₁ + K * M * (ℓ / M) := by
    conv_lhs => rw [← hl]
    ring
  refine ⟨?_, e⟩
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- `P = (n - w') mod (K M)` is at least `K`, where `w' = ℓ₁ K + k₁`, provided `ℓ₁` is neither
`M - 1`, nor `⌊n/K⌋ mod M`, nor one less than it (unconditional in `Q`; `h1` covers the wrap-around
case `⌊n/K⌋ ≡ 0`). -/
theorem P_ge {n K M ℓ₁ k₁ : ℕ} (hK : 0 < K) (hM : 0 < M) (hℓ₁ : ℓ₁ < M) (hk₁ : k₁ < K)
    (h1 : ℓ₁ ≠ M - 1) (h2 : ℓ₁ ≠ n / K % M) (h3 : ℓ₁ + 1 ≠ n / K % M) :
    (K : ℤ) ≤ ((n : ℤ) - (ℓ₁ * K + k₁ : ℕ)) % (K * M : ℕ) := by
  set N₁ := n / K % M with hN₁
  set x := n % (K * M) with hx
  have hxK : x / K = N₁ := by rw [hx, Nat.mod_mul_right_div_self]
  have hxK' : x % K = n % K := by rw [hx, Nat.mod_mul_right_mod]
  have hxe : x = N₁ * K + n % K := by
    have := Nat.div_add_mod x K
    rw [hxK, hxK'] at this; linarith [mul_comm K N₁]
  have hN₁M : N₁ < M := Nat.mod_lt _ hM
  have hn0 : n % K < K := Nat.mod_lt _ hK
  -- reduce `n` to `x` modulo `K M`
  have hcong : ((n : ℤ) - (ℓ₁ * K + k₁ : ℕ)) % (K * M : ℕ) =
      ((x : ℤ) - (ℓ₁ * K + k₁ : ℕ)) % (K * M : ℕ) := by
    have hxn : (x : ℤ) = (n : ℤ) % ((K * M : ℕ) : ℤ) := by rw [hx]; exact Int.natCast_mod _ _
    have h : (n : ℤ) ≡ (x : ℤ) [ZMOD ((K * M : ℕ) : ℤ)] := by
      rw [hxn]; exact (Int.mod_modEq _ _).symm
    exact h.sub_right _
  rw [hcong]
  -- products as atoms
  set A := ℓ₁ * K with hA
  set B := N₁ * K with hB
  set C := K * M with hC
  have hBC : B + K ≤ C := by
    have := Nat.mul_le_mul_right K (show N₁ + 1 ≤ M by omega)
    rw [add_mul, one_mul] at this; rw [hB, hC, mul_comm K M]; exact this
  have hAC : A + 2 * K ≤ C := by
    have := Nat.mul_le_mul_right K (show ℓ₁ + 2 ≤ M by omega)
    rw [add_mul] at this; rw [hA, hC, mul_comm K M]; linarith
  have hAB : A + 2 * K ≤ B ∨ B + K ≤ A := by
    rcases lt_or_gt_of_ne h2 with hlt | hgt
    · left
      have := Nat.mul_le_mul_right K (show ℓ₁ + 2 ≤ N₁ by omega)
      rw [add_mul] at this; rw [hA, hB]; linarith
    · right
      have := Nat.mul_le_mul_right K (show N₁ + 1 ≤ ℓ₁ by omega)
      rw [add_mul, one_mul] at this; rw [hA, hB]; exact this
  have hCpos : (0 : ℤ) < (C : ℕ) := by positivity
  rcases le_or_gt (A + k₁) x with hle | hgt
  · have hval : ((x : ℤ) - (A + k₁ : ℕ)) % (C : ℕ) = (x : ℤ) - (A + k₁ : ℕ) := by
      apply Int.emod_eq_of_lt
      · push_cast; omega
      · push_cast; omega
    rw [hval]; push_cast; omega
  · have hval : ((x : ℤ) - (A + k₁ : ℕ)) % (C : ℕ) = (x : ℤ) - (A + k₁ : ℕ) + C := by
      rw [show ((x : ℤ) - (A + k₁ : ℕ)) % (C : ℕ) = ((x : ℤ) - (A + k₁ : ℕ) + (C : ℕ) * 1) % (C : ℕ)
        from (Int.add_mul_emod_self_left _ _ _).symm, mul_one]
      apply Int.emod_eq_of_lt
      · push_cast; omega
      · push_cast; omega
    rw [hval]; push_cast; omega

/-- **The key step**: for good `ℓ`, `D(w + k₂) - D(w) = D(w' + k₂) - D(w')`. -/
theorem DQ_shift {Q n κ ρ ℓ k₁ k₂ : ℕ} (hk₁ : k₁ < 2 ^ κ) (hk₂ : k₂ < 2 ^ κ)
    (g1 : ℓ % 2 ^ ρ ≠ 2 ^ ρ - 1) (g2 : ℓ % 2 ^ ρ ≠ n / 2 ^ κ % 2 ^ ρ)
    (g3 : ℓ % 2 ^ ρ ≠ (n / 2 ^ κ + 2 ^ ρ - 1) % 2 ^ ρ) :
    DQ Q n (ℓ * 2 ^ κ + k₁ + k₂) - DQ Q n (ℓ * 2 ^ κ + k₁) =
      DQ Q n ((ℓ * 2 ^ κ + k₁ + k₂) % 2 ^ (κ + ρ)) - DQ Q n ((ℓ * 2 ^ κ + k₁) % 2 ^ (κ + ρ)) := by
  set K := 2 ^ κ with hKdef
  set M := 2 ^ ρ with hMdef
  have hK : 0 < K := by positivity
  have hM : 0 < M := by positivity
  have hσ : 2 ^ (κ + ρ) = K * M := pow_add 2 κ ρ
  set ℓ₁ := ℓ % M with hℓ₁
  have hℓ₁M : ℓ₁ < M := Nat.mod_lt _ hM
  have hℓ₁2 : ℓ₁ + 2 ≤ M := by omega
  obtain ⟨hwmod, hwe⟩ := mul_add_mod_mul (ℓ := ℓ) (M := M) hM hk₁
  set w' := ℓ₁ * K + k₁ with hw'
  set H := ℓ / M with hH
  have hsmall : w' + k₂ < K * M := by
    have := Nat.mul_le_mul_right K hℓ₁2
    rw [add_mul, mul_comm M K] at this; rw [hw']; omega
  have hw'lt : w' < K * M := by omega
  have hwk : (ℓ * K + k₁ + k₂) % (K * M) = w' + k₂ := by
    rw [hwe, show w' + K * M * H + k₂ = w' + k₂ + K * M * H by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hsmall]
  rw [hσ, hwk, hwmod]
  -- the digit sums of the arguments
  have sA : s (ℓ * K + k₁ + k₂) = s (w' + k₂) + s H := by
    rw [hwe, show w' + K * M * H + k₂ = (w' + k₂) + 2 ^ (κ + ρ) * H by rw [hσ]; ring]
    exact s_add_two_pow_mul (by rw [hσ]; exact hsmall) H
  have sB : s (ℓ * K + k₁) = s w' + s H := by
    rw [hwe, show w' + K * M * H = w' + 2 ^ (κ + ρ) * H by rw [hσ]]
    exact s_add_two_pow_mul (by rw [hσ]; exact hw'lt) H
  unfold DQ
  rw [sA, sB]
  push_cast
  -- the digit sums of `R`
  rcases le_or_gt Q (κ + ρ) with hQ | hQ
  · -- `R` depends only on the argument modulo `2^Q`
    have hdvd : 2 ^ Q ∣ K * M := by rw [← hσ]; exact pow_dvd_pow 2 hQ
    have c1 : RQ Q n (ℓ * K + k₁ + k₂) = RQ Q n (w' + k₂) := by
      apply RQ_congr
      rw [hwe, show w' + K * M * H + k₂ = (w' + k₂) + K * M * H by ring]
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, mul_assoc, Nat.add_mul_mod_self_left]
    have c2 : RQ Q n (ℓ * K + k₁) = RQ Q n w' := by
      apply RQ_congr
      rw [hwe]
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, mul_assoc, Nat.add_mul_mod_self_left]
    rw [c1, c2]; ring
  · -- `σ < Q`: the number `P` is at least `2^κ`
    have hσQ : κ + ρ ≤ Q := hQ.le
    have hPw : RQ Q n (ℓ * K + k₁) % 2 ^ (κ + ρ) = RQ Q n w' % 2 ^ (κ + ρ) := by
      rw [RQ_mod hσQ, RQ_mod hσQ]
      apply RQ_congr
      rw [hσ, hwmod, Nat.mod_eq_of_lt hw'lt]
    have hPge : K ≤ RQ Q n w' % 2 ^ (κ + ρ) := by
      rw [RQ_mod hσQ]
      have g3' : ℓ₁ + 1 ≠ n / K % M := by
        intro h
        apply g3
        have : (n / K + M - 1) % M = ℓ₁ := by
          rw [show n / K + M - 1 = n / K % M + (M - 1) + M * (n / K / M) by
            have := Nat.mod_add_div (n / K) M; omega, Nat.add_mul_mod_self_left, ← h,
            show ℓ₁ + 1 + (M - 1) = ℓ₁ + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hℓ₁M]
        exact this.symm
      have hP := P_ge (n := n) hK hM hℓ₁M hk₁ g1 g2 g3'
      have hc := RQ_cast (κ + ρ) n w'
      have hσZ : ((2 : ℤ) ^ (κ + ρ)) = ((K * M : ℕ) : ℤ) := by rw [← hσ]; norm_num
      rw [hσZ] at hc
      have h' : (K : ℤ) ≤ (RQ (κ + ρ) n w' : ℤ) := by rw [hc]; exact hP
      exact_mod_cast h'
    have hk₂w' : k₂ ≤ RQ Q n w' % 2 ^ (κ + ρ) := by omega
    have hk₂w : k₂ ≤ RQ Q n (ℓ * K + k₁) % 2 ^ (κ + ρ) := by rw [hPw]; exact hk₂w'
    have r1 := (RQ_add hk₂w).2
    have r2 := (RQ_add hk₂w').2
    rw [hPw] at r1
    linarith

/-- At most `2^{λ-ρ}` of the `ℓ < 2^λ` lie in one class modulo `2^ρ`. -/
theorem card_class_le {lam ρ c : ℕ} (hρ : ρ ≤ lam) :
    ((range (2 ^ lam)).filter (fun ℓ => ℓ % 2 ^ ρ = c)).card ≤ 2 ^ (lam - ρ) := by
  have hM : 0 < 2 ^ ρ := by positivity
  calc ((range (2 ^ lam)).filter (fun ℓ => ℓ % 2 ^ ρ = c)).card
      ≤ (range (2 ^ (lam - ρ))).card := by
        apply card_le_card_of_injOn (fun ℓ => ℓ / 2 ^ ρ)
        · intro ℓ hℓ
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq, coe_range, Set.mem_Iio] at hℓ ⊢
          rw [Nat.div_lt_iff_lt_mul hM, ← pow_add, Nat.sub_add_cancel hρ]
          exact hℓ.1
        · intro a ha b hb hab
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ha hb
          have e1 := Nat.mod_add_div a (2 ^ ρ)
          have e2 := Nat.mod_add_div b (2 ^ ρ)
          simp only at hab
          rw [ha.2, hab] at e1; rw [hb.2] at e2; omega
    _ = 2 ^ (lam - ρ) := card_range _

/-- **Lemma A (A1)** (Paper III). -/
theorem lemmaA1 (Q n : ℕ) (α : ℝ) (κ lam ρ : ℕ) (hρ : ρ < lam) :
    ((range (2 ^ lam)).filter (fun ℓ => ∃ k₁ < 2 ^ κ, ∃ k₂ < 2 ^ κ,
      fA Q n α (ℓ * 2 ^ κ + k₁ + k₂) * starRingEnd ℂ (fA Q n α (ℓ * 2 ^ κ + k₁)) ≠
        fA Q n α ((ℓ * 2 ^ κ + k₁ + k₂) % 2 ^ (κ + ρ)) *
          starRingEnd ℂ (fA Q n α ((ℓ * 2 ^ κ + k₁) % 2 ^ (κ + ρ))))).card ≤ 3 * 2 ^ (lam - ρ) := by
  classical
  rcases Nat.eq_zero_or_pos ρ with h0 | hρ1
  · subst h0
    calc _ ≤ (range (2 ^ lam)).card := card_filter_le _ _
      _ = 2 ^ lam := card_range _
      _ ≤ 3 * 2 ^ (lam - 0) := by rw [Nat.sub_zero]; omega
  set M := 2 ^ ρ
  set N' := n / 2 ^ κ
  have hfeq : ∀ a b a' b' : ℕ, DQ Q n a - DQ Q n b = DQ Q n a' - DQ Q n b' →
      fA Q n α a * starRingEnd ℂ (fA Q n α b) = fA Q n α a' * starRingEnd ℂ (fA Q n α b') := by
    intro a b a' b' h
    unfold fA
    rw [conj_ee, conj_ee, ← ee_add, ← ee_add]
    exact congrArg ee (by
      have : ((DQ Q n a : ℝ) - DQ Q n b) = (DQ Q n a' : ℝ) - DQ Q n b' := by exact_mod_cast h
      linear_combination α * this)
  have hsub : (range (2 ^ lam)).filter (fun ℓ => ∃ k₁ < 2 ^ κ, ∃ k₂ < 2 ^ κ,
      fA Q n α (ℓ * 2 ^ κ + k₁ + k₂) * starRingEnd ℂ (fA Q n α (ℓ * 2 ^ κ + k₁)) ≠
        fA Q n α ((ℓ * 2 ^ κ + k₁ + k₂) % 2 ^ (κ + ρ)) *
          starRingEnd ℂ (fA Q n α ((ℓ * 2 ^ κ + k₁) % 2 ^ (κ + ρ)))) ⊆
      ((range (2 ^ lam)).filter (fun ℓ => ℓ % M = M - 1) ∪
        (range (2 ^ lam)).filter (fun ℓ => ℓ % M = N' % M)) ∪
        (range (2 ^ lam)).filter (fun ℓ => ℓ % M = (N' + M - 1) % M) := by
    intro ℓ hℓ
    rw [mem_filter] at hℓ
    obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := hℓ.2
    simp only [mem_union, mem_filter]
    by_contra hc
    push Not at hc
    exact hne (hfeq _ _ _ _ (DQ_shift hk₁ hk₂ (hc.1.1 hℓ.1) (hc.1.2 hℓ.1) (hc.2 hℓ.1)))
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ (_ + _) + _ := by gcongr; exact card_union_le _ _
    _ ≤ 2 ^ (lam - ρ) + 2 ^ (lam - ρ) + 2 ^ (lam - ρ) := by
        gcongr <;> exact card_class_le hρ.le
    _ = 3 * 2 ^ (lam - ρ) := by ring

end DigitSums

#print axioms DigitSums.lemmaA1
