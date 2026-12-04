/-
Copyright (c) 2026 Martin. All rights reserved.
S009 Complete End-to-End Lean 4 Formalization of `C1` `5`-Free Integers (`S009C1FiveFreeEndToEnd.lean`):

Completes the full machine-checked chain for unconditional positive-density `5`-free integers in
Base-10 `{0, 1}` (`𝒜_{10,{0,1}}(R)`), matching the end-to-end rigor of `C4` squarefree:
1. `card_pow5_eq_mod_pow_two_le_one`: For every `t ≥ 1` and odd `c`, `u⁵ ≡ c (mod 2^t)` has
   at most `1` solution `u ∈ [0, 2^t)` (since `gcd(5, φ(2^t)) = gcd(5, 2^{t-1}) = 1`).
2. `card_pow5_eq_mod_pow_five_le_five`: For every `t ≥ 1` and `5 ∤ c`, `u⁵ ≡ c (mod 5^t)` has
   at most `5` solutions `u ∈ [0, 5^t)` (since `(ZMod (5^t))ˣ` is cyclic).
3. `card_pow5_eq_mod_pow_ten_le_five`: By CRT (`gcd(2^t, 5^t) = 1`), for every `t ≥ 1` and
   `gcd(c, 10) = 1`, `u⁵ ≡ c (mod 10^t)` has at most `5` solutions `u ∈ [0, 10^t)`.
4. `c1_padic_fifth_root_tail_le`: Exact `10`-adic `5`-th root dyadic tail for Base-10 `{0, 1}`:
   for every `R, t ≥ 1` with `t ≤ R` and `P ≥ 1` with `2 * P < 10^t`,
     `∑_{p ∈ (P, 2P], gcd(p,10)=1} #{x ∈ 𝒜_{10,{0,1}}(R) : gcd(x,10)=1 ∧ p⁵ ∣ x} ≤ 5 * (10^R / P⁵) * 2^t`.
   At `P ≥ X^{3/20}`, this gives `o(2^R)` via `10^5 = 100000 < 131072 = 2^{17}`.
5. `c1_mod_k4_parseval_bound`: Exact `L⁴`-Parseval `K = 4` single-modulus bound for Base-10 `{0, 1}`
   (closing the middle-medium bridge `X^{1/20} < p ≤ X^{1/10}` between `K = 6` and `K = 2`):
   for every `d ≥ 2` with `gcd(10, d) = 1` and `4 * L ≤ R`,
     `|#{x ∈ 𝒜_{10,{0,1}}(R) : d ∣ x} - 2^R / d| ≤ (2^R / d) * (d * (3/8)^L + 8 π * 10^L * (3/8)^L)`.

Strictly scoping file inside `notes/exchange/scoping/out/gemini/S009/`.
Completely unconditional: 0 external Props, 0 `sorry`, 0 `axiom`, 0 `native_decide`.
-/
import Mathlib
import DigitSums.D14V15NewLemmas
import DigitSums.D14CantorL1Level

set_option autoImplicit false
open scoped Classical

namespace S009C1FiveFreeEndToEnd

open Finset BigOperators Real Complex MeasureTheory intervalIntegral
open DigitSums.TierCD11ExactHalf (eAdd eAdd_zero eAdd_add eAdd_int norm_eAdd)
open DigitSums.D14V15NewLemmas (cantorSet cantorSet_lt card_cantorSet psiD cantorFourier
  norm_psiD_le_one psiD_add_int cantorFourier_eq_prod cantorFourier_split_norm_le)
open DigitSums.D14CantorL1Level (char_orth_mod sobolev_gallagher_well_spaced)

/-! ## Section 1: `10`-Adic `5`-th Root Multiplicity (`≤ 5` Solutions Mod `10^t`) -/

/-- **Theorem 1 (`card_pow5_eq_mod_pow_two_le_one`)**:
For every `t ≥ 1` and `c` with `Nat.Coprime c 2`, `u⁵ ≡ c (mod 2^t)` has at most `1` solution
in `Finset.range (2^t)`. -/
theorem card_pow5_eq_mod_pow_two_le_one {t c : ℕ} (ht : 1 ≤ t) (hc : Nat.Coprime c 2) :
    ((Finset.range (2 ^ t)).filter (fun u : ℕ => u ^ 5 % 2 ^ t = c % 2 ^ t)).card ≤ 1 := by
  set M : ℕ := 2 ^ t
  have : NeZero M := ⟨by dsimp [M]; positivity⟩
  set S : Finset ℕ := (Finset.range M).filter (fun u : ℕ => u ^ 5 % M = c % M)
  rw [Finset.card_le_one]
  intro u1 hu1 u2 hu2
  have h1 := Finset.mem_filter.1 hu1
  have h2 := Finset.mem_filter.1 hu2
  have hlt1 : u1 < M := Finset.mem_range.1 h1.1
  have hlt2 : u2 < M := Finset.mem_range.1 h2.1
  have hcop_cM : Nat.Coprime c M := hc.pow_right t
  have hcop_u : ∀ u, u ^ 5 % M = c % M → Nat.Coprime u M := by
    intro u heq
    have hcop5 : Nat.Coprime (u ^ 5) M := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, heq, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hcop_cM
    exact (Nat.coprime_pow_left_iff (by norm_num : 0 < 5) u M).1 hcop5
  have hunit1 : IsUnit (u1 : ZMod M) := (ZMod.isUnit_iff_coprime u1 M).2 (hcop_u u1 h1.2)
  have hunit2 : IsUnit (u2 : ZMod M) := (ZMod.isUnit_iff_coprime u2 M).2 (hcop_u u2 h2.2)
  obtain ⟨x1, hx1⟩ := hunit1
  obtain ⟨x2, hx2⟩ := hunit2
  have hpow_eq : x1 ^ 5 = x2 ^ 5 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hx1, hx2]
    have hmod : u1 ^ 5 ≡ u2 ^ 5 [MOD M] := h1.2.trans h2.2.symm
    exact_mod_cast (ZMod.natCast_eq_natCast_iff (u1 ^ 5) (u2 ^ 5) M).2 hmod
  set y : (ZMod M)ˣ := x1 * x2⁻¹
  have hy5 : y ^ 5 = 1 := by
    dsimp [y]; rw [mul_pow, inv_pow, hpow_eq, mul_inv_cancel]
  have hcard : Fintype.card (ZMod M)ˣ = Nat.totient M := ZMod.card_units_eq_totient M
  have htot : Nat.totient M = 2 ^ (t - 1) := by
    dsimp [M]; rw [Nat.totient_prime_pow Nat.prime_two (by omega)]; simp
  have hy_card : y ^ (2 ^ (t - 1)) = 1 := by
    rw [← htot, ← hcard]; exact pow_card_eq_one
  have hcop52 : Nat.Coprime 5 (2 ^ (t - 1)) :=
    (by decide : Nat.Coprime 5 2).pow_right (t - 1)
  have hord : orderOf y = 1 := by
    have hd1 : orderOf y ∣ 5 := orderOf_dvd_of_pow_eq_one hy5
    have hd2 : orderOf y ∣ 2 ^ (t - 1) := orderOf_dvd_of_pow_eq_one hy_card
    exact Nat.dvd_one.1 (hcop52.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
  have hy1 : y = 1 := orderOf_eq_one_iff.1 hord
  have hx12 : x1 = x2 := by
    calc x1 = y * x2 := by dsimp [y]; group
      _ = x2 := by rw [hy1, one_mul]
  have hcast : (u1 : ZMod M) = (u2 : ZMod M) := by rw [← hx1, ← hx2, hx12]
  have hval := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval

/-- **Theorem 2 (`card_pow5_eq_mod_pow_five_le_five`)**:
For every `t ≥ 1` and `c` with `Nat.Coprime c 5`, `u⁵ ≡ c (mod 5^t)` has at most `5` solutions
in `Finset.range (5^t)` (proved directly by elementary `5`-adic binomial lifting). -/
theorem card_pow5_eq_mod_pow_five_le_five {t c : ℕ} (ht : 1 ≤ t) (hc : Nat.Coprime c 5) :
    ((Finset.range (5 ^ t)).filter (fun u : ℕ => u ^ 5 % 5 ^ t = c % 5 ^ t)).card ≤ 5 := by
  set M : ℕ := 5 ^ t
  set S : Finset ℕ := (Finset.range M).filter (fun u : ℕ => u ^ 5 % M = c % M)
  by_cases ht1 : t = 1
  · subst ht1
    exact (Finset.card_filter_le _ _).trans (by simp [M])
  · have ht2 : 2 ≤ t := by omega
    by_cases hne : S.Nonempty
    · obtain ⟨u0, hu0⟩ := hne
      have hu0_eq : u0 ^ 5 % M = c % M := (Finset.mem_filter.1 hu0).2
      have h5_dvd_M : 5 ∣ M := dvd_pow_self 5 (by omega : t ≠ 0)
      have hu0_ndvd5 : ¬ 5 ∣ u0 := by
        intro h5u0
        have hmod5 : u0 ^ 5 % 5 = c % 5 := by
          have h1 := congrArg (fun x => x % 5) hu0_eq
          rwa [Nat.mod_mod_of_dvd _ h5_dvd_M, Nat.mod_mod_of_dvd _ h5_dvd_M] at h1
        have h5c : 5 ∣ c := Nat.dvd_of_mod_eq_zero (by rw [← hmod5]; exact Nat.mod_eq_zero_of_dvd (dvd_pow h5u0 (by norm_num)))
        have hgcd := Nat.dvd_gcd h5c (dvd_refl 5)
        rw [hc.gcd_eq_one] at hgcd; omega
      have hlift : ∀ u ∈ S, ((5 ^ (t - 1) : ℕ) : ℤ) ∣ ((u : ℤ) - (u0 : ℤ)) := by
        intro u hu
        have hu_eq : u ^ 5 % M = u0 ^ 5 % M := (Finset.mem_filter.1 hu).2.trans hu0_eq.symm
        have hM_dvd : ((M : ℤ)) ∣ (u : ℤ) ^ 5 - (u0 : ℤ) ^ 5 := by
          have hmod : (u : ℤ) ^ 5 % (M : ℤ) = (u0 : ℤ) ^ 5 % (M : ℤ) := by exact_mod_cast hu_eq
          exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
        suffices ∀ s : ℕ, 1 ≤ s → s ≤ t - 1 → ((5 ^ s : ℕ) : ℤ) ∣ ((u : ℤ) - (u0 : ℤ)) by
          exact this (t - 1) (by omega) le_rfl
        intro s hs1 hst
        induction s with
        | zero => omega
        | succ s ih =>
          by_cases hs0 : s = 0
          · subst hs0
            have h5_dvd : (5 : ℤ) ∣ (u : ℤ) ^ 5 - (u0 : ℤ) ^ 5 :=
              dvd_trans (by exact_mod_cast h5_dvd_M) hM_dvd
            have hflt : ∀ a : ℤ, (5 : ℤ) ∣ a ^ 5 - a := by
              intro a
              haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
              have hz : ((a ^ 5 - a : ℤ) : ZMod 5) = 0 := by
                push_cast; rw [ZMod.pow_card]; ring
              exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 hz
            have hdiff : (u : ℤ) - (u0 : ℤ) =
                ((u : ℤ) ^ 5 - (u0 : ℤ) ^ 5) - ((u : ℤ) ^ 5 - (u : ℤ)) + ((u0 : ℤ) ^ 5 - (u0 : ℤ)) := by ring
            simpa using hdiff ▸ dvd_add (dvd_sub h5_dvd (hflt u)) (hflt u0)
          · have ⟨k, hk⟩ := ih (by omega) (by omega)
            have hu_rew : (u : ℤ) = (u0 : ℤ) + (5 : ℤ) ^ s * k := by push_cast at hk; linarith
            have h5s2_dvd_M : (5 : ℤ) ^ (s + 2) ∣ (M : ℤ) := by
              dsimp [M]; exact_mod_cast Nat.pow_dvd_pow 5 (by omega : s + 2 ≤ t)
            have h5s2_dvd : (5 : ℤ) ^ (s + 2) ∣ (u : ℤ) ^ 5 - (u0 : ℤ) ^ 5 := dvd_trans h5s2_dvd_M hM_dvd
            have hexp : (u : ℤ) ^ 5 - (u0 : ℤ) ^ 5 =
                (5 : ℤ) ^ (s + 1) * ((u0 : ℤ) ^ 4 * k) +
                (5 : ℤ) ^ (s + 2) * (2 * (5 : ℤ) ^ (s - 1) * (u0 : ℤ) ^ 3 * k ^ 2 +
                  2 * (5 : ℤ) ^ (2 * s - 1) * (u0 : ℤ) ^ 2 * k ^ 3 +
                  (5 : ℤ) ^ (3 * s - 1) * (u0 : ℤ) * k ^ 4 +
                  (5 : ℤ) ^ (4 * s - 2) * k ^ 5) := by
              rw [hu_rew]
              have hp1 : (5 : ℤ) ^ (s + 2) * (5 : ℤ) ^ (s - 1) = (5 : ℤ) ^ (2 * s + 1) := by
                rw [← pow_add]; congr 1; omega
              have hp2 : (5 : ℤ) ^ (s + 2) * (5 : ℤ) ^ (2 * s - 1) = (5 : ℤ) ^ (3 * s + 1) := by
                rw [← pow_add]; congr 1; omega
              have hp3 : (5 : ℤ) ^ (s + 2) * (5 : ℤ) ^ (3 * s - 1) = (5 : ℤ) ^ (4 * s + 1) := by
                rw [← pow_add]; congr 1; omega
              have hp4 : (5 : ℤ) ^ (s + 2) * (5 : ℤ) ^ (4 * s - 2) = (5 : ℤ) ^ (5 * s) := by
                rw [← pow_add]; congr 1; omega
              calc ((u0 : ℤ) + (5 : ℤ) ^ s * k) ^ 5 - (u0 : ℤ) ^ 5
                  = 5 * (5 : ℤ) ^ s * (u0 : ℤ) ^ 4 * k +
                    10 * ((5 : ℤ) ^ s) ^ 2 * (u0 : ℤ) ^ 3 * k ^ 2 +
                    10 * ((5 : ℤ) ^ s) ^ 3 * (u0 : ℤ) ^ 2 * k ^ 3 +
                    5 * ((5 : ℤ) ^ s) ^ 4 * (u0 : ℤ) * k ^ 4 +
                    ((5 : ℤ) ^ s) ^ 5 * k ^ 5 := by ring
                _ = (5 : ℤ) ^ (s + 1) * ((u0 : ℤ) ^ 4 * k) +
                    2 * (5 : ℤ) ^ (2 * s + 1) * (u0 : ℤ) ^ 3 * k ^ 2 +
                    2 * (5 : ℤ) ^ (3 * s + 1) * (u0 : ℤ) ^ 2 * k ^ 3 +
                    (5 : ℤ) ^ (4 * s + 1) * (u0 : ℤ) * k ^ 4 +
                    (5 : ℤ) ^ (5 * s) * k ^ 5 := by
                      simp only [← pow_mul, pow_succ]; ring
                _ = _ := by rw [← hp1, ← hp2, ← hp3, ← hp4]; ring
            have hfirst : (5 : ℤ) ^ (s + 2) ∣ (5 : ℤ) ^ (s + 1) * ((u0 : ℤ) ^ 4 * k) := by
              rw [hexp] at h5s2_dvd
              exact (dvd_add_left (dvd_mul_right _ _)).1 h5s2_dvd
            have h5_dvd_prod : (5 : ℤ) ∣ (u0 : ℤ) ^ 4 * k := by
              rw [pow_succ] at hfirst
              exact (mul_dvd_mul_iff_left (by positivity : (5 : ℤ) ^ (s + 1) ≠ 0)).1
                (by simpa [mul_comm] using hfirst)
            have h5_prime : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.2 (by decide)
            have h5k : (5 : ℤ) ∣ k := by
              rcases h5_prime.dvd_or_dvd h5_dvd_prod with h4 | hk5
              · exfalso
                have h5u0 : (5 : ℤ) ∣ (u0 : ℤ) := h5_prime.dvd_of_dvd_pow h4
                exact hu0_ndvd5 (Int.natCast_dvd_natCast.1 h5u0)
              · exact hk5
            obtain ⟨k', rfl⟩ := h5k
            refine ⟨k', ?_⟩
            push_cast at hk ⊢; rw [hk, pow_succ]; ring
      set Q : ℕ := 5 ^ (t - 1)
      set r0 : ℕ := u0 % Q
      have hsub : S ⊆ (Finset.range 5).image (fun j : ℕ => r0 + j * Q) := by
        intro u hu
        have hu_lt : u < M := Finset.mem_range.1 (Finset.mem_filter.1 hu).1
        have hQ_dvd : (Q : ℤ) ∣ ((u : ℤ) - (u0 : ℤ)) := hlift u hu
        have hmodQ : u % Q = r0 := by
          have hz : (u : ℤ) % (Q : ℤ) = (u0 : ℤ) % (Q : ℤ) := by
            exact (Int.modEq_iff_dvd.2 hQ_dvd).symm
          exact_mod_cast hz
        have hj_lt : u / Q < 5 := by
          have hM_eq : M = 5 * Q := by dsimp [M, Q]; rw [← pow_succ']; congr 1; omega
          rw [Nat.div_lt_iff_lt_mul (by dsimp [Q]; positivity)]; omega
        rw [Finset.mem_image]
        refine ⟨u / Q, Finset.mem_range.2 hj_lt, ?_⟩
        rw [← hmodQ, mul_comm, add_comm]; exact Nat.div_add_mod u Q
      calc S.card ≤ ((Finset.range 5).image (fun j : ℕ => r0 + j * Q)).card := Finset.card_le_card hsub
        _ ≤ (Finset.range 5).card := Finset.card_image_le
        _ = 5 := Finset.card_range 5
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

/-- **Theorem 3 (`card_pow5_eq_mod_pow_ten_le_five`)**:
For every `t ≥ 1` and `c` with `Nat.Coprime c 10`, `u⁵ ≡ c (mod 10^t)` has at most `5` solutions
in `Finset.range (10^t)`. -/
theorem card_pow5_eq_mod_pow_ten_le_five {t c : ℕ} (ht : 1 ≤ t) (hc : Nat.Coprime c 10) :
    ((Finset.range (10 ^ t)).filter (fun u : ℕ => u ^ 5 % 10 ^ t = c % 10 ^ t)).card ≤ 5 := by
  set M10 : ℕ := 10 ^ t
  set M2 : ℕ := 2 ^ t
  set M5 : ℕ := 5 ^ t
  have hM10 : M10 = M2 * M5 := by dsimp [M10, M2, M5]; rw [← mul_pow]; norm_num
  have hcop25 : Nat.Coprime M2 M5 := (by decide : Nat.Coprime 2 5).pow t t
  have hc2 : Nat.Coprime c 2 := hc.coprime_dvd_right (by norm_num : 2 ∣ 10)
  have hc5 : Nat.Coprime c 5 := hc.coprime_dvd_right (by norm_num : 5 ∣ 10)
  set S := (Finset.range M10).filter (fun u : ℕ => u ^ 5 % M10 = c % M10)
  set S2 := (Finset.range M2).filter (fun u : ℕ => u ^ 5 % M2 = c % M2)
  set S5 := (Finset.range M5).filter (fun u : ℕ => u ^ 5 % M5 = c % M5)
  let ψ : ℕ → ℕ × ℕ := fun u => (u % M2, u % M5)
  have hinj : Set.InjOn ψ (S : Set ℕ) := by
    intro u1 h1 u2 h2 heq
    have hlt1 : u1 < M10 := Finset.mem_range.1 (Finset.mem_filter.1 h1).1
    have hlt2 : u2 < M10 := Finset.mem_range.1 (Finset.mem_filter.1 h2).1
    have hm2 : u1 ≡ u2 [MOD M2] := (Prod.mk.inj heq).1
    have hm5 : u1 ≡ u2 [MOD M5] := (Prod.mk.inj heq).2
    have hm10 : u1 ≡ u2 [MOD M10] := hM10 ▸ (Nat.modEq_and_modEq_iff_modEq_mul hcop25).1 ⟨hm2, hm5⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hm10
    exact hm10
  have hmaps : ∀ u ∈ S, ψ u ∈ S2 ×ˢ S5 := by
    intro u hu
    have heq := (Finset.mem_filter.1 hu).2
    have hM2_dvd : M2 ∣ M10 := hM10 ▸ dvd_mul_right M2 M5
    have hM5_dvd : M5 ∣ M10 := hM10 ▸ dvd_mul_left M5 M2
    rw [Finset.mem_product]
    constructor
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt u (by dsimp [M2]; positivity), ?_⟩
      have h1 := congrArg (fun x => x % M2) heq
      rw [Nat.mod_mod_of_dvd _ hM2_dvd, Nat.mod_mod_of_dvd _ hM2_dvd] at h1
      dsimp only [ψ]; rwa [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt u (by dsimp [M5]; positivity), ?_⟩
      have h1 := congrArg (fun x => x % M5) heq
      rw [Nat.mod_mod_of_dvd _ hM5_dvd, Nat.mod_mod_of_dvd _ hM5_dvd] at h1
      dsimp only [ψ]; rwa [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
  calc S.card = (S.image ψ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (S2 ×ˢ S5).card := Finset.card_le_card (Finset.image_subset_iff.2 hmaps)
    _ = S2.card * S5.card := Finset.card_product S2 S5
    _ ≤ 1 * 5 := Nat.mul_le_mul (card_pow5_eq_mod_pow_two_le_one ht hc2)
        (card_pow5_eq_mod_pow_five_le_five ht hc5)
    _ = 5 := by norm_num

private lemma cantorSet_mod_mem {g : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < g)
    {R t : ℕ} (htR : t ≤ R) {x : ℕ} (hx : x ∈ cantorSet g D R) :
    x % g ^ t ∈ cantorSet g D t := by
  induction t generalizing x R with
  | zero =>
    simp [DigitSums.D14V15NewLemmas.cantorSet]
    exact Nat.mod_one x
  | succ t ih =>
    cases R with
    | zero => omega
    | succ R =>
      simp only [DigitSums.D14V15NewLemmas.cantorSet, Finset.mem_image, Finset.mem_product] at hx ⊢
      rcases hx with ⟨⟨d, y⟩, ⟨hd, hy⟩, rfl⟩
      have hd_lt : d < g := hD d hd
      have hmod : (d + g * y) % g ^ (t + 1) = d + g * (y % g ^ t) := by
        have hy_split : y = g ^ t * (y / g ^ t) + y % g ^ t := (Nat.div_add_mod y (g ^ t)).symm
        have hlt : d + g * (y % g ^ t) < g ^ (t + 1) := by
          have hy_lt : y % g ^ t < g ^ t := Nat.mod_lt y (pow_pos (by omega) t)
          rw [pow_succ']; nlinarith
        have hrew : d + g * y = (d + g * (y % g ^ t)) + g ^ (t + 1) * (y / g ^ t) := by
          conv_lhs => rw [hy_split]
          rw [pow_succ']; ring
        rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      exact ⟨(d, y % g ^ t), ⟨hd, ih (by omega) hy⟩, hmod.symm⟩

/-- **Theorem 4 (`c1_padic_fifth_root_tail_le`) — Exact `10`-Adic `5`-th Root Dyadic Tail for `C1`**:
For ANY `R, t ≥ 1` with `t ≤ R` and ANY dyadic scale `P ≥ 1` with `2 * P < 10^t`:
  `∑_{p ∈ (P, 2P], gcd(p, 10) = 1} #{x ∈ 𝒜_{10,{0,1}}(R) : gcd(x, 10) = 1 ∧ p⁵ ∣ x} ≤ 5 * (10^R / P⁵) * 2^t`. -/
theorem c1_padic_fifth_root_tail_le {R t P : ℕ} (ht : 1 ≤ t) (htR : t ≤ R) (hP : 1 ≤ P) (h2P : 2 * P < 10 ^ t) :
    let D : Finset ℕ := {0, 1}
    (∑ p ∈ (Finset.Ioc P (2 * P)).filter (fun p : ℕ => Nat.Coprime p 10),
      ((cantorSet 10 D R).filter (fun x : ℕ => Nat.Coprime x 10 ∧ p ^ 5 ∣ x)).card) ≤
      5 * (10 ^ R / P ^ 5) * 2 ^ t := by
  intro D
  have hD : ∀ d ∈ D, d < 10 := by intro d hd; simp [D] at hd; omega
  have hDcard : D.card = 2 := by decide
  set M : ℕ := 10 ^ t
  set Pset : Finset ℕ := (Finset.Ioc P (2 * P)).filter (fun p : ℕ => Nat.Coprime p 10)
  set Pairs : Finset (ℕ × ℕ) :=
    Pset.biUnion (fun p => ((cantorSet 10 D R).filter (fun x : ℕ => Nat.Coprime x 10 ∧ p ^ 5 ∣ x)).image (fun x => (p, x)))
  have hsum_eq : (∑ p ∈ Pset, ((cantorSet 10 D R).filter (fun x : ℕ => Nat.Coprime x 10 ∧ p ^ 5 ∣ x)).card) =
      Pairs.card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
    · intro p1 _ p2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [Finset.mem_image] at hz1 hz2
      obtain ⟨_, _, rfl⟩ := hz1
      obtain ⟨_, _, h2⟩ := hz2
      exact hne (Prod.mk.inj h2).1.symm
  rw [hsum_eq]
  set Target : Finset (ℕ × ℕ) := Finset.Icc 1 (10 ^ R / P ^ 5) ×ˢ cantorSet 10 D t
  let φ : ℕ × ℕ → ℕ × ℕ := fun z => (z.2 / z.1 ^ 5, z.2 % M)
  have hmaps : ∀ z ∈ Pairs, φ z ∈ Target := by
    intro z hz
    simp only [Pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hz
    rcases hz with ⟨p, hp', x, ⟨hx_mem, hxcop, hpx⟩, rfl⟩
    have hp_Ioc := (Finset.mem_filter.1 hp').1
    have hp_lo : P < p := (Finset.mem_Ioc.1 hp_Ioc).1
    have hP5_le : P ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left hp_lo.le 5
    have hx_pos : 0 < x := by
      by_contra h0; push Not at h0
      have hx0 : x = 0 := by omega
      subst hx0; simp at hxcop
    have hlt : x < 10 ^ R := cantorSet_lt hD R x hx_mem
    have hm_ge1 : 1 ≤ x / p ^ 5 := by
      have hge : p ^ 5 ≤ x := Nat.le_of_dvd hx_pos hpx
      exact (Nat.le_div_iff_mul_le (pow_pos (by omega) 5)).2 (by simpa using hge)
    have hm_le : x / p ^ 5 ≤ 10 ^ R / P ^ 5 :=
      le_trans (Nat.div_le_div_left hP5_le (pow_pos hP 5)) (Nat.div_le_div_right hlt.le)
    exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hm_ge1, hm_le⟩, cantorSet_mod_mem hD htR hx_mem⟩
  have hfiber : ∀ y ∈ Target, (Pairs.filter (fun z => φ z = y)).card ≤ 5 := by
    intro ⟨m, r⟩ _
    set Fib := Pairs.filter (fun z => φ z = (m, r))
    by_cases hfib : Fib.Nonempty
    · obtain ⟨z0, h0⟩ := hfib
      have h0_mem := (Finset.mem_filter.1 h0).1
      have h0_phi := (Finset.mem_filter.1 h0).2
      simp only [Pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at h0_mem
      rcases h0_mem with ⟨p0, _, x0, ⟨_, hx0_cop, hp0_dvd⟩, rfl⟩
      have hm_eq : x0 / p0 ^ 5 = m := (Prod.mk.inj h0_phi).1
      have hr_eq : x0 % M = r := (Prod.mk.inj h0_phi).2
      have hx0_eq : p0 ^ 5 * m = x0 := by rw [← hm_eq]; exact Nat.mul_div_cancel' hp0_dvd
      have h10_dvd_M : 10 ∣ M := dvd_pow_self 10 (by omega : t ≠ 0)
      have hm_cop10 : Nat.Coprime m 10 := hx0_cop.coprime_dvd_left (hx0_eq ▸ dvd_mul_left m (p0 ^ 5))
      have hr_cop10 : Nat.Coprime r 10 := by
        have hmod10 : x0 % 10 = r % 10 := by
          have := congrArg (fun a => a % 10) hr_eq
          rwa [Nat.mod_mod_of_dvd _ h10_dvd_M] at this
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, ← hmod10, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hx0_cop
      have hcop_mM : Nat.Coprime m M := hm_cop10.pow_right t
      have hm_inv_exists : ∃ minv : ℕ, (m * minv) % M = 1 % M := by
        have : NeZero M := ⟨by dsimp [M]; positivity⟩
        refine ⟨(ZMod.val ((m : ZMod M)⁻¹)), ?_⟩
        have hunit : IsUnit (m : ZMod M) := (ZMod.isUnit_iff_coprime m M).2 hcop_mM
        have hmul : (m : ZMod M) * (m : ZMod M)⁻¹ = ((1 : ℕ) : ZMod M) := by
          simpa using ZMod.mul_inv_of_unit _ hunit
        have hval := congrArg ZMod.val hmul
        rw [ZMod.val_mul, ZMod.val_natCast, ZMod.val_natCast] at hval
        simpa [Nat.mod_mul_mod] using hval
      obtain ⟨minv, hminv⟩ := hm_inv_exists
      have hminv_cop10 : Nat.Coprime minv 10 := by
        have h1 := congrArg (fun a => a % 10) hminv
        rw [Nat.mod_mod_of_dvd _ h10_dvd_M, Nat.mod_mod_of_dvd _ h10_dvd_M] at h1
        have hcop_prod : Nat.Coprime (m * minv) 10 := by
          rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h1]
          norm_num
        exact hcop_prod.coprime_dvd_left (dvd_mul_left minv m)
      set c : ℕ := r * minv
      have hc_cop10 : Nat.Coprime c 10 := hr_cop10.mul_left hminv_cop10
      set Sols := (Finset.range M).filter (fun u : ℕ => u ^ 5 % M = c % M)
      have hinj_fib : Set.InjOn Prod.fst (Fib : Set (ℕ × ℕ)) := by
        intro z1 h1 z2 h2 hpeq
        have h1_mem := (Finset.mem_filter.1 h1).1
        have h1_phi := (Finset.mem_filter.1 h1).2
        have h2_mem := (Finset.mem_filter.1 h2).1
        have h2_phi := (Finset.mem_filter.1 h2).2
        simp only [Pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at h1_mem h2_mem
        rcases h1_mem with ⟨p1, _, x1, ⟨_, _, hd1⟩, rfl⟩
        rcases h2_mem with ⟨p2, _, x2, ⟨_, _, hd2⟩, rfl⟩
        dsimp only at hpeq; subst hpeq
        have hm1 : x1 / p1 ^ 5 = m := (Prod.mk.inj h1_phi).1
        have hm2 : x2 / p1 ^ 5 = m := (Prod.mk.inj h2_phi).1
        have hx1 : p1 ^ 5 * m = x1 := by rw [← hm1]; exact Nat.mul_div_cancel' hd1
        have hx2 : p1 ^ 5 * m = x2 := by rw [← hm2]; exact Nat.mul_div_cancel' hd2
        rw [← hx1, ← hx2]
      have hmaps_fib : ∀ z ∈ Fib, z.1 ∈ Sols := by
        intro z hz
        have hz_mem := (Finset.mem_filter.1 hz).1
        have hz_phi := (Finset.mem_filter.1 hz).2
        simp only [Pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hz_mem
        rcases hz_mem with ⟨p, hp', x, ⟨_, _, hpx⟩, rfl⟩
        have hp_hi : p ≤ 2 * P := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp').1).2
        have hp_ltM : p < M := lt_of_le_of_lt hp_hi h2P
        have hm_z : x / p ^ 5 = m := (Prod.mk.inj hz_phi).1
        have hr_z : x % M = r := (Prod.mk.inj hz_phi).2
        have hx_eq : p ^ 5 * m = x := by rw [← hm_z]; exact Nat.mul_div_cancel' hpx
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨hp_ltM, ?_⟩
        calc p ^ 5 % M = (p ^ 5 * 1) % M := by simp
          _ = (p ^ 5 * (1 % M)) % M := by rw [Nat.mul_mod_mod]
          _ = (p ^ 5 * ((m * minv) % M)) % M := by rw [← hminv]
          _ = ((p ^ 5 * m) * minv) % M := by rw [Nat.mul_mod_mod, mul_assoc]
          _ = (x * minv) % M := by rw [hx_eq]
          _ = ((x % M) * minv) % M := by rw [Nat.mod_mul_mod]
          _ = c % M := by rw [hr_z]
      calc Fib.card = (Fib.image Prod.fst).card := (Finset.card_image_of_injOn hinj_fib).symm
        _ ≤ Sols.card := Finset.card_le_card (Finset.image_subset_iff.2 hmaps_fib)
        _ ≤ 5 := card_pow5_eq_mod_pow_ten_le_five ht hc_cop10
    · rw [Finset.not_nonempty_iff_eq_empty.1 hfib]; simp
  calc Pairs.card
      = ∑ y ∈ Target, (Pairs.filter (fun z => φ z = y)).card := by
        rw [← Finset.card_eq_sum_card_fiberwise hmaps]
    _ ≤ ∑ _y ∈ Target, 5 := Finset.sum_le_sum hfiber
    _ = Target.card * 5 := by rw [Finset.sum_const, smul_eq_mul]
    _ = 5 * (10 ^ R / P ^ 5) * 2 ^ t := by
        dsimp [Target]
        rw [Finset.card_product, Nat.card_Icc, card_cantorSet hD t, hDcard]
        simp [mul_comm, mul_left_comm]

/-! ## Section 2: Exact `K = 4` `L⁴`-Parseval Bound for Base-10 `{0, 1}` -/

private lemma norm_cantorFourier_add_int {g : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < g) (L : ℕ)
    (θ : ℝ) (m : ℤ) :
    ‖cantorFourier g D L (θ + (m : ℝ))‖ = ‖cantorFourier g D L θ‖ := by
  rw [cantorFourier_eq_prod hD L, cantorFourier_eq_prod hD L, norm_prod, norm_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have harg : (g : ℝ) ^ j * (θ + (m : ℝ)) = (g : ℝ) ^ j * θ + ((((g ^ j : ℕ) : ℤ) * m : ℤ) : ℝ) := by
    push_cast; ring
  rw [harg, psiD_add_int]

private lemma norm_cantorFourier_le_prod_blocks {g : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < g)
    (hDne : D.Nonempty) {R K L : ℕ} (hKL : K * L ≤ R) (θ : ℝ) :
    ‖cantorFourier g D R θ‖ ≤
      ∏ k ∈ Finset.range K, ‖cantorFourier g D L ((g : ℝ) ^ (k * L) * θ)‖ := by
  have hadd : ∀ A B : ℕ, ‖cantorFourier g D (A + B) θ‖ =
      ‖cantorFourier g D A θ‖ * ‖cantorFourier g D B ((g : ℝ) ^ A * θ)‖ := by
    intro A B
    rw [cantorFourier_eq_prod hD (A + B), cantorFourier_eq_prod hD A,
      cantorFourier_eq_prod hD B, norm_prod, norm_prod, norm_prod]
    induction B with
    | zero => simp
    | succ b ihb =>
      rw [show A + (b + 1) = (A + b) + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
        ihb, mul_assoc]
      have harg : (g : ℝ) ^ (A + b) * θ = (g : ℝ) ^ b * ((g : ℝ) ^ A * θ) := by rw [pow_add]; ring
      rw [harg]
  refine (cantorFourier_split_norm_le hD hDne hKL θ).trans (le_of_eq ?_)
  clear hKL
  induction K with
  | zero => simp [cantorFourier_eq_prod hD 0]
  | succ K ih =>
    rw [show (K + 1) * L = K * L + L by ring, hadd, ih, Finset.prod_range_succ]

private lemma prod_le_avg_pow {K : ℕ} (hK : 1 ≤ K) (f : ℕ → ℝ) (hf : ∀ k ∈ Finset.range K, 0 ≤ f k) :
    ∏ k ∈ Finset.range K, f k ≤ (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, (f k) ^ K := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hsum_w : ∑ _k ∈ Finset.range K, (1 / (K : ℝ)) = 1 := by
    simp [Finset.sum_const, div_eq_mul_inv, mul_inv_cancel₀ hKpos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.range K)
    (fun _ => (1 / (K : ℝ))) (fun k => (f k) ^ K)
    (fun _ _ => by positivity) hsum_w (fun k hk => pow_nonneg (hf k hk) K)
  have hlhs : ∏ k ∈ Finset.range K, ((f k) ^ K) ^ (1 / (K : ℝ)) = ∏ k ∈ Finset.range K, f k := by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [← Real.rpow_natCast (f k) K, ← Real.rpow_mul (hf k hk)]
    have h1 : (K : ℝ) * (1 / (K : ℝ)) = 1 := by field_simp [hKpos.ne']
    rw [h1, Real.rpow_one]
  rw [hlhs, ← Finset.mul_sum] at hamgm
  exact hamgm

private lemma continuous_sum_finset {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [this]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    simp_rw [Finset.sum_insert hk]
    have hsum_int : IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b := by
      have heq : (fun x => ∑ i ∈ t, f i x) = ∑ i ∈ t, f i := by ext x; simp
      rw [heq]; exact IntervalIntegrable.sum t fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k t)) hsum_int,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_eAdd_sub (m n : ℕ) :
    ∫ θ in (0 : ℝ)..1, eAdd (θ * ((m : ℝ) - (n : ℝ))) = if m = n then (1 : ℂ) else 0 := by
  by_cases hmn : m = n
  · subst hmn; simp [eAdd_zero]
  · simp only [hmn, ↓reduceIte]
    set k : ℤ := (m : ℤ) - (n : ℤ)
    have hk : k ≠ 0 := by omega
    have hkc : (2 * Real.pi * Complex.I * (k : ℂ) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne'))
        Complex.I_ne_zero) (by exact_mod_cast hk)
    let F : ℝ → ℂ := fun θ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ)) /
      (2 * Real.pi * Complex.I * (k : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (eAdd (θ * ((m : ℝ) - (n : ℝ)))) θ := by
      intro θ _
      have hlin : HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I * (k : ℂ)) * (t : ℂ))
          (2 * Real.pi * Complex.I * (k : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (2 * Real.pi * Complex.I * (k : ℂ))
      have hdiv := hlin.cexp.div_const (2 * Real.pi * Complex.I * (k : ℂ))
      convert hdiv using 1
      unfold eAdd; rw [mul_div_cancel_right₀ _ hkc]; congr 1; dsimp [k]; push_cast; ring
    have hcont : Continuous (fun θ : ℝ => eAdd (θ * ((m : ℝ) - (n : ℝ)))) := by
      unfold eAdd
      exact Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    dsimp [F]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (1 : ℂ)) = 1 := by
      rw [mul_one, show 2 * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have h0 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (0 : ℂ)) = 1 := by simp
    rw [h1, h0, sub_self]

private lemma parseval_trig_poly (s : Finset ℕ) (c : ℕ → ℂ) :
    ∫ θ in (0 : ℝ)..1, ‖∑ n ∈ s, c n * eAdd (θ * (n : ℝ))‖ ^ 2 = ∑ n ∈ s, ‖c n‖ ^ 2 := by
  have hC : ∫ θ in (0 : ℝ)..1, ((‖∑ n ∈ s, c n * eAdd (θ * (n : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      ((∑ n ∈ s, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    have hpt : ∀ θ : ℝ, ((‖∑ n ∈ s, c n * eAdd (θ * (n : ℝ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ s, ∑ n ∈ s, (c m * starRingEnd ℂ (c n)) * eAdd (θ * ((m : ℝ) - (n : ℝ))) := by
      intro θ
      have hsq : ((‖∑ n ∈ s, c n * eAdd (θ * (n : ℝ))‖ ^ 2 : ℝ) : ℂ) =
          (∑ n ∈ s, c n * eAdd (θ * (n : ℝ))) * starRingEnd ℂ (∑ n ∈ s, c n * eAdd (θ * (n : ℝ))) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      rw [hsq, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul]
      have hconj : starRingEnd ℂ (eAdd (θ * (n : ℝ))) = eAdd (-(θ * (n : ℝ))) := by
        unfold eAdd; rw [← Complex.exp_conj]; congr 1
        simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      rw [hconj]
      have hadd : eAdd (θ * (m : ℝ)) * eAdd (-(θ * (n : ℝ))) = eAdd (θ * ((m : ℝ) - (n : ℝ))) := by
        rw [← eAdd_add]; congr 1; ring
      calc (c m * eAdd (θ * (m : ℝ))) * (starRingEnd ℂ (c n) * eAdd (-(θ * (n : ℝ))))
          = (c m * starRingEnd ℂ (c n)) * (eAdd (θ * (m : ℝ)) * eAdd (-(θ * (n : ℝ)))) := by ring
        _ = (c m * starRingEnd ℂ (c n)) * eAdd (θ * ((m : ℝ) - (n : ℝ))) := by rw [hadd]
    simp_rw [hpt]
    have hcont_mn : ∀ m n : ℕ, Continuous (fun θ : ℝ =>
        (c m * starRingEnd ℂ (c n)) * eAdd (θ * ((m : ℝ) - (n : ℝ)))) := fun m n => by
      unfold eAdd
      exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))))
    rw [integral_sum_finset _ _ 0 1 (fun m _ =>
      (continuous_sum_finset _ _ fun n _ => hcont_mn m n).intervalIntegrable 0 1)]
    have hinner : ∀ m ∈ s,
        ∫ θ in (0 : ℝ)..1, ∑ n ∈ s, (c m * starRingEnd ℂ (c n)) * eAdd (θ * ((m : ℝ) - (n : ℝ))) =
          ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
      intro m hm
      rw [integral_sum_finset _ _ 0 1 (fun n _ => (hcont_mn m n).intervalIntegrable 0 1)]
      have hterm : ∀ n ∈ s,
          ∫ θ in (0 : ℝ)..1, (c m * starRingEnd ℂ (c n)) * eAdd (θ * ((m : ℝ) - (n : ℝ))) =
            if m = n then ((‖c m‖ ^ 2 : ℝ) : ℂ) else 0 := fun n _ => by
        rw [intervalIntegral.integral_const_mul, integral_eAdd_sub m n]
        split_ifs with hmn
        · subst hmn; rw [mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        · rw [mul_zero]
      rw [Finset.sum_congr rfl hterm]; simp [hm]
    rw [Finset.sum_congr rfl hinner, Complex.ofReal_sum]
  have hre := congrArg Complex.re hC
  have hre_int : (∫ θ in (0 : ℝ)..1, ((‖∑ n ∈ s, c n * eAdd (θ * (n : ℝ))‖ ^ 2 : ℝ) : ℂ)).re =
      ∫ θ in (0 : ℝ)..1, ‖∑ n ∈ s, c n * eAdd (θ * (n : ℝ))‖ ^ 2 := by
    rw [intervalIntegral.integral_ofReal]; simp
  rw [hre_int, Complex.ofReal_re] at hre
  exact hre

private lemma parseval_L2_bernstein (N : ℕ) (c : ℕ → ℂ) :
    let P : ℝ → ℂ := fun θ => ∑ n ∈ Finset.range N, c n * eAdd (θ * (n : ℝ))
    ∫ θ in (0 : ℝ)..1, ‖deriv P θ‖ ^ 2 ≤
      (2 * Real.pi * (N : ℝ)) ^ 2 * ∫ θ in (0 : ℝ)..1, ‖P θ‖ ^ 2 := by
  intro P
  have hderiv_eq : ∀ θ : ℝ, deriv P θ =
      ∑ n ∈ Finset.range N, (c n * (2 * Real.pi * Complex.I * (n : ℂ))) * eAdd (θ * (n : ℝ)) := by
    intro θ
    have hterm : ∀ n ∈ Finset.range N,
        HasDerivAt (fun t : ℝ => c n * eAdd (t * (n : ℝ)))
          ((c n * (2 * Real.pi * Complex.I * (n : ℂ))) * eAdd (θ * (n : ℝ))) θ := by
      intro n _
      unfold eAdd
      have hc : HasDerivAt (fun t : ℝ => (t : ℂ) * (n : ℂ)) (n : ℂ) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const (n : ℂ)
      have h1 : HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I : ℂ) * ((t * (n : ℝ) : ℝ) : ℂ))
          ((2 * Real.pi * Complex.I : ℂ) * (n : ℂ)) θ := by
        simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using hc.const_mul (2 * Real.pi * Complex.I : ℂ)
      have hexp := (h1.cexp).const_mul (c n)
      convert hexp using 1; ring
    exact (HasDerivAt.fun_sum hterm).deriv
  simp_rw [hderiv_eq]
  rw [parseval_trig_poly, parseval_trig_poly, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [norm_mul, mul_pow, mul_comm (‖c n‖ ^ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast]
  have hlt : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.1 hn).le
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hlt (by positivity)) 2

private lemma norm_psiD_zero_one (θ : ℝ) :
    ‖psiD ({0, 1} : Finset ℕ) θ‖ = |Real.cos (Real.pi * θ)| := by
  have hDcard : ({0, 1} : Finset ℕ).card = 2 := by decide
  unfold psiD
  rw [hDcard, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  simp only [Nat.cast_zero, mul_zero, eAdd_zero, Nat.cast_one, mul_one]
  rw [norm_mul, norm_inv, Complex.norm_natCast]; push_cast
  have hsq : ‖(1 : ℂ) + eAdd θ‖ ^ 2 = (2 * |Real.cos (Real.pi * θ)|) ^ 2 := by
    have hre : ((1 : ℂ) + eAdd θ).re = 1 + Real.cos (2 * Real.pi * θ) := by
      unfold eAdd
      have h1 : 2 * Real.pi * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [Complex.add_re, Complex.one_re, h1, Complex.exp_ofReal_mul_I_re]
    have him : ((1 : ℂ) + eAdd θ).im = Real.sin (2 * Real.pi * θ) := by
      unfold eAdd
      have h1 : 2 * Real.pi * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [Complex.add_im, Complex.one_im, zero_add, h1, Complex.exp_ofReal_mul_I_im]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * θ)
    have h2cos : Real.cos (2 * Real.pi * θ) = 2 * Real.cos (Real.pi * θ) ^ 2 - 1 := by
      have := Real.cos_two_mul (Real.pi * θ)
      rw [show 2 * (Real.pi * θ) = 2 * Real.pi * θ by ring] at this; exact this
    have habs : |Real.cos (Real.pi * θ)| ^ 2 = Real.cos (Real.pi * θ) ^ 2 := sq_abs _
    nlinarith [hsc, h2cos, habs]
  have hnorm : ‖(1 : ℂ) + eAdd θ‖ = 2 * |Real.cos (Real.pi * θ)| := by
    nlinarith [norm_nonneg ((1 : ℂ) + eAdd θ), abs_nonneg (Real.cos (Real.pi * θ)), hsq]
  rw [hnorm]; ring

private lemma sum_cos_tenth_zero (x : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk9 : k ≤ 9) :
    ∑ r ∈ Finset.range 10, Real.cos (2 * Real.pi * (k : ℝ) * ((x + (r : ℝ)) / 10)) = 0 := by
  have hC : ∑ r ∈ Finset.range 10, eAdd ((k : ℝ) * ((x + (r : ℝ)) / 10)) = 0 := by
    have hfac : ∀ r ∈ Finset.range 10,
        eAdd ((k : ℝ) * ((x + (r : ℝ)) / 10)) =
          eAdd ((k : ℝ) * x / 10) * eAdd ((r : ℝ) * (k : ℝ) / 10) := fun r _ => by
      rw [← eAdd_add]; congr 1; ring
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
    have horth := char_orth_mod (d := 10) (by omega) (k : ℤ)
    have hndvd : ¬ ((10 : ℤ) ∣ (k : ℤ)) := by
      intro hdvd; have := Int.le_of_dvd (by omega) hdvd; omega
    push_cast at horth
    rw [ite_eq_right_iff.2 (fun h => absurd h hndvd)] at horth
    rw [horth, mul_zero]
  have hre := congrArg Complex.re hC
  rw [Complex.zero_re, Complex.re_sum] at hre
  have hterm : ∀ r ∈ Finset.range 10,
      (eAdd ((k : ℝ) * ((x + (r : ℝ)) / 10))).re =
        Real.cos (2 * Real.pi * (k : ℝ) * ((x + (r : ℝ)) / 10)) := fun r _ => by
    unfold eAdd
    have harg : 2 * Real.pi * Complex.I * (((k : ℝ) * ((x + (r : ℝ)) / 10) : ℝ) : ℂ) =
        (((2 * Real.pi * (k : ℝ) * ((x + (r : ℝ)) / 10)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  rw [Finset.sum_congr rfl hterm] at hre
  exact hre

private lemma c1_L4_exact_energy (L : ℕ) :
    ∫ θ in (0 : ℝ)..1, ‖cantorFourier 10 ({0, 1} : Finset ℕ) L θ‖ ^ 4 = (3 / 8 : ℝ) ^ L := by
  set D : Finset ℕ := {0, 1}
  have hD : ∀ d ∈ D, d < 10 := by intro d hd; simp [D] at hd; omega
  have hrow : ∀ x : ℝ, ∑ r ∈ Finset.range 10, ‖psiD D ((x + (r : ℝ)) / 10)‖ ^ 4 = 15 / 4 := by
    intro x
    have hpt : ∀ r ∈ Finset.range 10,
        ‖psiD D ((x + (r : ℝ)) / 10)‖ ^ 4 =
          (1 / 8 : ℝ) *
            (Real.cos (2 * Real.pi * 2 * ((x + (r : ℝ)) / 10)) +
              4 * Real.cos (2 * Real.pi * 1 * ((x + (r : ℝ)) / 10)) + 3) := fun r _ => by
      rw [norm_psiD_zero_one]
      set t := Real.pi * ((x + (r : ℝ)) / 10)
      have habs : |Real.cos t| ^ 4 = Real.cos t ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
      have h2 : Real.cos (2 * t) = 2 * Real.cos t ^ 2 - 1 := Real.cos_two_mul t
      have h4 : Real.cos (4 * t) = 2 * Real.cos (2 * t) ^ 2 - 1 := by
        have := Real.cos_two_mul (2 * t); rw [show 2 * (2 * t) = 4 * t by ring] at this; exact this
      have hrw4 : 2 * Real.pi * 2 * ((x + (r : ℝ)) / 10) = 4 * t := by dsimp [t]; ring
      have hrw2 : 2 * Real.pi * 1 * ((x + (r : ℝ)) / 10) = 2 * t := by dsimp [t]; ring
      rw [habs, hrw4, hrw2, h4, h2]; ring
    have hz2 := sum_cos_tenth_zero x (k := 2) (by omega) (by omega)
    have hz1 := sum_cos_tenth_zero x (k := 1) (by omega) (by omega)
    push_cast at hz2 hz1
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hz2, hz1]
    norm_num
  have hcont_cf : ∀ m : ℕ, Continuous (cantorFourier 10 D m) := fun m => by
    unfold cantorFourier eAdd
    refine continuous_const.mul (continuous_sum_finset _ _ fun n _ => ?_)
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
  induction L with
  | zero =>
    have h0 : ∀ θ : ℝ, ‖cantorFourier 10 D 0 θ‖ ^ 4 = 1 := fun θ => by
      rw [cantorFourier_eq_prod hD 0]; simp
    simp [h0]
  | succ L ih =>
    have hcont : Continuous (fun θ : ℝ => ‖cantorFourier 10 D (L + 1) θ‖ ^ 4) :=
      (hcont_cf (L + 1)).norm.pow 4
    have hsplit_aux : ∀ m : ℕ,
        ∑ r ∈ Finset.range m, ∫ θ in ((r : ℝ) / 10)..(((r + 1 : ℕ) : ℝ) / 10),
          ‖cantorFourier 10 D (L + 1) θ‖ ^ 4 =
        ∫ θ in (0 : ℝ)..((m : ℝ) / 10), ‖cantorFourier 10 D (L + 1) θ‖ ^ 4 := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    have hsplit : ∫ θ in (0 : ℝ)..1, ‖cantorFourier 10 D (L + 1) θ‖ ^ 4 =
        ∑ r ∈ Finset.range 10, ∫ θ in ((r : ℝ) / 10)..(((r + 1 : ℕ) : ℝ) / 10),
          ‖cantorFourier 10 D (L + 1) θ‖ ^ 4 := by
      have h10 := hsplit_aux 10
      rw [show ((10 : ℕ) : ℝ) / 10 = 1 by norm_num] at h10
      exact h10.symm
    have hsub : ∀ r ∈ Finset.range 10,
        ∫ θ in ((r : ℝ) / 10)..(((r + 1 : ℕ) : ℝ) / 10), ‖cantorFourier 10 D (L + 1) θ‖ ^ 4 =
          (1 / 10 : ℝ) * ∫ x in (0 : ℝ)..1,
            ‖psiD D ((x + (r : ℝ)) / 10)‖ ^ 4 * ‖cantorFourier 10 D L x‖ ^ 4 := by
      intro r _
      have hcomp := intervalIntegral.integral_comp_mul_add
        (f := fun θ : ℝ => ‖cantorFourier 10 D (L + 1) θ‖ ^ 4) (a := (0 : ℝ)) (b := 1)
        (c := (1 / 10 : ℝ)) (d := (r : ℝ) / 10) (by norm_num)
      have ha : (1 / 10 : ℝ) * 0 + (r : ℝ) / 10 = (r : ℝ) / 10 := by ring
      have hb : (1 / 10 : ℝ) * 1 + (r : ℝ) / 10 = ((r + 1 : ℕ) : ℝ) / 10 := by push_cast; ring
      rw [ha, hb] at hcomp
      have hinv : ((1 / 10 : ℝ)⁻¹ : ℝ) = 10 := by norm_num
      rw [hinv, smul_eq_mul] at hcomp
      have heq_int : ∫ x in (0 : ℝ)..1, ‖cantorFourier 10 D (L + 1) ((1 / 10 : ℝ) * x + (r : ℝ) / 10)‖ ^ 4 =
          ∫ x in (0 : ℝ)..1, ‖psiD D ((x + (r : ℝ)) / 10)‖ ^ 4 * ‖cantorFourier 10 D L x‖ ^ 4 := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        have harg : (1 / 10 : ℝ) * x + (r : ℝ) / 10 = (x + (r : ℝ)) / 10 := by ring
        rw [harg, cantorFourier_eq_prod hD (L + 1), Finset.prod_range_succ', norm_mul, mul_pow]
        push_cast; rw [pow_zero, one_mul]
        have htail : ‖∏ j ∈ Finset.range L, psiD D ((10 : ℝ) ^ (j + 1) * ((x + (r : ℝ)) / 10))‖ =
            ‖cantorFourier 10 D L x‖ := by
          rw [cantorFourier_eq_prod hD L, norm_prod, norm_prod]
          refine Finset.prod_congr rfl fun j _ => ?_
          have h10j : (10 : ℝ) ^ (j + 1) * ((x + (r : ℝ)) / 10) =
              (10 : ℝ) ^ j * x + ((((10 ^ j * r : ℕ) : ℤ) : ℝ)) := by
            rw [pow_succ]; push_cast; ring
          push_cast; rw [h10j, psiD_add_int]
        rw [htail, mul_comm]
      linarith [hcomp, heq_int]
    rw [hsplit, Finset.sum_congr rfl hsub, ← Finset.mul_sum]
    have hcont_term : ∀ r : ℕ, Continuous (fun x : ℝ => ‖psiD D ((x + (r : ℝ)) / 10)‖ ^ 4 * ‖cantorFourier 10 D L x‖ ^ 4) := by
      intro r
      have hc1 : Continuous (fun x : ℝ => psiD D ((x + (r : ℝ)) / 10)) := by
        unfold psiD eAdd
        refine continuous_const.mul (continuous_sum_finset _ _ fun d _ => ?_)
        exact Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (((continuous_id.add continuous_const).div_const 10).mul continuous_const)))
      exact (hc1.norm.pow 4).mul ((hcont_cf L).norm.pow 4)
    rw [← integral_sum_finset _ _ 0 1 (fun r _ => (hcont_term r).intervalIntegrable 0 1)]
    have hpt : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        ∑ r ∈ Finset.range 10, ‖psiD D ((x + (r : ℝ)) / 10)‖ ^ 4 * ‖cantorFourier 10 D L x‖ ^ 4 =
          (15 / 4 : ℝ) * ‖cantorFourier 10 D L x‖ ^ 4 := fun x _ => by
      rw [← Finset.sum_mul, hrow x]
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul, ih, pow_succ']
    ring

/-- **Theorem 5 (`c1_mod_k4_parseval_bound`) — Exact `L⁴`-Parseval `K = 4` Bound for Base-10 `{0, 1}`**:
For ANY `d ≥ 2` with `gcd(10, d) = 1` and ANY `L, R` with `4 * L ≤ R`:
  `|#{x ∈ 𝒜_{10,{0,1}}(R) : d ∣ x} - 2^R / d| ≤
      (2^R / d) * (d * (3 / 8)^L + 8 * π * 10^L * (3 / 8)^L)`.
Closes the middle-medium bridge `X^{1/20} < p ≤ X^{1/10}` between `K = 6` and `K = 2` for `C1` `5`-free! -/
theorem c1_mod_k4_parseval_bound {d R L : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime 10 d) (h4L : 4 * L ≤ R) :
    let D : Finset ℕ := {0, 1}
    |(((cantorSet 10 D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
        ((2 : ℝ) ^ R) / (d : ℝ)| ≤
      (((2 : ℝ) ^ R) / (d : ℝ)) *
        ((d : ℝ) * ((3 : ℝ) / 8) ^ L + 8 * Real.pi * ((10 : ℝ) ^ L) * ((3 : ℝ) / 8) ^ L) := by
  intro D
  have hD : ∀ x ∈ D, x < 10 := by intro x hx; simp [D] at hx; omega
  have hDcard : D.card = 2 := by decide
  have hDne : D.Nonempty := ⟨0, by simp [D]⟩
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hmR_ne : ((2 : ℂ) ^ R) ≠ 0 := pow_ne_zero R (by norm_num)
  have hfourier : |(((cantorSet 10 D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
      ((2 : ℝ) ^ R) / (d : ℝ)| ≤
      (((2 : ℝ) ^ R) / (d : ℝ)) *
        ∑ a ∈ Finset.Ico (1 : ℕ) d, ‖cantorFourier 10 D R ((a : ℝ) / (d : ℝ))‖ := by
    have hcard_C : ((((cantorSet 10 D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) : ℂ) =
        (((2 : ℂ) ^ R) / (d : ℂ)) *
          ∑ a ∈ Finset.range d, cantorFourier 10 D R ((a : ℝ) / (d : ℝ)) := by
      have h1 : ((((cantorSet 10 D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) : ℂ) =
          ((d : ℂ)⁻¹) * ∑ x ∈ cantorSet 10 D R,
            ∑ a ∈ Finset.range d, eAdd ((a : ℝ) * (x : ℝ) / (d : ℝ)) := by
        have hinner : ∀ x ∈ cantorSet 10 D R,
            ∑ a ∈ Finset.range d, eAdd ((a : ℝ) * (x : ℝ) / (d : ℝ)) =
              if d ∣ x then (d : ℂ) else 0 := fun x _ => by
          have h := char_orth_mod (by omega : 1 ≤ d) (x : ℤ)
          simpa only [Int.cast_natCast, Int.natCast_dvd_natCast] using h
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          mul_left_comm, inv_mul_cancel₀ (by exact_mod_cast hdpos.ne'), mul_one]
        norm_cast
      rw [h1, Finset.sum_comm, div_eq_mul_inv, mul_comm ((2 : ℂ) ^ R), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold cantorFourier
      rw [hDcard]; push_cast
      rw [← mul_assoc, mul_inv_cancel₀ hmR_ne, one_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1; ring
    have hrange_split : Finset.range d = insert 0 (Finset.Ico 1 d) := by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0_not : (0 : ℕ) ∉ Finset.Ico 1 d := by simp
    have hPhi0 : cantorFourier 10 D R (((0 : ℕ) : ℝ) / (d : ℝ)) = 1 := by
      unfold cantorFourier
      rw [Nat.cast_zero, zero_div]
      have hterm : ∀ x ∈ cantorSet 10 D R, eAdd (0 * (x : ℝ)) = 1 := fun _ _ => by simp [eAdd_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_cantorSet hD R, hDcard, nsmul_eq_mul, mul_one]
      push_cast; exact inv_mul_cancel₀ hmR_ne
    have hdiff_C : ((((cantorSet 10 D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
        ((2 : ℝ) ^ R) / (d : ℝ) : ℂ) =
        (((2 : ℂ) ^ R) / (d : ℂ)) *
          ∑ a ∈ Finset.Ico 1 d, cantorFourier 10 D R ((a : ℝ) / (d : ℝ)) := by
      rw [hcard_C, hrange_split, Finset.sum_insert h0_not, hPhi0, mul_add, mul_one]
      push_cast; ring
    have hnorm_eq : |(((cantorSet 10 D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
        ((2 : ℝ) ^ R) / (d : ℝ)| =
        ‖((((cantorSet 10 D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
          ((2 : ℝ) ^ R) / (d : ℝ) : ℂ)‖ := by
      have hcast : (((((cantorSet 10 D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
          ((2 : ℝ) ^ R) / (d : ℝ) : ℝ) : ℂ) =
          ((((cantorSet 10 D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
          ((2 : ℝ) ^ R) / (d : ℝ) : ℂ) := by push_cast; rfl
      rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, hdiff_C, norm_mul, norm_div, Complex.norm_pow, Complex.norm_ofNat, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  set S_idx := Finset.Ico (1 : ℕ) d
  have hpow_bij : ∀ (m : ℕ), ∑ a ∈ S_idx, ‖cantorFourier 10 D L (((10 : ℝ) ^ m) * ((a : ℝ) / (d : ℝ)))‖ ^ 4 =
      ∑ a ∈ S_idx, ‖cantorFourier 10 D L ((a : ℝ) / (d : ℝ))‖ ^ 4 := by
    intro m
    have hcopM : Nat.Coprime (10 ^ m) d := hcop.pow_left m
    have hinv : ∀ a ∈ S_idx, (10 ^ m * a) % d ∈ S_idx := by
      intro a ha; simp only [S_idx, Finset.mem_Ico] at ha ⊢
      refine ⟨?_, Nat.mod_lt _ (by omega)⟩
      by_contra h0; push Not at h0
      have hdvd : d ∣ 10 ^ m * a := Nat.dvd_of_mod_eq_zero (by omega)
      have hda : d ∣ a := hcopM.symm.dvd_of_dvd_mul_left hdvd
      have := Nat.le_of_dvd (by omega) hda; omega
    have hinj : Set.InjOn (fun a : ℕ => (10 ^ m * a) % d) ↑S_idx := by
      intro a ha b hb heq
      have ha_lt : a < d := (Finset.mem_Ico.1 ha).2
      have hb_lt : b < d := (Finset.mem_Ico.1 hb).2
      have hab : a ≡ b [MOD d] := Nat.ModEq.cancel_left_of_coprime hcopM.symm heq
      rw [Nat.ModEq, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hab; exact hab
    have hmod_eq : ∀ a ∈ S_idx,
        ‖cantorFourier 10 D L (((10 : ℝ) ^ m) * ((a : ℝ) / (d : ℝ)))‖ =
          ‖cantorFourier 10 D L ((((10 ^ m * a) % d : ℕ) : ℝ) / (d : ℝ))‖ := by
      intro a _
      set q : ℕ := 10 ^ m * a / d
      set r : ℕ := (10 ^ m * a) % d
      have hdiv : d * q + r = 10 ^ m * a := Nat.div_add_mod (10 ^ m * a) d
      have h1 : ((10 : ℝ) ^ m) * (a : ℝ) = (d : ℝ) * (q : ℝ) + (r : ℝ) := by
        have h0 : ((10 ^ m * a : ℕ) : ℝ) = ((d * q + r : ℕ) : ℝ) := by exact_mod_cast hdiv.symm
        push_cast at h0; linarith
      have hR : ((10 : ℝ) ^ m) * ((a : ℝ) / (d : ℝ)) = ((r : ℝ) / (d : ℝ)) + ((q : ℤ) : ℝ) := by
        have hqZ : ((q : ℤ) : ℝ) = (q : ℝ) := by norm_cast
        rw [hqZ]; field_simp [hdpos.ne']; linarith
      rw [hR, norm_cantorFourier_add_int hD L]
    rw [Finset.sum_congr rfl fun a ha => by rw [hmod_eq a ha]]
    have himg : S_idx.image (fun a : ℕ => (10 ^ m * a) % d) = S_idx := by
      refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hinv) ?_
      rw [Finset.card_image_of_injOn hinj]
    rw [← Finset.sum_image (f := fun b : ℕ => ‖cantorFourier 10 D L ((b : ℝ) / (d : ℝ))‖ ^ 4) hinj, himg]
  have h4block : ∑ a ∈ S_idx, ‖cantorFourier 10 D R ((a : ℝ) / (d : ℝ))‖ ≤
      ∑ a ∈ S_idx, ‖cantorFourier 10 D L ((a : ℝ) / (d : ℝ))‖ ^ 4 := by
    have hpt : ∑ a ∈ S_idx, ‖cantorFourier 10 D R ((a : ℝ) / (d : ℝ))‖ ≤
        ∑ a ∈ S_idx, (1 / (4 : ℝ)) *
          ∑ k ∈ Finset.range 4, ‖cantorFourier 10 D L ((10 : ℝ) ^ (k * L) * ((a : ℝ) / (d : ℝ)))‖ ^ 4 :=
      Finset.sum_le_sum fun a _ =>
        (norm_cantorFourier_le_prod_blocks hD hDne h4L _).trans
          (prod_le_avg_pow (K := 4) (by omega) _ fun _ _ => norm_nonneg _)
    refine hpt.trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun k _ => hpow_bij (k * L), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  refine (hfourier.trans (mul_le_mul_of_nonneg_left h4block (by positivity))).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  set δ : ℝ := 1 / (d : ℝ)
  have hδ_pos : 0 < δ := by positivity
  let P_cf : ℝ → ℂ := fun θ => (cantorFourier 10 D L θ) ^ 2
  let f : ℝ → ℂ := fun θ => (cantorFourier 10 D L θ) ^ 4
  have hsmooth_cf : ContDiff ℝ 1 (cantorFourier 10 D L) := by
    unfold cantorFourier eAdd
    refine contDiff_const.mul (ContDiff.sum fun m _ => ?_)
    exact Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const)))
  have hsmooth_P : ContDiff ℝ 1 P_cf := hsmooth_cf.pow 2
  have hsmooth : ContDiff ℝ 1 f := hsmooth_cf.pow 4
  set N : ℕ := 2 * 10 ^ L
  let T2 := cantorSet 10 D L ×ˢ cantorSet 10 D L
  let c : ℕ → ℂ := fun m =>
    (((2 : ℂ) ^ L)⁻¹) ^ 2 * (((T2.filter (fun p => p.1 + p.2 = m)).card : ℕ) : ℂ)
  have hP_eq : ∀ θ : ℝ, P_cf θ = ∑ m ∈ Finset.range N, c m * eAdd (θ * (m : ℝ)) := by
    intro θ
    dsimp [P_cf]; unfold cantorFourier; rw [hDcard]; push_cast; rw [mul_pow]; congr 1
    have hsq : (∑ n ∈ cantorSet 10 D L, eAdd (θ * (n : ℝ))) ^ 2 =
        ∑ p ∈ T2, eAdd (θ * (((p.1 + p.2 : ℕ) : ℝ))) := by
      rw [pow_two, Finset.sum_mul, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← eAdd_add]; congr 1; push_cast; ring
    rw [hsq]
    have hmaps : ∀ p ∈ T2, p.1 + p.2 ∈ Finset.range N := by
      intro p hp
      simp only [T2, Finset.mem_product] at hp
      have h1 := cantorSet_lt hD L p.1 hp.1
      have h2 := cantorSet_lt hD L p.2 hp.2
      rw [Finset.mem_range]; dsimp [N]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hconst : ∑ p ∈ T2.filter (fun p => p.1 + p.2 = m),
        eAdd (θ * (((p.1 + p.2 : ℕ) : ℝ))) =
        (((T2.filter (fun p => p.1 + p.2 = m)).card : ℕ) : ℂ) * eAdd (θ * (m : ℝ)) := by
      have hrew : ∀ p ∈ T2.filter (fun p => p.1 + p.2 = m),
          eAdd (θ * (((p.1 + p.2 : ℕ) : ℝ))) = eAdd (θ * (m : ℝ)) := by
        intro p hp; rw [(Finset.mem_filter.1 hp).2]
      rw [Finset.sum_congr rfl hrew, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]; dsimp [c]; ring
  have hbern := parseval_L2_bernstein N c
  have hP_fun : P_cf = (fun θ => ∑ m ∈ Finset.range N, c m * eAdd (θ * (m : ℝ))) := funext hP_eq
  rw [← hP_fun] at hbern
  have hP_L2 : ∫ θ in (0 : ℝ)..1, ‖P_cf θ‖ ^ 2 = ((3 : ℝ) / 8) ^ L := by
    have hpt : ∀ θ : ℝ, ‖P_cf θ‖ ^ 2 = ‖cantorFourier 10 D L θ‖ ^ 4 := fun θ => by
      dsimp [P_cf]; rw [norm_pow, ← pow_mul]
    simp_rw [hpt]; exact c1_L4_exact_energy L
  dsimp only at hbern; rw [hP_L2] at hbern
  let frac : ℕ → ℝ := fun a => (a : ℝ) / (d : ℝ)
  have hinj : Set.InjOn frac ↑S_idx := by
    intro a _ b _ heq; dsimp [frac] at heq
    exact_mod_cast (div_left_inj₀ hdpos.ne').1 heq
  set S : Finset ℝ := S_idx.image frac
  have hmem : ∀ x ∈ S, δ / 2 ≤ x ∧ x ≤ 1 - δ / 2 := by
    intro x hx; rw [Finset.mem_image] at hx; obtain ⟨a, ha, rfl⟩ := hx
    simp only [S_idx, Finset.mem_Ico] at ha
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1
    have ha2 : (a : ℝ) ≤ (d : ℝ) - 1 := by
      have : (a : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast ha.2
      linarith
    constructor
    · dsimp [δ, frac]; rw [div_div, div_le_div_iff₀ (by positivity) hdpos]; nlinarith
    · dsimp [δ, frac]; rw [div_div, le_sub_iff_add_le, div_add_div _ _ hdpos.ne' (by positivity),
        div_le_one (by positivity)]; nlinarith
  have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y| := by
    intro x hx y hy hne; rw [Finset.mem_image] at hx hy
    obtain ⟨a, _, rfl⟩ := hx; obtain ⟨b, _, rfl⟩ := hy
    have hab : (a : ℤ) - (b : ℤ) ≠ 0 := by
      intro h0; apply hne; dsimp [frac]; congr 1; exact_mod_cast (by omega : a = b)
    have hge1 : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by exact_mod_cast Int.one_le_abs hab
    dsimp [δ, frac]; rw [← sub_div, abs_div, abs_of_pos hdpos]
    exact div_le_div_of_nonneg_right hge1 hdpos.le
  have hsg := sobolev_gallagher_well_spaced hsmooth hδ_pos S hmem hsep
  have hsum_eq : ∑ a ∈ S_idx, ‖cantorFourier 10 D L ((a : ℝ) / (d : ℝ))‖ ^ 4 =
      ∑ x ∈ S, ‖f x‖ := by
    rw [Finset.sum_image (f := fun x => ‖f x‖) hinj]
    refine Finset.sum_congr rfl fun a _ => by simp [f, frac]
  have hint_f : ∫ θ in (0 : ℝ)..1, ‖f θ‖ = ((3 : ℝ) / 8) ^ L := by
    have : ∀ θ : ℝ, ‖f θ‖ = ‖cantorFourier 10 D L θ‖ ^ 4 := fun θ => by simp [f]
    simp_rw [this]; exact c1_L4_exact_energy L
  have hint_df : ∫ θ in (0 : ℝ)..1, ‖deriv f θ‖ ≤ 8 * Real.pi * ((10 : ℝ) ^ L) * ((3 : ℝ) / 8) ^ L := by
    set B : ℝ := 2 * Real.pi * (N : ℝ)
    have hBpos : 0 < B := by dsimp [B, N]; positivity
    have hf_eq_P2 : f = P_cf ^ 2 := by ext θ; dsimp [f, P_cf]; ring
    have hpt : ∀ θ : ℝ, ‖deriv f θ‖ ≤ B * ‖P_cf θ‖ ^ 2 + (1 / B) * ‖deriv P_cf θ‖ ^ 2 := by
      intro θ
      have hP : HasDerivAt P_cf (deriv P_cf θ) θ := (hsmooth_P.differentiable (by simp) θ).hasDerivAt
      have hpow : HasDerivAt f ((2 : ℂ) * P_cf θ * deriv P_cf θ) θ := by
        rw [hf_eq_P2]; convert HasDerivAt.pow hP 2 using 1; ring
      rw [hpow.deriv, norm_mul, norm_mul, Complex.norm_ofNat]
      set u := ‖P_cf θ‖
      set v := ‖deriv P_cf θ‖
      have hsq : 0 ≤ (Real.sqrt B * u - (1 / Real.sqrt B) * v) ^ 2 := sq_nonneg _
      have hsb : Real.sqrt B ^ 2 = B := Real.sq_sqrt hBpos.le
      have hsb_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.2 hBpos).ne'
      have hcross : (Real.sqrt B * u) * ((1 / Real.sqrt B) * v) = u * v := by field_simp [hsb_ne]
      have hsq2 : ((1 / Real.sqrt B) * v) ^ 2 = (1 / B) * v ^ 2 := by rw [mul_pow, one_div_pow, hsb]
      nlinarith [hsq, hsb, hcross, hsq2]
    have hcont_df : Continuous (fun θ => ‖deriv f θ‖) := (hsmooth.continuous_deriv (by simp)).norm
    have hcont_t1 : Continuous (fun θ => B * ‖P_cf θ‖ ^ 2) :=
      continuous_const.mul (hsmooth_P.continuous.norm.pow 2)
    have hcont_t2 : Continuous (fun θ => (1 / B) * ‖deriv P_cf θ‖ ^ 2) :=
      continuous_const.mul ((hsmooth_P.continuous_deriv (by simp)).norm.pow 2)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1)
      (hcont_df.intervalIntegrable 0 1) ((hcont_t1.add hcont_t2).intervalIntegrable 0 1) (fun θ _ => hpt θ)
    simp only [Pi.add_apply] at hmono
    rw [intervalIntegral.integral_add (hcont_t1.intervalIntegrable 0 1) (hcont_t2.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hP_L2] at hmono
    have hB_val : B = 4 * Real.pi * ((10 : ℝ) ^ L) := by dsimp [B, N]; push_cast; ring
    calc ∫ θ in (0 : ℝ)..1, ‖deriv f θ‖
        ≤ B * ((3 : ℝ) / 8) ^ L + (1 / B) * (B ^ 2 * ((3 : ℝ) / 8) ^ L) :=
          hmono.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbern (by positivity)))
      _ = 2 * B * ((3 : ℝ) / 8) ^ L := by field_simp [hBpos.ne']; ring
      _ = 8 * Real.pi * ((10 : ℝ) ^ L) * ((3 : ℝ) / 8) ^ L := by rw [hB_val]; ring
  have hinv_δ : 1 / δ = (d : ℝ) := by dsimp [δ]; field_simp [hdpos.ne']
  rw [hsum_eq]; rw [hinv_δ, hint_f] at hsg
  exact hsg.trans (add_le_add le_rfl hint_df)

end S009C1FiveFreeEndToEnd

