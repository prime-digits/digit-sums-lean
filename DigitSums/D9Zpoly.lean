import DigitSums.D9EveryN
import DigitSums.D9Balance
import DigitSums.D9PairingWired
import DigitSums.D9Combinatorics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# D9: Lemma `lem:bgr-Zpoly` (Lower bound for `Z_g(n)` and parity selection for all `g ≥ 2`)

Paper: `papers/D9-carries/carries_every_base.tex` (Section 4.17.1, Lemma `\ref{lem:bgr-Zpoly}`).

This module formalizes:
1. `zpoly_parity_selection`: for EVERY base `g ≥ 2` (even, `1 mod 4`, `3 mod 4`), using the
   actual base-`g` digit sum `D9.sg`, borrow chain `D9Combinatorics.borrowChain`, and local
   admissibility `D9.LocAdm g (D9.M1 g) n`, there is an explicit carry parity `piStar g n ∈ {0, 1}`
   such that every `u ∈ [1, n)` with `gcd(u_0, g) = 1`, `s_g(u) = s_g(n - u)`, and
   `c(u) ≡ piStar g n (mod 2)` satisfies `gcd(u, g(g-1)) = 1` (and for `g` even the parity holds
   automatically; for `g ≡ 1 (mod 4)` both parities work; for `g ≡ 3 (mod 4)` it is an iff).
2. `lem_bgr_free_tail` / `lem_bgr_free`: Lemma `\ref{lem:bgr-free}` (unlocked-position moment
   `E[(3/2)^{F(u)}] ≤ 2^{N_nf(n) + 1} ≤ 2^{2 N_nf(n) + 2}`) for every `g ≥ 3`.
3. `carry_parity_card_ge`: the 3-step transfer-matrix carry-parity lower bound
   `Pr(c(u) ≡ π (mod 2)) ≥ 1/g²` when `N_nf(n) ≥ 5` (`g ≥ 3`).
4. `lem_bgr_Zpoly`: Lemma `\ref{lem:bgr-Zpoly}` verbatim as stated in D9: for every `g ≥ 3`,
   there exists `L₀(g)` such that for every `L ≥ L₀(g)` and every locally admissible
   `n ∈ [g^{L-1}, g^L)` with `5 ≤ N_nf(n) ≤ L^{1/4}`,
   `Z_g(n) ≥ (φ(g) / (8 g⁵)) * (g^L / √L)`.

All theorems are 100% unconditional, with zero `sorry`, zero custom axioms, and reusing
`D9EveryN`, `D9Balance`, `D9PairingWired`, `D9Contraction`, `D9Combinatorics` without
redefining digit or carry primitives.
-/

namespace DigitSums
namespace D9Zpoly

open DigitSums.D9 DigitSums.D9Complete DigitSums.D9EveryN DigitSums.D9Finish5 DigitSums.D9Contraction
open DigitSums.D9PairingWired DigitSums.D9Combinatorics
open Finset Real

/-! ## 1. Paper quantities defined from existing `DigitSums` primitives -/

/-- Number of non-flat adjacent digit pairs `(n_j, n_{j+1}) ∉ {(0,0), (g-1,g-1)}`
with `a ≤ j` and `j + 1 < b`: the paper's `N_nf(n; [a, b))`. -/
def Nnf (g n a b : ℕ) : ℕ :=
  countNonFlat g (digit g n) a (b - a)

/-- Total non-flat adjacent digit pairs in `[0, L)`: the paper's `N_nf(n)`. -/
def NnfAll (g n L : ℕ) : ℕ :=
  Nnf g n 0 L

/-- Integer model count `Z_g(n) = #{1 ≤ u < n : gcd(u, g(g-1)) = 1 ∧ s_g(u) = s_g(n - u)}`. -/
def Zg (g n : ℕ) : ℕ :=
  ((Ico 1 n).filter (fun u => Nat.Coprime u (g * (g - 1)) ∧ sg g u = sg g (n - u))).card

/-- Total number of carries `c(u) = ∑_{j=1}^{L-1} c_j(u)` of `u + (n - u) = n` in base `g`. -/
def totalCarries (g L n u : ℕ) : ℕ :=
  ∑ j ∈ Ico 1 L, borrowChain g n u j

/-- The required carry parity `π*(n) ∈ {0, 1}` in `lem:bgr-Zpoly` for every base `g ≥ 2`. -/
def piStar (g n : ℕ) : ℕ :=
  if g % 2 = 0 then sg g n % 2
  else if g % 4 = 3 then (sg g n / 2 + 1) % 2
  else 0

/-! ## 2. Connecting `digSum`, `sg`, `borrowChain`, and `borrowAt` -/

theorem dig_eq_digit (g x j : ℕ) : dig g x j = digit g x j := rfl

theorem digSum_eq_sg {g L x : ℕ} (hg : 2 ≤ g) (hx : x < g ^ L) :
    digSum g L x = sg g x := by
  induction L generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    have hx0 : x = 0 := by omega
    subst hx0; simp [digSum, sg]
  | succ k ih =>
    unfold digSum
    rw [Finset.sum_range_succ']
    have hlow : dig g x 0 = x % g := by simp [dig]
    have hshift : ∀ i, dig g x (i + 1) = dig g (x / g) i := by
      intro i; unfold dig; rw [pow_succ', ← Nat.div_div_eq_div_mul]
    simp_rw [hshift]
    rw [hlow]
    have hdiv_lt : x / g < g ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < g)]
      simpa [pow_succ] using hx
    have hrec : ∑ i ∈ range k, dig g (x / g) i = sg g (x / g) := ih hdiv_lt
    rw [hrec]
    by_cases hx0 : x = 0
    · subst hx0; simp [sg]
    · unfold sg
      rw [Nat.digits_def' (by omega : 1 < g) (Nat.pos_of_ne_zero hx0), List.sum_cons, add_comm]

theorem sg_add_sg_sub_eq_carries {g L n u : ℕ} (hg : 2 ≤ g) (hn : n < g ^ L) (hu : u ≤ n) :
    sg g u + sg g (n - u) = sg g n + (g - 1) * totalCarries g L n u := by
  have huL : u < g ^ L := lt_of_le_of_lt hu hn
  have hnuL : n - u < g ^ L := lt_of_le_of_lt (Nat.sub_le n u) hn
  obtain ⟨-, -, hiff, hspec⟩ := bgr_chain_spec hg hn huL
  have hcL : borrowChain g n u L = 0 := hiff.mp hu
  have hdigs := (hspec hu).1
  rw [← digSum_eq_sg hg huL, ← digSum_eq_sg hg hnuL, ← digSum_eq_sg hg hn]
  unfold digSum totalCarries
  have hsum_step : ∑ j ∈ range L, (dig g u j + borrowDigit g n u j + borrowChain g n u j) =
      ∑ j ∈ range L, (dig g n j + g * borrowChain g n u (j + 1)) :=
    sum_congr rfl fun j _ => borrowDigit_step hg n u j
  have hdig_sub : ∑ j ∈ range L, dig g (n - u) j = ∑ j ∈ range L, borrowDigit g n u j :=
    sum_congr rfl fun j hj => hdigs j (mem_range.mp hj)
  rw [hdig_sub]
  simp only [sum_add_distrib, ← mul_sum] at hsum_step
  have hshift : ∑ j ∈ range L, borrowChain g n u (j + 1) = ∑ j ∈ Ico 1 L, borrowChain g n u j := by
    cases L with
    | zero => simp
    | succ m =>
      rw [sum_range_succ, hcL, add_zero]
      have hbij : ∑ j ∈ range m, borrowChain g n u (j + 1) =
          ∑ j ∈ Ico 1 (m + 1), borrowChain g n u j := by
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [mem_range] at hj; rw [mem_Ico]; omega
        · intro j1 _ j2 _ h; omega
        · intro j hj; rw [mem_Ico] at hj; exact ⟨j - 1, mem_range.mpr (by omega), by omega⟩
        · intro j _; rfl
      exact hbij
  have hzero : ∑ j ∈ range L, borrowChain g n u j = ∑ j ∈ Ico 1 L, borrowChain g n u j := by
    cases L with
    | zero => simp
    | succ m =>
      rw [sum_range_succ', borrowChain, add_zero]
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_range] at hj; rw [mem_Ico]; omega
      · intro j1 _ j2 _ h; omega
      · intro j hj; rw [mem_Ico] at hj; exact ⟨j - 1, mem_range.mpr (by omega), by omega⟩
      · intro j _; rfl
  rw [hshift, hzero] at hsum_step
  have hg1 : g * (∑ j ∈ Ico 1 L, borrowChain g n u j) =
      (g - 1) * (∑ j ∈ Ico 1 L, borrowChain g n u j) + ∑ j ∈ Ico 1 L, borrowChain g n u j := by
    set S := ∑ j ∈ Ico 1 L, borrowChain g n u j
    have hge : g = (g - 1) + 1 := by omega
    calc g * S = ((g - 1) + 1) * S := by rw [← hge]
      _ = (g - 1) * S + S := by ring
  omega

theorem sg_mod_g_sub_one {g : ℕ} (hg : 2 ≤ g) (x : ℕ) :
    sg g x ≡ x [MOD (g - 1)] := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx0 : x = 0
    · subst hx0; simp [sg, Nat.ModEq]
    · have hlt : x / g < x := Nat.div_lt_self (Nat.pos_of_ne_zero hx0) (by omega)
      have hrec := ih (x / g) hlt
      have hsg : sg g x = x % g + sg g (x / g) := by
        unfold sg; rw [Nat.digits_def' (by omega : 1 < g) (Nat.pos_of_ne_zero hx0), List.sum_cons]
      have hdiv : x = x % g + (g - 1) * (x / g) + x / g := by
        have h1 := Nat.mod_add_div x g
        have h2 : g * (x / g) = (g - 1) * (x / g) + x / g := by
          have hge : g = (g - 1) + 1 := by omega
          calc g * (x / g) = ((g - 1) + 1) * (x / g) := by rw [← hge]
            _ = (g - 1) * (x / g) + x / g := by ring
        omega
      rw [hsg]
      calc x % g + sg g (x / g) ≡ x % g + x / g [MOD (g - 1)] := Nat.ModEq.add_left _ hrec
        _ ≡ x % g + x / g + (g - 1) * (x / g) [MOD (g - 1)] := by
            rw [Nat.ModEq, Nat.add_mul_mod_self_left]
        _ = x := by omega

theorem borrowChain_eq_borrowAt (g n u j : ℕ) :
    borrowChain g n u j = (borrowAt g n u 0 0 j).val := by
  induction j with
  | zero => simp [borrowChain, borrowAt]
  | succ k ih =>
    simp only [borrowChain, borrowAt, stepBorrow, zero_add, dig_eq_digit, ih]
    by_cases h : digit g n k < digit g u k + (borrowAt g n u 0 0 k).val
    · simp [h]
    · simp [h]

private lemma coprime_iff_of_modEq {a b m : ℕ} (h : a ≡ b [MOD m]) :
    Nat.Coprime a m ↔ Nat.Coprime b m := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one,
    Nat.gcd_comm a m, Nat.gcd_comm b m, Nat.gcd_rec m a, Nat.gcd_rec m b]
  exact Eq.congr_left (congrArg (fun x => Nat.gcd x m) h)

/-! ## 3. Target 1 (Part A): Parity selection for EVERY base `g ≥ 2` (even, `1 mod 4`, `3 mod 4`) -/

/-- **Lemma `lem:bgr-Zpoly`, parity-selection step (every base `g ≥ 2`).**
Paper: D9 §4.17.1, proof of Lemma \ref{lem:bgr-Zpoly} (first paragraph):
For every base `g ≥ 2` (even, `1 mod 4`, `3 mod 4`), every `L ≥ 1`, every locally admissible
`n < g^L` for model `M_1`, and every `u ∈ [1, n)` with `gcd(u_0, g) = 1` and `s_g(u) = s_g(n - u)`:
- If `g` is even: `gcd(u, g(g-1)) = 1` and `c(u) ≡ s_g(n) (mod 2)` both hold automatically.
- If `g ≡ 1 (mod 4)`: `gcd(u, g(g-1)) = 1` holds automatically for both carry parities.
- If `g ≡ 3 (mod 4)`: `gcd(u, g(g-1)) = 1 ↔ c(u) ≡ s_g(n)/2 + 1 (mod 2)`.
In particular, in every base `g ≥ 2`, if `c(u) ≡ piStar g n (mod 2)` then `gcd(u, g(g-1)) = 1`. -/
theorem zpoly_parity_selection {g L n u : ℕ} (hg : 2 ≤ g) (hn : n < g ^ L)
    (hadm : LocAdm g (M1 g) n) (hu1 : 1 ≤ u) (hun : u < n)
    (hu0 : Nat.Coprime (digit g u 0) g) (heq : sg g u = sg g (n - u)) :
    (g % 2 = 0 → Nat.Coprime u (g * (g - 1)) ∧ totalCarries g L n u % 2 = piStar g n) ∧
    (g % 4 = 1 → Nat.Coprime u (g * (g - 1))) ∧
    (g % 4 = 3 → (Nat.Coprime u (g * (g - 1)) ↔ totalCarries g L n u % 2 = piStar g n)) ∧
    (totalCarries g L n u % 2 = piStar g n → Nat.Coprime u (g * (g - 1))) := by
  have hcop_g : Nat.Coprime u g := by
    have hmod : digit g u 0 = u % g := by simp [digit]
    rw [hmod] at hu0
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]
    exact hu0.gcd_eq_one
  have hcop_u_iff : Nat.Coprime u (g - 1) ↔ Nat.Coprime (sg g u) (g - 1) := by
    exact (coprime_iff_of_modEq (sg_mod_g_sub_one hg u)).symm
  have hcarry := sg_add_sg_sub_eq_carries hg hn (le_of_lt hun)
  rw [← heq] at hcarry
  have h2su : 2 * sg g u = sg g n + (g - 1) * totalCarries g L n u := by omega
  have h2su_mod : 2 * sg g u ≡ n [MOD (g - 1)] := by
    have h1 : sg g n + (g - 1) * totalCarries g L n u ≡ sg g n [MOD (g - 1)] := by
      rw [Nat.ModEq, Nat.add_mul_mod_self_left]
    rw [h2su]
    exact h1.trans (sg_mod_g_sub_one hg n)
  obtain ⟨heven_b, hodd3_b, hodd1_b, -⟩ := thm_closed_b g hg
  have hE : g % 2 = 0 → Nat.Coprime u (g * (g - 1)) ∧ totalCarries g L n u % 2 = piStar g n := by
    intro hge
    have hcn : Nat.Coprime n (g - 1) := (heven_b hge).1 n |>.mp hadm
    have hcop_2su : Nat.Coprime (2 * sg g u) (g - 1) := (coprime_iff_of_modEq h2su_mod).mpr hcn
    have hcop_su : Nat.Coprime (sg g u) (g - 1) := (Nat.coprime_mul_iff_left.mp hcop_2su).2
    have hcop_u : Nat.Coprime u (g - 1) := hcop_u_iff.mpr hcop_su
    refine ⟨Nat.coprime_mul_iff_right.mpr ⟨hcop_g, hcop_u⟩, ?_⟩
    unfold piStar
    simp only [hge, ↓reduceIte]
    have hg1 : (g - 1) % 2 = 1 := by omega
    have hpar : (2 * sg g u) % 2 = 0 := by omega
    rw [h2su, Nat.add_mod, Nat.mul_mod, hg1] at hpar
    omega
  have h1 : g % 4 = 1 → Nat.Coprime u (g * (g - 1)) := by
    intro hg1
    obtain ⟨hn2, hcn⟩ := (hodd1_b hg1).1 n |>.mp hadm
    set H := (g - 1) / 2
    have hg_eq : g - 1 = 2 * H := by omega
    have hH_even : H % 2 = 0 := by omega
    have hsgn_even : sg g n % 2 = 0 := by
      have := sg_mod_g_sub_one hg n
      have h2dvd : 2 ∣ g - 1 := by omega
      have hmod2 : sg g n % 2 = n % 2 := Nat.ModEq.of_dvd h2dvd this
      omega
    have hsu_eq : sg g u = sg g n / 2 + H * totalCarries g L n u := by
      have h2eq : 2 * sg g u = 2 * (sg g n / 2 + H * totalCarries g L n u) := by
        have hsgn2 : sg g n = 2 * (sg g n / 2) := by omega
        calc 2 * sg g u = sg g n + (g - 1) * totalCarries g L n u := h2su
          _ = 2 * (sg g n / 2) + 2 * H * totalCarries g L n u := by rw [hg_eq]; omega
          _ = 2 * (sg g n / 2 + H * totalCarries g L n u) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) h2eq
    have hsu_mod_H : sg g u ≡ n / 2 [MOD H] := by
      have hmul : 2 * sg g u ≡ 2 * (n / 2) [MOD (2 * H)] := by
        rw [← hg_eq, show 2 * (n / 2) = n by omega]; exact h2su_mod
      rw [Nat.ModEq] at hmul ⊢
      rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmul
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hmul
    have hcop_H : Nat.Coprime (sg g u) H := (coprime_iff_of_modEq hsu_mod_H).mpr hcn
    have hcop_2 : Nat.Coprime (sg g u) 2 := by
      have h2H : 2 ∣ H := Nat.dvd_of_mod_eq_zero hH_even
      exact Nat.Coprime.coprime_dvd_right h2H hcop_H
    have hcop_su : Nat.Coprime (sg g u) (g - 1) := by
      rw [hg_eq]; exact Nat.coprime_mul_iff_right.mpr ⟨hcop_2, hcop_H⟩
    exact Nat.coprime_mul_iff_right.mpr ⟨hcop_g, hcop_u_iff.mpr hcop_su⟩
  have h3 : g % 4 = 3 → (Nat.Coprime u (g * (g - 1)) ↔ totalCarries g L n u % 2 = piStar g n) := by
    intro hg3
    obtain ⟨hn2, hcn⟩ := (hodd3_b hg3).1 n |>.mp hadm
    set H := (g - 1) / 2
    have hg_eq : g - 1 = 2 * H := by omega
    have hH_odd : H % 2 = 1 := by omega
    have hsgn_even : sg g n % 2 = 0 := by
      have := sg_mod_g_sub_one hg n
      have h2dvd : 2 ∣ g - 1 := by omega
      have hmod2 : sg g n % 2 = n % 2 := Nat.ModEq.of_dvd h2dvd this
      omega
    have hsu_eq : sg g u = sg g n / 2 + H * totalCarries g L n u := by
      have h2eq : 2 * sg g u = 2 * (sg g n / 2 + H * totalCarries g L n u) := by
        have hsgn2 : sg g n = 2 * (sg g n / 2) := by omega
        calc 2 * sg g u = sg g n + (g - 1) * totalCarries g L n u := h2su
          _ = 2 * (sg g n / 2) + 2 * H * totalCarries g L n u := by rw [hg_eq]; omega
          _ = 2 * (sg g n / 2 + H * totalCarries g L n u) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) h2eq
    have hsu_mod_H : sg g u ≡ n / 2 [MOD H] := by
      have hmul : 2 * sg g u ≡ 2 * (n / 2) [MOD (2 * H)] := by
        rw [← hg_eq, show 2 * (n / 2) = n by omega]; exact h2su_mod
      rw [Nat.ModEq] at hmul ⊢
      rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmul
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hmul
    have hcop_H : Nat.Coprime (sg g u) H := (coprime_iff_of_modEq hsu_mod_H).mpr hcn
    have hpi : piStar g n = (sg g n / 2 + 1) % 2 := by
      unfold piStar; simp [show g % 2 ≠ 0 by omega, hg3]
    rw [hpi, Nat.coprime_mul_iff_right, and_iff_right hcop_g, hcop_u_iff, hg_eq,
      Nat.coprime_mul_iff_right, and_iff_left hcop_H]
    have hcop2_iff : Nat.Coprime (sg g u) 2 ↔ sg g u % 2 = 1 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      omega
    rw [hcop2_iff, hsu_eq, Nat.add_mod, Nat.mul_mod, hH_odd]
    omega
  refine ⟨hE, h1, h3, ?_⟩
  intro hpar
  rcases Nat.mod_two_eq_zero_or_one g with hge | hgo
  · exact (hE hge).1
  · have : g % 4 = 1 ∨ g % 4 = 3 := by omega
    rcases this with hg1 | hg3
    · exact h1 hg1
    · exact (h3 hg3).mpr hpar

/-! ## 4. Three-step carry-parity lower bound (`g ≥ 3`) -/

private theorem matProd_add (g : ℕ) (d : ℕ → ℕ) (θ : ℝ) (a len1 len2 : ℕ) :
    matProd g d θ a (len1 + len2) =
      matProd g d θ a len1 * matProd g d θ (a + len1) len2 := by
  induction len1 generalizing a with
  | zero => simp [matProd]
  | succ m ih =>
    have e1 : m + 1 + len2 = (m + len2) + 1 := by omega
    have e2 : a + 1 + m = a + (m + 1) := by omega
    rw [e1]
    simp only [matProd]
    rw [ih (a + 1), e2, Matrix.mul_assoc]

private theorem infNorm_matProd_le_one {g : ℕ} (hg : 3 ≤ g) (d : ℕ → ℕ)
    (hd : ∀ j, d j < g) (θ : ℝ) (a len : ℕ) :
    infNorm (matProd g d θ a len) ≤ 1 := by
  induction len generalizing a with
  | zero => simp [matProd, infNorm_one]
  | succ m ih =>
    simp only [matProd]
    have h1 : infNorm (matM g (d a) (ee ((g : ℝ) ^ a * θ))) ≤ 1 :=
      infNorm_matM_le_one hg (hd a) _
    have h2 : infNorm (matProd g d θ (a + 1) m) ≤ 1 := ih (a + 1)
    have hn1 := infNorm_nonneg (matM g (d a) (ee ((g : ℝ) ^ a * θ)))
    have hn2 := infNorm_nonneg (matProd g d θ (a + 1) m)
    exact (infNorm_mul_le _ _).trans (by nlinarith)

/-- If `N_nf(n) ≥ 5`, there is a non-flat pair `(n_{j₀}, n_{j₀+1})` with `1 ≤ j₀` and `j₀ + 3 ≤ L - 1`,
so `‖matProd g (digit g n) 0 1 (L - 2)‖_∞ ≤ 1 - 2/g²`. -/
theorem infNorm_matProd_zero_le_one_sub {g L n : ℕ} (hg : 3 ≤ g) (hL : 5 ≤ L)
    (hnf5 : 5 ≤ NnfAll g n L) :
    infNorm (matProd g (digit g n) 0 1 (L - 2)) ≤ 1 - 2 / (g : ℝ) ^ 2 := by
  have hex : ∃ j0, 1 ≤ j0 ∧ j0 + 3 ≤ L - 1 ∧
      IsNonFlat g (digit g n j0) (digit g n (j0 + 1)) := by
    by_contra hnone
    push Not at hnone
    have hsub : (range (L - 1)).filter (fun k => IsNonFlat g (digit g n (0 + k)) (digit g n (0 + k + 1))) ⊆
        ({0, L - 3, L - 2} : Finset ℕ) := by
      intro k hk
      simp only [mem_filter, mem_range, zero_add] at hk
      simp only [mem_insert, mem_singleton]
      by_contra hnot
      push Not at hnot
      exact hnone k (by omega) (by omega) hk.2
    have hle : NnfAll g n L ≤ ({0, L - 3, L - 2} : Finset ℕ).card := by
      unfold NnfAll Nnf countNonFlat
      simpa using card_le_card hsub
    have h3 : ({0, L - 3, L - 2} : Finset ℕ).card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
    omega
  obtain ⟨j0, hj0_lo, hj0_hi, hj0_nf⟩ := hex
  have hlen_split : L - 2 = (j0 - 1) + (3 + (L - 2 - (j0 - 1) - 3)) := by omega
  rw [hlen_split, matProd_add, matProd_add]
  have h1 : infNorm (matProd g (digit g n) 0 1 (j0 - 1)) ≤ 1 :=
    infNorm_matProd_le_one hg (digit g n) (digit_lt (by omega) n) 0 1 (j0 - 1)
  have h3 : infNorm (matProd g (digit g n) 0 (1 + (j0 - 1) + 3) (L - 2 - (j0 - 1) - 3)) ≤ 1 :=
    infNorm_matProd_le_one hg (digit g n) (digit_lt (by omega) n) 0 _ _
  have h2 : infNorm (matProd g (digit g n) 0 (1 + (j0 - 1)) 3) ≤ 1 - 2 / (g : ℝ) ^ 2 := by
    have ha : 1 + (j0 - 1) = j0 := by omega
    rw [ha]
    have hprod3 : matProd g (digit g n) 0 j0 3 =
        matM g (digit g n j0) 1 * matM g (digit g n (j0 + 1)) 1 * matM g (digit g n (j0 + 2)) 1 := by
      simp only [matProd, mul_zero, ee, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
        Matrix.mul_assoc]
    rw [hprod3]
    exact infNorm_three_step_one hg (digit_lt (by omega) n j0)
      (digit_lt (by omega) n (j0 + 1)) (digit_lt (by omega) n (j0 + 2)) hj0_nf
  have hnn2 : 0 ≤ 1 - 2 / (g : ℝ) ^ 2 := by
    have hgr : (3 : ℝ) ≤ g := by exact_mod_cast hg
    have : 2 / (g : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith
  have h23 : infNorm (matProd g (digit g n) 0 (1 + (j0 - 1)) 3 *
      matProd g (digit g n) 0 (1 + (j0 - 1) + 3) (L - 2 - (j0 - 1) - 3)) ≤ 1 - 2 / (g : ℝ) ^ 2 :=
    (infNorm_mul_le _ _).trans (mul_le_mul h2 h3 (infNorm_nonneg _) hnn2) |>.trans (by linarith)
  exact (infNorm_mul_le _ _).trans (mul_le_mul h1 h23 (infNorm_nonneg _) (by norm_num)) |>.trans (by linarith)

/-- The set of `u ∈ [0, g^{L-1})` with `gcd(u % g, g) = 1`.
For `g ≥ 3` and `n ≥ g^{L-1}`, every such `u` satisfies `1 ≤ u < n`. -/
def Uset (g L : ℕ) : Finset ℕ :=
  (range (g ^ (L - 1))).filter (fun u => Nat.Coprime (u % g) g)

theorem Uset_card {g L : ℕ} (hg : 2 ≤ g) (hL : 2 ≤ L) :
    (Uset g L).card = Nat.totient g * g ^ (L - 2) := by
  have hpow : g ^ (L - 1) = g * g ^ (L - 2) := by
    have : L - 1 = (L - 2) + 1 := by omega
    rw [this, pow_succ']
  have hbij : (Uset g L).card =
      (((range g).filter (fun u0 => Nat.Coprime u0 g)) ×ˢ range (g ^ (L - 2))).card := by
    refine Finset.card_bij (fun u _ => (u % g, u / g)) ?_ ?_ ?_
    · intro u hu
      simp only [Uset, mem_filter, mem_range] at hu
      simp only [mem_product, mem_filter, mem_range]
      refine ⟨⟨Nat.mod_lt u (by omega), hu.2⟩, ?_⟩
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < g)]
      simpa [hpow, mul_comm] using hu.1
    · intro u1 _ u2 _ heq
      simp only [Prod.mk.injEq] at heq
      have h1 := Nat.mod_add_div u1 g
      have h2 := Nat.mod_add_div u2 g
      rw [heq.1, heq.2] at h1; omega
    · rintro ⟨u0, v⟩ hp
      simp only [mem_product, mem_filter, mem_range] at hp
      refine ⟨u0 + g * v, ?_, ?_⟩
      · simp only [Uset, mem_filter, mem_range]
        refine ⟨?_, ?_⟩
        · rw [hpow]
          have : g * (v + 1) ≤ g * g ^ (L - 2) := Nat.mul_le_mul_left g (by omega)
          nlinarith [hp.1.1]
        · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1.1]; exact hp.1.2
      · simp only [Prod.mk.injEq]
        exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1.1],
          by rw [Nat.add_mul_div_left _ _ (by omega : 0 < g), Nat.div_eq_of_lt hp.1.1, zero_add]⟩
  rw [hbij, card_product, card_range]
  congr 1
  rw [Nat.totient_eq_card_coprime]
  refine congrArg Finset.card ?_
  ext u0; simp [Nat.coprime_comm]

theorem Uset_subset_Ico {g L n : ℕ} (hg : 2 ≤ g) (hn_lo : g ^ (L - 1) ≤ n) :
    Uset g L ⊆ Ico 1 n := by
  intro u hu
  simp only [Uset, mem_filter, mem_range] at hu
  rw [mem_Ico]
  refine ⟨?_, lt_of_lt_of_le hu.1 hn_lo⟩
  by_contra h0; push Not at h0
  have hu0 : u = 0 := by omega
  subst hu0
  simp only [Nat.zero_mod, Nat.coprime_zero_left] at hu
  omega

/-- For each fixed unit `u0 < g`, the average of `(-1)^{totalCarries g L n (u0 + g * v)}` over
`v < g^{L-2}` has absolute value at most `1 - 2/g²` whenever `5 ≤ NnfAll g n L`. -/
theorem carry_parity_unit_avg {g L n u0 : ℕ} (hg : 3 ≤ g) (hL : 5 ≤ L)
    (hnf5 : 5 ≤ NnfAll g n L) (hu0 : u0 < g) :
    |(1 / ((g ^ (L - 2) : ℕ) : ℝ)) *
        ∑ v ∈ range (g ^ (L - 2)), (-1 : ℝ) ^ (totalCarries g L n (u0 + g * v))| ≤
      1 - 2 / (g : ℝ) ^ 2 := by
  set c1 : Fin 2 := stepBorrow (digit g n 0) u0 0
  have hterm : ∀ v : ℕ,
      totalCarries g L n (u0 + g * v) =
        c1.val + ∑ k ∈ range (L - 2), (borrowAt g n v 1 c1 (k + 1)).val := by
    intro v
    unfold totalCarries
    have hsplit : Ico 1 L = insert 1 (Ico 2 L) := by
      ext j; simp only [mem_Ico, mem_insert]; omega
    rw [hsplit, sum_insert (by simp)]
    congr 1
    · rw [borrowChain_eq_borrowAt]
      simp only [borrowAt, zero_add, c1, digit, pow_zero, Nat.div_one,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu0]
    · have hborrow_shift : ∀ k, borrowAt g n (u0 + g * v) 0 0 (k + 2) =
          borrowAt g n v 1 c1 (k + 1) := by
        intro k
        induction k with
        | zero =>
          simp only [borrowAt, zero_add, c1]
          congr 1
          · unfold digit
            rw [pow_one, Nat.add_mul_div_left _ _ (by omega : 0 < g), Nat.div_eq_of_lt hu0,
              zero_add, pow_zero, Nat.div_one]
          · simp only [digit, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hu0]
        | succ m ih =>
          change stepBorrow (digit g n (0 + (m + 2))) (digit g (u0 + g * v) (m + 2))
            (borrowAt g n (u0 + g * v) 0 0 (m + 2)) =
            stepBorrow (digit g n (1 + (m + 1))) (digit g v (m + 1))
              (borrowAt g n v 1 c1 (m + 1))
          rw [ih]
          congr 1
          · congr 1; omega
          · unfold digit
            rw [pow_succ', ← Nat.div_div_eq_div_mul,
              Nat.add_mul_div_left _ _ (by omega : 0 < g), Nat.div_eq_of_lt hu0, zero_add]
      refine Finset.sum_bij (fun j _ => j - 2) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_Ico] at hj; rw [mem_range]; omega
      · intro j1 hj1 j2 hj2 h; rw [mem_Ico] at hj1 hj2; omega
      · intro k hk; rw [mem_range] at hk; exact ⟨k + 2, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [mem_Ico] at hj
        rw [borrowChain_eq_borrowAt]
        have hj2 : j = (j - 2) + 2 := by omega
        conv_lhs => rw [hj2]
        rw [hborrow_shift (j - 2)]
  have hcomplex :
      ‖(((1 / ((g ^ (L - 2) : ℕ) : ℝ)) *
          ∑ v ∈ range (g ^ (L - 2)), (-1 : ℝ) ^ (totalCarries g L n (u0 + g * v)) : ℝ) : ℂ)‖ =
      ‖avgTail g n 0 1 (L - 2) c1‖ := by
    unfold avgTail
    have hsum : (∑ v ∈ range (g ^ (L - 2)), ((-1 : ℂ) ^ (totalCarries g L n (u0 + g * v)))) =
        ((-1 : ℂ) ^ c1.val) *
        ∑ v ∈ range (g ^ (L - 2)),
          ((-1 : ℂ) ^ (∑ k ∈ range (L - 2), (borrowAt g n v 1 c1 (k + 1)).val)) *
            ee ((g : ℝ) ^ 1 * 0 * (v : ℝ)) := by
      rw [mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [hterm v, pow_add]
      simp [ee]
    have hcast : (((1 / ((g ^ (L - 2) : ℕ) : ℝ)) *
        ∑ v ∈ range (g ^ (L - 2)), (-1 : ℝ) ^ (totalCarries g L n (u0 + g * v)) : ℝ) : ℂ) =
        (1 / ((g ^ (L - 2) : ℕ) : ℂ)) *
          ∑ v ∈ range (g ^ (L - 2)), ((-1 : ℂ) ^ (totalCarries g L n (u0 + g * v))) := by
      push_cast; rfl
    rw [hcast, hsum]
    have hrew : (1 / ((g ^ (L - 2) : ℕ) : ℂ)) *
        (((-1 : ℂ) ^ c1.val) * ∑ v ∈ range (g ^ (L - 2)),
          ((-1 : ℂ) ^ (∑ k ∈ range (L - 2), (borrowAt g n v 1 c1 (k + 1)).val)) *
            ee ((g : ℝ) ^ 1 * 0 * (v : ℝ))) =
        ((-1 : ℂ) ^ c1.val) * avgTail g n 0 1 (L - 2) c1 := by
      unfold avgTail; ring
    rw [hrew, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; rfl
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  exact hcomplex.le.trans ((norm_avgTail_le_infNorm hg 0 (L - 2) 1 c1).trans
    (infNorm_matProd_zero_le_one_sub hg hL hnf5))

/-- For `g ≥ 3`, `L ≥ 5`, `5 ≤ NnfAll g n L`, and either parity `par ∈ {0, 1}`, at least a
`1 / g²` fraction of `u ∈ Uset g L` has `totalCarries g L n u % 2 = par`. -/
theorem carry_parity_card_ge {g L n par : ℕ} (hg : 3 ≤ g) (hL : 5 ≤ L)
    (hnf5 : 5 ≤ NnfAll g n L) (hπ : par = 0 ∨ par = 1) :
    (1 / (g : ℝ) ^ 2) * ((Uset g L).card : ℝ) ≤
      (((Uset g L).filter (fun u => totalCarries g L n u % 2 = par)).card : ℝ) := by
  have hg_pos : (0 : ℝ) < g ^ (L - 2) := by positivity
  set units := (range g).filter (fun u0 => Nat.Coprime u0 g)
  have hsum_U : ∑ u ∈ Uset g L, (-1 : ℝ) ^ (totalCarries g L n u) =
      ∑ u0 ∈ units, ∑ v ∈ range (g ^ (L - 2)), (-1 : ℝ) ^ (totalCarries g L n (u0 + g * v)) := by
    rw [← sum_product']
    refine Finset.sum_bij (fun u _ => (u % g, u / g)) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Uset, mem_filter, mem_range] at hu
      simp only [mem_product, units, mem_filter, mem_range]
      refine ⟨⟨Nat.mod_lt u (by omega), hu.2⟩, ?_⟩
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < g)]
      have hpow : g ^ (L - 1) = g ^ (L - 2) * g := by
        have : L - 1 = (L - 2) + 1 := by omega
        rw [this, pow_succ]
      exact lt_of_lt_of_eq hu.1 hpow
    · intro u1 _ u2 _ heq
      simp only [Prod.mk.injEq] at heq
      have h1 := Nat.mod_add_div u1 g
      have h2 := Nat.mod_add_div u2 g
      rw [← h1, ← h2, heq.1, heq.2]
    · rintro ⟨u0, v⟩ hp
      simp only [mem_product, units, mem_filter, mem_range] at hp
      refine ⟨u0 + g * v, ?_, ?_⟩
      · simp only [Uset, mem_filter, mem_range]
        have hpow : g ^ (L - 1) = g * g ^ (L - 2) := by
          have : L - 1 = (L - 2) + 1 := by omega
          rw [this, pow_succ']
        refine ⟨?_, ?_⟩
        · rw [hpow]
          have : g * (v + 1) ≤ g * g ^ (L - 2) := Nat.mul_le_mul_left g (by omega)
          nlinarith [hp.1.1]
        · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1.1]; exact hp.1.2
      · simp only [Prod.mk.injEq]
        exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1.1],
          by rw [Nat.add_mul_div_left _ _ (by omega : 0 < g), Nat.div_eq_of_lt hp.1.1, zero_add]⟩
    · intro u _
      have hdiv : u % g + g * (u / g) = u := Nat.mod_add_div u g
      rw [hdiv]
  have habs_le : |∑ u ∈ Uset g L, (-1 : ℝ) ^ (totalCarries g L n u)| ≤
      (1 - 2 / (g : ℝ) ^ 2) * ((Uset g L).card : ℝ) := by
    rw [hsum_U]
    have htri := abs_sum_le_sum_abs
      (fun u0 => ∑ v ∈ range (g ^ (L - 2)), (-1 : ℝ) ^ (totalCarries g L n (u0 + g * v))) units
    refine htri.trans ?_
    have hunit_le : ∀ u0 ∈ units,
        |∑ v ∈ range (g ^ (L - 2)), (-1 : ℝ) ^ (totalCarries g L n (u0 + g * v))| ≤
        (1 - 2 / (g : ℝ) ^ 2) * ((g ^ (L - 2) : ℕ) : ℝ) := by
      intro u0 hu0
      have hu0_lt : u0 < g := (mem_range.mp (mem_filter.mp hu0).1)
      have havg := carry_parity_unit_avg hg hL hnf5 hu0_lt
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((g ^ (L - 2) : ℕ) : ℝ))] at havg
      have hmul := mul_le_mul_of_nonneg_left havg (by positivity : (0 : ℝ) ≤ ((g ^ (L - 2) : ℕ) : ℝ))
      have hcancel : ((g ^ (L - 2) : ℕ) : ℝ) * (1 / ((g ^ (L - 2) : ℕ) : ℝ)) = 1 := by
        field_simp [ne_of_gt hg_pos]
      rw [← mul_assoc, hcancel, one_mul] at hmul
      linarith
    calc ∑ u0 ∈ units, |∑ v ∈ range (g ^ (L - 2)), (-1 : ℝ) ^ (totalCarries g L n (u0 + g * v))|
        ≤ ∑ _u0 ∈ units, ((1 - 2 / (g : ℝ) ^ 2) * ((g ^ (L - 2) : ℕ) : ℝ)) := sum_le_sum hunit_le
      _ = (units.card : ℝ) * ((1 - 2 / (g : ℝ) ^ 2) * ((g ^ (L - 2) : ℕ) : ℝ)) := by simp
      _ = (1 - 2 / (g : ℝ) ^ 2) * ((Uset g L).card : ℝ) := by
          rw [Uset_card (by omega) (by omega)]
          have huc : units.card = Nat.totient g := by
            rw [Nat.totient_eq_card_coprime]
            refine congrArg Finset.card ?_
            ext u0; simp [units, Nat.coprime_comm]
          rw [huc]; push_cast; ring
  -- Relate `∑ (-1)^c` to the counts of `c % 2 = 0` and `c % 2 = 1`
  set A0 := (Uset g L).filter (fun u => totalCarries g L n u % 2 = 0)
  set A1 := (Uset g L).filter (fun u => totalCarries g L n u % 2 = 1)
  have hunion : Uset g L = A0 ∪ A1 := by
    ext u; simp only [A0, A1, mem_union, mem_filter]
    constructor
    · intro hu; by_cases h0 : totalCarries g L n u % 2 = 0
      · exact Or.inl ⟨hu, h0⟩
      · exact Or.inr ⟨hu, by omega⟩
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
  have hdisj : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]; intro u h0 h1
    simp only [A0, A1, mem_filter] at h0 h1; omega
  have hpart : A0.card + A1.card = (Uset g L).card := by
    rw [← card_union_of_disjoint hdisj, ← hunion]
  have hsum_val : ∑ u ∈ Uset g L, (-1 : ℝ) ^ (totalCarries g L n u) = (A0.card : ℝ) - (A1.card : ℝ) := by
    conv_lhs => rw [hunion, sum_union hdisj]
    have h0 : ∑ u ∈ A0, (-1 : ℝ) ^ (totalCarries g L n u) = (A0.card : ℝ) := by
      calc ∑ u ∈ A0, (-1 : ℝ) ^ (totalCarries g L n u)
          = ∑ _u ∈ A0, (1 : ℝ) := by
            refine sum_congr rfl fun u hu => ?_
            have hev : Even (totalCarries g L n u) := Nat.even_iff.mpr (mem_filter.mp hu).2
            exact hev.neg_one_pow
        _ = (A0.card : ℝ) := by simp
    have h1 : ∑ u ∈ A1, (-1 : ℝ) ^ (totalCarries g L n u) = -(A1.card : ℝ) := by
      calc ∑ u ∈ A1, (-1 : ℝ) ^ (totalCarries g L n u)
          = ∑ _u ∈ A1, (-1 : ℝ) := by
            refine sum_congr rfl fun u hu => ?_
            have hodd : Odd (totalCarries g L n u) := Nat.odd_iff.mpr (mem_filter.mp hu).2
            exact hodd.neg_one_pow
        _ = -(A1.card : ℝ) := by simp
    rw [h0, h1]; ring
  rw [hsum_val] at habs_le
  have hpartR : (A0.card : ℝ) + (A1.card : ℝ) = ((Uset g L).card : ℝ) := by exact_mod_cast hpart
  have hexp : (1 - 2 / (g : ℝ) ^ 2) * ((Uset g L).card : ℝ) =
      ((Uset g L).card : ℝ) - 2 * ((1 / (g : ℝ) ^ 2) * ((Uset g L).card : ℝ)) := by ring
  rw [hexp] at habs_le
  have habs := abs_le.mp habs_le
  rcases hπ with rfl | rfl
  · change (1 / (g : ℝ) ^ 2) * ((Uset g L).card : ℝ) ≤ (A0.card : ℝ); linarith
  · change (1 / (g : ℝ) ^ 2) * ((Uset g L).card : ℝ) ≤ (A1.card : ℝ); linarith

/-! ## 5. Lemma `lem:bgr-free` (Unlocked-position moment bound for `g ≥ 3`) -/

/-- Whether position `j` of `n` is locked for incoming carry `c ∈ Fin 2`:
`(n_j = g - 1 ∧ c = 0) ∨ (n_j = 0 ∧ c = 1)`. -/
def isLockedPos (g n j : ℕ) (c : Fin 2) : Bool :=
  (digit g n j == g - 1 && c.val == 0) || (digit g n j == 0 && c.val == 1)

/-- Number of unlocked positions in `[a, a + len)` for digit vector `v` starting with carry `c₀`. -/
def unlockedCount (g n a len : ℕ) (c0 : Fin 2) (v : ℕ) : ℕ :=
  ((range len).filter (fun k => !isLockedPos g n (a + k) (borrowAt g n v a c0 k))).card

private theorem unlockedCount_zero (g n a : ℕ) (c0 : Fin 2) (v : ℕ) :
    unlockedCount g n a 0 c0 v = 0 := by
  simp [unlockedCount]

private theorem unlockedCount_succ {g n a len u0 v : ℕ} (hg : 1 ≤ g) (hu0 : u0 < g)
    (c0 : Fin 2) :
    unlockedCount g n a (len + 1) c0 (u0 + g * v) =
      (if isLockedPos g n a c0 then 0 else 1) +
      unlockedCount g n (a + 1) len (stepBorrow (digit g n a) u0 c0) v := by
  unfold unlockedCount
  have hshift : ∀ k, borrowAt g n (u0 + g * v) a c0 (k + 1) =
      borrowAt g n v (a + 1) (stepBorrow (digit g n a) u0 c0) k := by
    intro k
    induction k with
    | zero =>
      simp only [borrowAt, add_zero, digit, pow_zero, Nat.div_one,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu0]
    | succ m ih =>
      change stepBorrow (digit g n (a + (m + 1))) (digit g (u0 + g * v) (m + 1))
        (borrowAt g n (u0 + g * v) a c0 (m + 1)) =
        stepBorrow (digit g n (a + 1 + m)) (digit g v m)
          (borrowAt g n v (a + 1) (stepBorrow (digit g n a) u0 c0) m)
      rw [ih]
      congr 1
      · congr 1; omega
      · unfold digit
        rw [pow_succ', ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (by omega : 0 < g), Nat.div_eq_of_lt hu0, zero_add]
  have hsplit : ((range (len + 1)).filter
      (fun k => !isLockedPos g n (a + k) (borrowAt g n (u0 + g * v) a c0 k))).card =
      (if !isLockedPos g n a c0 then 1 else 0) +
      ((range len).filter
        (fun k => !isLockedPos g n (a + 1 + k)
          (borrowAt g n v (a + 1) (stepBorrow (digit g n a) u0 c0) k))).card := by
    have hrange : range (len + 1) = insert 0 ((range len).image (· + 1)) := by
      ext k; simp only [mem_range, mem_insert, mem_image]
      cases k with
      | zero => simp
      | succ m => simp
    rw [hrange, filter_insert]
    have h0_not : 0 ∉ ((range len).image (· + 1)).filter
        (fun k => !isLockedPos g n (a + k) (borrowAt g n (u0 + g * v) a c0 k)) := by
      simp
    have himg : (((range len).image (· + 1)).filter
        (fun k => !isLockedPos g n (a + k) (borrowAt g n (u0 + g * v) a c0 k))).card =
        ((range len).filter
          (fun k => !isLockedPos g n (a + 1 + k)
            (borrowAt g n v (a + 1) (stepBorrow (digit g n a) u0 c0) k))).card := by
      refine Finset.card_bij (fun k _ => k - 1) ?_ ?_ ?_
      · intro k hk
        simp only [mem_filter, mem_image, mem_range] at hk ⊢
        rcases hk.1 with ⟨m, hm, rfl⟩
        refine ⟨by omega, ?_⟩
        have e1 : m + 1 - 1 = m := by omega
        have e2 : a + 1 + m = a + (m + 1) := by omega
        rw [e1, e2, ← hshift m]
        exact hk.2
      · intro k1 hk1 k2 hk2 heq
        simp only [mem_filter, mem_image, mem_range] at hk1 hk2
        rcases hk1.1 with ⟨m1, -, rfl⟩
        rcases hk2.1 with ⟨m2, -, rfl⟩
        omega
      · intro m hm
        simp only [mem_filter, mem_range] at hm
        refine ⟨m + 1, ?_, by omega⟩
        simp only [mem_filter, mem_image, mem_range]
        refine ⟨⟨m, hm.1, rfl⟩, ?_⟩
        have e2 : a + (m + 1) = a + 1 + m := by omega
        rw [e2, hshift m]
        exact hm.2
    simp only [add_zero, borrowAt]
    split_ifs with h
    · rw [card_insert_of_notMem h0_not, himg]; omega
    · rw [himg]; omega
  rw [hsplit]
  cases isLockedPos g n a c0 <;> simp

private theorem sum_range_pow_succ {α : Type*} [AddCommMonoid α] {g len : ℕ} (hg : 1 ≤ g)
    (f : ℕ → α) :
    ∑ x ∈ range (g ^ (len + 1)), f x =
      ∑ u0 ∈ range g, ∑ v ∈ range (g ^ len), f (u0 + g * v) := by
  rw [← sum_product']
  refine Finset.sum_bij (fun x _ => (x % g, x / g)) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_range] at hx
    simp only [mem_product, mem_range]
    refine ⟨Nat.mod_lt x (by omega), ?_⟩
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < g)]
    simpa [pow_succ, mul_comm] using hx
  · intro x1 _ x2 _ heq
    simp only [Prod.mk.injEq] at heq
    have h1 := Nat.mod_add_div x1 g
    have h2 := Nat.mod_add_div x2 g
    rw [heq.1, heq.2] at h1; omega
  · rintro ⟨u0, v⟩ hp
    simp only [mem_product, mem_range] at hp
    refine ⟨u0 + g * v, mem_range.mpr ?_, ?_⟩
    · rw [pow_succ']
      have : g * (v + 1) ≤ g * g ^ len := Nat.mul_le_mul_left g (by omega)
      nlinarith [hp.1]
    · simp only [Prod.mk.injEq]
      exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1],
        by rw [Nat.add_mul_div_left _ _ (by omega : 0 < g), Nat.div_eq_of_lt hp.1, zero_add]⟩
  · intro x _
    rw [Nat.mod_add_div x g]

/-- Single-run moment bound: on a run `[a, a + r)` of a single extreme digit `d ∈ {0, g - 1}`,
weighted by any terminal continuation `W : Fin 2 → ℝ` with `0 ≤ W c ≤ M`, the moment
`(1 / g^r) ∑_{v < g^r} (3/2)^{unlockedCount} W(c_out)` is `≤ M` if starting locked,
and `≤ 2 * M` if starting unlocked (for every `g ≥ 3`). -/
private theorem run_moment_bound {g n : ℕ} (hg : 3 ≤ g) (d : ℕ) (hd : d = 0 ∨ d = g - 1)
    {M : ℝ} (hM : 0 ≤ M) (W : Fin 2 → ℝ) (hW0 : ∀ c, 0 ≤ W c) (hWM : ∀ c, W c ≤ M) :
    ∀ (r a : ℕ), (∀ k < r, digit g n (a + k) = d) →
      ∀ c0 : Fin 2,
        (1 / ((g ^ r : ℕ) : ℝ)) *
          ∑ v ∈ range (g ^ r),
            (3 / 2 : ℝ) ^ (unlockedCount g n a r c0 v) * W (borrowAt g n v a c0 r) ≤
          if isLockedPos g n a c0 then M else 2 * M := by
  intro r
  induction r with
  | zero =>
    intro a _ c0
    simp only [pow_zero, Nat.cast_one, div_one, range_one, sum_singleton, unlockedCount_zero,
      borrowAt, one_mul]
    split_ifs
    · exact hWM c0
    · linarith [hWM c0]
  | succ m ih =>
    intro a hrun c0
    have hda : digit g n a = d := by simpa using hrun 0 (by omega)
    have hrun' : ∀ k < m, digit g n (a + 1 + k) = d := by
      intro k hk; have := hrun (k + 1) (by omega); rwa [show a + (k + 1) = a + 1 + k by omega] at this
    have hg_pos : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
    have hgm_pos : (0 : ℝ) < (g ^ m : ℕ) := by exact_mod_cast pow_pos (show 0 < g by omega) m
    rw [sum_range_pow_succ (α := ℝ) (by omega : 1 ≤ g)]
    have hpow_cast : (1 / ((g ^ (m + 1) : ℕ) : ℝ)) =
        (1 / (g : ℝ)) * (1 / ((g ^ m : ℕ) : ℝ)) := by
      push_cast [pow_succ']; field_simp [ne_of_gt hg_pos, ne_of_gt hgm_pos]
    rw [hpow_cast, mul_assoc, mul_sum]
    have hterm_eq : ∀ u0 ∈ range g,
        (1 / ((g ^ m : ℕ) : ℝ)) *
          ∑ v ∈ range (g ^ m),
            (3 / 2 : ℝ) ^ (unlockedCount g n a (m + 1) c0 (u0 + g * v)) *
              W (borrowAt g n (u0 + g * v) a c0 (m + 1)) =
        (if isLockedPos g n a c0 then (1 : ℝ) else 3 / 2) *
          ((1 / ((g ^ m : ℕ) : ℝ)) *
            ∑ v ∈ range (g ^ m),
              (3 / 2 : ℝ) ^ (unlockedCount g n (a + 1) m (stepBorrow (digit g n a) u0 c0) v) *
                W (borrowAt g n v (a + 1) (stepBorrow (digit g n a) u0 c0) m)) := by
      intro u0 hu0
      have hu0_lt : u0 < g := mem_range.mp hu0
      conv_rhs => rw [← mul_assoc, mul_comm (if isLockedPos g n a c0 then (1 : ℝ) else 3 / 2), mul_assoc,
        mul_sum]
      congr 1
      refine sum_congr rfl fun v _ => ?_
      rw [unlockedCount_succ (by omega) hu0_lt c0, pow_add]
      have hbat : borrowAt g n (u0 + g * v) a c0 (m + 1) =
          borrowAt g n v (a + 1) (stepBorrow (digit g n a) u0 c0) m := by
        have hgen : ∀ k, borrowAt g n (u0 + g * v) a c0 (k + 1) =
            borrowAt g n v (a + 1) (stepBorrow (digit g n a) u0 c0) k := by
          intro k
          induction k with
          | zero =>
            simp only [borrowAt, add_zero, digit, pow_zero, Nat.div_one,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu0_lt]
          | succ k ihk =>
            change stepBorrow (digit g n (a + (k + 1))) (digit g (u0 + g * v) (k + 1))
              (borrowAt g n (u0 + g * v) a c0 (k + 1)) =
              stepBorrow (digit g n (a + 1 + k)) (digit g v k)
                (borrowAt g n v (a + 1) (stepBorrow (digit g n a) u0 c0) k)
            rw [ihk]
            congr 1
            · congr 1; omega
            · unfold digit
              rw [pow_succ', ← Nat.div_div_eq_div_mul,
                Nat.add_mul_div_left _ _ (by omega : 0 < g), Nat.div_eq_of_lt hu0_lt, zero_add]
        exact hgen m
      rw [hbat]
      cases isLockedPos g n a c0 <;> simp [mul_assoc]
    rw [sum_congr rfl hterm_eq]
    by_cases hlock : isLockedPos g n a c0
    · simp only [hlock, ↓reduceIte, one_mul]
      have hstep_lock : ∀ u0 < g, stepBorrow (digit g n a) u0 c0 = c0 := by
        intro u0 hu0
        rw [hda]
        unfold isLockedPos at hlock
        rw [hda] at hlock
        unfold stepBorrow
        fin_cases c0 <;> rcases hd with rfl | rfl <;> simp at hlock ⊢ <;> omega
      have hinner_le : ∀ u0 ∈ range g,
          (1 / ((g ^ m : ℕ) : ℝ)) *
            ∑ v ∈ range (g ^ m),
              (3 / 2 : ℝ) ^ (unlockedCount g n (a + 1) m (stepBorrow (digit g n a) u0 c0) v) *
                W (borrowAt g n v (a + 1) (stepBorrow (digit g n a) u0 c0) m) ≤ M := by
        intro u0 hu0
        rw [hstep_lock u0 (mem_range.mp hu0)]
        have hrec := ih (a + 1) hrun' c0
        cases m with
        | zero =>
          simp only [pow_zero, Nat.cast_one, div_one, range_one, sum_singleton, unlockedCount_zero,
            borrowAt, one_mul]
          exact hWM c0
        | succ m' =>
          have hlock' : isLockedPos g n (a + 1) c0 = true := by
            unfold isLockedPos at hlock ⊢
            have hda1 : digit g n (a + 1) = d := by simpa using hrun' 0 (by omega)
            rw [hda1, ← hda]; exact hlock
          simpa [hlock'] using hrec
      calc (1 / (g : ℝ)) * ∑ u0 ∈ range g, _
          ≤ (1 / (g : ℝ)) * ∑ _u0 ∈ range g, M :=
            mul_le_mul_of_nonneg_left (sum_le_sum hinner_le) (by positivity)
        _ = M := by simp; field_simp [ne_of_gt hg_pos]
    · simp only [hlock, ↓reduceIte]
      have hd_lt : d < g := by rcases hd with rfl | rfl <;> omega
      have hstep_other : ∀ u0 < g, u0 ≠ d →
          stepBorrow (digit g n a) u0 c0 = (if d = 0 then 1 else 0) := by
        intro u0 hu0 hne
        rw [hda]
        unfold isLockedPos at hlock
        rw [hda] at hlock
        unfold stepBorrow
        fin_cases c0 <;> rcases hd with rfl | rfl <;> simp at hlock ⊢ <;> (try split_ifs) <;> omega
      have hinner_le : ∀ u0 ∈ range g,
          (3 / 2 : ℝ) *
            ((1 / ((g ^ m : ℕ) : ℝ)) *
              ∑ v ∈ range (g ^ m),
                (3 / 2 : ℝ) ^ (unlockedCount g n (a + 1) m (stepBorrow (digit g n a) u0 c0) v) *
                  W (borrowAt g n v (a + 1) (stepBorrow (digit g n a) u0 c0) m)) ≤
            (3 / 2 : ℝ) * (if u0 = d then 2 * M else M) := by
        intro u0 hu0
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hrec := ih (a + 1) hrun' (stepBorrow (digit g n a) u0 c0)
        by_cases hud : u0 = d
        · rw [if_pos hud]
          refine hrec.trans ?_; split_ifs <;> linarith
        · rw [if_neg hud]
          cases m with
          | zero =>
            simp only [pow_zero, Nat.cast_one, div_one, range_one, sum_singleton, unlockedCount_zero,
              borrowAt, one_mul]
            exact hWM _
          | succ m' =>
            have hlock' : isLockedPos g n (a + 1) (stepBorrow (digit g n a) u0 c0) = true := by
              rw [hstep_other u0 (mem_range.mp hu0) hud]
              unfold isLockedPos
              have hda1 : digit g n (a + 1) = d := by simpa using hrun' 0 (by omega)
              rw [hda1]
              rcases hd with rfl | rfl <;> simp <;> omega
            rwa [if_pos hlock'] at hrec
      have hsum_ite : ∑ u0 ∈ range g, ((3 / 2 : ℝ) * (if u0 = d then 2 * M else M)) =
          (3 / 2 : ℝ) * (((g : ℝ) + 1) * M) := by
        rw [← mul_sum]
        congr 1
        have hsplit := Finset.add_sum_erase (range g) (fun u0 => if u0 = d then 2 * M else M)
          (mem_range.mpr hd_lt)
        rw [← hsplit, if_pos rfl]
        have hrest : ∑ u0 ∈ (range g).erase d, (if u0 = d then 2 * M else M) =
            ((g : ℝ) - 1) * M := by
          calc ∑ u0 ∈ (range g).erase d, (if u0 = d then 2 * M else M)
              = ∑ _u0 ∈ (range g).erase d, M :=
                sum_congr rfl fun u0 hu0 => if_neg (mem_erase.mp hu0).1
            _ = (((range g).erase d).card : ℝ) * M := by simp
            _ = ((g : ℝ) - 1) * M := by
                rw [card_erase_of_mem (mem_range.mpr hd_lt), card_range,
                  Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]
        rw [hrest]; ring
      calc (1 / (g : ℝ)) * ∑ u0 ∈ range g, _
          ≤ (1 / (g : ℝ)) * ∑ u0 ∈ range g, ((3 / 2 : ℝ) * (if u0 = d then 2 * M else M)) :=
            mul_le_mul_of_nonneg_left (sum_le_sum hinner_le) (by positivity)
        _ = (1 / (g : ℝ)) * ((3 / 2 : ℝ) * (((g : ℝ) + 1) * M)) := by rw [hsum_ite]
        _ ≤ 2 * M := by
            have hgr : (3 : ℝ) ≤ g := by exact_mod_cast hg
            rw [one_div, inv_mul_le_iff₀ hg_pos]
            nlinarith

private theorem unlockedCount_add {g n a r len : ℕ} (hg : 1 ≤ g) (c0 : Fin 2) (v : ℕ) :
    unlockedCount g n a (r + len) c0 v =
      unlockedCount g n a r c0 (v % g ^ r) +
      unlockedCount g n (a + r) len (borrowAt g n (v % g ^ r) a c0 r) (v / g ^ r) := by
  induction r generalizing a c0 v with
  | zero => simp [unlockedCount_zero, borrowAt]
  | succ m ih =>
    have hsplit_v : v = v % g + g * (v / g) := (Nat.mod_add_div v g).symm
    have hv0 : v % g < g := Nat.mod_lt v (by omega)
    have hmod_eq : v % g ^ (m + 1) = v % g + g * ((v / g) % g ^ m) := by
      have h1 : v = (v % g + g * ((v / g) % g ^ m)) + g ^ (m + 1) * ((v / g) / g ^ m) := by
        have hdiv1 := Nat.mod_add_div v g
        have hdiv2 := Nat.mod_add_div (v / g) (g ^ m)
        rw [pow_succ']; nlinarith
      have hlt : v % g + g * ((v / g) % g ^ m) < g ^ (m + 1) := by
        rw [pow_succ']
        have hm_lt : (v / g) % g ^ m < g ^ m := Nat.mod_lt _ (pow_pos (by omega) m)
        have : g * ((v / g) % g ^ m + 1) ≤ g * g ^ m := Nat.mul_le_mul_left g (by omega)
        nlinarith
      conv_lhs => rw [h1]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hdiv_eq : v / g ^ (m + 1) = (v / g) / g ^ m := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have hbat_eq : borrowAt g n (v % g ^ (m + 1)) a c0 (m + 1) =
        borrowAt g n ((v / g) % g ^ m) (a + 1) (stepBorrow (digit g n a) (v % g) c0) m := by
      rw [hmod_eq]
      have hgen : ∀ (w k : ℕ), borrowAt g n (v % g + g * w) a c0 (k + 1) =
          borrowAt g n w (a + 1) (stepBorrow (digit g n a) (v % g) c0) k := by
        intro w k
        induction k with
        | zero =>
          simp only [borrowAt, add_zero, digit, pow_zero, Nat.div_one,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv0]
        | succ j ihj =>
          change stepBorrow (digit g n (a + (j + 1))) (digit g (v % g + g * w) (j + 1))
            (borrowAt g n (v % g + g * w) a c0 (j + 1)) =
            stepBorrow (digit g n (a + 1 + j)) (digit g w j)
              (borrowAt g n w (a + 1) (stepBorrow (digit g n a) (v % g) c0) j)
          rw [ihj]
          congr 1
          · congr 1; omega
          · unfold digit
            rw [pow_succ', ← Nat.div_div_eq_div_mul,
              Nat.add_mul_div_left _ _ (by omega : 0 < g), Nat.div_eq_of_lt hv0, zero_add]
      exact hgen ((v / g) % g ^ m) m
    have e1 : m + 1 + len = (m + len) + 1 := by omega
    rw [e1]
    conv_lhs => rw [hsplit_v]
    rw [unlockedCount_succ hg hv0 c0, hmod_eq, unlockedCount_succ hg hv0 c0,
      ih (stepBorrow (digit g n a) (v % g) c0) (v / g)]
    rw [hdiv_eq, ← hmod_eq, hbat_eq, show a + 1 + m = a + (m + 1) by omega]
    omega

private theorem sum_range_pow_add {α : Type*} [AddCommMonoid α] {g r len : ℕ} (hg : 1 ≤ g)
    (f : ℕ → α) :
    ∑ v ∈ range (g ^ (r + len)), f v =
      ∑ v1 ∈ range (g ^ r), ∑ v2 ∈ range (g ^ len), f (v1 + g ^ r * v2) := by
  have hgr : 0 < g ^ r := pow_pos (by omega) r
  rw [← sum_product']
  refine Finset.sum_bij (fun v _ => (v % g ^ r, v / g ^ r)) ?_ ?_ ?_ ?_
  · intro v hv
    rw [mem_range] at hv
    simp only [mem_product, mem_range]
    refine ⟨Nat.mod_lt v hgr, ?_⟩
    rw [Nat.div_lt_iff_lt_mul hgr]
    simpa [pow_add, mul_comm] using hv
  · intro v1 _ v2 _ heq
    simp only [Prod.mk.injEq] at heq
    have h1 := Nat.mod_add_div v1 (g ^ r)
    have h2 := Nat.mod_add_div v2 (g ^ r)
    rw [heq.1, heq.2] at h1; omega
  · rintro ⟨v1, v2⟩ hp
    simp only [mem_product, mem_range] at hp
    refine ⟨v1 + g ^ r * v2, mem_range.mpr ?_, ?_⟩
    · rw [pow_add]
      have : g ^ r * (v2 + 1) ≤ g ^ r * g ^ len := Nat.mul_le_mul_left (g ^ r) (by omega)
      nlinarith [hp.1]
    · simp only [Prod.mk.injEq]
      exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1],
        by rw [Nat.add_mul_div_left _ _ hgr, Nat.div_eq_of_lt hp.1, zero_add]⟩
  · intro v _
    rw [Nat.mod_add_div v (g ^ r)]

private theorem Nnf_step_ge {g n a r len : ℕ} (hr : 1 ≤ r) (hrest : 1 ≤ len)
    (hbd : IsNonFlat g (digit g n (a + r - 1)) (digit g n (a + r))) :
    Nnf g n (a + r) (a + r + len) + 1 ≤ Nnf g n a (a + r + len) := by
  unfold Nnf countNonFlat
  have hlen1 : a + r + len - (a + r) = len := by omega
  have hlen2 : a + r + len - a = r + len := by omega
  rw [hlen1, hlen2]
  set S1 := (range (len - 1)).filter
    (fun k => IsNonFlat g (digit g n (a + r + k)) (digit g n (a + r + k + 1)))
  set S2 := (range (r + len - 1)).filter
    (fun k => IsNonFlat g (digit g n (a + k)) (digit g n (a + k + 1)))
  have hmem_bd : r - 1 ∈ S2 := by
    simp only [S2, mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    have e1 : a + (r - 1) = a + r - 1 := by omega
    have e2 : a + r - 1 + 1 = a + r := by omega
    rw [e1, e2]; exact hbd
  have hsub : insert (r - 1) (S1.image (· + r)) ⊆ S2 := by
    intro k hk
    simp only [mem_insert, mem_image] at hk
    rcases hk with rfl | ⟨m, hm, rfl⟩
    · exact hmem_bd
    · simp only [S1, S2, mem_filter, mem_range] at hm ⊢
      refine ⟨by omega, ?_⟩
      have e1 : a + (m + r) = a + r + m := by omega
      rw [e1]; exact hm.2
  have hnot : r - 1 ∉ S1.image (· + r) := by
    simp only [mem_image]; rintro ⟨m, -, heq⟩; omega
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem hnot, card_image_of_injective S1 (fun _ _ h => by omega)] at hcard
  exact hcard

/-- **Lemma `lem:bgr-free` (Unlocked-position moment bound).**
Paper: D9 §4.17.1, Lemma \ref{lem:bgr-free}: for every `g ≥ 3`, `a`, `len`, and `c₀ ∈ Fin 2`,
`E_{v < g^len}[(3/2)^{unlockedCount}] ≤ 2^{N_nf(n; [a, a+len)) + 1}`. -/
theorem lem_bgr_free_tail {g n : ℕ} (hg : 3 ≤ g) :
    ∀ (len a : ℕ) (c0 : Fin 2),
      (1 / ((g ^ len : ℕ) : ℝ)) *
        ∑ v ∈ range (g ^ len), (3 / 2 : ℝ) ^ (unlockedCount g n a len c0 v) ≤
      (2 : ℝ) ^ (Nnf g n a (a + len) + 1) := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro a c0
    rcases Nat.eq_zero_or_pos len with rfl | hlen_pos
    · simp only [pow_zero, Nat.cast_one, div_one, range_one, sum_singleton, unlockedCount_zero,
        add_zero, one_mul]
      exact one_le_pow₀ (by norm_num)
    · by_cases hint : 1 ≤ digit g n a ∧ digit g n a ≤ g - 2
      · -- Peel off single interior digit at `a`
        have hlen1 : len = 1 + (len - 1) := by omega
        rw [hlen1, sum_range_pow_add (α := ℝ) (by omega : 1 ≤ g)]
        have hg_pos : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
        have hgl_pos : (0 : ℝ) < (g ^ (len - 1) : ℕ) := by
          exact_mod_cast pow_pos (show 0 < g by omega) (len - 1)
        have hpow_cast : (1 / ((g ^ (1 + (len - 1)) : ℕ) : ℝ)) =
            (1 / (g : ℝ)) * (1 / ((g ^ (len - 1) : ℕ) : ℝ)) := by
          push_cast [pow_add, pow_one]; field_simp [ne_of_gt hg_pos, ne_of_gt hgl_pos]
        rw [hpow_cast, pow_one, mul_assoc, mul_sum]
        have hinner : ∀ u0 ∈ range g,
            (1 / ((g ^ (len - 1) : ℕ) : ℝ)) *
              ∑ v2 ∈ range (g ^ (len - 1)),
                (3 / 2 : ℝ) ^ (unlockedCount g n a (1 + (len - 1)) c0 (u0 + g * v2)) ≤
            2 * (2 : ℝ) ^ (Nnf g n (a + 1) (a + 1 + (len - 1)) + 1) := by
          intro u0 hu0
          have hu0_lt : u0 < g := mem_range.mp hu0
          have hterm : ∀ v2 ∈ range (g ^ (len - 1)),
              (3 / 2 : ℝ) ^ (unlockedCount g n a (1 + (len - 1)) c0 (u0 + g * v2)) ≤
              (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ (unlockedCount g n (a + 1) (len - 1)
                (stepBorrow (digit g n a) u0 c0) v2) := by
            intro v2 _
            rw [show 1 + (len - 1) = (len - 1) + 1 by omega,
              unlockedCount_succ (by omega) hu0_lt c0, pow_add]
            have h1 : (3 / 2 : ℝ) ^ (if isLockedPos g n a c0 then 0 else 1) ≤ 3 / 2 := by
              split_ifs <;> norm_num
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
          calc (1 / ((g ^ (len - 1) : ℕ) : ℝ)) * ∑ v2 ∈ range (g ^ (len - 1)), _
              ≤ (3 / 2 : ℝ) * ((1 / ((g ^ (len - 1) : ℕ) : ℝ)) *
                  ∑ v2 ∈ range (g ^ (len - 1)),
                    (3 / 2 : ℝ) ^ (unlockedCount g n (a + 1) (len - 1)
                      (stepBorrow (digit g n a) u0 c0) v2)) := by
                conv_rhs => rw [← mul_assoc, mul_comm (3 / 2 : ℝ), mul_assoc, mul_sum]
                exact mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)
            _ ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ (Nnf g n (a + 1) (a + 1 + (len - 1)) + 1) :=
                mul_le_mul_of_nonneg_left (ih (len - 1) (by omega) (a + 1) _) (by norm_num)
            _ ≤ 2 * (2 : ℝ) ^ (Nnf g n (a + 1) (a + 1 + (len - 1)) + 1) := by
                have : (0 : ℝ) ≤ (2 : ℝ) ^ (Nnf g n (a + 1) (a + 1 + (len - 1)) + 1) := by positivity
                linarith
        rcases Nat.eq_zero_or_pos (len - 1) with h0 | hpos
        · -- `len = 1`
          have hlen_eq : len = 1 := by omega
          subst hlen_eq
          simp only [Nat.sub_self, pow_zero, range_one, sum_singleton, Nat.cast_one, div_one,
            add_zero, mul_zero, one_mul]
          have hterm1 : ∀ u0 ∈ range g,
              (3 / 2 : ℝ) ^ (unlockedCount g n a 1 c0 u0) ≤ 2 := by
            intro u0 hu0
            have hle : unlockedCount g n a 1 c0 u0 ≤ 1 := by
              unfold unlockedCount; exact (card_filter_le _ _).trans (by simp)
            calc (3 / 2 : ℝ) ^ (unlockedCount g n a 1 c0 u0)
                ≤ (3 / 2 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hle
              _ ≤ 2 := by norm_num
          calc (1 / (g : ℝ)) * ∑ u0 ∈ range g, (3 / 2 : ℝ) ^ (unlockedCount g n a 1 c0 u0)
              ≤ (1 / (g : ℝ)) * ∑ _u0 ∈ range g, (2 : ℝ) :=
                mul_le_mul_of_nonneg_left (sum_le_sum hterm1) (by positivity)
            _ = 2 := by simp; field_simp [ne_of_gt hg_pos]
            _ = (2 : ℝ) ^ (0 + 1) := by norm_num
            _ ≤ (2 : ℝ) ^ (Nnf g n a (a + 1) + 1) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
        · -- `len ≥ 2`: `(digit g n a, digit g n (a + 1))` is non-flat!
          have hnf_bd : IsNonFlat g (digit g n (a + 1 - 1)) (digit g n (a + 1)) := by
            simp only [Nat.add_sub_cancel]; exact ⟨by omega, by omega⟩
          have hnnf := Nnf_step_ge (g := g) (n := n) (a := a) (r := 1) (len := len - 1)
            (by omega) hpos hnf_bd
          calc (1 / (g : ℝ)) * ∑ u0 ∈ range g, _
              ≤ (1 / (g : ℝ)) * ∑ _u0 ∈ range g,
                  (2 * (2 : ℝ) ^ (Nnf g n (a + 1) (a + 1 + (len - 1)) + 1)) :=
                mul_le_mul_of_nonneg_left (sum_le_sum hinner) (by positivity)
            _ = (2 : ℝ) ^ (Nnf g n (a + 1) (a + 1 + (len - 1)) + 1 + 1) := by
                simp only [sum_const, card_range, nsmul_eq_mul]
                field_simp [ne_of_gt hg_pos]; ring
            _ ≤ (2 : ℝ) ^ (Nnf g n a (a + (1 + (len - 1))) + 1) := by
                have e : a + (1 + (len - 1)) = a + 1 + (len - 1) := by omega
                rw [e]
                exact pow_le_pow_right₀ (by norm_num) (by omega)
      · -- `digit g n a` is extreme (`0` or `g - 1`)
        have hd_lt : digit g n a < g := digit_lt (by omega) n a
        have hd_ext : digit g n a = 0 ∨ digit g n a = g - 1 := by omega
        set d := digit g n a
        -- Maximal run `[a, a + r)` of digit `d` inside `[a, a + len)`
        set S_diff := (range len).filter (fun k => digit g n (a + k) ≠ d)
        by_cases hall : S_diff = ∅
        · -- Entire interval `[a, a + len)` is a single run of `d`!
          have hrun : ∀ k < len, digit g n (a + k) = d := by
            intro k hk
            by_contra hne
            have : k ∈ S_diff := mem_filter.mpr ⟨mem_range.mpr hk, hne⟩
            rw [hall] at this; exact notMem_empty k this
          have hrm := run_moment_bound hg d hd_ext (M := 1) (by norm_num)
            (fun _ => 1) (fun _ => by norm_num) (fun _ => le_rfl) len a hrun c0
          simp only [mul_one] at hrm
          calc (1 / ((g ^ len : ℕ) : ℝ)) *
                ∑ v ∈ range (g ^ len), (3 / 2 : ℝ) ^ (unlockedCount g n a len c0 v)
              ≤ if isLockedPos g n a c0 then (1 : ℝ) else 2 := hrm
            _ ≤ 2 := by split_ifs <;> norm_num
            _ = (2 : ℝ) ^ (0 + 1) := by norm_num
            _ ≤ (2 : ℝ) ^ (Nnf g n a (a + len) + 1) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
        · -- Run ends at `r = S_diff.min' < len`
          have hne : S_diff.Nonempty := Finset.ne_empty_iff_nonempty.mp hall
          set r := S_diff.min' hne
          have hr_mem : r ∈ S_diff := min'_mem S_diff hne
          have hr_lt : r < len := mem_range.mp (mem_filter.mp hr_mem).1
          have hr_diff : digit g n (a + r) ≠ d := (mem_filter.mp hr_mem).2
          have hr_pos : 1 ≤ r := by
            by_contra h0; push Not at h0
            have hr0 : r = 0 := by omega
            rw [hr0, add_zero] at hr_diff; exact hr_diff rfl
          have hrun : ∀ k < r, digit g n (a + k) = d := by
            intro k hk
            by_contra hne'
            have hk_mem : k ∈ S_diff := mem_filter.mpr ⟨mem_range.mpr (by omega), hne'⟩
            have := min'_le S_diff k hk_mem
            omega
          have hnf_bd : IsNonFlat g (digit g n (a + r - 1)) (digit g n (a + r)) := by
            have hprev : digit g n (a + r - 1) = d := by
              have := hrun (r - 1) (by omega)
              rwa [show a + (r - 1) = a + r - 1 by omega] at this
            rw [hprev]
            rcases hd_ext with hd0 | hdg
            · rw [hd0] at hr_diff ⊢; exact ⟨by omega, by omega⟩
            · rw [hdg] at hr_diff ⊢; exact ⟨by omega, by omega⟩
          have hnnf := Nnf_step_ge (g := g) (n := n) (a := a) (r := r) (len := len - r)
            hr_pos (by omega) hnf_bd
          set W : Fin 2 → ℝ := fun c =>
            (1 / ((g ^ (len - r) : ℕ) : ℝ)) *
              ∑ v2 ∈ range (g ^ (len - r)), (3 / 2 : ℝ) ^ (unlockedCount g n (a + r) (len - r) c v2)
          set M : ℝ := (2 : ℝ) ^ (Nnf g n (a + r) (a + r + (len - r)) + 1)
          have hW0 : ∀ c, 0 ≤ W c := fun c =>
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
          have hWM : ∀ c, W c ≤ M := fun c => ih (len - r) (by omega) (a + r) c
          have hlen_split : len = r + (len - r) := by omega
          have hgr_pos : (0 : ℝ) < (g ^ r : ℕ) := by exact_mod_cast pow_pos (show 0 < g by omega) r
          have hgl_pos : (0 : ℝ) < (g ^ (len - r) : ℕ) := by
            exact_mod_cast pow_pos (show 0 < g by omega) (len - r)
          rw [hlen_split, sum_range_pow_add (α := ℝ) (by omega : 1 ≤ g)]
          have hpow_cast : (1 / ((g ^ (r + (len - r)) : ℕ) : ℝ)) =
              (1 / ((g ^ r : ℕ) : ℝ)) * (1 / ((g ^ (len - r) : ℕ) : ℝ)) := by
            push_cast [pow_add]; field_simp [ne_of_gt hgr_pos, ne_of_gt hgl_pos]
          rw [hpow_cast, mul_assoc, mul_sum]
          have hrew : ∀ v1 ∈ range (g ^ r),
              (1 / ((g ^ (len - r) : ℕ) : ℝ)) *
                ∑ v2 ∈ range (g ^ (len - r)),
                  (3 / 2 : ℝ) ^ (unlockedCount g n a (r + (len - r)) c0 (v1 + g ^ r * v2)) =
              (3 / 2 : ℝ) ^ (unlockedCount g n a r c0 v1) * W (borrowAt g n v1 a c0 r) := by
            intro v1 hv1
            have hv1_lt : v1 < g ^ r := mem_range.mp hv1
            have hterm : ∀ v2,
                (3 / 2 : ℝ) ^ (unlockedCount g n a (r + (len - r)) c0 (v1 + g ^ r * v2)) =
                (3 / 2 : ℝ) ^ (unlockedCount g n a r c0 v1) *
                  (3 / 2 : ℝ) ^ (unlockedCount g n (a + r) (len - r)
                    (borrowAt g n v1 a c0 r) v2) := by
              intro v2
              rw [unlockedCount_add (by omega : 1 ≤ g) c0 (v1 + g ^ r * v2), pow_add]
              have hm : (v1 + g ^ r * v2) % g ^ r = v1 := by
                rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv1_lt]
              have hd' : (v1 + g ^ r * v2) / g ^ r = v2 := by
                rw [Nat.add_mul_div_left _ _ (pow_pos (by omega : 0 < g) r),
                  Nat.div_eq_of_lt hv1_lt, zero_add]
              rw [hm, hd']
            simp_rw [hterm, ← mul_sum]
            dsimp only [W]; ring
          rw [sum_congr rfl hrew]
          have hrm := run_moment_bound hg d hd_ext (by positivity : 0 ≤ M) W hW0 hWM r a hrun c0
          calc (1 / ((g ^ r : ℕ) : ℝ)) * ∑ v1 ∈ range (g ^ r), _
              ≤ if isLockedPos g n a c0 then M else 2 * M := hrm
            _ ≤ 2 * M := by split_ifs <;> linarith [show 0 ≤ M by positivity]
            _ = (2 : ℝ) ^ (Nnf g n (a + r) (a + r + (len - r)) + 1 + 1) := by
                simp only [M, pow_succ']
            _ ≤ (2 : ℝ) ^ (Nnf g n a (a + (r + (len - r))) + 1) := by
                have e : a + (r + (len - r)) = a + r + (len - r) := by omega
                rw [e]
                exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Markov consequence of `lem:bgr-free`: for `g ≥ 3`, `L ≥ 5`, and any threshold `T`,
the number of `u ∈ Uset g L` with `unlockedCount` on `[1, L-1)` exceeding `T` is at most
`(2 / 3)^T * 2^{N_nf(n) + 1} * (Uset g L).card`. -/
theorem unlocked_markov_bound {g L n T : ℕ} (hg : 3 ≤ g) (hL : 5 ≤ L) :
    (((Uset g L).filter (fun u =>
        T < unlockedCount g n 1 (L - 2) (stepBorrow (digit g n 0) (u % g) 0) (u / g))).card : ℝ) ≤
      (2 / 3 : ℝ) ^ T * (2 : ℝ) ^ (NnfAll g n L + 1) * ((Uset g L).card : ℝ) := by
  have hg_pos : (0 : ℝ) < (g ^ (L - 2) : ℕ) := by exact_mod_cast pow_pos (show 0 < g by omega) (L - 2)
  have hNnf_le : Nnf g n 1 (1 + (L - 2)) ≤ NnfAll g n L := by
    unfold NnfAll Nnf countNonFlat
    simp only [Nat.add_sub_cancel_left, Nat.sub_zero]
    refine Finset.card_le_card_of_injOn (· + 1) ?_ (fun _ _ _ _ h => by dsimp at h; omega)
    intro k hk
    simp only [Finset.mem_coe, mem_filter, mem_range] at hk ⊢
    refine ⟨by omega, ?_⟩
    have e1 : 0 + (k + 1) = 1 + k := by omega
    rw [e1]; exact hk.2
  have hmoment_all :
      ∑ u ∈ Uset g L,
        (3 / 2 : ℝ) ^ (unlockedCount g n 1 (L - 2) (stepBorrow (digit g n 0) (u % g) 0) (u / g)) ≤
      (2 : ℝ) ^ (NnfAll g n L + 1) * ((Uset g L).card : ℝ) := by
    set units := (range g).filter (fun u0 => Nat.Coprime u0 g)
    have hsplit : ∑ u ∈ Uset g L,
        (3 / 2 : ℝ) ^ (unlockedCount g n 1 (L - 2) (stepBorrow (digit g n 0) (u % g) 0) (u / g)) =
        ∑ u0 ∈ units, ∑ v ∈ range (g ^ (L - 2)),
          (3 / 2 : ℝ) ^ (unlockedCount g n 1 (L - 2) (stepBorrow (digit g n 0) u0 0) v) := by
      rw [← sum_product']
      refine Finset.sum_bij (fun u _ => (u % g, u / g)) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [Uset, mem_filter, mem_range] at hu
        simp only [mem_product, units, mem_filter, mem_range]
        refine ⟨⟨Nat.mod_lt u (by omega), hu.2⟩, ?_⟩
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < g)]
        have hpow : g ^ (L - 1) = g ^ (L - 2) * g := by
          have : L - 1 = (L - 2) + 1 := by omega
          rw [this, pow_succ]
        exact lt_of_lt_of_eq hu.1 hpow
      · intro u1 _ u2 _ heq
        simp only [Prod.mk.injEq] at heq
        have h1 := Nat.mod_add_div u1 g
        have h2 := Nat.mod_add_div u2 g
        rw [← h1, ← h2, heq.1, heq.2]
      · rintro ⟨u0, v⟩ hp
        simp only [mem_product, units, mem_filter, mem_range] at hp
        refine ⟨u0 + g * v, ?_, ?_⟩
        · simp only [Uset, mem_filter, mem_range]
          have hpow : g ^ (L - 1) = g * g ^ (L - 2) := by
            have : L - 1 = (L - 2) + 1 := by omega
            rw [this, pow_succ']
          refine ⟨?_, ?_⟩
          · rw [hpow]
            have : g * (v + 1) ≤ g * g ^ (L - 2) := Nat.mul_le_mul_left g (by omega)
            nlinarith [hp.1.1]
          · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1.1]; exact hp.1.2
        · simp only [Prod.mk.injEq]
          exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1.1],
            by rw [Nat.add_mul_div_left _ _ (by omega : 0 < g), Nat.div_eq_of_lt hp.1.1, zero_add]⟩
      · intro u _; rfl
    rw [hsplit]
    have hunit : ∀ u0 ∈ units,
        ∑ v ∈ range (g ^ (L - 2)),
          (3 / 2 : ℝ) ^ (unlockedCount g n 1 (L - 2) (stepBorrow (digit g n 0) u0 0) v) ≤
        (2 : ℝ) ^ (NnfAll g n L + 1) * ((g ^ (L - 2) : ℕ) : ℝ) := by
      intro u0 _
      have hfree := lem_bgr_free_tail (n := n) hg (L - 2) 1 (stepBorrow (digit g n 0) u0 0)
      have hle2 : (2 : ℝ) ^ (Nnf g n 1 (1 + (L - 2)) + 1) ≤ (2 : ℝ) ^ (NnfAll g n L + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h1 := hfree.trans hle2
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((g ^ (L - 2) : ℕ) : ℝ))
      have hcancel : ((g ^ (L - 2) : ℕ) : ℝ) * (1 / ((g ^ (L - 2) : ℕ) : ℝ)) = 1 := by
        field_simp [ne_of_gt hg_pos]
      rw [← mul_assoc, hcancel, one_mul] at hmul
      linarith
    calc ∑ u0 ∈ units, _
        ≤ ∑ _u0 ∈ units, ((2 : ℝ) ^ (NnfAll g n L + 1) * ((g ^ (L - 2) : ℕ) : ℝ)) :=
          sum_le_sum hunit
      _ = (units.card : ℝ) * ((2 : ℝ) ^ (NnfAll g n L + 1) * ((g ^ (L - 2) : ℕ) : ℝ)) := by simp
      _ = (2 : ℝ) ^ (NnfAll g n L + 1) * ((Uset g L).card : ℝ) := by
          rw [Uset_card (by omega) (by omega)]
          have huc : units.card = Nat.totient g := by
            rw [Nat.totient_eq_card_coprime]
            refine congrArg Finset.card ?_
            ext u0; simp [units, Nat.coprime_comm]
          rw [huc]; push_cast; ring
  set Bad := (Uset g L).filter (fun u =>
    T < unlockedCount g n 1 (L - 2) (stepBorrow (digit g n 0) (u % g) 0) (u / g))
  have hmarkov : (3 / 2 : ℝ) ^ T * (Bad.card : ℝ) ≤
      ∑ u ∈ Uset g L,
        (3 / 2 : ℝ) ^ (unlockedCount g n 1 (L - 2) (stepBorrow (digit g n 0) (u % g) 0) (u / g)) := by
    calc (3 / 2 : ℝ) ^ T * (Bad.card : ℝ)
        = ∑ _u ∈ Bad, (3 / 2 : ℝ) ^ T := by simp [mul_comm]
      _ ≤ ∑ u ∈ Bad,
            (3 / 2 : ℝ) ^ (unlockedCount g n 1 (L - 2) (stepBorrow (digit g n 0) (u % g) 0) (u / g)) := by
          refine sum_le_sum fun u hu => ?_
          exact pow_le_pow_right₀ (by norm_num) (le_of_lt (mem_filter.mp hu).2)
      _ ≤ ∑ u ∈ Uset g L, _ :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have hcomb := hmarkov.trans hmoment_all
  have hinv : (2 / 3 : ℝ) ^ T * (3 / 2 : ℝ) ^ T = 1 := by
    rw [← mul_pow]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ T)
  calc (Bad.card : ℝ)
      = ((2 / 3 : ℝ) ^ T * (3 / 2 : ℝ) ^ T) * (Bad.card : ℝ) := by rw [hinv, one_mul]
    _ = (2 / 3 : ℝ) ^ T * ((3 / 2 : ℝ) ^ T * (Bad.card : ℝ)) := by ring
    _ ≤ (2 / 3 : ℝ) ^ T * ((2 : ℝ) ^ (NnfAll g n L + 1) * ((Uset g L).card : ℝ)) := hmul
    _ = (2 / 3 : ℝ) ^ T * (2 : ℝ) ^ (NnfAll g n L + 1) * ((Uset g L).card : ℝ) := by ring

/-! ## 6. Peaked fiber lower bound (Chebyshev + discrete Fourier anti-concentration) -/

/-- Exact total count of `betaConv` iteration: `∑_D (ws.foldr betaConv δ₀)(D) = ∏ (w + 1)`. -/
private theorem sum_betaConv_eq {f : ℤ → ℕ} {B : ℕ} (hsupp : ∀ D : ℤ, B < |D| → f D = 0) (w : ℕ) :
    (∀ D : ℤ, (B + w : ℕ) < |D| → betaConv w f D = 0) ∧
    ∑ D ∈ Icc (-(B + w : ℤ)) (B + w : ℤ), betaConv w f D =
      (w + 1) * ∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), f D := by
  have hsupp' : ∀ D : ℤ, (B + w : ℕ) < |D| → betaConv w f D = 0 := by
    intro D hD
    unfold betaConv
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjw : j ≤ w := Nat.lt_succ_iff.mp (mem_range.mp hj)
    apply hsupp
    have : |D| ≤ |D + w - 2 * (j : ℤ)| + w := by
      have hab : |(w : ℤ) - 2 * (j : ℤ)| ≤ (w : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have htri := abs_add_le (D + w - 2 * (j : ℤ)) (-(w - 2 * (j : ℤ)))
      rw [abs_neg] at htri
      have heq : D + w - 2 * (j : ℤ) + -(w - 2 * (j : ℤ)) = D := by ring
      rw [heq] at htri; linarith
    push_cast at hD; omega
  refine ⟨hsupp', ?_⟩
  unfold betaConv
  rw [Finset.sum_comm]
  have hterm : ∀ j ∈ range (w + 1),
      ∑ D ∈ Icc (-(B + w : ℤ)) (B + w : ℤ), f (D + w - 2 * (j : ℤ)) =
        ∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), f D := by
    intro j hj
    have hjw : j ≤ w := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hshift : ∑ D ∈ Icc (-(B + w : ℤ)) (B + w : ℤ), f (D + w - 2 * (j : ℤ)) =
        ∑ x ∈ Icc (-(B + w : ℤ) + w - 2 * (j : ℤ)) ((B + w : ℤ) + w - 2 * (j : ℤ)), f x := by
      refine Finset.sum_bij (fun D _ => D + w - 2 * (j : ℤ)) ?_ ?_ ?_ ?_
      · intro D hD; rw [mem_Icc] at hD ⊢; omega
      · intro D1 _ D2 _ h; omega
      · intro x hx; rw [mem_Icc] at hx; exact ⟨x - w + 2 * (j : ℤ), mem_Icc.mpr (by omega), by ring⟩
      · intro _ _; rfl
    rw [hshift]
    have hsub : Icc (-(B : ℤ)) (B : ℤ) ⊆
        Icc (-(B + w : ℤ) + w - 2 * (j : ℤ)) ((B + w : ℤ) + w - 2 * (j : ℤ)) := by
      intro x hx; rw [mem_Icc] at hx ⊢; omega
    exact (Finset.sum_subset hsub (fun x _ hx => hsupp x (lt_abs.mpr (by
      rw [mem_Icc] at hx; push Not at hx; omega)))).symm
  rw [sum_congr rfl hterm, sum_const, card_range, smul_eq_mul]

/-- Exact second moment of `betaConv` iteration: `∑_D D² (f * β_w)(D) = (w+1) ∑ D² f(D) + (∑_j (w-2j)²) ∑ f(D)`. -/
private theorem sq_sum_betaConv_le {f : ℤ → ℕ} {B : ℕ}
    (hsupp : ∀ D : ℤ, B < |D| → f D = 0) (hsym : ∀ D, f (-D) = f D) (w : ℕ) :
    ∑ D ∈ Icc (-(B + w : ℤ)) (B + w : ℤ), (D : ℝ) ^ 2 * (betaConv w f D : ℝ) ≤
      ((w + 1 : ℕ) : ℝ) * (∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), (D : ℝ) ^ 2 * (f D : ℝ) +
        (w : ℝ) ^ 2 * (∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), (f D : ℝ))) := by
  have hmean0 : ∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), (D : ℝ) * (f D : ℝ) = 0 := by
    have hneg : ∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), (D : ℝ) * (f D : ℝ) =
        ∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), (-(D : ℝ)) * (f D : ℝ) := by
      refine Finset.sum_bij (fun D _ => -D) ?_ ?_ ?_ ?_
      · intro D hD; rw [mem_Icc] at hD ⊢; omega
      · intro D1 _ D2 _ h; omega
      · intro D hD; rw [mem_Icc] at hD; exact ⟨-D, mem_Icc.mpr (by omega), by omega⟩
      · intro D _; rw [hsym D]; simp
    simp only [neg_mul, sum_neg_distrib] at hneg
    linarith
  unfold betaConv
  simp_rw [Nat.cast_sum, mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ j ∈ range (w + 1),
      ∑ D ∈ Icc (-(B + w : ℤ)) (B + w : ℤ), (D : ℝ) ^ 2 * (f (D + w - 2 * (j : ℤ)) : ℝ) ≤
        ∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), (D : ℝ) ^ 2 * (f D : ℝ) +
        (w : ℝ) ^ 2 * ∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), (f D : ℝ) := by
    intro j hj
    have hjw : j ≤ w := Nat.lt_succ_iff.mp (mem_range.mp hj)
    set s : ℤ := (w : ℤ) - 2 * (j : ℤ)
    have hs_le : |(s : ℝ)| ≤ (w : ℝ) := by
      have : |s| ≤ (w : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      exact_mod_cast this
    have hshift : ∑ D ∈ Icc (-(B + w : ℤ)) (B + w : ℤ), (D : ℝ) ^ 2 * (f (D + s) : ℝ) =
        ∑ x ∈ Icc (-(B : ℤ)) (B : ℤ), ((x : ℝ) - (s : ℝ)) ^ 2 * (f x : ℝ) := by
      have h1 : ∑ D ∈ Icc (-(B + w : ℤ)) (B + w : ℤ), (D : ℝ) ^ 2 * (f (D + s) : ℝ) =
          ∑ x ∈ Icc (-(B + w : ℤ) + s) ((B + w : ℤ) + s), ((x : ℝ) - (s : ℝ)) ^ 2 * (f x : ℝ) := by
        refine Finset.sum_bij (fun D _ => D + s) ?_ ?_ ?_ ?_
        · intro D hD; rw [mem_Icc] at hD ⊢; omega
        · intro D1 _ D2 _ h; omega
        · intro x hx; rw [mem_Icc] at hx; exact ⟨x - s, mem_Icc.mpr (by omega), by ring⟩
        · intro D _; push_cast; ring
      rw [h1]
      have hsub : Icc (-(B : ℤ)) (B : ℤ) ⊆ Icc (-(B + w : ℤ) + s) ((B + w : ℤ) + s) := by
        intro x hx; rw [mem_Icc] at hx ⊢; omega
      exact (Finset.sum_subset hsub (fun x _ hx => by
        rw [hsupp x (lt_abs.mpr (by rw [mem_Icc] at hx; push Not at hx; omega))]
        simp)).symm
    have hadd_s : ∀ D : ℤ, D + w - 2 * (j : ℤ) = D + s := fun D => by simp only [s]; ring
    simp_rw [hadd_s]
    rw [hshift]
    have hexp : ∑ x ∈ Icc (-(B : ℤ)) (B : ℤ), ((x : ℝ) - (s : ℝ)) ^ 2 * (f x : ℝ) =
        ∑ x ∈ Icc (-(B : ℤ)) (B : ℤ), (x : ℝ) ^ 2 * (f x : ℝ) -
        2 * (s : ℝ) * (∑ x ∈ Icc (-(B : ℤ)) (B : ℤ), (x : ℝ) * (f x : ℝ)) +
        (s : ℝ) ^ 2 * (∑ x ∈ Icc (-(B : ℤ)) (B : ℤ), (f x : ℝ)) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => by ring
    rw [hexp, hmean0, mul_zero, sub_zero]
    have hs2 : (s : ℝ) ^ 2 ≤ (w : ℝ) ^ 2 := by
      rw [← sq_abs (s : ℝ), ← sq_abs (w : ℝ)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hs_le.trans (le_abs_self _)) 2
    gcongr
  calc ∑ j ∈ range (w + 1), _
      ≤ ∑ _j ∈ range (w + 1),
          (∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), (D : ℝ) ^ 2 * (f D : ℝ) +
            (w : ℝ) ^ 2 * ∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), (f D : ℝ)) := sum_le_sum hterm
    _ = ((w + 1 : ℕ) : ℝ) * _ := by simp [← mul_sum]; ring

/-- Fourier transform of `betaConv w f`:
`∑_D (f * β_w)(D) e(θ D) = (∑_{j ≤ w} e(θ (2j - w))) * ∑_D f(D) e(θ D)`. -/
private theorem fourier_betaConv {f : ℤ → ℕ} {B : ℕ}
    (hsupp : ∀ D : ℤ, B < |D| → f D = 0) (w : ℕ) (θ : ℝ) :
    ∑ D ∈ Icc (-(B + w : ℤ)) (B + w : ℤ), (betaConv w f D : ℂ) * ee (θ * (D : ℝ)) =
      (∑ j ∈ range (w + 1), ee (θ * ((2 * (j : ℝ) - (w : ℝ))))) *
        ∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), (f D : ℂ) * ee (θ * (D : ℝ)) := by
  unfold betaConv
  simp_rw [Nat.cast_sum, sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have hjw : j ≤ w := Nat.lt_succ_iff.mp (mem_range.mp hj)
  set s : ℤ := (w : ℤ) - 2 * (j : ℤ)
  have hadd_s : ∀ D : ℤ, D + w - 2 * (j : ℤ) = D + s := fun D => by simp only [s]; ring
  simp_rw [hadd_s]
  rw [mul_sum]
  have h1 : ∑ D ∈ Icc (-(B + w : ℤ)) (B + w : ℤ), (f (D + s) : ℂ) * ee (θ * (D : ℝ)) =
      ∑ x ∈ Icc (-(B + w : ℤ) + s) ((B + w : ℤ) + s),
        ee (θ * (2 * (j : ℝ) - (w : ℝ))) * ((f x : ℂ) * ee (θ * (x : ℝ))) := by
    refine Finset.sum_bij (fun D _ => D + s) ?_ ?_ ?_ ?_
    · intro D hD; rw [mem_Icc] at hD ⊢; omega
    · intro D1 _ D2 _ h; omega
    · intro x hx; rw [mem_Icc] at hx; exact ⟨x - s, mem_Icc.mpr (by omega), by ring⟩
    · intro D _
      rw [← mul_assoc, mul_comm (ee _), mul_assoc, ← ee_add]
      congr 2; simp only [s]; push_cast; ring
  rw [h1]
  have hsub : Icc (-(B : ℤ)) (B : ℤ) ⊆ Icc (-(B + w : ℤ) + s) ((B + w : ℤ) + s) := by
    intro x hx; rw [mem_Icc] at hx ⊢; omega
  exact (Finset.sum_subset hsub (fun x _ hx => by
    rw [hsupp x (lt_abs.mpr (by rw [mem_Icc] at hx; push Not at hx; omega))]
    simp)).symm

/-- Discrete Fourier inversion on `Icc (-B) B` with modulus `N = 2 * B + 1`. -/
private theorem discrete_fourier_eval {f : ℤ → ℕ} {B : ℕ}
    (hsupp : ∀ D : ℤ, B < |D| → f D = 0) {d : ℤ} (hd : |d| ≤ B) :
    let N := 2 * B + 1
    ((f d : ℕ) : ℝ) ≤
      (1 / (N : ℝ)) * ∑ r ∈ range N,
        ‖∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), (f D : ℂ) * ee (((r : ℝ) / (N : ℝ)) * (D : ℝ))‖ := by
  intro N
  have hN_pos : 0 < N := by omega
  have hN_posR : (0 : ℝ) < N := by exact_mod_cast hN_pos
  have horth : ∀ D ∈ Icc (-(B : ℤ)) (B : ℤ),
      ∑ r ∈ range N, ee (((r : ℝ) / (N : ℝ)) * ((D : ℝ) - (d : ℝ))) =
        if D = d then (N : ℂ) else 0 := by
    intro D hD
    rw [mem_Icc] at hD
    by_cases hDd : D = d
    · subst hDd; simp [ee]
    · simp only [hDd, ↓reduceIte]
      set ω : ℂ := ee (((D : ℝ) - (d : ℝ)) / (N : ℝ))
      have hgeom : ∑ r ∈ range N, ee (((r : ℝ) / (N : ℝ)) * ((D : ℝ) - (d : ℝ))) =
          ∑ r ∈ range N, ω ^ r := by
        refine sum_congr rfl fun r _ => ?_
        simp only [ω, ee_pow_nat]; congr 1; ring
      rw [hgeom]
      have hω_ne : ω ≠ 1 := by
        intro h1
        have harg : ∃ k : ℤ, ((D : ℝ) - (d : ℝ)) / (N : ℝ) = (k : ℝ) := by
          unfold ω ee at h1
          rw [Complex.exp_eq_one_iff] at h1
          rcases h1 with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          have : (((((D : ℝ) - (d : ℝ)) / (N : ℝ)) : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
            apply mul_left_cancel₀ hpi
            push_cast at hk ⊢; linear_combination hk
          exact Complex.ofReal_injective this
        rcases harg with ⟨k, hk⟩
        have hmul : (D : ℝ) - (d : ℝ) = (k : ℝ) * (N : ℝ) := by
          field_simp [ne_of_gt hN_posR] at hk; linarith
        have hint : D - d = k * (N : ℤ) := by exact_mod_cast hmul
        have hlt : |D - d| < (N : ℤ) := by
          have : |d| ≤ (B : ℤ) := hd
          have : |D| ≤ (B : ℤ) := abs_le.mpr hD
          have := abs_sub D d
          omega
        have hk0 : k = 0 := by
          by_contra hk_ne
          have h1 : 1 ≤ |k| := le_abs.mpr (by omega)
          have h2 : (N : ℤ) ≤ |k * (N : ℤ)| := by
            rw [abs_mul, abs_of_pos (by exact_mod_cast hN_pos : (0 : ℤ) < N)]
            nlinarith
          rw [← hint] at h2; omega
        rw [hk0, zero_mul] at hint; exact hDd (by omega)
      have hωN : ω ^ N = 1 := by
        simp only [ω, ee_pow_nat]
        have : (N : ℝ) * (((D : ℝ) - (d : ℝ)) / (N : ℝ)) = ((D - d : ℤ) : ℝ) := by
          push_cast; field_simp [ne_of_gt hN_posR]
        rw [this, ee_int]
      have hsum := mul_geom_sum ω N
      rw [hωN, sub_self] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left (sub_ne_zero.mpr hω_ne)
  have hinv : ((f d : ℕ) : ℂ) =
      (1 / (N : ℂ)) * ∑ r ∈ range N,
        ee (-(((r : ℝ) / (N : ℝ)) * (d : ℝ))) *
          ∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), (f D : ℂ) * ee (((r : ℝ) / (N : ℝ)) * (D : ℝ)) := by
    have hswap : ∑ r ∈ range N,
        ee (-(((r : ℝ) / (N : ℝ)) * (d : ℝ))) *
          ∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), (f D : ℂ) * ee (((r : ℝ) / (N : ℝ)) * (D : ℝ)) =
        ∑ D ∈ Icc (-(B : ℤ)) (B : ℤ),
          (f D : ℂ) * ∑ r ∈ range N, ee (((r : ℝ) / (N : ℝ)) * ((D : ℝ) - (d : ℝ))) := by
      simp_rw [mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun D _ => ?_
      refine sum_congr rfl fun r _ => ?_
      rw [← mul_assoc, mul_comm (ee _), mul_assoc, ← ee_add]
      congr 2; ring
    rw [hswap]
    have hcollapse : ∑ D ∈ Icc (-(B : ℤ)) (B : ℤ),
        (f D : ℂ) * ∑ r ∈ range N, ee (((r : ℝ) / (N : ℝ)) * ((D : ℝ) - (d : ℝ))) =
        (f d : ℂ) * (N : ℂ) := by
      rw [sum_congr rfl (fun D hD => by rw [horth D hD])]
      simp [mem_Icc, abs_le.mp hd]
    rw [hcollapse]
    have hN_neC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN_pos)
    field_simp [hN_neC]
  have hnorm : ((f d : ℕ) : ℝ) = ‖((f d : ℕ) : ℂ)‖ := by simp
  rw [hnorm, hinv, norm_mul, one_div, norm_inv, Complex.norm_natCast, ← one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖∑ r ∈ range N, ee (-(((r : ℝ) / (N : ℝ)) * (d : ℝ))) *
          ∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), (f D : ℂ) * ee (((r : ℝ) / (N : ℝ)) * (D : ℝ))‖
      ≤ ∑ r ∈ range N, ‖ee (-(((r : ℝ) / (N : ℝ)) * (d : ℝ))) *
          ∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), (f D : ℂ) * ee (((r : ℝ) / (N : ℝ)) * (D : ℝ))‖ :=
        norm_sum_le _ _
    _ = ∑ r ∈ range N, ‖∑ D ∈ Icc (-(B : ℤ)) (B : ℤ),
          (f D : ℂ) * ee (((r : ℝ) / (N : ℝ)) * (D : ℝ))‖ := by
        refine sum_congr rfl fun r _ => by rw [norm_mul, norm_ee, one_mul]

/-- Normalized norm of the single-coordinate factor of `betaConv w` at frequency `θ`:
always `≤ 1`, and equals `‖phi_g g (2 θ)‖` when `w = g - 1`. -/
private theorem norm_beta_factor_le {w : ℕ} (θ : ℝ) :
    ‖∑ j ∈ range (w + 1), ee (θ * (2 * (j : ℝ) - (w : ℝ)))‖ ≤ ((w + 1 : ℕ) : ℝ) := by
  calc ‖∑ j ∈ range (w + 1), ee (θ * (2 * (j : ℝ) - (w : ℝ)))‖
      ≤ ∑ j ∈ range (w + 1), ‖ee (θ * (2 * (j : ℝ) - (w : ℝ)))‖ := norm_sum_le _ _
    _ = ((w + 1 : ℕ) : ℝ) := by simp [norm_ee]

private theorem norm_beta_factor_eq_phi_g {g : ℕ} (hg : 2 ≤ g) (θ : ℝ) :
    ‖∑ j ∈ range g, ee (θ * (2 * (j : ℝ) - ((g - 1 : ℕ) : ℝ)))‖ =
      (g : ℝ) * ‖phi_g g (2 * θ)‖ := by
  have hg_pos : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  unfold phi_g
  rw [norm_mul, one_div, norm_inv, Complex.norm_natCast, ← mul_assoc,
    mul_inv_cancel₀ (ne_of_gt hg_pos), one_mul]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  congr 1
  rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]
  ring

/-- Periodicity of `‖phi_g g θ‖`: `‖phi_g g θ‖ ≤ exp(-4 * (distInt θ)² / g)` for all `θ : ℝ`. -/
private theorem norm_phi_g_distInt {g : ℕ} (hg : 2 ≤ g) (θ : ℝ) :
    ‖phi_g g θ‖ ≤ Real.exp (-4 * (distInt θ) ^ 2 / (g : ℝ)) := by
  set r := θ - round θ
  have hr : |r| ≤ 1 / 2 := abs_sub_round θ
  have hshift : ‖phi_g g θ‖ = ‖phi_g g r‖ := by
    unfold phi_g
    have hfac : ∀ k : ℕ, ee (θ * ((k : ℝ) - ((g : ℝ) - 1) / 2)) =
        ee (-(((round θ : ℤ) : ℝ) * (((g : ℝ) - 1) / 2))) *
          ee (r * ((k : ℝ) - ((g : ℝ) - 1) / 2)) := by
      intro k
      have harg : θ * ((k : ℝ) - ((g : ℝ) - 1) / 2) =
          (((round θ : ℤ) * (k : ℤ) : ℤ) : ℝ) +
          (-(((round θ : ℤ) : ℝ) * (((g : ℝ) - 1) / 2)) + r * ((k : ℝ) - ((g : ℝ) - 1) / 2)) := by
        simp only [r]; push_cast; ring
      rw [harg, ee_add, ee_int, one_mul, ee_add]
    rw [sum_congr rfl (fun k _ => hfac k), ← mul_sum, ← mul_assoc,
      mul_comm (1 / (g : ℂ)), mul_assoc, norm_mul, norm_ee, one_mul]
  rw [hshift]
  have hbound := phi_g_bound hg hr
  have hr2 : r ^ 2 = (distInt θ) ^ 2 := by simp only [distInt, r, sq_abs]
  rwa [hr2] at hbound

set_option maxHeartbeats 400000 in
/-- For any list `ws` of `≤ L` weights `≤ g - 1` containing at least `m` entries equal to `g - 1`,
and any `d : ℤ` with `|d| < 2 * g` and `(d - (ws.sum : ℤ)) % 2 = 0`, if `L` is sufficiently large
so that `4 * g * (4 * L^(-1/4) + 4 / (2 * g * L + 1) + exp(-2 * √L / g)) ≤ 1/4` and
`m ≥ L / 2`, then `(ws.foldr betaConv δ₀) d ≥ (1 / (4 * g * √L)) * ∏ (w + 1)`. -/
theorem peaked_conv_point_lower {g L m : ℕ} (hg : 3 ≤ g) (hL : 16 ≤ L)
    (ws : List ℕ) (hlen : ws.length ≤ L) (hw : ∀ w ∈ ws, w ≤ g - 1)
    (hlocked : m ≤ (ws.filter (· == g - 1)).length) (hm : L / 2 ≤ m)
    {d : ℤ} (hd : |d| ≤ 2 * (g - 1)) (hpar : (d - (ws.sum : ℤ)) % 2 = 0)
    (hanti : (4 * (g : ℝ) + 1) * (3 * (L : ℝ) ^ (-(1 / 4 : ℝ)) + 3 / ((2 * (g * L) + 1 : ℕ) : ℝ) +
      Real.exp (-4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ) * (m : ℝ))) ≤ 1 / 4) :
    let F := ws.foldr betaConv (fun D => if D = 0 then 1 else 0)
    let tot : ℕ := (ws.map (fun w : ℕ => w + 1)).prod
    (1 / (4 * (g : ℝ) * Real.sqrt L)) * (tot : ℝ) ≤ (F d : ℝ) := by
  intro F tot
  have hg_pos : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hpeak : Peaked F := peaked_betaConv_list ws
  -- Induction properties of `ws.foldr betaConv δ₀`: support, total sum, variance, Fourier norm
  have hprops : ∀ (l : List ℕ), (∀ w ∈ l, w ≤ g - 1) →
      let fl := l.foldr betaConv (fun D => if D = 0 then 1 else 0)
      let Bl := l.sum
      let totl : ℕ := (l.map (fun w : ℕ => w + 1)).prod
      (∀ D : ℤ, Bl < |D| → fl D = 0) ∧
      (∑ D ∈ Icc (-(Bl : ℤ)) (Bl : ℤ), fl D = totl) ∧
      (∑ D ∈ Icc (-(Bl : ℤ)) (Bl : ℤ), (D : ℝ) ^ 2 * (fl D : ℝ) ≤
        ((l.length : ℝ) * ((g : ℝ) - 1) ^ 2) * (totl : ℝ)) ∧
      (∀ θ : ℝ, ‖∑ D ∈ Icc (-(Bl : ℤ)) (Bl : ℤ), (fl D : ℂ) * ee (θ * (D : ℝ))‖ ≤
        (totl : ℝ) * ‖phi_g g (2 * θ)‖ ^ (l.filter (· == g - 1)).length) := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro D hD; simp at hD ⊢; omega
      · simp
      · simp
      · intro θ; simp [ee]
    | cons w l ih =>
      intro hwl
      have hw1 : w ≤ g - 1 := hwl w (by simp)
      obtain ⟨hsupp, htot, hvar, hfour⟩ := ih (fun x hx => hwl x (by simp [hx]))
      have hB : (w :: l).sum = l.sum + w := by simp [add_comm]
      have htot_eq : ((w :: l).map (fun x : ℕ => x + 1)).prod = (w + 1) * (l.map (fun x : ℕ => x + 1)).prod := by simp
      obtain ⟨hsupp', hsum'⟩ := sum_betaConv_eq hsupp w
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hB]; exact hsupp'
      · have hcast_B : ((l.sum + w : ℕ) : ℤ) = (l.sum : ℤ) + (w : ℤ) := by push_cast; rfl
        rw [hB, htot_eq, ← htot, hcast_B]; exact hsum'
      · rw [hB, htot_eq]
        have hsym : ∀ D, (l.foldr betaConv (fun D => if D = 0 then 1 else 0)) (-D) =
            (l.foldr betaConv (fun D => if D = 0 then 1 else 0)) D := (peaked_betaConv_list l).1
        have hsq := sq_sum_betaConv_le hsupp hsym w
        have hwR : (w : ℝ) ^ 2 ≤ ((g : ℝ) - 1) ^ 2 := by
          have : (w : ℝ) ≤ (g : ℝ) - 1 := by
            have hcast : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := Nat.cast_sub (by omega)
            rw [← hcast]; exact_mod_cast hw1
          exact pow_le_pow_left₀ (Nat.cast_nonneg w) this 2
        have hsum_cast : ∑ D ∈ Icc (-(l.sum : ℤ)) (l.sum : ℤ),
            ((l.foldr betaConv (fun D => if D = 0 then 1 else 0) D : ℕ) : ℝ) =
            ((l.map (fun x : ℕ => x + 1)).prod : ℝ) := by exact_mod_cast htot
        have hcast_B : ((l.sum + w : ℕ) : ℤ) = (l.sum : ℤ) + (w : ℤ) := by push_cast; rfl
        rw [hcast_B]
        calc ∑ D ∈ Icc (-((l.sum : ℤ) + (w : ℤ))) ((l.sum : ℤ) + (w : ℤ)),
              (D : ℝ) ^ 2 * ((betaConv w (l.foldr betaConv (fun D => if D = 0 then 1 else 0)) D : ℕ) : ℝ)
            ≤ ((w + 1 : ℕ) : ℝ) * (∑ D ∈ Icc (-(l.sum : ℤ)) (l.sum : ℤ),
                (D : ℝ) ^ 2 * ((l.foldr betaConv (fun D => if D = 0 then 1 else 0) D : ℕ) : ℝ) +
                (w : ℝ) ^ 2 * ((l.map (fun x : ℕ => x + 1)).prod : ℝ)) := by
              rwa [hsum_cast] at hsq
          _ ≤ ((w + 1 : ℕ) : ℝ) * (((l.length : ℝ) * ((g : ℝ) - 1) ^ 2) * ((l.map (fun x : ℕ => x + 1)).prod : ℝ) +
                ((g : ℝ) - 1) ^ 2 * ((l.map (fun x : ℕ => x + 1)).prod : ℝ)) := by
              gcongr
          _ = (((w :: l).length : ℝ) * ((g : ℝ) - 1) ^ 2) * (((w + 1) * (l.map (fun x : ℕ => x + 1)).prod : ℕ) : ℝ) := by
              simp only [List.length_cons, Nat.cast_add, Nat.cast_one, Nat.cast_mul]; ring
      · intro θ
        rw [hB, htot_eq]
        have hf := fourier_betaConv hsupp w θ
        have hcast_B : ((l.sum + w : ℕ) : ℤ) = (l.sum : ℤ) + (w : ℤ) := by push_cast; rfl
        simp only [List.foldr_cons]
        rw [hcast_B, hf, norm_mul]
        by_cases hwg : w = g - 1
        · subst hwg
          have hfilt : (((g - 1) :: l).filter (· == g - 1)).length =
              (l.filter (· == g - 1)).length + 1 := by simp
          rw [hfilt, pow_succ', show g - 1 + 1 = g by omega]
          rw [norm_beta_factor_eq_phi_g (by omega : 2 ≤ g) θ]
          have h1 := hfour θ
          rw [Nat.cast_mul]
          calc (g : ℝ) * ‖phi_g g (2 * θ)‖ * ‖∑ D ∈ Icc (-(l.sum : ℤ)) (l.sum : ℤ), _‖
              ≤ (g : ℝ) * ‖phi_g g (2 * θ)‖ *
                  (((l.map (fun x : ℕ => x + 1)).prod : ℝ) * ‖phi_g g (2 * θ)‖ ^ (l.filter (· == g - 1)).length) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (g : ℝ) * ((l.map (fun x : ℕ => x + 1)).prod : ℝ) *
                  (‖phi_g g (2 * θ)‖ * ‖phi_g g (2 * θ)‖ ^ (l.filter (· == g - 1)).length) := by ring
        · have hfilt : ((w :: l).filter (· == g - 1)).length = (l.filter (· == g - 1)).length := by
            simp [hwg]
          rw [hfilt]
          have h1 := norm_beta_factor_le (w := w) θ
          have h2 := hfour θ
          rw [Nat.cast_mul]
          calc ‖∑ j ∈ range (w + 1), _‖ * ‖∑ D ∈ Icc (-(l.sum : ℤ)) (l.sum : ℤ), _‖
              ≤ ((w + 1 : ℕ) : ℝ) * (((l.map (fun x : ℕ => x + 1)).prod : ℝ) *
                  ‖phi_g g (2 * θ)‖ ^ (l.filter (· == g - 1)).length) :=
                mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            _ = ((w + 1 : ℕ) : ℝ) * ((l.map (fun x : ℕ => x + 1)).prod : ℝ) *
                  ‖phi_g g (2 * θ)‖ ^ (l.filter (· == g - 1)).length := by ring
  obtain ⟨hsupp, htot, hvar, hfour⟩ := hprops ws hw
  set B := g * L
  have hws_sum_le : ws.sum ≤ B := by
    have : ws.sum ≤ ws.length * (g - 1) := by
      have := List.sum_le_card_nsmul ws (g - 1) hw
      simpa [smul_eq_mul] using this
    calc ws.sum ≤ ws.length * (g - 1) := this
      _ ≤ L * g := Nat.mul_le_mul hlen (by omega)
      _ = B := mul_comm L g
  have hsuppB : ∀ D : ℤ, B < |D| → F D = 0 := fun D hD => hsupp D (by omega)
  have htotB : ∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), (F D : ℝ) = (tot : ℝ) := by
    have hsub : Icc (-(ws.sum : ℤ)) (ws.sum : ℤ) ⊆ Icc (-(B : ℤ)) (B : ℤ) := by
      intro D hD; rw [mem_Icc] at hD ⊢; omega
    have h1 : ∑ D ∈ Icc (-(ws.sum : ℤ)) (ws.sum : ℤ), F D = ∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), F D :=
      Finset.sum_subset hsub (fun D _ hD =>
        hsupp D (lt_abs.mpr (by rw [mem_Icc] at hD; push Not at hD; omega)))
    have h2 : ∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), F D = tot := h1.symm.trans htot
    exact_mod_cast h2
  -- 1. Chebyshev tail: `∑_{|D| > 2 g √L} F D ≤ (1/4) * tot`
  set R : ℕ := Nat.floor (2 * (g : ℝ) * Real.sqrt L)
  set Tail := (Icc (-(B : ℤ)) (B : ℤ)).filter (fun D => (R : ℤ) < |D|)
  have htail_le : ∑ D ∈ Tail, (F D : ℝ) ≤ (1 / 4 : ℝ) * (tot : ℝ) := by
    have hR_ge : 2 * (g : ℝ) * Real.sqrt L - 1 < (R : ℝ) := by
      have := Nat.lt_floor_add_one (2 * (g : ℝ) * Real.sqrt L)
      linarith
    have hcheb : ∀ D ∈ Tail, (2 * ((g : ℝ) - 1) * Real.sqrt L) ^ 2 * (F D : ℝ) ≤
        (D : ℝ) ^ 2 * (F D : ℝ) := by
      intro D hD
      have hDR : (R : ℤ) + 1 ≤ |D| := (mem_filter.mp hD).2
      have hDR' : 2 * (g : ℝ) * Real.sqrt L ≤ |(D : ℝ)| := by
        have h1 : ((R : ℝ) + 1) ≤ |(D : ℝ)| := by exact_mod_cast hDR
        linarith
      have hge : 2 * ((g : ℝ) - 1) * Real.sqrt L ≤ |(D : ℝ)| := by nlinarith
      have hg1_nn : (0 : ℝ) ≤ (g : ℝ) - 1 := by
        have h3 : (3 : ℝ) ≤ g := by exact_mod_cast hg
        linarith
      have hsq : (2 * ((g : ℝ) - 1) * Real.sqrt L) ^ 2 ≤ (D : ℝ) ^ 2 := by
        rw [← sq_abs (D : ℝ)]
        exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) hg1_nn) (Real.sqrt_nonneg _)) hge 2
      exact mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)
    have hsum_tail : (2 * ((g : ℝ) - 1) * Real.sqrt L) ^ 2 * ∑ D ∈ Tail, (F D : ℝ) ≤
        ((ws.length : ℝ) * ((g : ℝ) - 1) ^ 2) * (tot : ℝ) := by
      rw [mul_sum]
      calc ∑ D ∈ Tail, (2 * ((g : ℝ) - 1) * Real.sqrt L) ^ 2 * (F D : ℝ)
          ≤ ∑ D ∈ Tail, (D : ℝ) ^ 2 * (F D : ℝ) := sum_le_sum hcheb
        _ ≤ ∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), (D : ℝ) ^ 2 * (F D : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
        _ = ∑ D ∈ Icc (-(ws.sum : ℤ)) (ws.sum : ℤ), (D : ℝ) ^ 2 * (F D : ℝ) := by
            have hsub : Icc (-(ws.sum : ℤ)) (ws.sum : ℤ) ⊆ Icc (-(B : ℤ)) (B : ℤ) := by
              intro D hD; rw [mem_Icc] at hD ⊢; omega
            exact (Finset.sum_subset hsub (fun D _ hD => by
              have h0 : F D = 0 := hsupp D (lt_abs.mpr (by rw [mem_Icc] at hD; push Not at hD; omega))
              simp [h0])).symm
        _ ≤ ((ws.length : ℝ) * ((g : ℝ) - 1) ^ 2) * (tot : ℝ) := hvar
    have hcoeff : (2 * ((g : ℝ) - 1) * Real.sqrt L) ^ 2 = 4 * ((g : ℝ) - 1) ^ 2 * (L : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hL_pos)]; ring
    rw [hcoeff] at hsum_tail
    have hg1_pos : (0 : ℝ) < ((g : ℝ) - 1) ^ 2 := by
      have : (3 : ℝ) ≤ g := by exact_mod_cast hg
      have : (2 : ℝ) ≤ (g : ℝ) - 1 := by linarith
      positivity
    have hlenR : (ws.length : ℝ) ≤ (L : ℝ) := by exact_mod_cast hlen
    have hbound : 4 * (((g : ℝ) - 1) ^ 2 * (L : ℝ)) * ∑ D ∈ Tail, (F D : ℝ) ≤
        (((g : ℝ) - 1) ^ 2 * (L : ℝ)) * (tot : ℝ) := by
      have h1 : ((ws.length : ℝ) * ((g : ℝ) - 1) ^ 2) * (tot : ℝ) ≤
          ((L : ℝ) * ((g : ℝ) - 1) ^ 2) * (tot : ℝ) := by gcongr
      linarith [hsum_tail, h1]
    have hpos_fac : 0 < ((g : ℝ) - 1) ^ 2 * (L : ℝ) := mul_pos hg1_pos hL_pos
    nlinarith
  -- 2. Anti-concentration on `|D| < 2 g`: `∑_{|D| < 2 g} F D ≤ (1/4) * tot`
  set Small := (Icc (-(B : ℤ)) (B : ℤ)).filter (fun D => |D| < 2 * (g : ℤ))
  have hpoint_anti : ∀ D0 : ℤ, |D0| ≤ B →
      (F D0 : ℝ) ≤ (3 * (L : ℝ) ^ (-(1 / 4 : ℝ)) + 3 / ((2 * B + 1 : ℕ) : ℝ) +
        Real.exp (-4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ) * (m : ℝ))) * (tot : ℝ) := by
    intro D0 hD0
    have hdf := discrete_fourier_eval hsuppB hD0
    set N := 2 * B + 1
    have hN_posR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    -- Each frequency `r` has Fourier norm `≤ tot * ‖phi_g g (2r/N)‖^m`
    have hfreq : ∀ r ∈ range N,
        ‖∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), (F D : ℂ) * ee (((r : ℝ) / (N : ℝ)) * (D : ℝ))‖ ≤
        (tot : ℝ) * ‖phi_g g (2 * ((r : ℝ) / (N : ℝ)))‖ ^ m := by
      intro r _
      have hsub : Icc (-(ws.sum : ℤ)) (ws.sum : ℤ) ⊆ Icc (-(B : ℤ)) (B : ℤ) := by
        intro D hD; rw [mem_Icc] at hD ⊢; omega
      have heq_sum : ∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), (F D : ℂ) * ee (((r : ℝ) / (N : ℝ)) * (D : ℝ)) =
          ∑ D ∈ Icc (-(ws.sum : ℤ)) (ws.sum : ℤ), (F D : ℂ) * ee (((r : ℝ) / (N : ℝ)) * (D : ℝ)) :=
        (Finset.sum_subset hsub (fun D _ hD => by
          have h0 : F D = 0 := hsupp D (lt_abs.mpr (by rw [mem_Icc] at hD; push Not at hD; omega))
          simp [h0])).symm
      rw [heq_sum]
      have h1 := hfour ((r : ℝ) / (N : ℝ))
      have hphi_le1 : ‖phi_g g (2 * ((r : ℝ) / (N : ℝ)))‖ ≤ 1 := by
        have := norm_phi_g_distInt (by omega : 2 ≤ g) (2 * ((r : ℝ) / (N : ℝ)))
        have hexp1 : Real.exp (-4 * (distInt (2 * ((r : ℝ) / (N : ℝ)))) ^ 2 / (g : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have hnn : 0 ≤ 4 * (distInt (2 * ((r : ℝ) / (N : ℝ)))) ^ 2 / (g : ℝ) := by positivity
            have heq : -4 * (distInt (2 * ((r : ℝ) / (N : ℝ)))) ^ 2 / (g : ℝ) =
                -(4 * (distInt (2 * ((r : ℝ) / (N : ℝ)))) ^ 2 / (g : ℝ)) := by ring
            linarith)
        exact this.trans hexp1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (norm_nonneg _) hphi_le1 hlocked) (Nat.cast_nonneg _))
    -- Split `r ∈ range N` into near-integer (`distInt (2r/N) ≤ L^{-1/4}`) and far
    set δ : ℝ := (L : ℝ) ^ (-(1 / 4 : ℝ))
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hL_pos _
    set Near := (range N).filter (fun r : ℕ => distInt (2 * ((r : ℝ) / (N : ℝ))) ≤ δ)
    set Far := (range N).filter (fun r : ℕ => ¬ distInt (2 * ((r : ℝ) / (N : ℝ))) ≤ δ)
    have hNear_card : (Near.card : ℝ) ≤ 3 * (N : ℝ) * δ + 3 := by
      -- For `r < N`, `0 ≤ 2r/N < 2`, so `round(2r/N) ∈ {0, 1, 2}`
      set S0 := (range N).filter (fun r : ℕ => |2 * (r : ℝ) - 0 * (N : ℝ)| ≤ (N : ℝ) * δ)
      set S1 := (range N).filter (fun r : ℕ => |2 * (r : ℝ) - 1 * (N : ℝ)| ≤ (N : ℝ) * δ)
      set S2 := (range N).filter (fun r : ℕ => |2 * (r : ℝ) - 2 * (N : ℝ)| ≤ (N : ℝ) * δ)
      have hsub : Near ⊆ S0 ∪ (S1 ∪ S2) := by
        intro r hr
        simp only [Near, mem_filter, mem_range] at hr
        have hr0 : (0 : ℝ) ≤ 2 * ((r : ℝ) / (N : ℝ)) := by positivity
        have hr2 : 2 * ((r : ℝ) / (N : ℝ)) < 2 := by
          have : (r : ℝ) < (N : ℝ) := by exact_mod_cast hr.1
          rw [mul_div_assoc', div_lt_iff₀ hN_posR]; linarith
        have hround_bounds : (0 : ℤ) ≤ round (2 * ((r : ℝ) / (N : ℝ))) ∧
            round (2 * ((r : ℝ) / (N : ℝ))) ≤ 2 := by
          have hab := abs_sub_round (2 * ((r : ℝ) / (N : ℝ)))
          rw [abs_le] at hab
          constructor
          · have hlt : (-1 : ℤ) < round (2 * ((r : ℝ) / (N : ℝ))) := by
              exact_mod_cast (show (-1 : ℝ) < (round (2 * ((r : ℝ) / (N : ℝ))) : ℝ) by linarith)
            omega
          · have hlt : round (2 * ((r : ℝ) / (N : ℝ))) < (3 : ℤ) := by
              exact_mod_cast (show (round (2 * ((r : ℝ) / (N : ℝ))) : ℝ) < (3 : ℝ) by linarith)
            omega
        have hmul : |2 * (r : ℝ) - (round (2 * ((r : ℝ) / (N : ℝ))) : ℝ) * (N : ℝ)| ≤ (N : ℝ) * δ := by
          have heq : 2 * (r : ℝ) - (round (2 * ((r : ℝ) / (N : ℝ))) : ℝ) * (N : ℝ) =
              (N : ℝ) * (2 * ((r : ℝ) / (N : ℝ)) - (round (2 * ((r : ℝ) / (N : ℝ))) : ℝ)) := by
            field_simp [ne_of_gt hN_posR]
          rw [heq, abs_mul, abs_of_pos hN_posR]
          exact mul_le_mul_of_nonneg_left hr.2 (le_of_lt hN_posR)
        have hcases : round (2 * ((r : ℝ) / (N : ℝ))) = 0 ∨
            round (2 * ((r : ℝ) / (N : ℝ))) = 1 ∨
            round (2 * ((r : ℝ) / (N : ℝ))) = 2 := by omega
        rcases hcases with h | h | h <;> rw [h] at hmul
        · apply mem_union_left; simp only [S0, mem_filter, mem_range]; exact ⟨hr.1, by simpa using hmul⟩
        · apply mem_union_right; apply mem_union_left; simp only [S1, mem_filter, mem_range]; exact ⟨hr.1, by simpa using hmul⟩
        · apply mem_union_right; apply mem_union_right; simp only [S2, mem_filter, mem_range]; exact ⟨hr.1, by simpa using hmul⟩
      have hSk_card : ∀ k : ℕ, (((range N).filter (fun r : ℕ =>
          |2 * (r : ℝ) - (k : ℝ) * (N : ℝ)| ≤ (N : ℝ) * δ)).card : ℝ) ≤ (N : ℝ) * δ + 1 := by
        intro k
        set Sk := (range N).filter (fun r : ℕ => |2 * (r : ℝ) - (k : ℝ) * (N : ℝ)| ≤ (N : ℝ) * δ)
        by_cases hne : Sk.Nonempty
        · set rmin := Sk.min' hne
          set rmax := Sk.max' hne
          have h1 : |2 * (rmin : ℝ) - (k : ℝ) * (N : ℝ)| ≤ (N : ℝ) * δ :=
            (mem_filter.mp (min'_mem Sk hne)).2
          have h2 : |2 * (rmax : ℝ) - (k : ℝ) * (N : ℝ)| ≤ (N : ℝ) * δ :=
            (mem_filter.mp (max'_mem Sk hne)).2
          have hsub_Icc : Sk ⊆ Icc rmin rmax := fun r hr =>
            mem_Icc.mpr ⟨min'_le Sk r hr, le_max' Sk r hr⟩
          have hcard_le : Sk.card ≤ rmax - rmin + 1 := by
            have hc := card_le_card hsub_Icc; simp only [Nat.card_Icc] at hc; omega
          have hle : rmin ≤ rmax := min'_le Sk rmax (max'_mem Sk hne)
          have hdiff : (rmax : ℝ) - (rmin : ℝ) ≤ (N : ℝ) * δ := by
            have := abs_le.mp h1; have := abs_le.mp h2; linarith
          have hcast : (Sk.card : ℝ) ≤ (rmax : ℝ) - (rmin : ℝ) + 1 := by
            have : (Sk.card : ℝ) ≤ ((rmax - rmin + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
            rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_one] at this; exact this
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; positivity
      have hcu : Near.card ≤ S0.card + S1.card + S2.card := by
        have h1 := card_le_card hsub
        have h2 := card_union_le S0 (S1 ∪ S2)
        have h3 := card_union_le S1 S2
        omega
      have hcuR : (Near.card : ℝ) ≤ (S0.card : ℝ) + (S1.card : ℝ) + (S2.card : ℝ) := by exact_mod_cast hcu
      have c0 := hSk_card 0; have c1 := hSk_card 1; have c2 := hSk_card 2
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at c0 c1 c2
      linarith
    have hFar_term : ∀ r ∈ Far,
        ‖phi_g g (2 * ((r : ℝ) / (N : ℝ)))‖ ^ m ≤
          Real.exp (-4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ) * (m : ℝ)) := by
      intro r hr
      have hgt : δ < distInt (2 * ((r : ℝ) / (N : ℝ))) := not_le.mp (mem_filter.mp hr).2
      have hsq : (L : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (distInt (2 * ((r : ℝ) / (N : ℝ)))) ^ 2 := by
        have h1 : δ ^ 2 ≤ (distInt (2 * ((r : ℝ) / (N : ℝ)))) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt hδ_pos) (le_of_lt hgt) 2
        have h2 : δ ^ 2 = (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
          simp only [δ]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL_pos)]
          norm_num
        linarith
      have hphi := norm_phi_g_distInt (by omega : 2 ≤ g) (2 * ((r : ℝ) / (N : ℝ)))
      have hstep : ‖phi_g g (2 * ((r : ℝ) / (N : ℝ)))‖ ≤
          Real.exp (-4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ)) := by
        refine hphi.trans (Real.exp_le_exp.mpr ?_)
        have h1 : 4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ) ≤
            4 * (distInt (2 * ((r : ℝ) / (N : ℝ)))) ^ 2 / (g : ℝ) := by gcongr
        have he1 : -4 * (distInt (2 * ((r : ℝ) / (N : ℝ)))) ^ 2 / (g : ℝ) =
            -(4 * (distInt (2 * ((r : ℝ) / (N : ℝ)))) ^ 2 / (g : ℝ)) := by ring
        have he2 : -4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ) =
            -(4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ)) := by ring
        linarith
      calc ‖phi_g g (2 * ((r : ℝ) / (N : ℝ)))‖ ^ m
          ≤ (Real.exp (-4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ))) ^ m :=
            pow_le_pow_left₀ (norm_nonneg _) hstep m
        _ = Real.exp (-4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ) * (m : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have hsum_split : ∑ r ∈ range N,
        ‖∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), (F D : ℂ) * ee (((r : ℝ) / (N : ℝ)) * (D : ℝ))‖ ≤
        (tot : ℝ) * ((Near.card : ℝ) + (N : ℝ) * Real.exp (-4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ) * (m : ℝ))) := by
      have h1 : ∑ r ∈ range N,
          ‖∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), (F D : ℂ) * ee (((r : ℝ) / (N : ℝ)) * (D : ℝ))‖ ≤
          ∑ r ∈ range N, (tot : ℝ) * ‖phi_g g (2 * ((r : ℝ) / (N : ℝ)))‖ ^ m := sum_le_sum hfreq
      rw [← mul_sum] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      rw [← sum_filter_add_sum_filter_not (range N) (fun r : ℕ => distInt (2 * ((r : ℝ) / (N : ℝ))) ≤ δ)]
      have hN1 : ∑ r ∈ Near, ‖phi_g g (2 * ((r : ℝ) / (N : ℝ)))‖ ^ m ≤ (Near.card : ℝ) := by
        calc ∑ r ∈ Near, ‖phi_g g (2 * ((r : ℝ) / (N : ℝ)))‖ ^ m
            ≤ ∑ _r ∈ Near, (1 : ℝ) := by
              refine sum_le_sum fun r _ => pow_le_one₀ (norm_nonneg _) ?_
              have := norm_phi_g_distInt (by omega : 2 ≤ g) (2 * ((r : ℝ) / (N : ℝ)))
              exact this.trans (Real.exp_le_one_iff.mpr (by
                have hnn : 0 ≤ 4 * (distInt (2 * ((r : ℝ) / (N : ℝ)))) ^ 2 / (g : ℝ) := by positivity
                have heq : -4 * (distInt (2 * ((r : ℝ) / (N : ℝ)))) ^ 2 / (g : ℝ) =
                    -(4 * (distInt (2 * ((r : ℝ) / (N : ℝ)))) ^ 2 / (g : ℝ)) := by ring
                linarith))
          _ = (Near.card : ℝ) := by simp
      have hF1 : ∑ r ∈ Far, ‖phi_g g (2 * ((r : ℝ) / (N : ℝ)))‖ ^ m ≤
          (N : ℝ) * Real.exp (-4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ) * (m : ℝ)) := by
        calc ∑ r ∈ Far, ‖phi_g g (2 * ((r : ℝ) / (N : ℝ)))‖ ^ m
            ≤ ∑ _r ∈ Far, Real.exp (-4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ) * (m : ℝ)) :=
              sum_le_sum hFar_term
          _ = (Far.card : ℝ) * Real.exp (-4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ) * (m : ℝ)) := by simp
          _ ≤ (N : ℝ) * Real.exp (-4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ) * (m : ℝ)) := by
              gcongr
              exact_mod_cast (card_filter_le (range N) _).trans (by simp)
      linarith
    refine hdf.trans ?_
    calc (1 / (N : ℝ)) * ∑ r ∈ range N, _
        ≤ (1 / (N : ℝ)) * ((tot : ℝ) * ((Near.card : ℝ) +
            (N : ℝ) * Real.exp (-4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ) * (m : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsum_split (by positivity)
      _ ≤ (1 / (N : ℝ)) * ((tot : ℝ) * ((3 * (N : ℝ) * δ + 3) +
            (N : ℝ) * Real.exp (-4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ) * (m : ℝ)))) := by
          gcongr
      _ = (3 * δ + 3 / (N : ℝ) +
            Real.exp (-4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ) * (m : ℝ))) * (tot : ℝ) := by
          field_simp [ne_of_gt hN_posR]
  have hsmall_le : ∑ D ∈ Small, (F D : ℝ) ≤ (1 / 4 : ℝ) * (tot : ℝ) := by
    have hSmall_card : (Small.card : ℝ) ≤ 4 * (g : ℝ) + 1 := by
      have hsub : Small ⊆ Icc (-(2 * (g : ℤ))) (2 * (g : ℤ)) := by
        intro D hD; simp only [Small, mem_filter] at hD
        rw [mem_Icc]; have := abs_lt.mp hD.2; omega
      have hc : Small.card ≤ (Icc (-(2 * (g : ℤ))) (2 * (g : ℤ))).card := card_le_card hsub
      have hicc : (Icc (-(2 * (g : ℤ))) (2 * (g : ℤ))).card = 4 * g + 1 := by
        rw [Int.card_Icc]; omega
      rw [hicc] at hc; exact_mod_cast hc
    calc ∑ D ∈ Small, (F D : ℝ)
        ≤ ∑ _D ∈ Small,
            ((3 * (L : ℝ) ^ (-(1 / 4 : ℝ)) + 3 / ((2 * B + 1 : ℕ) : ℝ) +
              Real.exp (-4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ) * (m : ℝ))) * (tot : ℝ)) := by
          refine sum_le_sum fun D hD => hpoint_anti D ?_
          have hmem := (mem_filter.mp hD).1; rw [mem_Icc] at hmem; exact abs_le.mpr hmem
      _ = (Small.card : ℝ) * ((3 * (L : ℝ) ^ (-(1 / 4 : ℝ)) + 3 / ((2 * B + 1 : ℕ) : ℝ) +
            Real.exp (-4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ) * (m : ℝ))) * (tot : ℝ)) := by simp
      _ ≤ (4 * (g : ℝ) + 1) * ((3 * (L : ℝ) ^ (-(1 / 4 : ℝ)) + 3 / ((2 * B + 1 : ℕ) : ℝ) +
            Real.exp (-4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ) * (m : ℝ))) * (tot : ℝ)) := by
          gcongr
      _ ≤ (1 / 4 : ℝ) * (tot : ℝ) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hanti (Nat.cast_nonneg _)
  -- 3. Combine: `Mid = {2 g ≤ |D| ≤ R}` has sum `≥ (1/2) * tot`, and only same-parity `D` are nonzero!
  set Mid := (Icc (-(B : ℤ)) (B : ℤ)).filter
    (fun D => 2 * (g : ℤ) ≤ |D| ∧ |D| ≤ (R : ℤ) ∧ (D - (ws.sum : ℤ)) % 2 = 0)
  have hF_par : ∀ D : ℤ, (D - (ws.sum : ℤ)) % 2 ≠ 0 → F D = 0 := by
    have haux : ∀ (l : List ℕ) (D : ℤ), (D - (l.sum : ℤ)) % 2 ≠ 0 →
        l.foldr betaConv (fun D => if D = 0 then 1 else 0) D = 0 := by
      intro l
      induction l with
      | nil =>
        intro D hD; simp at hD ⊢; omega
      | cons w l ih =>
        intro D hD
        simp only [List.foldr_cons, betaConv]
        refine Finset.sum_eq_zero fun j _ => ih _ ?_
        simp only [List.sum_cons, Nat.cast_add] at hD; omega
    exact haux ws
  have hmid_ge : (1 / 2 : ℝ) * (tot : ℝ) ≤ ∑ D ∈ Mid, (F D : ℝ) := by
    have hcov : ∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), (F D : ℝ) ≤
        (∑ D ∈ Tail, (F D : ℝ)) + (∑ D ∈ Small, (F D : ℝ)) + (∑ D ∈ Mid, (F D : ℝ)) := by
      have hsub : (Icc (-(B : ℤ)) (B : ℤ)).filter (fun D => (D - (ws.sum : ℤ)) % 2 = 0) ⊆
          Tail ∪ (Small ∪ Mid) := by
        intro D hD
        simp only [mem_filter] at hD
        by_cases h1 : (R : ℤ) < |D|
        · exact mem_union_left _ (mem_filter.mpr ⟨hD.1, h1⟩)
        · by_cases h2 : |D| < 2 * (g : ℤ)
          · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hD.1, h2⟩))
          · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hD.1, by omega, by omega, hD.2⟩))
      have heq_par : ∑ D ∈ Icc (-(B : ℤ)) (B : ℤ), (F D : ℝ) =
          ∑ D ∈ (Icc (-(B : ℤ)) (B : ℤ)).filter (fun D => (D - (ws.sum : ℤ)) % 2 = 0), (F D : ℝ) := by
        refine (Finset.sum_subset (filter_subset _ _) fun D hD hnot => ?_).symm
        simp only [mem_filter] at hnot
        have hne : (D - (ws.sum : ℤ)) % 2 ≠ 0 := fun h => hnot ⟨hD, h⟩
        simp [hF_par D hne]
      rw [heq_par]
      have hsu : ∀ (s t : Finset ℤ), ∑ D ∈ s ∪ t, (F D : ℝ) ≤
          (∑ D ∈ s, (F D : ℝ)) + ∑ D ∈ t, (F D : ℝ) := fun s t => by
        have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fun D => (F D : ℝ))
        have hnn : 0 ≤ ∑ D ∈ s ∩ t, (F D : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        linarith
      have h1 : ∑ D ∈ (Icc (-(B : ℤ)) (B : ℤ)).filter (fun D => (D - (ws.sum : ℤ)) % 2 = 0), (F D : ℝ) ≤
          ∑ D ∈ Tail ∪ (Small ∪ Mid), (F D : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
      have h2 := hsu Tail (Small ∪ Mid)
      have h3 := hsu Small Mid
      linarith
    linarith
  -- Every `D ∈ Mid` has `|d| ≤ 2(g-1) < 2g ≤ |D|` and same parity, so `F D ≤ F d` by peakedness!
  have hmid_le : ∑ D ∈ Mid, (F D : ℝ) ≤ (Mid.card : ℝ) * (F d : ℝ) := by
    calc ∑ D ∈ Mid, (F D : ℝ)
        ≤ ∑ _D ∈ Mid, (F d : ℝ) := by
          refine sum_le_sum fun D hD => ?_
          simp only [Mid, mem_filter] at hD
          exact_mod_cast hpeak.le_of_abs (by omega : |d| ≤ |D|) (by omega : (D - d) % 2 = 0)
      _ = (Mid.card : ℝ) * (F d : ℝ) := by simp
  -- Card of `Mid`: at most `R` integers of fixed parity in `[-R, R] \ (-2g, 2g)`
  have hMid_card : (Mid.card : ℝ) ≤ 2 * (g : ℝ) * Real.sqrt L := by
    -- Actually `Mid` excludes `|D| < 2 g`, so if `R = 0` then `Mid = ∅`, else `R ≥ 2 g ≥ 6`
    -- Wait: `(R + 1)` vs `R`: note `k ∈ Icc (2 * g) R` has length `R - 2g + 1`, so `≤ R - 2g + 2 ≤ R`!
    have hsub2 : Mid ⊆ (Icc (2 * (g : ℤ)) (R : ℤ)).biUnion (fun k =>
        if (k - (ws.sum : ℤ)) % 2 = 0 then ({k, -k} : Finset ℤ) else ∅) := by
      intro D hD
      simp only [Mid, mem_filter] at hD
      simp only [mem_biUnion, mem_Icc]
      refine ⟨|D|, ⟨hD.2.1, hD.2.2.1⟩, ?_⟩
      have hpar_abs : (|D| - (ws.sum : ℤ)) % 2 = 0 := by
        rcases abs_choice D with h | h <;> rw [h] <;> omega
      rw [if_pos hpar_abs]
      simp only [mem_insert, mem_singleton]
      rcases abs_choice D with h | h <;> omega
    have hcard_le2 : Mid.card ≤
        ((Icc (2 * (g : ℤ)) (R : ℤ)).filter (fun k => (k - (ws.sum : ℤ)) % 2 = 0)).card * 2 := by
      calc Mid.card
          ≤ ((Icc (2 * (g : ℤ)) (R : ℤ)).biUnion (fun k =>
              if (k - (ws.sum : ℤ)) % 2 = 0 then ({k, -k} : Finset ℤ) else ∅)).card :=
            card_le_card hsub2
        _ ≤ ∑ k ∈ Icc (2 * (g : ℤ)) (R : ℤ),
              (if (k - (ws.sum : ℤ)) % 2 = 0 then ({k, -k} : Finset ℤ) else ∅).card :=
            card_biUnion_le
        _ ≤ ∑ k ∈ Icc (2 * (g : ℤ)) (R : ℤ), (if (k - (ws.sum : ℤ)) % 2 = 0 then 2 else 0) := by
            refine sum_le_sum fun k _ => ?_
            split_ifs
            · exact (card_insert_le _ _).trans (by simp)
            · simp
        _ = ((Icc (2 * (g : ℤ)) (R : ℤ)).filter (fun k => (k - (ws.sum : ℤ)) % 2 = 0)).card * 2 := by
            rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
    have hle_R : Mid.card ≤ R := by
      by_cases hRg : R < 2 * g
      · have hempty : Icc (2 * (g : ℤ)) (R : ℤ) = ∅ := by
          ext k; simp [mem_Icc]; omega
        rw [hempty, filter_empty, card_empty, zero_mul] at hcard_le2; omega
      · have hinj : Set.InjOn (fun k : ℤ => ((k - 2 * (g : ℤ)) / 2).toNat)
            (((Icc (2 * (g : ℤ)) (R : ℤ)).filter (fun k => (k - (ws.sum : ℤ)) % 2 = 0)) : Set ℤ) := by
          intro k1 hk1 k2 hk2 heq
          dsimp only at heq
          simp only [Finset.mem_coe, mem_filter, mem_Icc] at hk1 hk2
          have : (k1 - 2 * (g : ℤ)) / 2 = (k2 - 2 * (g : ℤ)) / 2 := by omega
          omega
        have hmaps : Set.MapsTo (fun k : ℤ => ((k - 2 * (g : ℤ)) / 2).toNat)
            (((Icc (2 * (g : ℤ)) (R : ℤ)).filter (fun k => (k - (ws.sum : ℤ)) % 2 = 0)) : Set ℤ)
            (range ((R - 2 * g + 2) / 2) : Set ℕ) := by
          intro k hk
          simp only [Finset.mem_coe, mem_filter, mem_Icc, mem_range] at hk ⊢
          omega
        have hc := Finset.card_le_card_of_injOn
          (fun k : ℤ => ((k - 2 * (g : ℤ)) / 2).toNat) hmaps hinj
        rw [card_range] at hc; omega
    have hR_le : (R : ℝ) ≤ 2 * (g : ℝ) * Real.sqrt L := Nat.floor_le (by positivity)
    exact (by exact_mod_cast hle_R : (Mid.card : ℝ) ≤ (R : ℝ)).trans hR_le
  have hfinal : (1 / 2 : ℝ) * (tot : ℝ) ≤ (2 * (g : ℝ) * Real.sqrt L) * (F d : ℝ) :=
    hmid_ge.trans (hmid_le.trans (mul_le_mul_of_nonneg_right hMid_card (Nat.cast_nonneg _)))
  have hdenom : 0 < 4 * (g : ℝ) * Real.sqrt L := by positivity
  rw [one_div, inv_mul_le_iff₀ hdenom]
  linarith

/-! ## 7. Fiber decomposition and Target 1 (Part B): Full `lem:bgr-Zpoly` -/

/-- For fixed `u₀ < g` and carry sequence `ε : ℕ → Fin 2` on `[1, L-1)` (with `ε 0 = c₁`),
the fiber of `v ∈ range (g^{L-2})` realizing carry sequence `ε` has `D₁(v) = ∑ (2 v_k - t_k)`
distributed identically to `ws.foldr betaConv δ₀`, where `w_k = min(t_k, 2g - 2 - t_k)`. -/
private def fiberCount (g n a : ℕ) (c0 : Fin 2) :
    ∀ (len : ℕ), (ℕ → Fin 2) → ℤ → ℕ
  | 0, _, D => if D = 0 then 1 else 0
  | len + 1, ε, D =>
      let nj := digit g n a
      let c1 := ε 1
      let t : ℤ := (nj : ℤ) - (c0.val : ℤ) + (g : ℤ) * (c1.val : ℤ)
      ∑ u0 ∈ (range g).filter (fun u0 => stepBorrow nj u0 c0 = c1),
        fiberCount g n (a + 1) c1 len (fun k => ε (k + 1)) (D - (2 * (u0 : ℤ) - t))

private theorem fiberCount_eq_betaConv {g n : ℕ} (hg : 2 ≤ g) :
    ∀ (len a : ℕ) (c0 : Fin 2) (ε : ℕ → Fin 2),
      ε 0 = c0 →
      (∀ k < len, let nj := digit g n (a + k)
                  let t : ℤ := (nj : ℤ) - ((ε k).val : ℤ) + (g : ℤ) * ((ε (k + 1)).val : ℤ)
                  0 ≤ t ∧ t ≤ 2 * (g : ℤ) - 2) →
      ∃ ws : List ℕ,
        ws.length = len ∧
        (∀ w ∈ ws, w ≤ g - 1) ∧
        (∀ k < len, isLockedPos g n (a + k) (ε k) = true →
          ws[k]? = some (g - 1)) ∧
        ((ws.sum : ℤ) - ∑ k ∈ range len,
          ((digit g n (a + k) : ℤ) - ((ε k).val : ℤ) + (g : ℤ) * ((ε (k + 1)).val : ℤ))) % 2 = 0 ∧
        (∀ D : ℤ, fiberCount g n a c0 len ε D =
          ws.foldr betaConv (fun D => if D = 0 then 1 else 0) D) := by
  intro len
  induction len with
  | zero =>
    intro a c0 ε _ _
    exact ⟨[], rfl, by simp, by simp, by simp, fun D => rfl⟩
  | succ m ih =>
    intro a c0 ε hε0 hvalid
    have hv0 := hvalid 0 (by omega)
    simp only [add_zero, hε0] at hv0
    have hv_rest : ∀ k < m,
        let nj := digit g n (a + 1 + k)
        let t : ℤ := (nj : ℤ) - ((ε (k + 1)).val : ℤ) + (g : ℤ) * ((ε (k + 2)).val : ℤ)
        0 ≤ t ∧ t ≤ 2 * (g : ℤ) - 2 := by
      intro k hk
      have := hvalid (k + 1) (by omega)
      rwa [show a + (k + 1) = a + 1 + k by omega] at this
    obtain ⟨ws, hlen, hwb, hlock, hpar, hfib⟩ := ih (a + 1) (ε 1) (fun k => ε (k + 1)) rfl hv_rest
    set nj := digit g n a
    set t : ℤ := (nj : ℤ) - (c0.val : ℤ) + (g : ℤ) * ((ε 1).val : ℤ)
    set w : ℕ := (min t (2 * (g : ℤ) - 2 - t)).toNat
    have hw_eq : (w : ℤ) = min t (2 * (g : ℤ) - 2 - t) :=
      Int.toNat_of_nonneg (le_min hv0.1 (by omega))
    have hw_le : w ≤ g - 1 := by omega
    have hstep_set : (range g).filter (fun u0 => stepBorrow nj u0 c0 = ε 1) =
        Icc ((t - w) / 2).toNat ((t + w) / 2).toNat := by
      have hnj : nj < g := digit_lt (by omega) n a
      have hv0' : 0 ≤ t ∧ t ≤ 2 * (g : ℤ) - 2 := by simpa [t, nj, zero_add] using hv0
      have hε1 : (ε 1).val = 0 ∨ (ε 1).val = 1 := by omega
      have hc0 : c0.val = 0 ∨ c0.val = 1 := by omega
      have hlo_eq : ((t - w) / 2).toNat = if t ≤ (g : ℤ) - 1 then 0 else (t - ((g : ℤ) - 1)).toNat := by
        split_ifs <;> omega
      have hhi_eq : ((t + w) / 2).toNat = if t ≤ (g : ℤ) - 1 then t.toNat else g - 1 := by
        split_ifs <;> omega
      ext u0
      rw [mem_filter, mem_range, mem_Icc, hlo_eq, hhi_eq]
      have hsb : stepBorrow nj u0 c0 = ε 1 ↔ (if nj < u0 + c0.val then (1 : ℕ) else 0) = (ε 1).val := by
        unfold stepBorrow; split_ifs <;> simp [Fin.ext_iff]
      rw [hsb]
      have ht_val : t = (nj : ℤ) - (c0.val : ℤ) + (g : ℤ) * ((ε 1).val : ℤ) := rfl
      clear hw_eq hlo_eq hhi_eq
      generalize t = T at hv0' ht_val ⊢
      rcases hε1 with h1 | h1 <;> rcases hc0 with h0 | h0
      · have hT : T = (nj : ℤ) := by simp only [h1, h0, Nat.cast_zero, mul_zero, sub_zero, add_zero] at ht_val; exact ht_val
        rw [hT] at hv0' ⊢; simp only [h1, h0, add_zero, show (nj : ℤ) ≤ (g : ℤ) - 1 by omega, ↓reduceIte, Int.toNat_natCast]
        by_cases hcmp : nj < u0
        · simp [hcmp]; try omega
        · simp [hcmp]; try omega
      · have hT : T = (nj : ℤ) - 1 := by simp only [h1, h0, Nat.cast_zero, Nat.cast_one, mul_zero, add_zero] at ht_val; exact ht_val
        rw [hT] at hv0' ⊢; simp only [h1, h0, show (nj : ℤ) - 1 ≤ (g : ℤ) - 1 by omega, ↓reduceIte]
        by_cases hcmp : nj < u0 + 1
        · simp [hcmp]; omega
        · simp [hcmp]; omega
      · have hT : T = (nj : ℤ) + (g : ℤ) := by simp only [h1, h0, Nat.cast_zero, Nat.cast_one, sub_zero, mul_one] at ht_val; exact ht_val
        rw [hT] at hv0' ⊢; simp only [h1, h0, add_zero, show ¬((nj : ℤ) + (g : ℤ) ≤ (g : ℤ) - 1) by omega, ↓reduceIte]
        by_cases hcmp : nj < u0
        · simp [hcmp]; omega
        · simp [hcmp]; omega
      · have hT : T = (nj : ℤ) - 1 + (g : ℤ) := by simp only [h1, h0, Nat.cast_one, mul_one] at ht_val; exact ht_val
        rw [hT] at hv0' ⊢; simp only [h1, h0]
        by_cases hcmp : nj < u0 + 1
        · simp [hcmp]; split_ifs <;> omega
        · simp [hcmp]; split_ifs <;> omega
    refine ⟨w :: ws, by simp [hlen], ?_, ?_, ?_, ?_⟩
    · intro x hx; simp only [List.mem_cons] at hx
      rcases hx with rfl | hx; exact hw_le; exact hwb x hx
    · intro k hk hlk
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq]
        simp only [add_zero, hε0] at hlk
        unfold isLockedPos at hlk
        have hnj : nj < g := digit_lt (by omega) n a
        have hε1 : (ε 1).val = 0 ∨ (ε 1).val = 1 := by omega
        have hc0 : c0.val = 0 ∨ c0.val = 1 := by omega
        dsimp only [t] at hw_eq hv0
        rcases hε1 with h1 | h1 <;> rcases hc0 with h0 | h0 <;>
          (simp only [h1, h0, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one] at hlk hw_eq hv0 ⊢; simp at hlk; omega)
      | succ k' =>
        simp only [List.getElem?_cons_succ]
        have hlk' : isLockedPos g n (a + 1 + k') (ε (k' + 1)) = true := by
          rwa [show a + 1 + k' = a + (k' + 1) by omega]
        exact hlock k' (by omega) hlk'
    · rw [List.sum_cons, Nat.cast_add, Finset.sum_range_succ']
      simp only [add_zero, zero_add, hε0]
      have hshift_sum : ∑ k ∈ range m,
          ((digit g n (a + (k + 1)) : ℤ) - ((ε (k + 1)).val : ℤ) + (g : ℤ) * ((ε (k + 1 + 1)).val : ℤ)) =
          ∑ k ∈ range m,
          ((digit g n (a + 1 + k) : ℤ) - ((ε (k + 1)).val : ℤ) + (g : ℤ) * ((ε (k + 2)).val : ℤ)) :=
        sum_congr rfl fun k _ => by rw [show a + (k + 1) = a + 1 + k by omega]
      have hpar' : ((ws.sum : ℤ) - ∑ k ∈ range m,
          ((digit g n (a + 1 + k) : ℤ) - ((ε (k + 1)).val : ℤ) + (g : ℤ) * ((ε (k + 2)).val : ℤ))) % 2 = 0 := by
        simpa only [show ∀ k : ℕ, k + 1 + 1 = k + 2 from fun k => by omega] using hpar
      rw [hshift_sum]
      have ht_def : ((digit g n a : ℤ) - (c0.val : ℤ) + (g : ℤ) * ((ε 1).val : ℤ)) = t := rfl
      rw [ht_def]
      have hw_par : ((w : ℤ) - t) % 2 = 0 := by omega
      omega
    · intro D
      simp only [fiberCount, List.foldr_cons, betaConv]
      rw [hstep_set]
      have hlo : 0 ≤ (t - w) / 2 := by omega
      have hhi : ((t + w) / 2).toNat = ((t - w) / 2).toNat + w := by omega
      have hlo_eq : (((t - w) / 2).toNat : ℤ) = (t - w) / 2 := Int.toNat_of_nonneg hlo
      have h2lo : 2 * ((t - w) / 2) = t - w := by omega
      refine Finset.sum_bij (fun u0 _ => u0 - ((t - w) / 2).toNat) ?_ ?_ ?_ ?_
      · intro u0 hu0; rw [mem_Icc] at hu0; rw [mem_range]; omega
      · intro u1 hu1 u2 hu2 h; rw [mem_Icc] at hu1 hu2; omega
      · intro j hj; rw [mem_range] at hj
        exact ⟨j + ((t - w) / 2).toNat, mem_Icc.mpr (by omega), by omega⟩
      · intro u0 hu0
        rw [mem_Icc] at hu0
        rw [hfib]
        refine congrArg (ws.foldr betaConv (fun D => if D = 0 then 1 else 0)) ?_
        have hcast : ((u0 - ((t - w) / 2).toNat : ℕ) : ℤ) = (u0 : ℤ) - (t - w) / 2 := by
          rw [Nat.cast_sub hu0.1, hlo_eq]
        rw [hcast]
        change D - (2 * (u0 : ℤ) - t) = D + (w : ℤ) - 2 * ((u0 : ℤ) - (t - w) / 2)
        linear_combination -h2lo

/-- Relation between `fiberCount` and actual cardinality of `v < g^len` in the fiber. -/
private theorem card_fiber_eq_fiberCount {g n : ℕ} (hg : 2 ≤ g) :
    ∀ (len a : ℕ) (c0 : Fin 2) (ε : ℕ → Fin 2) (D : ℤ),
      ε 0 = c0 →
      ((range (g ^ len)).filter (fun v =>
        (∀ k < len, borrowAt g n v a c0 (k + 1) = ε (k + 1)) ∧
        ∑ k ∈ range len,
          (2 * (digit g v k : ℤ) -
            ((digit g n (a + k) : ℤ) - ((ε k).val : ℤ) + (g : ℤ) * ((ε (k + 1)).val : ℤ))) = D)).card =
      fiberCount g n a c0 len ε D := by
  intro len
  induction len with
  | zero =>
    intro a c0 ε D _
    simp only [pow_zero, range_one, sum_range_zero, fiberCount]
    by_cases hD : D = 0
    · subst hD; simp
    · simp [hD, Ne.symm hD]
  | succ m ih =>
    intro a c0 ε D hε0
    simp only [fiberCount]
    set S_u0 := (range g).filter (fun u0 => stepBorrow (digit g n a) u0 c0 = ε 1)
    have hpart :
        ((range (g ^ (m + 1))).filter (fun v =>
          (∀ k < m + 1, borrowAt g n v a c0 (k + 1) = ε (k + 1)) ∧
          ∑ k ∈ range (m + 1),
            (2 * (digit g v k : ℤ) -
              ((digit g n (a + k) : ℤ) - ((ε k).val : ℤ) + (g : ℤ) * ((ε (k + 1)).val : ℤ))) = D)).card =
        ∑ u0 ∈ S_u0,
          ((range (g ^ m)).filter (fun v' =>
            (∀ k < m, borrowAt g n v' (a + 1) (ε 1) (k + 1) = ε (k + 2)) ∧
            ∑ k ∈ range m,
              (2 * (digit g v' k : ℤ) -
                ((digit g n (a + 1 + k) : ℤ) - ((ε (k + 1)).val : ℤ) +
                  (g : ℤ) * ((ε (k + 2)).val : ℤ))) =
              D - (2 * (u0 : ℤ) - ((digit g n a : ℤ) - (c0.val : ℤ) + (g : ℤ) * ((ε 1).val : ℤ))))).card := by
      have hcard_sum : ∀ (P : ℕ → Prop) [DecidablePred P],
          ((range (g ^ (m + 1))).filter P).card =
            ∑ u0 ∈ range g, ((range (g ^ m)).filter (fun v' => P (u0 + g * v'))).card := by
        intro P _
        simp_rw [Finset.card_filter]
        exact sum_range_pow_succ (by omega : 1 ≤ g) (fun x => if P x then 1 else 0)
      rw [hcard_sum]
      have hzero : ∀ u0 ∈ range g, u0 ∉ S_u0 →
          ((range (g ^ m)).filter (fun v' =>
            (∀ k < m + 1, borrowAt g n (u0 + g * v') a c0 (k + 1) = ε (k + 1)) ∧
            ∑ k ∈ range (m + 1),
              (2 * (digit g (u0 + g * v') k : ℤ) -
                ((digit g n (a + k) : ℤ) - ((ε k).val : ℤ) + (g : ℤ) * ((ε (k + 1)).val : ℤ))) = D)).card = 0 := by
        intro u0 hu0 hnot
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v' _ ⟨hb, _⟩
        have hb0 := hb 0 (by omega)
        simp only [borrowAt, add_zero, digit, pow_zero, Nat.div_one,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hu0)] at hb0
        exact hnot (mem_filter.mpr ⟨hu0, hb0⟩)
      rw [← Finset.sum_subset (filter_subset _ _) hzero]
      refine sum_congr rfl fun u0 hu0 => ?_
      have hu0_lt : u0 < g := mem_range.mp (mem_filter.mp hu0).1
      have hstep : stepBorrow (digit g n a) u0 c0 = ε 1 := (mem_filter.mp hu0).2
      congr 1; ext v'
      simp only [mem_filter, and_congr_right_iff]
      intro _
      have hbat : ∀ k, borrowAt g n (u0 + g * v') a c0 (k + 1) =
          borrowAt g n v' (a + 1) (ε 1) k := by
        intro k
        induction k with
        | zero =>
          simp only [borrowAt, add_zero]
          rw [show digit g (u0 + g * v') 0 = u0 by simp [digit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu0_lt], hstep]
        | succ j ihj =>
          change stepBorrow (digit g n (a + (j + 1))) (digit g (u0 + g * v') (j + 1))
            (borrowAt g n (u0 + g * v') a c0 (j + 1)) =
            stepBorrow (digit g n (a + 1 + j)) (digit g v' j) (borrowAt g n v' (a + 1) (ε 1) j)
          rw [ihj]
          congr 1
          · congr 1; omega
          · unfold digit
            rw [pow_succ', ← Nat.div_div_eq_div_mul,
              Nat.add_mul_div_left _ _ (by omega : 0 < g), Nat.div_eq_of_lt hu0_lt, zero_add]
      have hdig0 : digit g (u0 + g * v') 0 = u0 := by
        simp [digit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu0_lt]
      have hdigs : ∀ k, digit g (u0 + g * v') (k + 1) = digit g v' k := by
        intro k; unfold digit
        rw [pow_succ', ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (by omega : 0 < g), Nat.div_eq_of_lt hu0_lt, zero_add]
      rw [Finset.sum_range_succ', hdig0, add_zero, hε0]
      simp_rw [hdigs]
      have hshift_s : ∑ k ∈ range m,
          (2 * (digit g v' k : ℤ) -
            ((digit g n (a + (k + 1)) : ℤ) - ((ε (k + 1)).val : ℤ) + (g : ℤ) * ((ε (k + 1 + 1)).val : ℤ))) =
          ∑ k ∈ range m,
          (2 * (digit g v' k : ℤ) -
            ((digit g n (a + 1 + k) : ℤ) - ((ε (k + 1)).val : ℤ) + (g : ℤ) * ((ε (k + 2)).val : ℤ))) :=
        sum_congr rfl fun k _ => by rw [show a + (k + 1) = a + 1 + k by omega]
      rw [hshift_s]
      constructor
      · rintro ⟨hb, hs⟩
        refine ⟨fun k hk => ?_, by linarith⟩
        have := hb (k + 1) (by omega)
        rwa [hbat (k + 1)] at this
      · rintro ⟨hb, hs⟩
        refine ⟨fun k hk => ?_, by linarith⟩
        cases k with
        | zero => rw [hbat 0]; rfl
        | succ j => rw [hbat (j + 1)]; exact hb j (by omega)
    rw [hpart]
    refine sum_congr rfl fun u0 _ => ?_
    exact ih (a + 1) (ε 1) (fun k => ε (k + 1)) _ rfl

/-- Asymptotic threshold lemma: for every `g ≥ 3`, there exists `L₀(g) ≥ 16` such that for all
`L ≥ L₀(g)`, both the Markov bound `(2/3)^(L/4) * 2^(L^{1/4} + 1) ≤ 1/(2g²)` and the
anti-concentration bound hold. -/
private theorem exists_Zpoly_threshold (g : ℕ) (hg : 3 ≤ g) :
    ∃ L0 : ℕ, 16 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L →
      ((2 / 3 : ℝ) ^ (L / 4) * (2 : ℝ) ^ ((Nat.floor ((L : ℝ) ^ (1 / 4 : ℝ))) + 1) ≤
        1 / (2 * (g : ℝ) ^ 2)) ∧
      ((4 * (g : ℝ) + 1) *
        (3 * (L : ℝ) ^ (-(1 / 4 : ℝ)) + 3 / ((2 * (g * L) + 1 : ℕ) : ℝ) +
          Real.exp (-4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ) * ((L / 2 : ℕ) : ℝ))) ≤ 1 / 4) := by
  have hg_pos : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  -- Part 1: `(2/3)^(L/4) * 2^(L^{1/4} + 1) → 0`
  have h1 : Filter.Tendsto
      (fun L : ℕ => (2 / 3 : ℝ) ^ (L / 4) * (2 : ℝ) ^ (Nat.floor ((L : ℝ) ^ (1 / 4 : ℝ)) + 1))
      Filter.atTop (nhds 0) := by
    have hexp_tend : Filter.Tendsto (fun L : ℕ => Real.exp (-(L : ℝ) / 20)) Filter.atTop (nhds 0) := by
      have hlin : Filter.Tendsto (fun L : ℕ => -(L : ℝ) / 20) Filter.atTop Filter.atBot := by
        have h1 : Filter.Tendsto (fun L : ℕ => (L : ℝ)) Filter.atTop Filter.atTop :=
          tendsto_natCast_atTop_atTop
        have h2 : Filter.Tendsto (fun x : ℝ => x / 20) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_div_const (by norm_num) Filter.tendsto_id
        have h3 := Filter.tendsto_neg_atTop_atBot.comp (h2.comp h1)
        exact h3.congr (fun L => by simp [Function.comp_def, neg_div])
      exact Real.tendsto_exp_atBot.comp hlin
    -- For large `L`, `(2/3)^(L/4) * 2^(L^{1/4}+1) ≤ exp(-L/20)`
    -- since `log(3/2)/4 > 0.1 > 1/20` and `L^{1/4} = o(L)`
    have hlog32 : (1 / 10 : ℝ) < Real.log (3 / 2) / 4 := by
      have h1 : (2 / 5 : ℝ) < Real.log (3 / 2) := by
        have h2 : Real.exp (2 / 5 : ℝ) < 3 / 2 := by
          have := Real.exp_bound (x := (2 / 5 : ℝ)) (by norm_num) (n := 4) (by norm_num)
          rw [abs_le] at this
          have hsum : ∑ m ∈ range 4, (2 / 5 : ℝ) ^ m / (m.factorial : ℝ) =
              1 + 2 / 5 + (2 / 5) ^ 2 / 2 + (2 / 5) ^ 3 / 6 := by
            simp [Finset.sum_range_succ, Nat.factorial]
          rw [hsum] at this
          norm_num [Nat.factorial] at this
          linarith
        have h3 := Real.log_lt_log (Real.exp_pos _) h2
        rwa [Real.log_exp] at h3
      linarith
    have hfourth : ∀ᶠ L : ℕ in Filter.atTop,
        ((Nat.floor ((L : ℝ) ^ (1 / 4 : ℝ)) + 1 : ℕ) : ℝ) * Real.log 2 + Real.log (3 / 2) ≤
          (L : ℝ) / 20 := by
      have hdiv : Filter.Tendsto (fun L : ℕ => (L : ℝ) ^ (-(3 / 4 : ℝ))) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
      have hinv : Filter.Tendsto (fun L : ℕ => (1 : ℝ) / (L : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      filter_upwards [Filter.eventually_ge_atTop 1,
        hdiv.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (40 * Real.log 2))),
        hinv.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (40 * (Real.log 2 + Real.log (3 / 2)))))] with L hL1 hd hi
      have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL1
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
      have hfl : (Nat.floor ((L : ℝ) ^ (1 / 4 : ℝ)) : ℝ) ≤ (L : ℝ) ^ (1 / 4 : ℝ) :=
        Nat.floor_le (by positivity)
      have hprod : (L : ℝ) ^ (1 / 4 : ℝ) = (L : ℝ) * (L : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_one_add' (le_of_lt hL_pos) (by norm_num)]; norm_num
      have hterm1 : (L : ℝ) ^ (1 / 4 : ℝ) * Real.log 2 ≤ (L : ℝ) / 40 := by
        rw [hprod]
        have : (L : ℝ) ^ (-(3 / 4 : ℝ)) * Real.log 2 < 1 / 40 := by
          have := mul_lt_mul_of_pos_right hd hlog2_pos
          have hsimp : 1 / (40 * Real.log 2) * Real.log 2 = 1 / 40 := by
            field_simp [ne_of_gt hlog2_pos]
          linarith
        nlinarith
      have hterm2 : Real.log 2 + Real.log (3 / 2) ≤ (L : ℝ) / 40 := by
        have := mul_lt_mul_of_pos_right hi (add_pos hlog2_pos hlog32_pos)
        have hsimp : 1 / (40 * (Real.log 2 + Real.log (3 / 2))) * (Real.log 2 + Real.log (3 / 2)) = 1 / 40 := by
          field_simp [ne_of_gt (add_pos hlog2_pos hlog32_pos)]
        have : (1 / (L : ℝ)) * (Real.log 2 + Real.log (3 / 2)) < 1 / 40 := by linarith
        rw [one_div, inv_mul_lt_iff₀ hL_pos] at this; linarith
      push_cast
      nlinarith
    refine squeeze_zero' (Filter.Eventually.of_forall fun L => by positivity) ?_ hexp_tend
    filter_upwards [hfourth] with L hL4
    have hLdiv : (L : ℝ) / 4 - 1 ≤ ((L / 4 : ℕ) : ℝ) := by
      have : L < 4 * (L / 4) + 4 := by omega
      have hcast : (L : ℝ) < 4 * ((L / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast this
      linarith
    have hlog_le : Real.log ((2 / 3 : ℝ) ^ (L / 4) *
        (2 : ℝ) ^ (Nat.floor ((L : ℝ) ^ (1 / 4 : ℝ)) + 1)) ≤ -(L : ℝ) / 20 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      have hlog23 : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      rw [hlog23]
      have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
      nlinarith
    calc (2 / 3 : ℝ) ^ (L / 4) * (2 : ℝ) ^ (Nat.floor ((L : ℝ) ^ (1 / 4 : ℝ)) + 1)
        = Real.exp (Real.log ((2 / 3 : ℝ) ^ (L / 4) *
            (2 : ℝ) ^ (Nat.floor ((L : ℝ) ^ (1 / 4 : ℝ)) + 1))) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (-(L : ℝ) / 20) := Real.exp_le_exp.mpr hlog_le
  -- Part 2: anti-concentration sum → 0
  have h2 : Filter.Tendsto (fun L : ℕ =>
      (4 * (g : ℝ) + 1) * (3 * (L : ℝ) ^ (-(1 / 4 : ℝ)) + 3 / ((2 * (g * L) + 1 : ℕ) : ℝ) +
        Real.exp (-4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ) * ((L / 2 : ℕ) : ℝ))))
      Filter.atTop (nhds 0) := by
    have ht1 : Filter.Tendsto (fun L : ℕ => 3 * (L : ℝ) ^ (-(1 / 4 : ℝ))) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).const_mul 3
    have ht2 : Filter.Tendsto (fun L : ℕ => 3 / ((2 * (g * L) + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have h3inv : Filter.Tendsto (fun L : ℕ => (3 : ℝ) / (L : ℝ)) Filter.atTop (nhds 0) := by
        have h0 : Filter.Tendsto (fun L : ℕ => (3 : ℝ) * (1 / (L : ℝ))) Filter.atTop (nhds 0) := by
          simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3 : ℝ)
        exact h0.congr (fun L => by ring)
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ h3inv
      filter_upwards [Filter.eventually_ge_atTop 1] with L hL1
      have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL1
      have hle : (L : ℝ) ≤ ((2 * (g * L) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show L ≤ 2 * (g * L) + 1 by nlinarith)
      exact div_le_div_of_nonneg_left (by norm_num) hL_pos hle
    have ht3 : Filter.Tendsto (fun L : ℕ =>
        Real.exp (-4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ) * ((L / 2 : ℕ) : ℝ)))
        Filter.atTop (nhds 0) := by
      have hexp : Filter.Tendsto (fun L : ℕ => Real.exp (-(L : ℝ) ^ (1 / 2 : ℝ) / (g : ℝ)))
          Filter.atTop (nhds 0) := by
        have hsqrt : Filter.Tendsto (fun L : ℕ => (L : ℝ) ^ (1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
          (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
        have hdiv : Filter.Tendsto (fun L : ℕ => (L : ℝ) ^ (1 / 2 : ℝ) / (g : ℝ)) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_div_const hg_pos hsqrt
        have hneg : Filter.Tendsto (fun L : ℕ => -(L : ℝ) ^ (1 / 2 : ℝ) / (g : ℝ)) Filter.atTop Filter.atBot :=
          (Filter.tendsto_neg_atTop_atBot.comp hdiv).congr (fun L => by simp [Function.comp_def, neg_div])
        exact Real.tendsto_exp_atBot.comp hneg
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ hexp
      filter_upwards [Filter.eventually_ge_atTop 4] with L hL4
      apply Real.exp_le_exp.mpr
      have hL_pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
      have hhalf : (L : ℝ) / 4 ≤ ((L / 2 : ℕ) : ℝ) := by
        have : L ≤ 4 * (L / 2) := by omega
        have hcast : (L : ℝ) ≤ 4 * ((L / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hrpow : (L : ℝ) ^ (-(1 / 2 : ℝ)) * (L : ℝ) = (L : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add_one' (le_of_lt hL_pos) (by norm_num)]; norm_num
      have hstep : (L : ℝ) ^ (1 / 2 : ℝ) / (g : ℝ) ≤
          4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ) * ((L / 2 : ℕ) : ℝ) := by
        have h1 : (L : ℝ) ^ (1 / 2 : ℝ) = 4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) * ((L : ℝ) / 4) := by
          rw [← hrpow]; ring
        rw [h1]
        have h2 : 4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) * ((L : ℝ) / 4) / (g : ℝ) =
            4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ) * ((L : ℝ) / 4) := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_left hhalf (by positivity)
      have he1 : -4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ) * ((L / 2 : ℕ) : ℝ) =
          -(4 * (L : ℝ) ^ (-(1 / 2 : ℝ)) / (g : ℝ) * ((L / 2 : ℕ) : ℝ)) := by ring
      have he2 : -(L : ℝ) ^ (1 / 2 : ℝ) / (g : ℝ) = -((L : ℝ) ^ (1 / 2 : ℝ) / (g : ℝ)) := by ring
      linarith
    simpa using ((ht1.add ht2).add ht3).const_mul (4 * (g : ℝ) + 1)
  have hev1 := h1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * (g : ℝ) ^ 2)))
  have hev2 := h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  rw [Filter.eventually_atTop] at hev1 hev2
  obtain ⟨N1, hN1⟩ := hev1
  obtain ⟨N2, hN2⟩ := hev2
  refine ⟨max 16 (max N1 N2), le_max_left _ _, fun L hL => ?_⟩
  exact ⟨le_of_lt (hN1 L (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL)),
         le_of_lt (hN2 L (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL))⟩

/-- **Lemma `lem:bgr-Zpoly` (Lower bound for `Z_g(n)`).**
Paper: D9 §4.17.1, Lemma \ref{lem:bgr-Zpoly}:
Let `g ≥ 3` and `Z_g(n) = #{1 ≤ u < n : gcd(u, g(g-1)) = 1, s_g(u) = s_g(n - u)}`.
There exists `L₀(g)` such that for every `L ≥ L₀(g)` and every locally admissible
`n ∈ [g^{L-1}, g^L)` with `5 ≤ N_nf(n) ≤ L^{1/4}`,
`Z_g(n) ≥ (φ(g) / (8 g⁵)) * (g^L / √L)`.  100% unconditional. -/
theorem lem_bgr_Zpoly (g : ℕ) (hg : 3 ≤ g) :
    ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → ∀ n : ℕ,
      g ^ (L - 1) ≤ n → n < g ^ L →
      LocAdm g (M1 g) n →
      5 ≤ NnfAll g n L → (NnfAll g n L : ℝ) ≤ (L : ℝ) ^ (1 / 4 : ℝ) →
      ((Nat.totient g : ℝ) / (8 * (g : ℝ) ^ 5)) * ((g : ℝ) ^ L / Real.sqrt L) ≤ (Zg g n : ℝ) := by
  obtain ⟨L0, hL0_16, hL0_spec⟩ := exists_Zpoly_threshold g hg
  refine ⟨L0, fun L hL n hn_lo hn_hi hadm hnf5 hnf_ub => ?_⟩
  have hL16 : 16 ≤ L := le_trans hL0_16 hL
  obtain ⟨hmark_thr, hanti_thr⟩ := hL0_spec L hL
  -- Step 1: Good subset `Gset ⊆ Uset g L` with carry parity `piStar g n` and `≤ L/4` unlocked positions
  set par := piStar g n
  have hpar01 : par = 0 ∨ par = 1 := by
    unfold par piStar; split_ifs <;> omega
  set Good := (Uset g L).filter (fun u =>
    totalCarries g L n u % 2 = par ∧
    unlockedCount g n 1 (L - 2) (stepBorrow (digit g n 0) (u % g) 0) (u / g) ≤ L / 4)
  have hGood_card : (1 / (2 * (g : ℝ) ^ 2)) * ((Uset g L).card : ℝ) ≤ (Good.card : ℝ) := by
    have hpar := carry_parity_card_ge (n := n) hg (by omega) hnf5 hpar01
    have hmark := unlocked_markov_bound (L := L) (n := n) (T := L / 4) hg (by omega)
    have hnf_fl : NnfAll g n L ≤ Nat.floor ((L : ℝ) ^ (1 / 4 : ℝ)) :=
      Nat.le_floor hnf_ub
    have hpow2 : (2 : ℝ) ^ (NnfAll g n L + 1) ≤ (2 : ℝ) ^ (Nat.floor ((L : ℝ) ^ (1 / 4 : ℝ)) + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hbad_le : (((Uset g L).filter (fun u =>
        L / 4 < unlockedCount g n 1 (L - 2) (stepBorrow (digit g n 0) (u % g) 0) (u / g))).card : ℝ) ≤
        (1 / (2 * (g : ℝ) ^ 2)) * ((Uset g L).card : ℝ) := by
      refine hmark.trans ?_
      have h1 : (2 / 3 : ℝ) ^ (L / 4) * (2 : ℝ) ^ (NnfAll g n L + 1) ≤ 1 / (2 * (g : ℝ) ^ 2) :=
        (mul_le_mul_of_nonneg_left hpow2 (by positivity)).trans hmark_thr
      exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    have hsub : (Uset g L).filter (fun u => totalCarries g L n u % 2 = par) ⊆
        Good ∪ (Uset g L).filter (fun u =>
          L / 4 < unlockedCount g n 1 (L - 2) (stepBorrow (digit g n 0) (u % g) 0) (u / g)) := by
      intro u hu
      simp only [Good, mem_union, mem_filter] at hu ⊢
      by_cases hle : unlockedCount g n 1 (L - 2) (stepBorrow (digit g n 0) (u % g) 0) (u / g) ≤ L / 4
      · exact Or.inl ⟨hu.1, hu.2, hle⟩
      · exact Or.inr ⟨hu.1, by omega⟩
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have hcR : (((Uset g L).filter (fun u => totalCarries g L n u % 2 = par)).card : ℝ) ≤
        (Good.card : ℝ) + (((Uset g L).filter (fun u =>
          L / 4 < unlockedCount g n 1 (L - 2) (stepBorrow (digit g n 0) (u % g) 0) (u / g))).card : ℝ) := by
      exact_mod_cast hc
    have hhalf : (1 / (g : ℝ) ^ 2) * ((Uset g L).card : ℝ) =
        2 * ((1 / (2 * (g : ℝ) ^ 2)) * ((Uset g L).card : ℝ)) := by ring
    linarith
  -- Step 2: Partition `Good` by `(u % g, carry tuple on [1, L-1))`
  set tag : ℕ → ℕ × (Fin (L - 1) → Fin 2) := fun u =>
    (u % g, fun i => borrowAt g n (u / g) 1 (stepBorrow (digit g n 0) (u % g) 0) i.val)
  set Tags := Good.image tag
  -- Every `u ∈ Good` with `sg g u = sg g (n - u)` is in `Zg g n`!
  have hGood_in_Zg :
      (Good.filter (fun u => sg g u = sg g (n - u))).card ≤ Zg g n := by
    unfold Zg
    apply card_le_card
    intro u hu
    simp only [Good, mem_filter] at hu
    have hu_Ico : u ∈ Ico 1 n := Uset_subset_Ico (by omega) hn_lo hu.1.1
    rw [mem_Ico] at hu_Ico
    have hu0 : Nat.Coprime (digit g u 0) g := by
      simpa [digit] using (mem_filter.mp hu.1.1).2
    have hcop := (zpoly_parity_selection (by omega : 2 ≤ g) hn_hi hadm
      hu_Ico.1 hu_Ico.2 hu0 hu.2).2.2.2 hu.1.2.1
    exact mem_filter.mpr ⟨mem_Ico.mpr hu_Ico, hcop, hu.2⟩
  -- Step 3: On each fiber `T ∈ Tags`, prove `#{u ∈ fiber : sg g u = sg g (n - u)} ≥ (1/(4g√L)) * |fiber|`
  have hfiber_lb : ∀ τ ∈ Tags,
      (1 / (4 * (g : ℝ) * Real.sqrt L)) * ((Good.filter (fun u => tag u = τ)).card : ℝ) ≤
        ((Good.filter (fun u => tag u = τ ∧ sg g u = sg g (n - u))).card : ℝ) := by
    intro τ hτ
    obtain ⟨u_rep, hu_rep, rfl⟩ := mem_image.mp hτ
    set u0 := u_rep % g
    set c1 := stepBorrow (digit g n 0) u0 0
    set ε : ℕ → Fin 2 := fun k => borrowAt g n (u_rep / g) 1 c1 k
    have hu0_lt : u0 < g := Nat.mod_lt u_rep (by omega)
    have hu0_cop : Nat.Coprime u0 g := (mem_filter.mp (mem_filter.mp hu_rep).1).2
    have hu_rep_lt : u_rep < g ^ (L - 1) := (mem_range.mp (mem_filter.mp (mem_filter.mp hu_rep).1).1)
    have hv_rep_lt : u_rep / g < g ^ (L - 2) := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < g)]
      have hpow : g ^ (L - 1) = g ^ (L - 2) * g := by
        have : L - 1 = (L - 2) + 1 := by omega
        rw [this, pow_succ]
      rwa [← hpow]
    -- Helper: for any `u` with `u % g = u0` and `borrowAt ... = ε`, carries match `ε`
    have hε_valid : ∀ k < L - 2,
        let nj := digit g n (1 + k)
        let t : ℤ := (nj : ℤ) - ((ε k).val : ℤ) + (g : ℤ) * ((ε (k + 1)).val : ℤ)
        0 ≤ t ∧ t ≤ 2 * (g : ℤ) - 2 := by
      intro k _
      have hstep : ε (k + 1) = stepBorrow (digit g n (1 + k)) (digit g (u_rep / g) k) (ε k) := rfl
      have hnj : digit g n (1 + k) < g := digit_lt (by omega) n (1 + k)
      have hvj : digit g (u_rep / g) k < g := digit_lt (by omega) (u_rep / g) k
      have hek : (ε k).val ≤ 1 := by omega
      simp only [hstep, stepBorrow]
      split_ifs <;> simp <;> omega
    obtain ⟨ws, hws_len, hws_le, hws_lock, hws_par, hws_fib⟩ :=
      fiberCount_eq_betaConv (g := g) (n := n) (by omega) (L - 2) 1 c1 ε rfl hε_valid
    -- Locked count on `u_rep` is `≥ L / 2`
    have hlocked_ge : L / 2 ≤ (ws.filter (· == g - 1)).length := by
      have hunl : unlockedCount g n 1 (L - 2) c1 (u_rep / g) ≤ L / 4 :=
        (mem_filter.mp hu_rep).2.2
      have hlock_cnt : (L - 2) - unlockedCount g n 1 (L - 2) c1 (u_rep / g) =
          ((range (L - 2)).filter (fun k => isLockedPos g n (1 + k) (ε k))).card := by
        unfold unlockedCount
        have hpart := Finset.card_filter_add_card_filter_not (s := range (L - 2))
          (p := fun k => isLockedPos g n (1 + k) (ε k) = true)
        have hneg : ((range (L - 2)).filter (fun k => ¬ isLockedPos g n (1 + k) (ε k) = true)) =
            (range (L - 2)).filter (fun k => !isLockedPos g n (1 + k) (borrowAt g n (u_rep / g) 1 c1 k)) := by
          ext k; simp [ε]
        have hpos : ((range (L - 2)).filter (fun k => isLockedPos g n (1 + k) (ε k) = true)) =
            (range (L - 2)).filter (fun k => isLockedPos g n (1 + k) (ε k)) := by
          ext k; simp
        rw [card_range, hneg, hpos] at hpart
        omega
      have hge_half : L / 2 ≤ ((range (L - 2)).filter (fun k => isLockedPos g n (1 + k) (ε k))).card := by
        omega
      -- Map locked indices `k < L - 2` to entries `g - 1` of `ws`
      have hws_filt : ((range (L - 2)).filter (fun k => isLockedPos g n (1 + k) (ε k))).card ≤
          (ws.filter (· == g - 1)).length := by
        have h1 : (ws.filter (· == g - 1)).length =
            ((range (L - 2)).filter (fun k => ws[k]? == some (g - 1))).card := by
          have haux : ∀ (l : List ℕ), (l.filter (· == g - 1)).length =
              ((range l.length).filter (fun k => l[k]? == some (g - 1))).card := by
            intro l
            induction l with
            | nil => simp
            | cons x l ihl =>
              rw [List.filter_cons, List.length_cons]
              have hrange : range (l.length + 1) = insert 0 ((range l.length).image (· + 1)) := by
                ext k; cases k <;> simp
              rw [hrange, filter_insert]
              have h0_not : 0 ∉ ((range l.length).image (· + 1)).filter
                  (fun k => (x :: l)[k]? == some (g - 1)) := by simp
              have himg : (((range l.length).image (· + 1)).filter
                  (fun k => (x :: l)[k]? == some (g - 1))).card =
                  ((range l.length).filter (fun k => l[k]? == some (g - 1))).card := by
                refine Finset.card_bij (fun k _ => k - 1) ?_ ?_ ?_
                · intro k hk; simp only [mem_filter, mem_image, mem_range] at hk ⊢
                  rcases hk.1 with ⟨m, hm, rfl⟩; exact ⟨by omega, by simpa using hk.2⟩
                · intro k1 hk1 k2 hk2 h; simp only [mem_filter, mem_image] at hk1 hk2
                  rcases hk1.1 with ⟨m1, -, rfl⟩; rcases hk2.1 with ⟨m2, -, rfl⟩; omega
                · intro m hm; simp only [mem_filter, mem_range] at hm
                  exact ⟨m + 1, mem_filter.mpr ⟨mem_image.mpr ⟨m, mem_range.mpr hm.1, rfl⟩,
                    by simpa using hm.2⟩, by omega⟩
              by_cases hxg : x = g - 1
              · subst hxg
                simp only [beq_self_eq_true, ↓reduceIte, List.length_cons, List.getElem?_cons_zero]
                rw [card_insert_of_notMem h0_not, himg, ihl]
              · have hbeq : (some x == some (g - 1)) = false := by simp [hxg]
                have hbeq' : (x == g - 1) = false := by simp [hxg]
                simp only [hbeq', Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, hbeq]
                rw [himg, ihl]
          rw [← hws_len]; exact haux ws
        rw [h1]
        apply card_le_card
        intro k hk
        simp only [mem_filter, mem_range] at hk ⊢
        exact ⟨hk.1, by rw [hws_lock k hk.1 hk.2]; simp⟩
      exact hge_half.trans hws_filt
    -- Compute `Δ₀ = (u₀ - v₀) - (n_{L-1} - c_{L-1})` and show `D(u) = 0 ↔ D₁(v) = -Δ₀`
    set v0 := digit g n 0 + g * c1.val - u0
    set d0 : ℤ := -(((u0 : ℤ) - (v0 : ℤ)) - ((digit g n (L - 1) : ℤ) - ((ε (L - 2)).val : ℤ)))
    have hdig_top : 1 ≤ digit g n (L - 1) ∧ digit g n (L - 1) < g := by
      refine ⟨?_, digit_lt (by omega) n (L - 1)⟩
      unfold digit
      have hdiv_ge : 1 ≤ n / g ^ (L - 1) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hn_lo)
      have hdiv_lt : n / g ^ (L - 1) < g := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
        have : g * g ^ (L - 1) = g ^ L := by
          have : L = (L - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ']
        rwa [this])
      rw [Nat.mod_eq_of_lt hdiv_lt]; exact hdiv_ge
    have hv0_lt : v0 < g := by
      have h1 : digit g n 0 < g := digit_lt (by omega) n 0
      simp only [v0, c1, stepBorrow]; split_ifs <;> simp <;> omega
    have hd0_abs : |d0| ≤ 2 * (g - 1) := by
      have h1 : (u0 : ℤ) - (v0 : ℤ) ≤ (g : ℤ) - 1 := by omega
      have h2 : -((g : ℤ) - 1) ≤ (u0 : ℤ) - (v0 : ℤ) := by omega
      have h3 : (0 : ℤ) ≤ (digit g n (L - 1) : ℤ) - ((ε (L - 2)).val : ℤ) := by omega
      have h4 : (digit g n (L - 1) : ℤ) - ((ε (L - 2)).val : ℤ) ≤ (g : ℤ) - 1 := by omega
      rw [abs_le]; constructor <;> omega
    -- Check parity `(d0 - ws.sum) % 2 = 0`!
    have hd0_par : (d0 - (ws.sum : ℤ)) % 2 = 0 := by
      -- Since `u_rep ∈ Good`, `totalCarries g L n u_rep % 2 = π`!
      -- Wait: `sg g n + (g - 1) * totalCarries g L n u_rep` is EVEN!
      have htot_par : (sg g n + (g - 1) * totalCarries g L n u_rep) % 2 = 0 := by
        have htc : totalCarries g L n u_rep % 2 = par := (mem_filter.mp hu_rep).2.1
        obtain ⟨heven_b, hodd3_b, hodd1_b, -⟩ := thm_closed_b g (by omega)
        rcases Nat.mod_two_eq_zero_or_one g with hge | hgo
        · have hpi : par = sg g n % 2 := by unfold par piStar; simp [hge]
          have hg1 : (g - 1) % 2 = 1 := by omega
          rw [Nat.add_mod, Nat.mul_mod, hg1, htc, hpi]; omega
        · have hn2 : n % 2 = 0 := by
            have : g % 4 = 1 ∨ g % 4 = 3 := by omega
            rcases this with hg1 | hg3
            · exact ((hodd1_b hg1).1 n |>.mp hadm).1
            · exact ((hodd3_b hg3).1 n |>.mp hadm).1
          have hsgn2 : sg g n % 2 = 0 := by
            have h2dvd : 2 ∣ g - 1 := by omega
            have hmod2 : sg g n % 2 = n % 2 := Nat.ModEq.of_dvd h2dvd (sg_mod_g_sub_one (by omega) n)
            omega
          have hg1 : (g - 1) % 2 = 0 := by omega
          rw [Nat.add_mod, Nat.mul_mod, hg1, hsgn2]; simp
      -- And `∑_{k < L - 2} t_k + (n_0 + g c_1) + (n_{L-1} - c_{L-1}) = sg g n + (g - 1) * totalCarries g L n u_rep`!
      have htsum_eq :
          (∑ k ∈ range (L - 2),
            ((digit g n (1 + k) : ℤ) - ((ε k).val : ℤ) + (g : ℤ) * ((ε (k + 1)).val : ℤ))) +
          ((digit g n 0 : ℤ) + (g : ℤ) * (c1.val : ℤ)) +
          ((digit g n (L - 1) : ℤ) - ((ε (L - 2)).val : ℤ)) =
          (sg g n : ℤ) + ((g : ℤ) - 1) * (totalCarries g L n u_rep : ℤ) := by
        have hsg_n : (sg g n : ℤ) = (digit g n 0 : ℤ) +
            (∑ k ∈ range (L - 2), (digit g n (1 + k) : ℤ)) + (digit g n (L - 1) : ℤ) := by
          rw [← digSum_eq_sg (by omega) hn_hi]
          have h1 : digSum g L n = digSum g (L - 1) n + dig g n (L - 1) := by
            unfold digSum; conv_lhs => rw [show L = (L - 1) + 1 by omega, sum_range_succ]
          have h2 : digSum g (L - 1) n = dig g n 0 + ∑ k ∈ range (L - 2), dig g n (k + 1) := by
            unfold digSum; conv_lhs => rw [show L - 1 = (L - 2) + 1 by omega, sum_range_succ']
            ring
          rw [h1, h2]
          simp only [dig_eq_digit, Nat.cast_add, Nat.cast_sum]
          have : ∑ k ∈ range (L - 2), (digit g n (k + 1) : ℤ) =
              ∑ k ∈ range (L - 2), (digit g n (1 + k) : ℤ) :=
            sum_congr rfl fun k _ => by rw [add_comm]
          rw [this]
        have hcar_eq : (totalCarries g L n u_rep : ℤ) =
            (c1.val : ℤ) + ∑ k ∈ range (L - 2), ((ε (k + 1)).val : ℤ) := by
          unfold totalCarries
          have hsplit : Ico 1 L = insert 1 (Ico 2 L) := by
            ext j; simp only [mem_Ico, mem_insert]; omega
          rw [hsplit, sum_insert (by simp), Nat.cast_add, Nat.cast_sum]
          congr 1
          · rw [borrowChain_eq_borrowAt]
            simp only [borrowAt, zero_add, c1, u0, digit, pow_zero, Nat.div_one]
          · refine Finset.sum_bij (fun j _ => j - 2) ?_ ?_ ?_ ?_
            · intro j hj; rw [mem_Ico] at hj; rw [mem_range]; omega
            · intro j1 hj1 j2 hj2 h; rw [mem_Ico] at hj1 hj2; omega
            · intro k hk; rw [mem_range] at hk; exact ⟨k + 2, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro j hj
              rw [mem_Ico] at hj
              rw [borrowChain_eq_borrowAt]
              have hj2 : j = (j - 2) + 2 := by omega
              conv_lhs => rw [hj2]
              have hbat : ∀ k, borrowAt g n u_rep 0 0 (k + 2) = ε (k + 1) := by
                intro k
                have hsp : u_rep = u0 + g * (u_rep / g) := (Nat.mod_add_div u_rep g).symm
                conv_lhs => rw [hsp]
                induction k with
                | zero =>
                  simp only [borrowAt, zero_add, ε, c1]
                  congr 1
                  · unfold digit
                    rw [pow_one, Nat.add_mul_div_left _ _ (by omega : 0 < g), Nat.div_eq_of_lt hu0_lt,
                      zero_add, pow_zero, Nat.div_one]
                  · simp only [digit, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
                      Nat.mod_eq_of_lt hu0_lt]
                | succ j' ihj' =>
                  change stepBorrow (digit g n (0 + (j' + 2))) (digit g (u0 + g * (u_rep / g)) (j' + 2))
                    (borrowAt g n (u0 + g * (u_rep / g)) 0 0 (j' + 2)) =
                    stepBorrow (digit g n (1 + (j' + 1))) (digit g (u_rep / g) (j' + 1)) (ε (j' + 1))
                  rw [ihj']
                  congr 1
                  · congr 1; omega
                  · unfold digit
                    rw [pow_succ', ← Nat.div_div_eq_div_mul,
                      Nat.add_mul_div_left _ _ (by omega : 0 < g), Nat.div_eq_of_lt hu0_lt, zero_add]
              rw [hbat (j - 2)]
        have htele : ∑ k ∈ range (L - 2), (((ε (k + 1)).val : ℤ) - ((ε k).val : ℤ)) =
            ((ε (L - 2)).val : ℤ) - (c1.val : ℤ) := by
          have := Finset.sum_range_sub (fun k => ((ε k).val : ℤ)) (L - 2)
          simpa [ε, borrowAt] using this
        have hsum_split : ∑ k ∈ range (L - 2),
            ((digit g n (1 + k) : ℤ) - ((ε k).val : ℤ) + (g : ℤ) * ((ε (k + 1)).val : ℤ)) =
            (∑ k ∈ range (L - 2), (digit g n (1 + k) : ℤ)) +
            ((g : ℤ) - 1) * (∑ k ∈ range (L - 2), ((ε (k + 1)).val : ℤ)) +
            (∑ k ∈ range (L - 2), (((ε (k + 1)).val : ℤ) - ((ε k).val : ℤ))) := by
          rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun k _ => by ring
        rw [hsum_split, htele, hsg_n, hcar_eq]; ring
      have hv0_eq : (u0 : ℤ) + (v0 : ℤ) = (digit g n 0 : ℤ) + (g : ℤ) * (c1.val : ℤ) := by
        have hle : u0 ≤ digit g n 0 + g * c1.val := by
          simp only [c1, stepBorrow]; split_ifs <;> simp <;> omega
        unfold v0; omega
      have htot_parZ : ((sg g n : ℤ) + ((g : ℤ) - 1) * (totalCarries g L n u_rep : ℤ)) % 2 = 0 := by
        have hcast : ((sg g n + (g - 1) * totalCarries g L n u_rep : ℕ) : ℤ) =
            (sg g n : ℤ) + ((g : ℤ) - 1) * (totalCarries g L n u_rep : ℤ) := by
          push_cast [Nat.cast_sub (by omega : 1 ≤ g)]; ring
        rw [← hcast]; exact_mod_cast htot_par
      have hd0_par' : (d0 - ((digit g n 0 : ℤ) + (g : ℤ) * (c1.val : ℤ)) -
          ((digit g n (L - 1) : ℤ) - ((ε (L - 2)).val : ℤ))) % 2 = 0 := by
        simp only [d0]; omega
      omega
    -- Apply `peaked_conv_point_lower`!
    have hpeak_lb := peaked_conv_point_lower hg hL16 ws (by omega) hws_le
      (m := L / 2) hlocked_ge le_rfl hd0_abs hd0_par hanti_thr
    -- Connect `(ws.foldr betaConv δ₀) d0` to `#{u ∈ Good : tag u = tag u_rep ∧ sg g u = sg g (n - u)}`
    -- and `(ws.map (· + 1)).prod` to `#{u ∈ Good : tag u = tag u_rep}`!
    have hfib_size : (Good.filter (fun u => tag u = tag u_rep)).card ≤ (ws.map (fun w : ℕ => w + 1)).prod := by
      -- Every `u` in this fiber has `u = u0 + g * v` with `v < g^{L-2}` and `borrowAt g n v 1 c1 (k+1) = ε (k+1)`
      have hsub : (Good.filter (fun u => tag u = tag u_rep)).card ≤
          ((range (g ^ (L - 2))).filter (fun v =>
            ∀ k < L - 2, borrowAt g n v 1 c1 (k + 1) = ε (k + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun u => u / g) ?_ ?_
        · intro u hu
          simp only [Finset.mem_coe, Good, mem_filter] at hu
          simp only [Finset.mem_coe, mem_filter, mem_range]
          have htag_eq : u % g = u0 ∧ ∀ i : Fin (L - 1),
              borrowAt g n (u / g) 1 (stepBorrow (digit g n 0) (u % g) 0) i.val = ε i.val := by
            have h := Prod.mk.inj hu.2
            exact ⟨h.1, fun i => congrFun h.2 i⟩
          refine ⟨?_, fun k hk => ?_⟩
          · have hu_lt : u < g ^ (L - 1) := (mem_range.mp (mem_filter.mp hu.1.1).1)
            rw [Nat.div_lt_iff_lt_mul (by omega : 0 < g)]
            have hpow : g ^ (L - 1) = g ^ (L - 2) * g := by
              have : L - 1 = (L - 2) + 1 := by omega
              rw [this, pow_succ]
            rwa [← hpow]
          · have hi := htag_eq.2 ⟨k + 1, by omega⟩
            simpa [htag_eq.1, c1] using hi
        · intro u1 hu1 u2 hu2 heq
          simp only [Finset.mem_coe, mem_filter] at hu1 hu2
          have h1 := (Prod.mk.inj hu1.2).1
          have h2 := (Prod.mk.inj hu2.2).1
          have d1 := Nat.mod_add_div u1 g
          have d2 := Nat.mod_add_div u2 g
          have hmod : u1 % g = u2 % g := h1.trans h2.symm
          dsimp only at heq
          rw [← d1, ← d2, hmod, heq]
      have htot_fib : ((range (g ^ (L - 2))).filter (fun v =>
          ∀ k < L - 2, borrowAt g n v 1 c1 (k + 1) = ε (k + 1))).card = (ws.map (fun w : ℕ => w + 1)).prod := by
        -- Sum `card_fiber_eq_fiberCount` over all `D ∈ Icc (-ws.sum) ws.sum`!
        set Fv := (range (g ^ (L - 2))).filter (fun v =>
          ∀ k < L - 2, borrowAt g n v 1 c1 (k + 1) = ε (k + 1))
        set Dof : ℕ → ℤ := fun v => ∑ k ∈ range (L - 2),
          (2 * (digit g v k : ℤ) -
            ((digit g n (1 + k) : ℤ) - ((ε k).val : ℤ) + (g : ℤ) * ((ε (k + 1)).val : ℤ)))
        have hmaps : ∀ v ∈ Fv, Dof v ∈ Icc (-(ws.sum : ℤ)) (ws.sum : ℤ) := by
          intro v hv
          rw [mem_Icc]
          have hnz : 0 < fiberCount g n 1 c1 (L - 2) ε (Dof v) := by
            rw [← card_fiber_eq_fiberCount (by omega) (L - 2) 1 c1 ε (Dof v) rfl]
            exact Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2, rfl⟩⟩
          rw [hws_fib] at hnz
          by_contra hnot
          have hgt : (ws.sum : ℤ) < |Dof v| := lt_abs.mpr (by push Not at hnot; omega)
          have hzero : ws.foldr betaConv (fun D => if D = 0 then 1 else 0) (Dof v) = 0 := by
            have haux : ∀ (l : List ℕ) (D : ℤ), (l.sum : ℤ) < |D| →
                l.foldr betaConv (fun D => if D = 0 then 1 else 0) D = 0 := by
              intro l
              induction l with
              | nil => intro D hD; simp at hD ⊢; omega
              | cons w l ihl =>
                intro D hD
                have h := (sum_betaConv_eq (B := l.sum) ihl w).1 D
                simp only [List.sum_cons] at hD
                exact h (by push_cast at hD ⊢; omega)
            exact haux ws (Dof v) hgt
          omega
        have hsum_card : Fv.card = ∑ D ∈ Icc (-(ws.sum : ℤ)) (ws.sum : ℤ),
            (Fv.filter (fun v => Dof v = D)).card := by
          have := Finset.card_eq_sum_card_fiberwise (f := Dof) (s := Fv)
            (t := Icc (-(ws.sum : ℤ)) (ws.sum : ℤ)) (fun v hv => hmaps v hv)
          exact this
        rw [hsum_card]
        have hterm_eq : ∀ D ∈ Icc (-(ws.sum : ℤ)) (ws.sum : ℤ),
            (Fv.filter (fun v => Dof v = D)).card =
              ws.foldr betaConv (fun D => if D = 0 then 1 else 0) D := by
          intro D _
          rw [← hws_fib D, ← card_fiber_eq_fiberCount (by omega) (L - 2) 1 c1 ε D rfl]
          congr 1; ext v; simp only [Fv, Dof, mem_filter]; tauto
        rw [sum_congr rfl hterm_eq]
        have haux_tot : ∀ (l : List ℕ),
            ∑ D ∈ Icc (-(l.sum : ℤ)) (l.sum : ℤ),
              l.foldr betaConv (fun D => if D = 0 then 1 else 0) D = (l.map (· + 1)).prod := by
          intro l
          induction l with
          | nil => simp
          | cons w l ihl =>
            have hsupp_l : ∀ D : ℤ, (l.sum : ℤ) < |D| →
                l.foldr betaConv (fun D => if D = 0 then 1 else 0) D = 0 := by
              clear ihl
              induction l with
              | nil => intro D hD; simp at hD ⊢; omega
              | cons x l' ih' =>
                intro D hD
                exact (sum_betaConv_eq (B := l'.sum) ih' x).1 D (by simp at hD; push_cast at hD ⊢; omega)
            have hstep := (sum_betaConv_eq hsupp_l w).2
            have hB : ((w :: l).sum : ℤ) = (l.sum : ℤ) + (w : ℤ) := by simp; ring
            rw [hB, List.foldr_cons, List.map_cons, List.prod_cons, hstep, ihl]
        exact haux_tot ws
      exact hsub.trans (le_of_eq htot_fib)
    have hfib_hit : ws.foldr betaConv (fun D => if D = 0 then 1 else 0) d0 ≤
        (Good.filter (fun u => tag u = tag u_rep ∧ sg g u = sg g (n - u))).card := by
      rw [← hws_fib d0, ← card_fiber_eq_fiberCount (by omega) (L - 2) 1 c1 ε d0 rfl]
      refine Finset.card_le_card_of_injOn (fun v => u0 + g * v) ?_ ?_
      · intro v hv
        simp only [Finset.mem_coe, mem_filter, mem_range] at hv
        simp only [Finset.mem_coe, Good, mem_filter]
        have hu_lt : u0 + g * v < g ^ (L - 1) := by
          have hpow : g ^ (L - 1) = g * g ^ (L - 2) := by
            have : L - 1 = (L - 2) + 1 := by omega
            rw [this, pow_succ']
          rw [hpow]
          have : g * (v + 1) ≤ g * g ^ (L - 2) := Nat.mul_le_mul_left g (by omega)
          nlinarith [hu0_lt]
        have hu_mod : (u0 + g * v) % g = u0 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu0_lt]
        have hu_div : (u0 + g * v) / g = v := by
          rw [Nat.add_mul_div_left _ _ (by omega : 0 < g), Nat.div_eq_of_lt hu0_lt, zero_add]
        have hbat_eq : ∀ i : Fin (L - 1), borrowAt g n v 1 c1 i.val = ε i.val := by
          intro i
          rcases i with ⟨idx, hidx⟩
          cases idx with
          | zero => rfl
          | succ k => exact hv.2.1 k (by omega)
        have htag_eq : tag (u0 + g * v) = tag u_rep := by
          simp only [tag, hu_mod, hu_div, Prod.mk.injEq]
          exact ⟨rfl, funext hbat_eq⟩
        -- Since `borrowAt` agrees with `ε`, `totalCarries` and `unlockedCount` agree with `u_rep`!
        have hcar_eq : totalCarries g L n (u0 + g * v) = totalCarries g L n u_rep := by
          unfold totalCarries
          refine sum_congr rfl fun j hj => ?_
          rw [mem_Ico] at hj
          rw [borrowChain_eq_borrowAt, borrowChain_eq_borrowAt]
          have hshift_any : ∀ (w : ℕ) (j' : ℕ), w % g = u0 → 1 ≤ j' → j' < L →
              borrowAt g n w 0 0 j' = borrowAt g n (w / g) 1 c1 (j' - 1) := by
            intro w j' hw0 hj1 hjL
            have hw_sp : w = u0 + g * (w / g) := by rw [← hw0]; exact (Nat.mod_add_div w g).symm
            conv_lhs => rw [hw_sp]
            obtain ⟨k, rfl⟩ : ∃ k, j' = k + 1 := ⟨j' - 1, by omega⟩
            simp only [Nat.add_sub_cancel]
            clear hj1 hjL
            induction k with
            | zero =>
              simp only [borrowAt, zero_add, c1, digit, pow_zero, Nat.div_one,
                Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu0_lt]
            | succ m ihm =>
              change stepBorrow (digit g n (0 + (m + 1))) (digit g (u0 + g * (w / g)) (m + 1))
                (borrowAt g n (u0 + g * (w / g)) 0 0 (m + 1)) =
                stepBorrow (digit g n (1 + m)) (digit g (w / g) m) (borrowAt g n (w / g) 1 c1 m)
              rw [ihm]
              congr 1
              · congr 1; omega
              · unfold digit
                rw [pow_succ', ← Nat.div_div_eq_div_mul,
                  Nat.add_mul_div_left _ _ (by omega : 0 < g), Nat.div_eq_of_lt hu0_lt, zero_add]
          rw [hshift_any (u0 + g * v) j hu_mod hj.1 hj.2,
              hshift_any u_rep j rfl hj.1 hj.2, hu_div]
          exact congrArg Fin.val (hbat_eq ⟨j - 1, by omega⟩)
        have hunl_eq : unlockedCount g n 1 (L - 2) c1 v = unlockedCount g n 1 (L - 2) c1 (u_rep / g) := by
          unfold unlockedCount
          congr 1; ext k
          simp only [mem_filter, and_congr_right_iff]
          intro hk
          have hk' : k < L - 2 := mem_range.mp hk
          rw [hbat_eq ⟨k, by omega⟩]
        -- Finally show `sg g (u0 + g * v) = sg g (n - (u0 + g * v))` from `hv.2.2`!
        have hsg_eq : sg g (u0 + g * v) = sg g (n - (u0 + g * v)) := by
          have hu_le_n : u0 + g * v ≤ n := le_trans (le_of_lt hu_lt) hn_lo
          have hu_lt_gL : u0 + g * v < g ^ L := lt_of_le_of_lt hu_le_n hn_hi
          have hnu_lt_gL : n - (u0 + g * v) < g ^ L := lt_of_le_of_lt (Nat.sub_le _ _) hn_hi
          have hdiff := (bgr_chain_spec (by omega : 2 ≤ g) hn_hi hu_lt_gL).2.2.2 hu_le_n |>.2
          rw [digSum_eq_sg (by omega) hu_lt_gL, digSum_eq_sg (by omega) hnu_lt_gL] at hdiff
          -- Compute `∑_{j < L} (u_j - v_j)` = `(u0 - v0) + D1(v) - (n_{L-1} - c_{L-1})` = `0`!
          have hsum_zero : ∑ j ∈ range L,
              ((dig g (u0 + g * v) j : ℤ) - (borrowDigit g n (u0 + g * v) j : ℤ)) = 0 := by
            have hL_eq : L = (L - 1) + 1 := by omega
            conv_lhs => rw [hL_eq, sum_range_succ]
            have hLm1 : L - 1 = (L - 2) + 1 := by omega
            conv_lhs => rw [hLm1, sum_range_succ']
            -- Top digit `L - 1`: `u_{L-1} = 0`, `c_L = 0`, `c_{L-1} = ε (L - 2)`
            have htop_u : dig g (u0 + g * v) (L - 1) = 0 := by
              unfold dig; rw [Nat.div_eq_of_lt hu_lt]; simp
            have hcL0 : borrowChain g n (u0 + g * v) L = 0 :=
              ((bgr_chain_spec (by omega : 2 ≤ g) hn_hi hu_lt_gL).2.2.1).mp hu_le_n
            have hc_at : ∀ k < L - 1, borrowChain g n (u0 + g * v) (k + 1) = (ε k).val := by
              intro k hk
              rw [borrowChain_eq_borrowAt]
              have hbat : borrowAt g n (u0 + g * v) 0 0 (k + 1) = borrowAt g n v 1 c1 k := by
                clear hk
                induction k with
                | zero =>
                  simp only [borrowAt, zero_add, c1, digit, pow_zero, Nat.div_one,
                    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu0_lt]
                | succ m ihm =>
                  change stepBorrow (digit g n (0 + (m + 1))) (digit g (u0 + g * v) (m + 1))
                    (borrowAt g n (u0 + g * v) 0 0 (m + 1)) =
                    stepBorrow (digit g n (1 + m)) (digit g v m) (borrowAt g n v 1 c1 m)
                  rw [ihm]
                  congr 1
                  · congr 1; omega
                  · unfold digit
                    rw [pow_succ', ← Nat.div_div_eq_div_mul,
                      Nat.add_mul_div_left _ _ (by omega : 0 < g), Nat.div_eq_of_lt hu0_lt, zero_add]
              rw [hbat]
              exact congrArg Fin.val (hbat_eq ⟨k, by omega⟩)
            have htop_v : (borrowDigit g n (u0 + g * v) (L - 1) : ℤ) =
                (digit g n (L - 1) : ℤ) - ((ε (L - 2)).val : ℤ) := by
              have hstep := borrowDigit_step (by omega : 2 ≤ g) n (u0 + g * v) (L - 1)
              rw [htop_u, zero_add, show L - 1 + 1 = L by omega, hcL0, mul_zero, add_zero] at hstep
              have hcLm1 : borrowChain g n (u0 + g * v) (L - 1) = (ε (L - 2)).val := by
                have := hc_at (L - 2) (by omega); rwa [show L - 2 + 1 = L - 1 by omega] at this
              rw [hcLm1] at hstep
              have hcast : ((borrowDigit g n (u0 + g * v) (L - 1) + (ε (L - 2)).val : ℕ) : ℤ) =
                  (digit g n (L - 1) : ℤ) := by exact_mod_cast hstep
              push_cast at hcast; linarith
            -- Bottom digit `0`: `u_0 = u0`, `v_0 = v0`
            have hbot_u : dig g (u0 + g * v) 0 = u0 := by
              simp [dig, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu0_lt]
            have hbot_v : borrowDigit g n (u0 + g * v) 0 = v0 := by
              unfold borrowDigit v0
              rw [hbot_u, borrowChain, Nat.sub_zero, hc_at 0 (by omega)]
              rfl
            -- Middle digits `k + 1` for `k < L - 2`: `u_{k+1} - v_{k+1} = 2 v_k - t_k`
            have hmid_eq : ∑ k ∈ range (L - 2),
                ((dig g (u0 + g * v) (k + 1) : ℤ) - (borrowDigit g n (u0 + g * v) (k + 1) : ℤ)) =
                d0 := by
              rw [← hv.2.2]
              refine sum_congr rfl fun k hk => ?_
              have hk' : k < L - 2 := mem_range.mp hk
              have hstep := borrowDigit_step (by omega : 2 ≤ g) n (u0 + g * v) (k + 1)
              have huk : dig g (u0 + g * v) (k + 1) = digit g v k := by
                unfold dig digit
                rw [pow_succ', ← Nat.div_div_eq_div_mul,
                  Nat.add_mul_div_left _ _ (by omega : 0 < g), Nat.div_eq_of_lt hu0_lt, zero_add]
              rw [huk, hc_at k (by omega), hc_at (k + 1) (by omega), dig_eq_digit,
                show k + 1 = 1 + k by omega] at hstep
              have hcast : ((digit g v k + borrowDigit g n (u0 + g * v) (1 + k) + (ε k).val : ℕ) : ℤ) =
                  ((digit g n (1 + k) + g * (ε (1 + k)).val : ℕ) : ℤ) := by exact_mod_cast hstep
              push_cast at hcast
              rw [show 1 + k = k + 1 by omega] at hcast
              rw [huk, show k + 1 = 1 + k by omega]
              linarith
            rw [show L - 2 + 1 = L - 1 by omega, htop_u, htop_v, hbot_u, hbot_v, hmid_eq]
            simp only [Nat.cast_zero, zero_sub, d0]; ring
          omega
        refine ⟨⟨mem_filter.mpr ⟨mem_range.mpr hu_lt, by rwa [hu_mod]⟩, ?_, ?_⟩, htag_eq, hsg_eq⟩
        · rw [hcar_eq]; exact (mem_filter.mp hu_rep).2.1
        · rw [hu_mod, hu_div, hunl_eq]; exact (mem_filter.mp hu_rep).2.2
      · intro v1 _ v2 _ heq
        dsimp only at heq
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by omega : g * v1 = g * v2)
    calc (1 / (4 * (g : ℝ) * Real.sqrt L)) * ((Good.filter (fun u => tag u = tag u_rep)).card : ℝ)
        ≤ (1 / (4 * (g : ℝ) * Real.sqrt L)) * ((ws.map (fun w : ℕ => w + 1)).prod : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hfib_size) (by positivity)
      _ ≤ (ws.foldr betaConv (fun D => if D = 0 then 1 else 0) d0 : ℝ) := hpeak_lb
      _ ≤ ((Good.filter (fun u => tag u = tag u_rep ∧ sg g u = sg g (n - u))).card : ℝ) := by
          exact_mod_cast hfib_hit
  -- Step 4: Sum over all fibers `τ ∈ Tags`!
  have hsum_all : (1 / (4 * (g : ℝ) * Real.sqrt L)) * (Good.card : ℝ) ≤
      ((Good.filter (fun u => sg g u = sg g (n - u))).card : ℝ) := by
    have hcard_Good : (Good.card : ℝ) = ∑ τ ∈ Tags, ((Good.filter (fun u => tag u = τ)).card : ℝ) := by
      have h := Finset.card_eq_sum_card_fiberwise (f := tag) (s := Good) (t := Tags)
        (fun u hu => mem_image_of_mem tag hu)
      exact_mod_cast h
    have hcard_Hit : ((Good.filter (fun u => sg g u = sg g (n - u))).card : ℝ) =
        ∑ τ ∈ Tags, ((Good.filter (fun u => tag u = τ ∧ sg g u = sg g (n - u))).card : ℝ) := by
      have h := Finset.card_eq_sum_card_fiberwise (f := tag)
        (s := Good.filter (fun u => sg g u = sg g (n - u))) (t := Tags)
        (fun u hu => mem_image_of_mem tag (mem_filter.mp hu).1)
      have hcast : ((Good.filter (fun u => sg g u = sg g (n - u))).card : ℝ) =
          ∑ τ ∈ Tags, (((Good.filter (fun u => sg g u = sg g (n - u))).filter (fun u => tag u = τ)).card : ℝ) := by
        exact_mod_cast h
      rw [hcast]
      refine sum_congr rfl fun τ _ => ?_
      congr 2; ext u; simp only [mem_filter]; tauto
    rw [hcard_Good, hcard_Hit, mul_sum]
    exact sum_le_sum hfiber_lb
  -- Step 5: Assemble the final bound `(φ(g) / (8 g⁵)) * (g^L / √L) ≤ Zg g n`!
  have hg_pos : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hU_eq : ((Uset g L).card : ℝ) = (Nat.totient g : ℝ) * (g : ℝ) ^ (L - 2) := by
    rw [Uset_card (by omega) (by omega)]; push_cast; rfl
  have hpowL : (g : ℝ) ^ L = (g : ℝ) ^ 2 * (g : ℝ) ^ (L - 2) := by
    rw [← pow_add, show 2 + (L - 2) = L by omega]
  calc ((Nat.totient g : ℝ) / (8 * (g : ℝ) ^ 5)) * ((g : ℝ) ^ L / Real.sqrt L)
      = (1 / (4 * (g : ℝ) * Real.sqrt L)) *
          ((1 / (2 * (g : ℝ) ^ 2)) * ((Nat.totient g : ℝ) * (g : ℝ) ^ (L - 2))) := by
        rw [hpowL]; field_simp [ne_of_gt hg_pos, ne_of_gt (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < L))]
        ring
    _ = (1 / (4 * (g : ℝ) * Real.sqrt L)) * ((1 / (2 * (g : ℝ) ^ 2)) * ((Uset g L).card : ℝ)) := by
        rw [hU_eq]
    _ ≤ (1 / (4 * (g : ℝ) * Real.sqrt L)) * (Good.card : ℝ) :=
        mul_le_mul_of_nonneg_left hGood_card (by positivity)
    _ ≤ ((Good.filter (fun u => sg g u = sg g (n - u))).card : ℝ) := hsum_all
    _ ≤ (Zg g n : ℝ) := by exact_mod_cast hGood_in_Zg

end D9Zpoly
end DigitSums

#print axioms DigitSums.D9Zpoly.zpoly_parity_selection
#print axioms DigitSums.D9Zpoly.infNorm_matProd_zero_le_one_sub
#print axioms DigitSums.D9Zpoly.carry_parity_card_ge
#print axioms DigitSums.D9Zpoly.lem_bgr_free_tail
#print axioms DigitSums.D9Zpoly.unlocked_markov_bound
#print axioms DigitSums.D9Zpoly.peaked_conv_point_lower
#print axioms DigitSums.D9Zpoly.lem_bgr_Zpoly
