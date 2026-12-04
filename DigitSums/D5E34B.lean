import DigitSums.D5E34
import DigitSums.D11Quadrants

/-!
# D5 §14: Theorem `thm:e34-B` (linear phases with arbitrary top digits)

Paper: `papers/D5-prime-plus-integer/prime_plus_integer_every_n.tex`, Section `sec:e34-short`,
Theorem `thm:e34-B` and its proof in Section `sec:e34-typeI`.

The function is `g(n) = c(T(n)) e(an/2^k)` with `T(n) = ⌊n/2^ℓ⌋`. As in the paper we verify the two
hypotheses of MU26's Lemma 6.1 (`UstarBlock.lemma1`, via `D5FromUstarProof.e34A_frame`, which also
uses MU26's Lemma 6.4, `UstarBlock.HypT2_of_L3`):

* type II (`typeII_core`, `hypL3_g`): Cauchy–Schwarz, van der Corput (`UstarTypeIIa.vdc_dyad`) with
  `R = 2^ρ`, the linear phase `e(amr/2^k)` off the pairs where `T(mn+mr) ≠ T(mn)`; these pairs are
  counted by telescoping `Σ_n (T(m(n+r)) - T(mn))` (`telescope_le`), and the sums of
  `min(M', 1/(2‖ar/2^k‖))` over the distinct non-zero residues `ar mod 2^k` (`sum_vmin_inj`);
* type I (`hypT1_g`): splitting by the value of `T(mn)` and the same residue sums.

No published input is assumed: MU26's Lemmas 6.1 and 6.4 are the project's Lean files.
Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.D5E34B

open Finset Real DigitSums DigitSums.UstarDefs DigitSums.UstarTools ComplexConjugate
open DigitSums.D5FromUstarProof

/-! ## Part 1. Tools: geometric sums, residue sums, telescoping -/

theorem ee_eq_e (x : ℝ) : ee x = DigitSums.ErdosTuran.e x := by
  unfold ee DigitSums.ErdosTuran.e; congr 1; push_cast; ring

open DigitSums.D11Quadrants in
theorem vmin_mono {Y Y' : ℝ} (h : Y ≤ Y') (θ : ℝ) : vmin Y θ ≤ vmin Y' θ := by
  unfold vmin; split_ifs
  · exact h
  · exact min_le_min_right _ h

open DigitSums.D11Quadrants in
/-- `|Σ_{A<n≤B} e(nθ)| ≤ min(B-A, 1/(2‖θ‖))`. -/
theorem geom_Ioc_vmin (A B : ℕ) (θ : ℝ) :
    ‖∑ n ∈ Ioc A B, ee ((n : ℝ) * θ)‖ ≤ vmin ((B - A : ℕ) : ℝ) θ := by
  have hI : ∑ n ∈ Ioc A B, ee ((n : ℝ) * θ) =
      ∑ j ∈ range (B - A), DigitSums.ErdosTuran.e (((((A + 1 : ℕ) : ℤ) : ℝ) + j) * θ) := by
    have e1 : Ioc A B = Ico (A + 1) (A + 1 + (B - A)) := by
      ext n; simp only [mem_Ioc, mem_Ico]; omega
    rw [e1, sum_Ico_eq_sum_range, show A + 1 + (B - A) - (A + 1) = B - A by omega]
    refine sum_congr rfl (fun j _ => ?_)
    rw [ee_eq_e]; congr 1; push_cast; ring
  rw [hI]
  exact norm_geom_vmin _ _ θ

open DigitSums.D11Quadrants in
/-- The non-zero residues: `Σ_{1≤r<Q} min(Y, 1/(2‖r/Q‖)) ≤ Q(1 + log Q)`. -/
theorem sum_vmin_Ico1 {Q : ℕ} (hQ : 1 ≤ Q) {Y : ℝ} (hY : 0 ≤ Y) :
    ∑ r ∈ Ico 1 Q, vmin Y ((r : ℝ) / Q) ≤ Q * (1 + Real.log Q) := by
  have h := sum_vmin_residues Q hQ Y hY
  have hsplit : range Q = insert 0 (Ico 1 Q) := by
    ext r; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hsplit, sum_insert (by simp)] at h
  have h0 : vmin Y (((0 : ℕ) : ℝ) / Q) = Y := by
    unfold vmin; simp [dist0]
  rw [h0] at h
  linarith

open DigitSums.D11Quadrants in
/-- Distinct non-zero residues: if `x ↦ ax mod Q` is injective on `S` and never `0`, then
`Σ_{x ∈ S} min(Y, 1/(2‖ax/Q‖)) ≤ Q(1 + log Q)`. -/
theorem sum_vmin_inj (S : Finset ℕ) (a : ℤ) {Q : ℕ} (hQ : 1 ≤ Q) {Y : ℝ} (hY : 0 ≤ Y)
    (hnz : ∀ x ∈ S, (a * x) % Q ≠ 0)
    (hinj : Set.InjOn (fun x : ℕ => (a * x) % (Q : ℤ)) S) :
    ∑ x ∈ S, vmin Y (((a * x : ℤ) : ℝ) / Q) ≤ Q * (1 + Real.log Q) := by
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  set φ : ℕ → ℕ := fun x => ((a * x) % (Q : ℤ)).toNat with hφ
  have hval : ∀ x : ℕ, vmin Y (((a * x : ℤ) : ℝ) / Q) = vmin Y ((φ x : ℝ) / Q) := by
    intro x
    have h := Int.mul_ediv_add_emod (a * x) Q
    have hnn : 0 ≤ (a * x) % (Q : ℤ) := Int.emod_nonneg _ hQz.ne'
    have : (((a * x : ℤ) : ℝ) / Q) = (φ x : ℝ) / Q + (((a * x) / (Q : ℤ) : ℤ) : ℝ) := by
      have h2 := congrArg (fun z : ℤ => (z : ℝ)) h
      simp only [hφ]
      rw [show ((((a * x) % (Q : ℤ)).toNat : ℕ) : ℝ) = (((a * x) % (Q : ℤ) : ℤ) : ℝ) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]]
      push_cast at h2 ⊢
      field_simp
      linarith
    rw [this, vmin_add_int]
  simp_rw [hval]
  have hmaps : ∀ x ∈ S, φ x ∈ Ico 1 Q := by
    intro x hx
    have hnn : 0 ≤ (a * x) % (Q : ℤ) := Int.emod_nonneg _ hQz.ne'
    have hlt : (a * x) % (Q : ℤ) < Q := Int.emod_lt_of_pos _ hQz
    have h0 := hnz x hx
    simp only [hφ, mem_Ico]; omega
  have hinj' : Set.InjOn φ S := by
    intro x hx y hy hxy
    apply hinj hx hy
    have hx0 : 0 ≤ (a * x) % (Q : ℤ) := Int.emod_nonneg _ hQz.ne'
    have hy0 : 0 ≤ (a * y) % (Q : ℤ) := Int.emod_nonneg _ hQz.ne'
    simp only [hφ] at hxy
    show (a * x) % (Q : ℤ) = (a * y) % (Q : ℤ)
    omega
  rw [← sum_image (f := fun r : ℕ => vmin Y ((r : ℝ) / Q)) (fun x hx y hy h => hinj' hx hy h)]
  refine le_trans ?_ (sum_vmin_Ico1 hQ hY)
  apply sum_le_sum_of_subset_of_nonneg
  · intro r hr; obtain ⟨x, hx, rfl⟩ := mem_image.1 hr; exact hmaps x hx
  · intro r _ _; exact vmin_nonneg Y _ hY

/-- For odd `a`, the map `x ↦ ax mod 2^k` is injective and non-zero on `[1, 2^k)`. -/
theorem odd_residues {a : ℤ} (ha : Odd a) (k : ℕ) (S : Finset ℕ) (hS : ∀ x ∈ S, 1 ≤ x ∧ x < 2 ^ k) :
    (∀ x ∈ S, (a * x) % ((2 ^ k : ℕ) : ℤ) ≠ 0) ∧
      Set.InjOn (fun x : ℕ => (a * x) % ((2 ^ k : ℕ) : ℤ)) S := by
  have hcop : IsCoprime a ((2 ^ k : ℕ) : ℤ) := by
    push_cast
    apply IsCoprime.pow_right
    obtain ⟨b, rfl⟩ := ha
    exact ⟨1, -b, by ring⟩
  constructor
  · intro x hx h0
    obtain ⟨h1, h2⟩ := hS x hx
    have hd : ((2 ^ k : ℕ) : ℤ) ∣ a * x := Int.dvd_of_emod_eq_zero h0
    have hd' : ((2 ^ k : ℕ) : ℤ) ∣ (x : ℤ) := hcop.symm.dvd_of_dvd_mul_left hd
    have hd'' : 2 ^ k ∣ x := by exact_mod_cast hd'
    have := Nat.le_of_dvd (by omega) hd''
    omega
  · intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := hS x hx
    obtain ⟨hy1, hy2⟩ := hS y hy
    simp only at hxy
    have hd0 : ((2 ^ k : ℕ) : ℤ) ∣ a * y - a * x := Int.ModEq.dvd hxy
    have hd : ((2 ^ k : ℕ) : ℤ) ∣ a * ((y : ℤ) - x) := by rw [mul_sub]; exact hd0
    have hd' := hcop.symm.dvd_of_dvd_mul_left hd
    obtain ⟨q, hq⟩ := hd'
    set Q : ℕ := 2 ^ k with hQ
    have hx2' : (x : ℤ) < Q := by exact_mod_cast hx2
    have hy2' : (y : ℤ) < Q := by exact_mod_cast hy2
    have hx1' : (1 : ℤ) ≤ x := by exact_mod_cast hx1
    have hy1' : (1 : ℤ) ≤ y := by exact_mod_cast hy1
    have hk : (0 : ℤ) < Q := by omega
    rcases lt_trichotomy q 0 with hneg | h0 | hpos
    · have : (Q : ℤ) * q ≤ -Q := by nlinarith
      omega
    · rw [h0, mul_zero] at hq; omega
    · have : (Q : ℤ) ≤ (Q : ℤ) * q := by nlinarith
      omega

/-- Telescoping: for monotone `G`, `Σ_{a≤n<b} (G(n+r) - G(n)) ≤ r (G(b+r) - G(a))`. -/
theorem telescope_le {G : ℕ → ℝ} (hG : Monotone G) (a b r : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Ico a b, (G (n + r) - G n) ≤ r * (G (b + r) - G a) := by
  have hsplit : ∀ n, G (n + r) - G n = ∑ i ∈ range r, (G (n + i + 1) - G (n + i)) := by
    intro n
    have := sum_range_sub (fun i => G (n + i)) r
    simp only [add_zero] at this
    rw [← this]
    refine sum_congr rfl (fun i _ => ?_)
    rw [add_assoc]
  simp_rw [hsplit]
  rw [sum_comm]
  have hi : ∀ i ∈ range r, ∑ n ∈ Ico a b, (G (n + i + 1) - G (n + i)) ≤ G (b + r) - G a := by
    intro i hi
    have hi' := mem_range.1 hi
    rw [sum_Ico_eq_sum_range]
    have : ∑ j ∈ range (b - a), (G (a + j + i + 1) - G (a + j + i)) =
        G (a + i + (b - a)) - G (a + i) := by
      have h := sum_range_sub (fun j => G (a + i + j)) (b - a)
      simp only [add_zero] at h
      rw [← h]
      refine sum_congr rfl (fun j _ => ?_)
      rw [show a + j + i + 1 = a + i + (j + 1) by ring, show a + j + i = a + i + j by ring]
    rw [this]
    have h1 : G (a + i + (b - a)) ≤ G (b + r) := hG (by omega)
    have h2 : G a ≤ G (a + i) := hG (by omega)
    linarith
  calc _ ≤ ∑ i ∈ range r, (G (b + r) - G a) := sum_le_sum hi
    _ = r * (G (b + r) - G a) := by rw [sum_const, card_range, nsmul_eq_mul]

/-! ## Part 2. The function `g` and the type II sums -/

/-- `g(n) = c(T(n)) e(an/2^k)` with `T(n) = ⌊n/2^ℓ⌋`. -/
noncomputable def gB (c : ℕ → ℂ) (a : ℤ) (k ℓ : ℕ) (n : ℕ) : ℂ :=
  c (n / 2 ^ ℓ) * ee ((a : ℝ) * (n : ℝ) / 2 ^ k)

theorem norm_gB {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ = 1) (a : ℤ) (k ℓ n : ℕ) : ‖gB c a k ℓ n‖ = 1 := by
  unfold gB; rw [norm_mul, hc, norm_ee, one_mul]

/-- `⌊y/q⌋ - ⌊x/q⌋ ≤ (y - x)/q + 1` for `x ≤ y`. -/
theorem div_sub_div_le (x y q : ℕ) (hq : 0 < q) :
    ((y / q : ℕ) : ℝ) - ((x / q : ℕ) : ℝ) ≤ ((y : ℝ) - x) / q + 1 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ((y / q : ℕ) : ℝ) ≤ (y : ℝ) / q := Nat.cast_div_le
  have h2 : (x : ℝ) < ((x / q : ℕ) : ℝ) * q + q := by
    have := Nat.lt_div_mul_add (a := x) hq
    exact_mod_cast this
  have h3 : (x : ℝ) / q - 1 < ((x / q : ℕ) : ℝ) := by
    rw [div_sub_one hq'.ne', div_lt_iff₀ hq']; linarith
  have : ((y : ℝ) - x) / q = (y : ℝ) / q - (x : ℝ) / q := by ring
  linarith

open DigitSums.D11Quadrants in
/-- The inner sum over `m` for fixed `n, r`: off the `m` with `T(m(n+r)) ≠ T(mn)` the summand is
`e(amr/2^k)`. -/
theorem inner_m_bound {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ = 1) (a : ℤ) (k ℓ M' n r : ℕ) :
    ‖∑ m ∈ Ioc M' (2 * M'), gB c a k ℓ (m * (n + r)) * conj (gB c a k ℓ (m * n))‖ ≤
      vmin (M' : ℝ) (((a * r : ℤ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) +
        2 * ∑ m ∈ Ioc M' (2 * M'),
          (((m * (n + r) / 2 ^ ℓ : ℕ) : ℝ) - ((m * n / 2 ^ ℓ : ℕ) : ℝ)) := by
  set θ : ℝ := ((a * r : ℤ) : ℝ) / ((2 ^ k : ℕ) : ℝ) with hθ
  set u : ℕ → ℂ := fun m => c (m * (n + r) / 2 ^ ℓ) * conj (c (m * n / 2 ^ ℓ)) - 1 with hu
  have hterm : ∀ m, gB c a k ℓ (m * (n + r)) * conj (gB c a k ℓ (m * n)) =
      ee ((m : ℝ) * θ) + u m * ee ((m : ℝ) * θ) := by
    intro m
    unfold gB
    have he : ee ((a : ℝ) * ((m * (n + r) : ℕ) : ℝ) / 2 ^ k) *
        conj (ee ((a : ℝ) * ((m * n : ℕ) : ℝ) / 2 ^ k)) = ee ((m : ℝ) * θ) := by
      rw [UstarTypeIIa.ee_mul_conj_ee]; congr 1; rw [hθ]; push_cast; ring
    simp only [hu, map_mul]
    rw [← he]; ring
  simp_rw [hterm]
  rw [sum_add_distrib]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have := geom_Ioc_vmin M' (2 * M') θ
    rwa [show 2 * M' - M' = M' by omega] at this
  · refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum (fun m _ => ?_)
    rw [norm_mul, norm_ee, mul_one]
    have hmono : m * n / 2 ^ ℓ ≤ m * (n + r) / 2 ^ ℓ :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
    by_cases heq : m * (n + r) / 2 ^ ℓ = m * n / 2 ^ ℓ
    · have : u m = 0 := by
        simp only [hu, heq]
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
      rw [this, norm_zero, heq, sub_self, mul_zero]
    · have h1 : (1 : ℝ) ≤ ((m * (n + r) / 2 ^ ℓ : ℕ) : ℝ) - ((m * n / 2 ^ ℓ : ℕ) : ℝ) := by
        have : m * n / 2 ^ ℓ + 1 ≤ m * (n + r) / 2 ^ ℓ := by omega
        have : ((m * n / 2 ^ ℓ : ℕ) : ℝ) + 1 ≤ ((m * (n + r) / 2 ^ ℓ : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have h2 : ‖u m‖ ≤ 2 := by
        simp only [hu]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, RCLike.norm_conj, hc, hc, norm_one]; norm_num
      linarith

theorem two_pow_pred {σ : ℕ} (h : 1 ≤ σ) : 2 ^ σ = 2 * 2 ^ (σ - 1) := by
  conv_lhs => rw [show σ = σ - 1 + 1 by omega, pow_succ]
  ring

open DigitSums.D11Quadrants in
/-- **The type II bound** of the proof of `thm:e34-B`, before the numerics. With `M' = 2^{σ-1}`,
`N' = 2^{σ'-1}`, `R = 2^ρ ≤ N'`, `ρ ≤ k`, `K = 2^k` and `X = 2M'(N'+R)/2^ℓ + 1`, for `|α|,|β| ≤ 1`,
`|Σ_m Σ_n α_m β_n g(mn)|² ≤ M' (N'+R)/R (M'N' + 2(N' K(1 + log K) + 2M'R²X))`.
(Cauchy–Schwarz in `m`, van der Corput in `n`; the sum of `min(M', 1/(2‖ar/2^k‖))` over
`1 ≤ r < R`; the pairs with `T(mn+mr) ≠ T(mn)` counted by telescoping.) -/
theorem typeII_core {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ = 1) {a : ℤ} (ha : Odd a) {k ℓ σ σ' ρ : ℕ}
    (hσ : 1 ≤ σ) (hσ' : 1 ≤ σ') (hρk : ρ ≤ k)
    (α β : ℕ → ℂ) (hα : ∀ m, ‖α m‖ ≤ 1) (hβ : ∀ n, ‖β n‖ ≤ 1) :
    ‖∑ m ∈ Ioc (2 ^ (σ - 1)) (2 ^ σ), ∑ n ∈ Ioc (2 ^ (σ' - 1)) (2 ^ σ'),
        α m * β n * gB c a k ℓ (m * n)‖ ^ 2 ≤
      ((2 ^ (σ - 1) : ℕ) : ℝ) * ((((2 ^ (σ' - 1) : ℕ) : ℝ) + ((2 ^ ρ : ℕ) : ℝ)) / ((2 ^ ρ : ℕ) : ℝ)) *
        (((2 ^ (σ - 1) : ℕ) : ℝ) * ((2 ^ (σ' - 1) : ℕ) : ℝ) +
          2 * (((2 ^ (σ' - 1) : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * (1 + Real.log ((2 ^ k : ℕ) : ℝ))) +
            2 * ((2 ^ (σ - 1) : ℕ) : ℝ) * ((2 ^ ρ : ℕ) : ℝ) ^ 2 *
              (2 * ((2 ^ (σ - 1) : ℕ) : ℝ) * (((2 ^ (σ' - 1) : ℕ) : ℝ) + ((2 ^ ρ : ℕ) : ℝ)) /
                ((2 ^ ℓ : ℕ) : ℝ) + 1))) := by
  set M' : ℕ := 2 ^ (σ - 1) with hM'
  set N' : ℕ := 2 ^ (σ' - 1) with hN'
  set R : ℕ := 2 ^ ρ with hR
  set K : ℕ := 2 ^ k with hK
  set Λ : ℕ := 2 ^ ℓ with hΛ
  set X : ℝ := 2 * (M' : ℝ) * ((N' : ℝ) + R) / Λ + 1 with hX
  have hM2 : 2 ^ σ = 2 * M' := two_pow_pred hσ
  have hN2 : 2 ^ σ' = 2 * N' := two_pow_pred hσ'
  rw [hM2, hN2]
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  have hK1 : 1 ≤ K := Nat.one_le_two_pow
  have hRK : R ≤ K := Nat.pow_le_pow_right (by norm_num) hρk
  have hΛ0 : (0 : ℝ) < Λ := by positivity
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR1
  have hM'0 : (0 : ℝ) ≤ M' := by positivity
  have hN'0 : (0 : ℝ) ≤ N' := by positivity
  have hX0 : 0 ≤ X := by positivity
  set I := Ioc M' (2 * M') with hI
  set J := Ioc N' (2 * N') with hJ
  have hcardI : (I.card : ℝ) = M' := by rw [hI, Nat.card_Ioc]; push_cast; congr 1; omega
  have hcardJ : (J.card : ℝ) = N' := by rw [hJ, Nat.card_Ioc]; push_cast; congr 1; omega
  -- the van der Corput variable
  set XQ : ℝ := (2 : ℝ) ^ σ' with hXQ
  have hXQ1 : (1 : ℝ) ≤ XQ := one_le_pow₀ (by norm_num)
  have hdyadJ : dyad XQ = J := by
    rw [hXQ, UstarBlock.dyad_two_pow hσ', hN2]
  set z : ℕ → ℕ → ℂ := fun m n => β n * gB c a k ℓ (m * n) with hz
  set T : ℕ → ℂ := fun m => ∑ n ∈ J, z m n with hT
  have hB : ∑ m ∈ I, ∑ n ∈ J, α m * β n * gB c a k ℓ (m * n) = ∑ m ∈ I, α m * T m := by
    refine sum_congr rfl (fun m _ => ?_)
    simp only [hT, hz, mul_sum]; refine sum_congr rfl (fun n _ => ?_); ring
  rw [hB]
  -- (1) Cauchy–Schwarz in `m`
  have hCS : ‖∑ m ∈ I, α m * T m‖ ^ 2 ≤ M' * ∑ m ∈ I, ‖T m‖ ^ 2 := by
    have h1 : ‖∑ m ∈ I, α m * T m‖ ≤ ∑ m ∈ I, ‖T m‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum (fun m _ => ?_))
      rw [norm_mul]
      calc ‖α m‖ * ‖T m‖ ≤ 1 * ‖T m‖ := mul_le_mul_of_nonneg_right (hα m) (norm_nonneg _)
        _ = ‖T m‖ := one_mul _
    have h2 : (∑ m ∈ I, ‖T m‖) ^ 2 ≤ I.card * ∑ m ∈ I, ‖T m‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    rw [hcardI] at h2
    calc ‖∑ m ∈ I, α m * T m‖ ^ 2 ≤ (∑ m ∈ I, ‖T m‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
  -- (2) van der Corput in `n`
  set F : ℝ := ((N' : ℝ) + R) / R with hF
  have hF0 : 0 ≤ F := by positivity
  set C : ℕ → ℕ → ℂ := fun m r => ∑ n ∈ J.filter (fun n => n + 1 * r ∈ J),
    z m (n + 1 * r) * conj (z m n) with hC
  have hvdc : ∀ m, ‖T m‖ ^ 2 ≤ F * (N' + 2 * ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) * (C m r).re) := by
    intro m
    have hQN : XQ / 2 = (N' : ℝ) := by
      have h : ((2 ^ σ' : ℕ) : ℝ) = 2 * (N' : ℝ) := by rw [hN2]; push_cast; ring
      rw [hXQ]
      have h' : (2 : ℝ) ^ σ' = ((2 ^ σ' : ℕ) : ℝ) := by push_cast; rfl
      rw [h', h]; ring
    have h := UstarTypeIIa.vdc_dyad hXQ1 (z m) 1 R le_rfl hR1 (F := F) (by
      rw [hF, hQN]; push_cast; rw [one_mul])
    rw [hdyadJ] at h
    have hz2 : ∑ n ∈ J, ‖z m n‖ ^ 2 ≤ N' := by
      rw [← hcardJ]
      calc ∑ n ∈ J, ‖z m n‖ ^ 2 ≤ ∑ n ∈ J, (1 : ℝ) := by
            refine sum_le_sum (fun n _ => ?_)
            have h1 : ‖z m n‖ ≤ 1 := by
              simp only [hz, norm_mul, norm_gB hc, mul_one]; exact hβ n
            have := norm_nonneg (z m n)
            nlinarith
        _ = J.card := by simp
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hF0)
    linarith
  -- (3) sum over `m`
  have hsum : ∑ m ∈ I, ‖T m‖ ^ 2 ≤ F * (M' * N' + 2 * ∑ r ∈ Ico 1 R, ‖∑ m ∈ I, C m r‖) := by
    refine (sum_le_sum (fun m _ => hvdc m)).trans ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcardI]
    apply mul_le_mul_of_nonneg_left _ hF0
    have : ∑ m ∈ I, ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) * (C m r).re ≤
        ∑ r ∈ Ico 1 R, ‖∑ m ∈ I, C m r‖ := by
      rw [sum_comm]
      refine sum_le_sum (fun r hr => ?_)
      rw [← mul_sum, ← Complex.re_sum]
      exact UstarTypeIIa.weight_re_le (mem_Ico.1 hr).2 _
    linarith
  -- (4)–(6) each `r`
  set θ : ℕ → ℝ := fun r => ((a * r : ℤ) : ℝ) / ((K : ℕ) : ℝ) with hθ
  set G : ℕ → ℕ → ℝ := fun m n => ((m * n / Λ : ℕ) : ℝ) with hG
  have hGmono : ∀ m, Monotone (G m) := by
    intro m n n' hnn
    simp only [hG]
    exact_mod_cast Nat.div_le_div_right (Nat.mul_le_mul_left _ hnn)
  have hr_bound : ∀ r ∈ Ico 1 R, ‖∑ m ∈ I, C m r‖ ≤
      N' * vmin (M' : ℝ) (θ r) + 2 * (M' * (r * X)) := by
    intro r hr
    have hrR : r ≤ R := (mem_Ico.1 hr).2.le
    have e1 : ∑ m ∈ I, C m r = ∑ n ∈ J.filter (fun n => n + 1 * r ∈ J),
        β (n + r) * conj (β n) *
          ∑ m ∈ I, gB c a k ℓ (m * (n + r)) * conj (gB c a k ℓ (m * n)) := by
      simp only [hC]
      rw [sum_comm]
      refine sum_congr rfl (fun n _ => ?_)
      rw [mul_sum]; refine sum_congr rfl (fun m _ => ?_)
      simp only [hz, one_mul, map_mul]
      rw [show m * (n + r) = m * (n + r) from rfl]; ring
    rw [e1]
    have h2 : ‖∑ n ∈ J.filter (fun n => n + 1 * r ∈ J), β (n + r) * conj (β n) *
          ∑ m ∈ I, gB c a k ℓ (m * (n + r)) * conj (gB c a k ℓ (m * n))‖ ≤
        ∑ n ∈ J, (vmin (M' : ℝ) (θ r) + 2 * ∑ m ∈ I, (G m (n + r) - G m n)) := by
      refine (norm_sum_le _ _).trans ?_
      refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ J) (fun _ _ _ =>
        norm_nonneg _)) ?_
      refine sum_le_sum (fun n _ => ?_)
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      have hb : ‖β (n + r)‖ * ‖β n‖ ≤ 1 := by
        calc ‖β (n + r)‖ * ‖β n‖ ≤ 1 * 1 := mul_le_mul (hβ _) (hβ _) (norm_nonneg _) (by norm_num)
          _ = 1 := by norm_num
      have hin := inner_m_bound hc a k ℓ M' n r
      have hin0 : 0 ≤ ‖∑ m ∈ I, gB c a k ℓ (m * (n + r)) * conj (gB c a k ℓ (m * n))‖ :=
        norm_nonneg _
      calc _ ≤ 1 * ‖∑ m ∈ I, gB c a k ℓ (m * (n + r)) * conj (gB c a k ℓ (m * n))‖ :=
            mul_le_mul_of_nonneg_right hb hin0
        _ ≤ _ := by rw [one_mul]; exact hin
    refine h2.trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, hcardJ, ← mul_sum]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [sum_comm]
    have hm : ∀ m ∈ I, ∑ n ∈ J, (G m (n + r) - G m n) ≤ r * X := by
      intro m hm
      have hm2 : m ≤ 2 * M' := (mem_Ioc.1 hm).2
      have eJ : J = Ico (N' + 1) (2 * N' + 1) := by
        rw [hJ]; ext n; simp only [mem_Ioc, mem_Ico]; omega
      rw [eJ]
      refine (telescope_le (hGmono m) (N' + 1) (2 * N' + 1) r (by omega)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hd := div_sub_div_le (m * (N' + 1)) (m * (2 * N' + 1 + r)) Λ (by positivity)
      simp only [hG]
      refine hd.trans ?_
      rw [hX]
      have hmr : (m : ℝ) ≤ 2 * M' := by exact_mod_cast hm2
      have hrR' : (r : ℝ) ≤ R := by exact_mod_cast hrR
      have e : ((m * (2 * N' + 1 + r) : ℕ) : ℝ) - ((m * (N' + 1) : ℕ) : ℝ) = (m : ℝ) * (N' + r) := by
        push_cast; ring
      rw [e]
      gcongr
    calc ∑ m ∈ I, ∑ n ∈ J, (G m (n + r) - G m n) ≤ ∑ m ∈ I, (r * X) := sum_le_sum hm
      _ = M' * (r * X) := by rw [sum_const, nsmul_eq_mul, hcardI]
  -- (7) the sum over `r`
  have hres : ∑ r ∈ Ico 1 R, vmin (M' : ℝ) (θ r) ≤ K * (1 + Real.log K) := by
    obtain ⟨hnz, hinj⟩ := odd_residues ha k (Ico 1 R) (fun x hx => by
      rw [mem_Ico] at hx; exact ⟨hx.1, by omega⟩)
    have := sum_vmin_inj (Ico 1 R) a hK1 hM'0 hnz hinj
    simpa [hθ] using this
  have hrsum : ∑ r ∈ Ico 1 R, ‖∑ m ∈ I, C m r‖ ≤
      N' * (K * (1 + Real.log K)) + 2 * M' * R ^ 2 * X := by
    refine (sum_le_sum hr_bound).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    apply add_le_add (mul_le_mul_of_nonneg_left hres hN'0)
    have : ∀ r ∈ Ico 1 R, 2 * ((M' : ℝ) * (r * X)) ≤ 2 * M' * R * X := by
      intro r hr
      have : (r : ℝ) ≤ R := by exact_mod_cast (mem_Ico.1 hr).2.le
      have : (M' : ℝ) * (r * X) ≤ M' * (R * X) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hX0) hM'0
      linarith
    refine (sum_le_sum this).trans ?_
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    have : ((R - 1 : ℕ) : ℝ) ≤ R := by
      rw [Nat.cast_sub hR1]; simp
    have h0 : (0 : ℝ) ≤ 2 * M' * R * X := by positivity
    calc ((R - 1 : ℕ) : ℝ) * (2 * M' * R * X) ≤ R * (2 * M' * R * X) :=
          mul_le_mul_of_nonneg_right this h0
      _ = 2 * M' * R ^ 2 * X := by ring
  calc ‖∑ m ∈ I, α m * T m‖ ^ 2 ≤ M' * ∑ m ∈ I, ‖T m‖ ^ 2 := hCS
    _ ≤ M' * (F * (M' * N' + 2 * ∑ r ∈ Ico 1 R, ‖∑ m ∈ I, C m r‖)) :=
        mul_le_mul_of_nonneg_left hsum hM'0
    _ ≤ M' * (F * (M' * N' + 2 * (N' * (K * (1 + Real.log K)) + 2 * M' * R ^ 2 * X))) := by
        gcongr
    _ = _ := by rw [hF, hX]; ring

/-! ## Part 3. The numerics of the type II bound -/

theorem pow_le_pow_of_le' {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

/-- The bracket of the type II bound: with the choice of `ρ` of the paper,
`M'(N'+R)/R (M'N' + 2N'K(1+log K) + 2M'R²X) ≤ 100 · 4^L / 2^w`. -/
theorem typeII_num {σ σ' ρ k ℓ w lam L : ℕ} (hσ : 1 ≤ σ) (hσ' : 1 ≤ σ')
    (h1 : w ≤ ρ) (h2 : k + 2 + w + lam ≤ σ + ρ) (h3 : σ + ρ + w ≤ ℓ) (h4 : ρ + 5 + w ≤ σ')
    (h5 : σ + σ' ≤ L + 3) (hkL : k ≤ L) (hlam : L + 1 ≤ 2 ^ lam) :
    ((2 ^ (σ - 1) : ℕ) : ℝ) * ((((2 ^ (σ' - 1) : ℕ) : ℝ) + ((2 ^ ρ : ℕ) : ℝ)) / ((2 ^ ρ : ℕ) : ℝ)) *
        (((2 ^ (σ - 1) : ℕ) : ℝ) * ((2 ^ (σ' - 1) : ℕ) : ℝ) +
          2 * (((2 ^ (σ' - 1) : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * (1 + Real.log ((2 ^ k : ℕ) : ℝ))) +
            2 * ((2 ^ (σ - 1) : ℕ) : ℝ) * ((2 ^ ρ : ℕ) : ℝ) ^ 2 *
              (2 * ((2 ^ (σ - 1) : ℕ) : ℝ) * (((2 ^ (σ' - 1) : ℕ) : ℝ) + ((2 ^ ρ : ℕ) : ℝ)) /
                ((2 ^ ℓ : ℕ) : ℝ) + 1))) ≤
      100 * ((2 : ℝ) ^ L) ^ 2 / (2 : ℝ) ^ w := by
  push_cast
  set m : ℝ := (2 : ℝ) ^ (σ - 1) with hm
  set n : ℝ := (2 : ℝ) ^ (σ' - 1) with hn
  set r : ℝ := (2 : ℝ) ^ ρ with hr
  set K : ℝ := (2 : ℝ) ^ k with hK
  set Λ : ℝ := (2 : ℝ) ^ ℓ with hΛ
  set W : ℝ := (2 : ℝ) ^ w with hW
  set P : ℝ := (2 : ℝ) ^ lam with hP
  have hm0 : 0 < m := by positivity
  have hn0 : 0 < n := by positivity
  have hr0 : 0 < r := by positivity
  have hK0 : 0 < K := by positivity
  have hΛ0 : 0 < Λ := by positivity
  have hW0 : 0 < W := by positivity
  have f1 : W ≤ r := pow_le_pow_of_le' h1
  have f2 : 2 * K * W * P ≤ m * r := by
    have h := pow_le_pow_of_le' (show k + 1 + w + lam ≤ σ - 1 + ρ by omega)
    simp only [pow_add, pow_one] at h
    rw [hK, hW, hP, hm, hr]; linarith
  have f3 : 2 * m * r * W ≤ Λ := by
    have h := pow_le_pow_of_le' (show σ - 1 + ρ + w + 1 ≤ ℓ by omega)
    simp only [pow_add, pow_one] at h
    rw [hΛ, hW, hm, hr]; linarith
  have f4 : 16 * r * W ≤ n := by
    have h := pow_le_pow_of_le' (show ρ + w + 4 ≤ σ' - 1 by omega)
    simp only [pow_add] at h
    norm_num at h
    rw [hn, hW, hr]; linarith
  have f5 : m * n ≤ 2 * (2 : ℝ) ^ L := by
    have h := pow_le_pow_of_le' (show σ - 1 + (σ' - 1) ≤ L + 1 by omega)
    simp only [pow_add, pow_one] at h
    rw [hm, hn]; linarith
  have f6 : 1 + Real.log K ≤ P := by
    have hlog : Real.log K = k * Real.log 2 := by rw [hK, Real.log_pow]
    have hl2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hkr : (k : ℝ) ≤ L := by exact_mod_cast hkL
    have hP' : ((L + 1 : ℕ) : ℝ) ≤ P := by rw [hP]; exact_mod_cast hlam
    push_cast at hP'
    have : (k : ℝ) * Real.log 2 ≤ k := by
      have : (0 : ℝ) ≤ k := by positivity
      nlinarith
    linarith
  have hW1 : (1 : ℝ) ≤ W := one_le_pow₀ (by norm_num)
  have hrn : r ≤ n := by nlinarith
  -- the bracket
  have B2 : 2 * (n * (K * (1 + Real.log K))) ≤ m * n * r / W := by
    rw [le_div_iff₀ hW0]
    have e1 : K * (1 + Real.log K) ≤ K * P := mul_le_mul_of_nonneg_left f6 hK0.le
    have e2 : 2 * (n * (K * (1 + Real.log K))) * W ≤ 2 * (n * (K * P)) * W := by
      have : 0 ≤ 2 * n * W := by positivity
      nlinarith
    have e3 : 2 * (n * (K * P)) * W = n * (2 * K * W * P) := by ring
    have e4 : n * (2 * K * W * P) ≤ n * (m * r) := mul_le_mul_of_nonneg_left f2 hn0.le
    nlinarith
  have B3 : 2 * m * r ^ 2 * (2 * m * (n + r) / Λ + 1) ≤ 4 * m * n * r / W + m * n * r / (8 * W) := by
    have e1 : 2 * m * (n + r) / Λ ≤ 4 * m * n / Λ := by
      apply div_le_div_of_nonneg_right _ hΛ0.le; nlinarith
    have e2 : 2 * m * r ^ 2 * (4 * m * n / Λ) ≤ 4 * m * n * r / W := by
      rw [show 2 * m * r ^ 2 * (4 * m * n / Λ) = 8 * m * n * r * (m * r) / Λ by ring,
        div_le_div_iff₀ hΛ0 hW0]
      have h := mul_le_mul_of_nonneg_left f3 (by positivity : (0 : ℝ) ≤ 4 * m * n * r)
      calc 8 * m * n * r * (m * r) * W = 4 * m * n * r * (2 * m * r * W) := by ring
        _ ≤ 4 * m * n * r * Λ := h
    have e3 : 2 * m * r ^ 2 ≤ m * n * r / (8 * W) := by
      rw [le_div_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_left f4 (by positivity : (0 : ℝ) ≤ m * r)
      calc 2 * m * r ^ 2 * (8 * W) = m * r * (16 * r * W) := by ring
        _ ≤ m * r * n := h
        _ = m * n * r := by ring
    have h4 : 2 * m * r ^ 2 * (2 * m * (n + r) / Λ + 1) ≤ 2 * m * r ^ 2 * (4 * m * n / Λ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc 2 * m * r ^ 2 * (2 * m * (n + r) / Λ + 1) ≤ 2 * m * r ^ 2 * (4 * m * n / Λ + 1) := h4
      _ = 2 * m * r ^ 2 * (4 * m * n / Λ) + 2 * m * r ^ 2 := by ring
      _ ≤ _ := add_le_add e2 e3
  have hbr : m * n + 2 * (n * (K * (1 + Real.log K)) +
      2 * m * r ^ 2 * (2 * m * (n + r) / Λ + 1)) ≤ m * n * (1 + 10 * r / W) := by
    have : m * n * r / W + 2 * (4 * m * n * r / W + m * n * r / (8 * W)) ≤ m * n * (10 * r / W) := by
      rw [show m * n * (10 * r / W) = 10 * (m * n * r / W) by ring,
        show 4 * m * n * r / W = 4 * (m * n * r / W) by ring,
        show m * n * r / (8 * W) = (m * n * r / W) / 8 by field_simp]
      have : 0 ≤ m * n * r / W := by positivity
      linarith
    have e : m * n * (1 + 10 * r / W) = m * n + m * n * (10 * r / W) := by ring
    rw [e]
    linarith
  have hF : (n + r) / r ≤ 2 * n / r := by
    apply div_le_div_of_nonneg_right _ hr0.le; linarith
  have hbr0 : 0 ≤ m * n + 2 * (n * (K * (1 + Real.log K)) +
      2 * m * r ^ 2 * (2 * m * (n + r) / Λ + 1)) := by
    have : 0 ≤ 1 + Real.log K := by
      have : 0 ≤ Real.log K := Real.log_nonneg (one_le_pow₀ (by norm_num)); linarith
    positivity
  calc m * ((n + r) / r) * (m * n + 2 * (n * (K * (1 + Real.log K)) +
        2 * m * r ^ 2 * (2 * m * (n + r) / Λ + 1)))
      ≤ m * (2 * n / r) * (m * n * (1 + 10 * r / W)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hF hm0.le) hbr hbr0 (by positivity)
    _ = 2 * (m * n) ^ 2 * (1 / r + 10 / W) := by field_simp
    _ ≤ 2 * (m * n) ^ 2 * (11 / W) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : 1 / r ≤ 1 / W := one_div_le_one_div_of_le hW0 f1
        have : 10 / W = 10 * (1 / W) := by ring
        have : 11 / W = 11 * (1 / W) := by ring
        linarith
    _ ≤ 2 * (2 * (2 : ℝ) ^ L) ^ 2 * (11 / W) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : 0 ≤ m * n := by positivity
        nlinarith
    _ ≤ 100 * ((2 : ℝ) ^ L) ^ 2 / W := by
        rw [show 2 * (2 * (2 : ℝ) ^ L) ^ 2 * (11 / W) = 88 * ((2 : ℝ) ^ L) ^ 2 / W by ring]
        apply div_le_div_of_nonneg_right _ hW0.le
        nlinarith [sq_nonneg ((2 : ℝ) ^ L)]

/-! ## Part 4. The type II hypothesis of Lemma 6.4 for `g` -/

/-- `λ_L = ⌈log₂(L+1)⌉`. -/
def lamL (L : ℕ) : ℕ := Nat.clog 2 (L + 1)

theorem le_two_pow_lamL (L : ℕ) : L + 1 ≤ 2 ^ lamL L := Nat.le_pow_clog (by norm_num) _

theorem eight_mul_le_two_pow : ∀ q : ℕ, 12 ≤ q → 8 * q + 8 ≤ 2 ^ q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih => rw [pow_succ]; omega

theorem lamL_le {L : ℕ} (hL : 100 ≤ L) : lamL L ≤ L / 8 := by
  unfold lamL
  apply Nat.clog_le_of_le_pow
  have := eight_mul_le_two_pow (L / 8) (by omega)
  omega

theorem rpow_sq_eq (L w : ℕ) :
    ((2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ L) ^ 2 / (2 : ℝ) ^ w := by
  rw [← Real.rpow_mul_natCast (by norm_num), show ((L : ℝ) - (w : ℝ) / 2) * ((2 : ℕ) : ℝ) =
    ((2 * L : ℕ) : ℝ) - (w : ℝ) by push_cast; ring, Real.rpow_sub (by norm_num),
    Real.rpow_natCast, Real.rpow_natCast, pow_mul']

/-- **The type II hypothesis** ((`P5:L3-hyp`), Lemma 6.4 of MU26) for `g(n) = c(T(n)) e(an/2^k)`,
`x = 2^L`, with `V = 10 · 2^{L - w/2}` (the paper has `V = 7.3 · 2^{L-w/2}`; Lean's `PairOK`
admits `μ+ν ≤ L+3` in place of the paper's `L+2`, which costs a factor `2`, partly recovered by
counting the pairs with `T(mn+mr) ≠ T(mn)` by telescoping). -/
theorem hypL3_g {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ = 1) {a : ℤ} (ha : Odd a) {L w ℓ k : ℕ}
    (hL : 100 ≤ L) (hw1 : 1 ≤ w) (hwL : 20 * w ≤ L) (hℓ : (L : ℝ) / 2 + 2 + 2 * w ≤ ℓ)
    (hwk : w ≤ k) (hk1 : k + 2 * w + lamL L + 2 ≤ ℓ) (hk2 : k + 2 * w + lamL L + 9 ≤ L) :
    UstarBlock.HypL3 (gB c a k ℓ) ((2 : ℝ) ^ L) (10 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2)) := by
  intro μ ν hpair b hb
  obtain ⟨hμ1, hν1, hr1, hr2, hs1, hs2⟩ := hpair
  have hlogb : Real.logb 2 ((2 : ℝ) ^ L) = L := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hlogb] at hs1 hs2
  have hs1' : L ≤ μ + ν + 2 := by
    have : (L : ℝ) ≤ ((μ + ν + 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hs2' : μ + ν ≤ L + 3 := by
    have : ((μ + ν : ℕ) : ℝ) ≤ ((L + 3 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hℓ' : L + 4 + 4 * w ≤ 2 * ℓ := by
    have : ((L + 4 + 4 * w : ℕ) : ℝ) ≤ ((2 * ℓ : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hlam := lamL_le hL
  -- both `μ` and `ν` are at least `0.26(L-2) ≥ 2 + w + λ_L`
  have hmin : ∀ p : ℕ, 0.26 * ((μ : ℝ) + ν) ≤ p → 2 + w + lamL L ≤ p := by
    intro p hp
    have h1 : ((L : ℕ) : ℝ) ≤ μ + ν + 2 := by exact_mod_cast hs1'
    have h2 : ((20 * w : ℕ) : ℝ) ≤ L := by exact_mod_cast hwL
    have h3 : ((8 * lamL L : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : 8 * lamL L ≤ L)
    have h4 : (100 : ℝ) ≤ L := by exact_mod_cast hL
    push_cast at h2 h3
    have : ((2 + w + lamL L : ℕ) : ℝ) ≤ p := by push_cast; linarith
    exact_mod_cast this
  have hμ0 : 0.26 * ((μ : ℝ) + ν) ≤ μ := hr1
  have hν0 : 0.26 * ((μ : ℝ) + ν) ≤ ν := by linarith
  have hμm := hmin μ hμ0
  have hνm := hmin ν hν0
  -- the bilinear form
  obtain ⟨α, hα, he⟩ := UstarBlock.phase (Ioc (2 ^ (μ - 1)) (2 ^ μ)) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => le_rfl)
    (fun m => ∑ n ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν), b n * gB c a k ℓ (m * n))
  simp only [one_mul] at he
  rw [he]
  have hV0 : (0 : ℝ) ≤ 10 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2) := by positivity
  -- the core estimate for an ordered pair `(σ, σ')`
  have key : ∀ σ σ' : ℕ, 1 ≤ σ → 1 ≤ σ' → σ ≤ σ' → σ + σ' ≤ L + 3 → L ≤ σ + σ' + 2 →
      2 + w + lamL L ≤ σ → ∀ A B : ℕ → ℂ, (∀ m, ‖A m‖ ≤ 1) → (∀ n, ‖B n‖ ≤ 1) →
      ‖∑ m ∈ Ioc (2 ^ (σ - 1)) (2 ^ σ), ∑ n ∈ Ioc (2 ^ (σ' - 1)) (2 ^ σ'),
        A m * B n * gB c a k ℓ (m * n)‖ ≤ 10 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2) := by
    intro σ σ' hσ hσ' hle hsum1 hsum2 hσm A B hA hB
    set ρ := max w (k + 2 + w + lamL L - σ) with hρ
    have hρk : ρ ≤ k := max_le hwk (by omega)
    have hcore := typeII_core hc ha (ℓ := ℓ) hσ hσ' hρk A B hA hB
    have hnum := typeII_num (σ := σ) (σ' := σ') (ρ := ρ) (k := k) (ℓ := ℓ) (w := w)
      (lam := lamL L) (L := L) hσ hσ' (le_max_left _ _) (by omega)
      (by rcases le_total w (k + 2 + w + lamL L - σ) with h | h
          · rw [hρ, max_eq_right h]; omega
          · rw [hρ, max_eq_left h]; omega)
      (by rcases le_total w (k + 2 + w + lamL L - σ) with h | h
          · rw [hρ, max_eq_right h]; omega
          · rw [hρ, max_eq_left h]; omega)
      hsum1 (by omega) (le_two_pow_lamL L)
    have h2 := hcore.trans hnum
    have h3 : 100 * ((2 : ℝ) ^ L) ^ 2 / (2 : ℝ) ^ w =
        (10 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, rpow_sq_eq]; ring
    rw [h3] at h2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hV0 two_ne_zero).1 h2
  have e1 : ∑ m ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ), α m *
      ∑ n ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν), b n * gB c a k ℓ (m * n) =
      ∑ m ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ), ∑ n ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν),
        α m * b n * gB c a k ℓ (m * n) := by
    refine sum_congr rfl (fun m _ => ?_); rw [mul_sum]
    refine sum_congr rfl (fun n _ => ?_); ring
  rw [e1]
  rcases le_total μ ν with hle | hle
  · exact key μ ν hμ1 hν1 hle hs2' hs1' hμm α b hα hb
  · have e2 : ∑ m ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ), ∑ n ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν),
        α m * b n * gB c a k ℓ (m * n) =
        ∑ n ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν), ∑ m ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ),
          b n * α m * gB c a k ℓ (n * m) := by
      rw [sum_comm]
      refine sum_congr rfl (fun n _ => sum_congr rfl (fun m _ => ?_))
      rw [mul_comm n m]; ring
    rw [e2]
    exact key ν μ hν1 hμ1 hle (by omega) (by omega) hνm b α hb hα

/-! ## Part 5. Type I sums for `g` -/

theorem prefix_eq (m N1 N2 Y : ℕ) (hm : 1 ≤ m) :
    (Ioc N1 N2).filter (fun n => m * n < Y) = Ioc N1 (min N2 ((Y - 1) / m)) := by
  ext n
  simp only [mem_filter, mem_Ioc, le_min_iff]
  rcases Nat.eq_zero_or_pos Y with hY | hY
  · subst hY; simp; intro h1 _; omega
  · have : n ≤ (Y - 1) / m ↔ m * n < Y := by
      rw [Nat.le_div_iff_mul_le (by omega), mul_comm n m]; omega
    rw [this]; tauto

theorem cast_sub_le_of_le {x y : ℕ} {B : ℝ} (h : (y : ℝ) - x ≤ B) (hB : 0 ≤ B) :
    ((y - x : ℕ) : ℝ) ≤ B := by
  rcases le_total x y with hxy | hxy
  · rw [Nat.cast_sub hxy]; exact h
  · rw [Nat.sub_eq_zero_of_le hxy]; simpa using hB

open DigitSums.D11Quadrants in
/-- One fibre `T(mn) = t` of the type I sum: `|Σ_{n: T(mn)=t} g(mn)| ≤ 2 min(2^ℓ/m + 1, 1/(2‖am/2^k‖))`. -/
theorem fibre_bound {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ ≤ 1) (a : ℤ) (k ℓ : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (N1 N2 t : ℕ) :
    ‖∑ n ∈ (Ioc N1 N2).filter (fun n => m * n / 2 ^ ℓ = t), gB c a k ℓ (m * n)‖ ≤
      2 * vmin ((2 : ℝ) ^ ℓ / m + 1) (((a * m : ℤ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by
  set Λ : ℕ := 2 ^ ℓ with hΛ
  set θ : ℝ := ((a * m : ℤ) : ℝ) / ((2 ^ k : ℕ) : ℝ) with hθ
  set Fb := (Ioc N1 N2).filter (fun n => m * n / 2 ^ ℓ = t) with hFb
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hΛ1 : 1 ≤ Λ := Nat.one_le_two_pow
  have hval : ∀ n ∈ Fb, gB c a k ℓ (m * n) = c t * ee ((n : ℝ) * θ) := by
    intro n hn
    have ht := (mem_filter.1 hn).2
    unfold gB; rw [ht]; congr 2; rw [hθ]; push_cast; ring
  rw [sum_congr rfl hval, ← mul_sum, norm_mul]
  have hc1 := hc t
  refine le_trans (mul_le_of_le_one_left (norm_nonneg _) hc1) ?_
  -- the fibre as a difference of two prefixes
  set P : ℕ → Finset ℕ := fun Y => (Ioc N1 N2).filter (fun n => m * n < Y) with hP
  have hFbeq : Fb = P ((t + 1) * Λ) \ P (t * Λ) := by
    ext n
    simp only [hFb, hP, mem_filter, mem_sdiff, hΛ, D5E34.div_eq_iff_two_pow]
    constructor
    · rintro ⟨hn, h1, h2⟩; exact ⟨⟨hn, by nlinarith⟩, fun h => by omega⟩
    · rintro ⟨⟨hn, h1⟩, h2⟩
      refine ⟨hn, ?_, by nlinarith⟩
      by_contra h; exact h2 ⟨hn, by omega⟩
  have hsub : P (t * Λ) ⊆ P ((t + 1) * Λ) := by
    intro n; simp only [hP, mem_filter]
    rintro ⟨hn, h⟩; exact ⟨hn, lt_of_lt_of_le h (Nat.mul_le_mul_right _ (by omega))⟩
  -- (a) the trivial bound
  have htriv : ‖∑ n ∈ Fb, ee ((n : ℝ) * θ)‖ ≤ (2 : ℝ) ^ ℓ / m + 1 := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_ee, sum_const, nsmul_eq_mul, mul_one]
    have hsubI : Fb ⊆ Ioc ((t * Λ - 1) / m) (((t + 1) * Λ - 1) / m) := by
      intro n hn
      rw [hFbeq, mem_sdiff] at hn
      obtain ⟨h2, h1⟩ := hn
      simp only [hP, mem_filter, not_and, not_lt] at h1 h2
      have hn1 := mem_Ioc.1 h2.1
      rw [mem_Ioc]
      constructor
      · rw [Nat.div_lt_iff_lt_mul hm]
        have h3 := h1 h2.1
        have hn0 : 1 ≤ n := by omega
        have : 1 ≤ n * m := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
        rw [mul_comm n m] at this ⊢; omega
      · rw [Nat.le_div_iff_mul_le hm, mul_comm n m]
        exact Nat.le_sub_one_of_lt h2.2
    refine le_trans (Nat.cast_le.2 (card_le_card hsubI)) ?_
    rw [Nat.card_Ioc]
    have hd := div_sub_div_le (t * Λ - 1) ((t + 1) * Λ - 1) m hm
    have hyx : ((((t + 1) * Λ - 1 : ℕ)) : ℝ) - ((t * Λ - 1 : ℕ) : ℝ) ≤ Λ := by
      have e1 : ((((t + 1) * Λ - 1 : ℕ)) : ℝ) = (t + 1) * Λ - 1 := by
        rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
      have e2 : (t : ℝ) * Λ - 1 ≤ ((t * Λ - 1 : ℕ) : ℝ) := by
        rcases Nat.eq_zero_or_pos (t * Λ) with h0 | h0
        · rw [h0]; simp
          have : ((t * Λ : ℕ) : ℝ) = 0 := by exact_mod_cast h0
          push_cast at this; linarith
        · rw [Nat.cast_sub h0]; push_cast; linarith
      rw [e1]; linarith
    have hΛr : ((Λ : ℕ) : ℝ) = (2 : ℝ) ^ ℓ := by rw [hΛ]; push_cast; rfl
    apply cast_sub_le_of_le _ (by positivity)
    refine hd.trans ?_
    rw [← hΛr]
    have : ((((t + 1) * Λ - 1 : ℕ)) : ℝ) - ((t * Λ - 1 : ℕ) : ℝ) ≤ Λ := hyx
    gcongr
  -- (b) two geometric sums
  have hpre : ∀ Y, ‖∑ n ∈ P Y, ee ((n : ℝ) * θ)‖ ≤ vmin ((N2 : ℝ) + Y) θ := by
    intro Y
    show ‖∑ n ∈ (Ioc N1 N2).filter (fun n => m * n < Y), ee ((n : ℝ) * θ)‖ ≤ _
    rw [prefix_eq m N1 N2 Y hm]
    refine (geom_Ioc_vmin _ _ θ).trans (vmin_mono ?_ θ)
    have : ((min N2 ((Y - 1) / m) - N1 : ℕ) : ℝ) ≤ N2 := by
      exact_mod_cast (show min N2 ((Y - 1) / m) - N1 ≤ N2 by omega)
    have : (0 : ℝ) ≤ Y := by positivity
    linarith
  have hdiff : ∑ n ∈ Fb, ee ((n : ℝ) * θ) =
      ∑ n ∈ P ((t + 1) * Λ), ee ((n : ℝ) * θ) - ∑ n ∈ P (t * Λ), ee ((n : ℝ) * θ) := by
    rw [hFbeq, sum_sdiff_eq_sub hsub]
  have hb1 := hpre ((t + 1) * Λ)
  have hb2 := hpre (t * Λ)
  set Y0 : ℝ := (2 : ℝ) ^ ℓ / m + 1 with hY0
  have hY0 : 0 ≤ Y0 := by positivity
  unfold vmin at hb1 hb2 ⊢
  split_ifs at hb1 hb2 ⊢ with hd
  · linarith
  · have hb : ‖∑ n ∈ Fb, ee ((n : ℝ) * θ)‖ ≤ 2 * (1 / (2 * dist0 θ)) := by
      rw [hdiff]
      refine (norm_sub_le _ _).trans ?_
      have := min_le_right ((N2 : ℝ) + ((t + 1) * Λ : ℕ)) (1 / (2 * dist0 θ))
      have := min_le_right ((N2 : ℝ) + (t * Λ : ℕ)) (1 / (2 * dist0 θ))
      linarith
    rcases min_cases Y0 (1 / (2 * dist0 θ)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

open DigitSums.D11Quadrants in
/-- The sum over one `m`: split by `t = T(mn) ≤ 2^{L-ℓ}` and use `fibre_bound`. -/
theorem m_bound_B {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ ≤ 1) (a : ℤ) (k : ℕ) {ℓ L : ℕ} (hℓL : ℓ ≤ L)
    {m : ℕ} (hm : 1 ≤ m) (N1 N2 : ℕ) (hN2 : m * N2 ≤ 2 ^ L) :
    ‖∑ n ∈ Ioc N1 N2, gB c a k ℓ (m * n)‖ ≤
      ((2 : ℝ) ^ (L - ℓ) + 1) *
        (2 * vmin ((2 : ℝ) ^ ℓ / m + 1) (((a * m : ℤ) : ℝ) / ((2 ^ k : ℕ) : ℝ))) := by
  have hmaps : ∀ n ∈ Ioc N1 N2, m * n / 2 ^ ℓ ∈ range (2 ^ (L - ℓ) + 1) := by
    intro n hn
    rw [mem_Ioc] at hn
    rw [mem_range, Nat.lt_succ_iff]
    calc m * n / 2 ^ ℓ ≤ 2 ^ L / 2 ^ ℓ :=
          Nat.div_le_div_right ((Nat.mul_le_mul_left _ hn.2).trans hN2)
      _ = 2 ^ (L - ℓ) := Nat.pow_div hℓL (by norm_num)
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (fun t _ => fibre_bound hc a k ℓ hm N1 N2 t)).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

theorem rpow_le_D {n : ℕ} {E : ℝ} (h : (n : ℝ) ≤ E) : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ E := by
  rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

open DigitSums.D11Quadrants in
/-- **The type I hypothesis** ((`I_x`), Lemma 6.1 of MU26) for `g(n) = c(T(n)) e(an/2^k)`,
`x = 2^L`, with `U_I = 4L · 2^{L-w/2}` (the paper has `U_I ≤ 2^{L+3-w}`). -/
theorem hypT1_g {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ ≤ 1) {a : ℤ} (ha : Odd a) {L w ℓ k : ℕ}
    (hL : 100 ≤ L) (hwL : 20 * w ≤ L) (hℓ : (L : ℝ) / 2 + 2 + 2 * w ≤ ℓ) (hℓL : ℓ ≤ L)
    (hwk : w ≤ k) (hk1 : k + 2 * w + lamL L + 2 ≤ ℓ) :
    UstarBlock.HypT1 (gB c a k ℓ) ((2 : ℝ) ^ L)
      (4 * L * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2)) := by
  intro M hM1 hM2 t _
  set x : ℝ := (2 : ℝ) ^ L with hx
  set D : ℝ := (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2) with hD
  set A : ℕ := L - ℓ with hA
  set K : ℕ := 2 ^ k with hK
  set Y : ℝ := (2 : ℝ) ^ (ℓ + 1) / M + 1 with hY
  set θ : ℕ → ℝ := fun m => ((a * m : ℤ) : ℝ) / ((K : ℕ) : ℝ) with hθ
  have hM0 : (0 : ℝ) < M := by linarith
  have hY0 : 0 ≤ Y := by positivity
  have hK1 : 1 ≤ K := Nat.one_le_two_pow
  have hLr : (100 : ℝ) ≤ L := by exact_mod_cast hL
  have hD0 : 0 < D := by positivity
  have hℓ' : L + 4 + 4 * w ≤ 2 * ℓ := by
    have : ((L + 4 + 4 * w : ℕ) : ℝ) ≤ ((2 * ℓ : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  -- per `m`
  have hper : ∀ m ∈ dyad M, ‖∑ n ∈ Ioc ⌊t m⌋₊ ⌊x / m⌋₊, gB c a k ℓ (m * n)‖ ≤
      ((2 : ℝ) ^ A + 1) * (2 * vmin Y (θ m)) := by
    intro m hm
    have hmd := (mem_dyad (by linarith) m).1 hm
    have hm0 : (0 : ℝ) < m := by have := hmd.1; linarith [show (0 : ℝ) < M / 2 by positivity]
    have hm1 : 1 ≤ m := by exact_mod_cast (show (0 : ℝ) < m from hm0)
    have hN2 : m * ⌊x / m⌋₊ ≤ 2 ^ L := by
      have h1 : (⌊x / m⌋₊ : ℝ) ≤ x / m := Nat.floor_le (by positivity)
      have : ((m * ⌊x / m⌋₊ : ℕ) : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by
        push_cast
        calc (m : ℝ) * ⌊x / m⌋₊ ≤ m * (x / m) := mul_le_mul_of_nonneg_left h1 hm0.le
          _ = (2 : ℝ) ^ L := by rw [hx]; field_simp
      exact_mod_cast this
    refine (m_bound_B hc a k hℓL hm1 _ _ hN2).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply vmin_mono _ (θ m)
    have : (2 : ℝ) ^ ℓ / m ≤ (2 : ℝ) ^ (ℓ + 1) / M := by
      rw [div_le_div_iff₀ hm0 hM0, pow_succ]
      have := hmd.1
      have : (0 : ℝ) ≤ 2 ^ ℓ := by positivity
      nlinarith
    linarith
  refine (sum_le_sum hper).trans ?_
  rw [← mul_sum, ← mul_sum]
  have hA1 : (2 : ℝ) ^ A + 1 ≤ 2 * (2 : ℝ) ^ A := by
    have : (1 : ℝ) ≤ 2 ^ A := one_le_pow₀ (by norm_num); linarith
  have hlogK : 1 + Real.log K ≤ (2 : ℝ) ^ lamL L := by
    have hlog : Real.log K = k * Real.log 2 := by rw [hK]; push_cast; rw [Real.log_pow]
    have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hkL : (k : ℝ) ≤ L := by exact_mod_cast (show k ≤ L by omega)
    have hP' : ((L + 1 : ℕ) : ℝ) ≤ ((2 ^ lamL L : ℕ) : ℝ) := by exact_mod_cast le_two_pow_lamL L
    push_cast at hP'
    have : (k : ℝ) * Real.log 2 ≤ k := by
      have : (0 : ℝ) ≤ k := by positivity
      nlinarith
    linarith
  have hlogK0 : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK1)
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  rcases lt_or_ge M (K : ℝ) with hMK | hMK
  · -- `M < 2^k`: distinct non-zero residues
    have hres : ∑ m ∈ dyad M, vmin Y (θ m) ≤ K * (1 + Real.log K) := by
      obtain ⟨hnz, hinj⟩ := odd_residues ha k (dyad M) (fun m hm => by
        have hmd := (mem_dyad (by linarith) m).1 hm
        have hm0 : (0 : ℝ) < m := by linarith [show (0 : ℝ) < M / 2 by positivity]
        refine ⟨by exact_mod_cast hm0, ?_⟩
        have : (m : ℝ) < ((2 ^ k : ℕ) : ℝ) := by linarith
        exact_mod_cast this)
      exact sum_vmin_inj (dyad M) a hK1 hY0 hnz hinj
    have hexp : ((A + k + lamL L + 2 : ℕ) : ℝ) ≤ (L : ℝ) - (w : ℝ) / 2 := by
      have : A + k + lamL L + 2 + 2 * w ≤ L := by omega
      have : ((A + k + lamL L + 2 + 2 * w : ℕ) : ℝ) ≤ L := by exact_mod_cast this
      push_cast at this ⊢
      have : (0 : ℝ) ≤ w := by positivity
      linarith
    have hpow := rpow_le_D hexp
    rw [pow_add, pow_add, pow_add] at hpow
    calc ((2 : ℝ) ^ A + 1) * (2 * ∑ m ∈ dyad M, vmin Y (θ m))
        ≤ (2 * (2 : ℝ) ^ A) * (2 * (K * (1 + Real.log K))) := by
          apply mul_le_mul hA1 (by linarith) (by
            have := sum_nonneg (fun m (_ : m ∈ dyad M) => vmin_nonneg Y (θ m) hY0); positivity)
            (by positivity)
      _ ≤ (2 * (2 : ℝ) ^ A) * (2 * (K * (2 : ℝ) ^ lamL L)) := by gcongr
      _ = (2 : ℝ) ^ A * (2 : ℝ) ^ k * (2 : ℝ) ^ lamL L * (2 : ℝ) ^ 2 := by
          rw [hK]; push_cast; ring
      _ ≤ D := hpow
      _ ≤ 4 * L * D := by nlinarith
  · -- `M ≥ 2^k`: blocks of `2^k` consecutive `m`
    set N : ℕ := (dyad M).card with hN
    set n₀ : ℤ := (⌊M / 2⌋₊ : ℤ) + 1 with hn₀
    have hdy : dyad M = (range N).map ⟨fun j => ⌊M / 2⌋₊ + 1 + j,
        add_right_injective (⌊M / 2⌋₊ + 1)⟩ := by
      have h2 := UstarTypeIIa.floor_half_le (show (0 : ℝ) ≤ M by linarith)
      ext n; simp only [mem_map, mem_range, Function.Embedding.coeFn_mk, dyad, mem_Ioc, hN,
        Nat.card_Ioc]
      constructor
      · rintro ⟨h3, h4⟩; exact ⟨n - (⌊M / 2⌋₊ + 1), by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    have hlin : ∑ m ∈ dyad M, vmin Y (θ m) ≤ ((N : ℝ) / K + 1) * (Y + K * (1 + Real.log K)) := by
      have hcop : IsCoprime a ((K : ℕ) : ℤ) := by
        rw [hK]; push_cast
        apply IsCoprime.pow_right
        obtain ⟨b, rfl⟩ := ha
        exact ⟨1, -b, by ring⟩
      have h := sum_vmin_linear a n₀ K hK1 hcop N Y hY0
      rw [hdy, sum_map]
      refine le_trans (le_of_eq ?_) h
      refine sum_congr rfl (fun j _ => ?_)
      simp only [Function.Embedding.coeFn_mk, hθ, hn₀]; congr 2
    have hNM : (N : ℝ) ≤ M / 2 + 1 := (Cnt1_card_dyad hM1).1.le
    have hfac : (N : ℝ) / K + 1 ≤ 3 * M / K := by
      rw [div_add_one (by positivity), div_le_div_iff_of_pos_right (by positivity)]
      linarith
    -- `2^A M ≤ 2^{L - w/2 - 2}`
    have hAM : (2 : ℝ) ^ A * M ≤ D / 4 := by
      have hM3 : M ≤ (2 : ℝ) ^ (0.3 * (L : ℝ)) := by
        rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hM2
        rw [mul_comm]; exact hM2
      have hA2 : ((2 * A : ℕ) : ℝ) ≤ (L : ℝ) - 4 - 4 * w := by
        have : 2 * A + 4 + 4 * w ≤ L := by omega
        have : ((2 * A + 4 + 4 * w : ℕ) : ℝ) ≤ L := by exact_mod_cast this
        push_cast at this ⊢; linarith
      push_cast at hA2
      calc (2 : ℝ) ^ A * M ≤ (2 : ℝ) ^ (A : ℝ) * (2 : ℝ) ^ (0.3 * (L : ℝ)) := by
            rw [Real.rpow_natCast]; exact mul_le_mul_of_nonneg_left hM3 (by positivity)
        _ = (2 : ℝ) ^ ((A : ℝ) + 0.3 * L) := by rw [Real.rpow_add (by norm_num)]
        _ ≤ (2 : ℝ) ^ (((L : ℝ) - (w : ℝ) / 2) - 2) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have : (0 : ℝ) ≤ w := by positivity
            have : ((20 * w : ℕ) : ℝ) ≤ L := by exact_mod_cast hwL
            push_cast at this
            linarith
        _ = D / 4 := by
            rw [Real.rpow_sub (by norm_num), hD]; norm_num
    have hLK : (2 : ℝ) ^ L / K ≤ D := by
      have h := rpow_le_D (n := L - w) (E := (L : ℝ) - (w : ℝ) / 2) (by
        rw [Nat.cast_sub (by omega)]; have : (0 : ℝ) ≤ w := by positivity
        linarith)
      have hsplit : (2 : ℝ) ^ L = (2 : ℝ) ^ (L - w) * (2 : ℝ) ^ w := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hKw : (2 : ℝ) ^ w ≤ K := by rw [hK]; push_cast; exact pow_le_pow_right₀ (by norm_num) hwk
      rw [div_le_iff₀ (by positivity), hsplit]
      calc (2 : ℝ) ^ (L - w) * 2 ^ w ≤ (2 : ℝ) ^ (L - w) * K :=
            mul_le_mul_of_nonneg_left hKw (by positivity)
        _ ≤ D * K := mul_le_mul_of_nonneg_right h (by positivity)
    have hAℓ : (2 : ℝ) ^ A * (2 : ℝ) ^ (ℓ + 1) = 2 * (2 : ℝ) ^ L := by
      rw [← pow_add, show A + (ℓ + 1) = L + 1 by omega, pow_succ]; ring
    have hsum0 : 0 ≤ ∑ m ∈ dyad M, vmin Y (θ m) :=
      sum_nonneg (fun m _ => vmin_nonneg Y (θ m) hY0)
    have hlogL : 1 + Real.log K ≤ L + 1 := by
      have hlog : Real.log K = k * Real.log 2 := by rw [hK]; push_cast; rw [Real.log_pow]
      have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      have hkL : (k : ℝ) ≤ L := by exact_mod_cast (show k ≤ L by omega)
      have : (k : ℝ) * Real.log 2 ≤ k := by
        have : (0 : ℝ) ≤ k := by positivity
        nlinarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
      linarith
    calc ((2 : ℝ) ^ A + 1) * (2 * ∑ m ∈ dyad M, vmin Y (θ m))
        ≤ (2 * (2 : ℝ) ^ A) * (2 * ((3 * M / K) * (Y + K * (1 + Real.log K)))) := by
          apply mul_le_mul hA1 _ (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          refine hlin.trans (mul_le_mul_of_nonneg_right hfac (by positivity))
      _ = 12 * ((2 : ℝ) ^ A * (2 : ℝ) ^ (ℓ + 1)) / K + 12 * ((2 : ℝ) ^ A * M) / K +
            12 * ((2 : ℝ) ^ A * M) * (1 + Real.log K) := by
          rw [hY]; field_simp; ring
      _ ≤ 24 * D + 12 * (D / 4) + 12 * (D / 4) * (L + 1) := by
          rw [hAℓ]
          have h1 : 12 * (2 * (2 : ℝ) ^ L) / K ≤ 24 * D := by
            rw [show 12 * (2 * (2 : ℝ) ^ L) / K = 24 * ((2 : ℝ) ^ L / K) by ring]; linarith
          have h2 : 12 * ((2 : ℝ) ^ A * M) / K ≤ 12 * (D / 4) := by
            rw [div_le_iff₀ (by positivity)]
            have : 0 ≤ (2 : ℝ) ^ A * M := by positivity
            nlinarith
          have h3 : 12 * ((2 : ℝ) ^ A * M) * (1 + Real.log K) ≤ 12 * (D / 4) * (L + 1) := by
            have : 0 ≤ (2 : ℝ) ^ A * M := by positivity
            apply mul_le_mul (by linarith) hlogL (by linarith) (by positivity)
          linarith
      _ ≤ 4 * L * D := by nlinarith

/-! ## Part 6. Theorem `thm:e34-B` -/

/-- `thm:e34-B` for `|c| = 1`, with the sum over `UstarTools.dyad (2^L)`. -/
theorem e34B_unit {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ = 1) {a : ℤ} (ha : Odd a) {L w ℓ k : ℕ}
    (hL : 100 ≤ L) (hw1 : 1 ≤ w) (hwL : 20 * w ≤ L) (hℓ : (L : ℝ) / 2 + 2 + 2 * w ≤ ℓ)
    (hℓL : ℓ ≤ L) (hwk : w ≤ k) (hk1 : k + 2 * w + lamL L + 2 ≤ ℓ)
    (hk2 : k + 2 * w + lamL L + 9 ≤ L) :
    ‖∑ n ∈ dyad ((2 : ℝ) ^ L), (ArithmeticFunction.vonMangoldt n : ℂ) * gB c a k ℓ n‖ ≤
      30 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2) := by
  set x : ℝ := (2 : ℝ) ^ L with hx
  set D : ℝ := (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2) with hD
  have hLr : (100 : ℝ) ≤ L := by exact_mod_cast hL
  have hD0 : 0 < D := by positivity
  have hT1 := hypT1_g (fun t => (hc t).le) ha hL hwL hℓ hℓL hwk hk1
  have hL3 := hypL3_g hc ha hL hw1 hwL hℓ hwk hk1 hk2
  have hframe := e34A_frame (gB c a k ℓ) (x := x) (pow_le_pow_right₀ (by norm_num) (by omega))
    (by positivity) (by positivity) hT1 hL3
  have hlogb : Real.logb 2 x = L := by
    rw [hx, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hlogx : Real.log x = L * Real.log 2 := by rw [hx, Real.log_pow]
  have hlog2x : Real.log (2 * x) = (L + 1) * Real.log 2 := by
    rw [hx, show (2 : ℝ) * 2 ^ L = 2 ^ (L + 1) by ring, Real.log_pow]; push_cast; ring
  have hpi := Real.pi_gt_d2
  have hl2 := D5E34.log_two_lt'
  have hl2' := D5E34.log_two_gt'
  have hII : 12 / π * (1 + Real.log (2 * x)) * (10 * D) ≤ 28 * L * D := by
    rw [hlog2x]
    have e1 : 12 / π * (1 + ((L : ℝ) + 1) * Real.log 2) ≤ 2.72 * L := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    calc 12 / π * (1 + ((L : ℝ) + 1) * Real.log 2) * (10 * D)
        ≤ 2.72 * L * (10 * D) := mul_le_mul_of_nonneg_right e1 (by positivity)
      _ ≤ 28 * L * D := by nlinarith
  have hmax : max (4 * L * D) (12 / π * (1 + Real.log (2 * x)) * (10 * D)) ≤ 28 * L * D :=
    max_le (by nlinarith) hII
  have hfac : (1.32 * Real.logb 2 x + 5.8) * Real.log x ≤ 15 / 14 * (L : ℝ) ^ 2 := by
    rw [hlogb, hlogx]; nlinarith
  have hfac0 : 0 ≤ (1.32 * Real.logb 2 x + 5.8) * Real.log x := by
    rw [hlogb, hlogx]; have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); positivity
  have hmax0 : 0 ≤ max (4 * L * D) (12 / π * (1 + Real.log (2 * x)) * (10 * D)) :=
    le_max_of_le_left (by positivity)
  calc _ ≤ _ := hframe
    _ ≤ 15 / 14 * (L : ℝ) ^ 2 * (28 * L * D) := mul_le_mul hfac hmax hmax0 (by positivity)
    _ = 30 * (L : ℝ) ^ 3 * D := by ring

/-- **Theorem `thm:e34-B`** (D5 §14, label `thm:e34-B`), as printed: let `L ≥ 100`, `w` an integer
with `1 ≤ w ≤ L/20`, `L/2 + 2 + 2w ≤ ℓ ≤ L`, `c` a coefficient function (`|c(t)| ≤ 1`), `a` an odd
integer and `k` an integer with `w ≤ k ≤ min(ℓ-2, L-9) - 2w - λ_L`, `λ_L = ⌈log₂(L+1)⌉`
(`lamL L = Nat.clog 2 (L+1)`). Then
`|Σ_{n ∈ 𝔅_L} Λ(n) c(T(n)) e(an/2^k)| ≤ 30 L³ 2^{L - w/2}`,
with `𝔅_L = (2^{L-1}, 2^L]`, `T(n) = ⌊n/2^ℓ⌋`.
`k` is taken in `ℕ` (it is `≥ w ≥ 1`); the upper bound on `k` is stated in `ℤ` as printed.
Lean-checked with no hypothesis beyond the statement: no published input is assumed (MU26's
Lemmas 6.1 and 6.4 are the project's Lean files `UstarBlock.lemma1`, `UstarBlock.HypT2_of_L3`, used
through `D5FromUstarProof.e34A_frame`). The constants inside the proof differ from the paper's
(`V = 10 · 2^{L-w/2}` for `7.3`, `U_I = 4L 2^{L-w/2}`; see `hypL3_g`), the final constant `30` is
the paper's. The reduction from `|c| ≤ 1` to `|c| = 1` is the paper's (`D5E34.unit_avg`). -/
theorem thm_e34_B {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ ≤ 1) {a : ℤ} (ha : Odd a) {L w ℓ k : ℕ}
    (hL : 100 ≤ L) (hw1 : 1 ≤ w) (hwL : (w : ℝ) ≤ L / 20) (hℓ : (L : ℝ) / 2 + 2 + 2 * w ≤ ℓ)
    (hℓL : ℓ ≤ L) (hwk : w ≤ k)
    (hk : (k : ℤ) ≤ min ((ℓ : ℤ) - 2) ((L : ℤ) - 9) - 2 * w - lamL L) :
    ‖∑ n ∈ Ioc (2 ^ (L - 1)) (2 ^ L), (ArithmeticFunction.vonMangoldt n : ℂ) *
        c (n / 2 ^ ℓ) * ee ((a : ℝ) * n / 2 ^ k)‖ ≤
      30 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2) := by
  have hwL' : 20 * w ≤ L := by
    have : ((20 * w : ℕ) : ℝ) ≤ L := by push_cast; linarith
    exact_mod_cast this
  have hk1 : k + 2 * w + lamL L + 2 ≤ ℓ := by omega
  have hk2 : k + 2 * w + lamL L + 9 ≤ L := by omega
  choose u v hu hv huv using fun t => D5E34.unit_avg (hc t)
  set S : (ℕ → ℂ) → ℂ := fun d => ∑ n ∈ dyad ((2 : ℝ) ^ L),
    (ArithmeticFunction.vonMangoldt n : ℂ) * gB d a k ℓ n with hS
  have hL1 : 1 ≤ L := by omega
  rw [← UstarBlock.dyad_two_pow hL1]
  have hterm : ∀ n, (ArithmeticFunction.vonMangoldt n : ℂ) * c (n / 2 ^ ℓ) *
      ee ((a : ℝ) * n / 2 ^ k) = (ArithmeticFunction.vonMangoldt n : ℂ) * gB c a k ℓ n := by
    intro n; unfold gB; ring
  simp_rw [hterm]
  have hsplit : S c = (S u + S v) / 2 := by
    simp only [hS]
    rw [← sum_add_distrib, sum_div]
    refine sum_congr rfl (fun n _ => ?_)
    unfold gB; rw [huv (n / 2 ^ ℓ)]; ring
  change ‖S c‖ ≤ _
  rw [hsplit, norm_div, Complex.norm_ofNat]
  have h1 := e34B_unit hu ha hL hw1 hwL' hℓ hℓL hwk hk1 hk2
  have h2 := e34B_unit hv ha hL hw1 hwL' hℓ hℓL hwk hk1 hk2
  have := norm_add_le (S u) (S v)
  linarith

end DigitSums.D5E34B

#print axioms DigitSums.D5E34B.sum_vmin_inj
#print axioms DigitSums.D5E34B.telescope_le
#print axioms DigitSums.D5E34B.typeII_core
#print axioms DigitSums.D5E34B.typeII_num
#print axioms DigitSums.D5E34B.hypL3_g
#print axioms DigitSums.D5E34B.fibre_bound
#print axioms DigitSums.D5E34B.hypT1_g
#print axioms DigitSums.D5E34B.e34B_unit
#print axioms DigitSums.D5E34B.thm_e34_B
