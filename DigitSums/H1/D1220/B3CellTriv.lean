import DigitSums.H1.D1220.B3Tail

/-!
# D1220 / (b3): `Node_CellTriv` is proved (no inputs)

Paper 1 v4.3, eq:triv-cell (l.1816-1828), summed over the cells of depth `l'`.
For a cell `z = {m : ⌊m/b^{n-l'}⌋ = τ, m ≡ ρ (b^{l'})}` (an interval of length `b^{n-l'}`
intersected with one class mod `b^{l'}`), `(u,q) = 1` and `(q,b) = 1`:
* `#{m ∈ z : u ∣ m, m ≡ c (q)} ≤ b^{n-2l'} gcd(u,b^{l'})/(uq) + 1` (one class mod
  `lcm(u,b^{l'}) q`), and the unit count is `≤ φ(q)` times this (fibres over `m mod q`);
* `Σ_{u ≤ U} τ_k(u) gcd(u,B)/u ≤ (Σ_{u≤U} gcd(u,B)/u)^k ≤ (τ(B)(1+log U))^k`
  (`sum_tauK_mul_le` with the submultiplicative weight `gcd(·,B)`, and
  `gcd(u,B) = Σ_{d ∣ (u,B)} φ(d)`);
* `τ(b^{l'}) ≤ b (l'+1)^b`.
Hence `typeISum ≤ 2 Z (b^{n-2l'} (1+log Q_0)(τ(b^{l'})(1+log U_0))^{C_0}
+ Q_0 U_0 (1+log U_0)^{C_0})` with `Z = Σ_z μ_z`, which is `≤ C n^{C_5} Σ_z μ_z (M_z + U_0Q_0)`.
-/

namespace D1220.B3

open SpecB1B5 D1220.B3Div
open scoped BigOperators Classical
open Finset

/-! ## Counting in one cell -/

/-- Points of an interval `[A, A + X)` that are pairwise congruent mod `M` number at most
`X/M + 1`. -/
theorem card_interval_modEq_le {A X M : ℕ} (_hM : 0 < M) (S : Finset ℕ)
    (hS : ∀ m ∈ S, A ≤ m ∧ m < A + X) (hc : ∀ m ∈ S, ∀ m' ∈ S, m ≡ m' [MOD M]) :
    (S.card : ℝ) ≤ (X : ℝ) / M + 1 := by
  have hcard : S.card ≤ (Finset.range (X / M + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun m => (m - A) / M) ?_ ?_
    · intro m hm
      simp only [Finset.coe_range, Set.mem_Iio]
      have h1 := (hS m hm)
      have := Nat.div_le_div_right (c := M) (show m - A ≤ X by omega)
      omega
    · intro m hm m' hm' heq
      simp only at heq
      have h1 := hS m hm; have h2 := hS m' hm'
      have hmod : (m - A) % M = (m' - A) % M := by
        have hc' := hc m hm m' hm'
        have e1 : m - A + A = m := by omega
        have e2 : m' - A + A = m' := by omega
        rw [← e1, ← e2] at hc'
        exact Nat.ModEq.add_right_cancel' A hc'
      have := Nat.div_add_mod (m - A) M
      have := Nat.div_add_mod (m' - A) M
      have e : m - A = m' - A := by
        rw [← Nat.div_add_mod (m - A) M, ← Nat.div_add_mod (m' - A) M, heq, hmod]
      omega
  rw [Finset.card_range] at hcard
  have h2 : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / M := Nat.cast_div_le
  calc (S.card : ℝ) ≤ ((X / M + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := by push_cast; linarith

/-- `gcd(q, radNat m) = 1` and `m ≠ 0` give `gcd(q, m) = 1`. -/
theorem coprime_of_coprime_radNat {q m : ℕ} (hm : m ≠ 0) (h : Nat.Coprime q (radNat m)) :
    Nat.Coprime q m := by
  refine Nat.coprime_of_dvd fun k hk hkq hkm => ?_
  have hmem : k ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hk, hkm, hm⟩
  have hkr : k ∣ radNat m := Finset.dvd_prod_of_mem _ hmem
  have : k ∣ Nat.gcd q (radNat m) := Nat.dvd_gcd hkq hkr
  rw [h] at this
  exact hk.one_lt.ne' (Nat.dvd_one.mp this)

/-- **One cell, one class.** For `(u,q) = 1`, `(q,b) = 1`, `2l' ≤ n`, the `m` of the cell
`(τ, ρ)` with `u ∣ m` and `m ≡ c (q)` number at most `b^{n-2l'} gcd(u,b^{l'})/(uq) + 1`. -/
theorem card_cell_class_le {b n l' u q τ ρ c : ℕ} (hb : 1 ≤ b) (hl : 2 * l' ≤ n)
    (hu : 0 < u) (hq : 0 < q) (huq : Nat.Coprime u q) (hqb : Nat.Coprime q b) (S : Finset ℕ)
    (hS : ∀ m ∈ S, m / b ^ (n - l') = τ ∧ m % b ^ l' = ρ ∧ u ∣ m ∧ m % q = c) :
    (S.card : ℝ) ≤ ((b ^ (n - 2 * l') : ℕ) : ℝ) * (Nat.gcd u (b ^ l') : ℝ) / ((u : ℝ) * q) + 1 := by
  set B := b ^ l' with hB
  have hB0 : 0 < B := pow_pos (by omega) _
  set Lc := Nat.lcm u B with hLc
  have hLc0 : 0 < Lc := Nat.lcm_pos hu hB0
  have hqB : Nat.Coprime Lc q := by
    refine Nat.Coprime.symm ?_
    rw [hLc]
    exact Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul u B)
      (Nat.Coprime.mul_right (Nat.Coprime.symm huq) (Nat.Coprime.pow_right _ hqb))
  have hX : ∀ m ∈ S, τ * b ^ (n - l') ≤ m ∧ m < τ * b ^ (n - l') + b ^ (n - l') := by
    intro m hm
    have h := (hS m hm).1
    have hp : 0 < b ^ (n - l') := pow_pos (by omega) _
    constructor
    · rw [← h]; exact Nat.div_mul_le_self m _
    · rw [← h]
      have := Nat.lt_div_mul_add (a := m) hp
      linarith
  have hcong : ∀ m ∈ S, ∀ m' ∈ S, m ≡ m' [MOD Lc * q] := by
    intro m hm m' hm'
    obtain ⟨-, h1, h2, h3⟩ := hS m hm
    obtain ⟨-, h1', h2', h3'⟩ := hS m' hm'
    refine (Nat.modEq_and_modEq_iff_modEq_mul hqB).mp ⟨?_, ?_⟩
    · have hu' : m ≡ m' [MOD u] :=
        (Nat.modEq_zero_iff_dvd.mpr h2).trans (Nat.modEq_zero_iff_dvd.mpr h2').symm
      have hB' : m ≡ m' [MOD B] := by unfold Nat.ModEq; rw [h1, h1']
      exact (Nat.modEq_and_modEq_iff_modEq_lcm).mp ⟨hu', hB'⟩
    · unfold Nat.ModEq; rw [h3, h3']
  have h := card_interval_modEq_le (Nat.mul_pos hLc0 hq) S hX hcong
  refine h.trans (le_of_eq ?_)
  congr 1
  -- `b^{n-l'} / (lcm(u,B) q) = b^{n-2l'} gcd(u,B) / (u q)`
  have hg : (Nat.gcd u B : ℝ) * Lc = (u : ℝ) * B := by
    exact_mod_cast Nat.gcd_mul_lcm u B
  have hpow : ((b ^ (n - l') : ℕ) : ℝ) = ((b ^ (n - 2 * l') : ℕ) : ℝ) * B := by
    rw [hB]; push_cast; rw [← pow_add]; congr 1; omega
  have hgpos : (0 : ℝ) < Nat.gcd u B := by exact_mod_cast Nat.gcd_pos_of_pos_left _ hu
  have hLcR : (0 : ℝ) < Lc := by exact_mod_cast hLc0
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB0
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [hpow]
  push_cast
  field_simp
  have : (Lc : ℝ) = (u : ℝ) * B / Nat.gcd u B := by
    rw [eq_div_iff hgpos.ne']; linarith
  rw [this]
  field_simp

/-- **One cell, units.** The unit count is at most `φ(q)` times the class count. -/
theorem card_cell_unit_le {b n l' u q τ ρ : ℕ} (hb : 1 ≤ b) (hl : 2 * l' ≤ n)
    (hu : 0 < u) (hq : 0 < q) (huq : Nat.Coprime u q) (hqb : Nat.Coprime q b) (S : Finset ℕ)
    (hS : ∀ m ∈ S, m / b ^ (n - l') = τ ∧ m % b ^ l' = ρ ∧ u ∣ m ∧ Nat.Coprime m q) :
    (S.card : ℝ) ≤ (Nat.totient q : ℝ) *
      (((b ^ (n - 2 * l') : ℕ) : ℝ) * (Nat.gcd u (b ^ l') : ℝ) / ((u : ℝ) * q) + 1) := by
  set T := (Finset.range q).filter (fun c => q.Coprime c)
  have hmaps : ∀ m ∈ S, m % q ∈ T := by
    intro m hm
    simp only [T, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt _ hq, coprime_mod_iff.mpr (hS m hm).2.2.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  have hT : (T.card : ℝ) = Nat.totient q := by
    rw [Nat.totient_eq_card_coprime]
  rw [← hT, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun c _ => ?_
  have := card_cell_class_le (c := c) hb hl hu hq huq hqb (S.filter (fun a => a % q = c))
    fun m hm => by
      rw [Finset.mem_filter] at hm
      exact ⟨(hS m hm.1).1, (hS m hm.1).2.1, (hS m hm.1).2.2.1, hm.2⟩
  push_cast at this
  exact this

/-! ## The gcd-weighted divisor sum -/

/-- `Σ_{u ≤ U, d ∣ u} d/u ≤ 1 + log U`. -/
theorem sum_dvd_div_le (U d : ℕ) (hd : 0 < d) :
    ∑ u ∈ (Icc 1 U).filter (fun u => d ∣ u), (d : ℝ) / u ≤ Lg U := by
  have hinj : Set.InjOn (fun u => u / d) ↑((Icc 1 U).filter (fun u => d ∣ u)) := by
    intro x hx y hy hxy
    simp only [coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hx hy
    simp only at hxy
    rw [← Nat.div_mul_cancel hx.2, ← Nat.div_mul_cancel hy.2, hxy]
  have e : ∑ u ∈ (Icc 1 U).filter (fun u => d ∣ u), (d : ℝ) / u =
      ∑ k ∈ ((Icc 1 U).filter (fun u => d ∣ u)).image (fun u => u / d), (1 : ℝ) / k := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_filter] at hu
    obtain ⟨k, rfl⟩ := hu.2
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    rw [Nat.mul_div_cancel_left _ hd]
    push_cast
    have hk : k ≠ 0 := by
      rintro rfl; simp at hu
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    field_simp
  rw [e]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
    (sum_inv_le_log U)
  intro k hk
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
  obtain ⟨u, ⟨⟨hu1, hu2⟩, ⟨j, rfl⟩⟩, rfl⟩ := hk
  rw [Nat.mul_div_cancel_left _ hd]
  constructor
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp at hu1
    · exact hj
  · calc j ≤ d * j := Nat.le_mul_of_pos_left j hd
      _ ≤ U := hu2

/-- `Σ_{u ≤ U} gcd(u,B)/u ≤ τ(B)(1 + log U)`, from `gcd(u,B) = Σ_{d ∣ (u,B)} φ(d)`. -/
theorem sum_gcd_div_le (U B : ℕ) (hB : 0 < B) :
    ∑ u ∈ Icc 1 U, (Nat.gcd u B : ℝ) / u ≤ (B.divisors.card : ℝ) * Lg U := by
  have h1 : ∀ u ∈ Icc 1 U, (Nat.gcd u B : ℝ) / u =
      ∑ d ∈ B.divisors, if d ∣ u then (Nat.totient d : ℝ) / u else 0 := by
    intro u hu
    have hu0 : u ≠ 0 := by have := (Finset.mem_Icc.mp hu).1; omega
    have hdiv : (Nat.gcd u B).divisors = B.divisors.filter (fun d => d ∣ u) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨⟨h2, hB.ne'⟩, h1⟩
      · rintro ⟨⟨h2, -⟩, h1⟩; exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_right _ hB).ne'⟩
    rw [← Finset.sum_filter, ← hdiv, ← Finset.sum_div]
    congr 1
    conv_lhs => rw [← Nat.sum_totient (Nat.gcd u B)]
    push_cast; rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun d hd => ?_
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  rw [← Finset.sum_filter]
  have h2 := sum_dvd_div_le U d hd0
  have hφ : (Nat.totient d : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  have e : ∑ u ∈ (Icc 1 U).filter (fun u => d ∣ u), (Nat.totient d : ℝ) / u =
      (Nat.totient d : ℝ) / d * ∑ u ∈ (Icc 1 U).filter (fun u => d ∣ u), (d : ℝ) / u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    field_simp
  rw [e]
  have h3 : (Nat.totient d : ℝ) / d ≤ 1 := (div_le_one hdR).mpr hφ
  have h4 : 0 ≤ ∑ u ∈ (Icc 1 U).filter (fun u => d ∣ u), (d : ℝ) / u :=
    Finset.sum_nonneg fun _ _ => by positivity
  push_cast
  calc (Nat.totient d : ℝ) / d * ∑ u ∈ (Icc 1 U).filter (fun u => d ∣ u), (d : ℝ) / u
      ≤ 1 * Lg U := mul_le_mul h3 h2 h4 zero_le_one
    _ = 1 * Lg U := rfl

/-- `Σ_{u ≤ U} τ_k(u) gcd(u,B)/u ≤ (τ(B)(1 + log U))^k`. -/
theorem sum_tauK_gcd_div_le (U B k : ℕ) (hB : 0 < B) :
    ∑ u ∈ Icc 1 U, (tauK k u : ℝ) * (Nat.gcd u B : ℝ) / u ≤
      ((B.divisors.card : ℝ) * Lg U) ^ k := by
  have h := sum_tauK_mul_le (fun u => (Nat.gcd u B : ℝ)) (fun _ => Nat.cast_nonneg _)
    (by simp) (fun d e => by
      have h1 : Nat.gcd (d * e) B ∣ Nat.gcd d B * Nat.gcd e B := by
        rw [Nat.gcd_comm, Nat.gcd_comm d, Nat.gcd_comm e]
        exact gcd_mul_dvd_mul_gcd B d e
      have h2 : 0 < Nat.gcd d B * Nat.gcd e B :=
        Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hB) (Nat.gcd_pos_of_pos_right _ hB)
      exact_mod_cast Nat.le_of_dvd h2 h1) U k
  exact h.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
    (sum_gcd_div_le U B hB) k)

/-- `τ(b^l) ≤ b (l+1)^b`. -/
theorem card_divisors_pow_le (b l : ℕ) (hb : 1 ≤ b) :
    ((b ^ l).divisors.card : ℝ) ≤ (b : ℝ) * ((l : ℝ) + 1) ^ b := by
  have hb0 : b ≠ 0 := by omega
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp only [pow_zero, Nat.divisors_one, Finset.card_singleton, Nat.cast_one, CharP.cast_eq_zero,
      zero_add, one_pow, mul_one]
    exact_mod_cast hb
  have hbl : b ^ l ≠ 0 := pow_ne_zero _ hb0
  rw [Nat.card_divisors hbl, Nat.primeFactors_pow _ hl.ne', Nat.factorization_pow]
  have hfac : ∀ p ∈ b.primeFactors, ((l • b.factorization) p + 1 : ℕ) ≤
      (b.factorization p + 1) * (l + 1) := by
    intro p _
    simp only [Finsupp.smul_apply, smul_eq_mul]
    nlinarith
  have h1 : (b.primeFactors.prod fun p => (l • b.factorization) p + 1) ≤
      b.primeFactors.prod fun p => (b.factorization p + 1) * (l + 1) :=
    Finset.prod_le_prod hfac
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← Nat.card_divisors hb0] at h1
  have h2 : b.divisors.card ≤ b := Nat.card_divisors_le_self b
  have h3 : b.primeFactors.card ≤ b := by
    have hsub : b.primeFactors ⊆ (Finset.range (b + 1)).erase 0 := by
      intro p hp
      rw [Finset.mem_erase, Finset.mem_range]
      exact ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero,
        Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hp)⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (by simp), Finset.card_range] at this
    omega
  have h4 : (l + 1) ^ b.primeFactors.card ≤ (l + 1) ^ b :=
    Nat.pow_le_pow_right (by omega) h3
  have h5 : ((b.primeFactors.prod fun p => (l • b.factorization) p + 1 : ℕ) : ℝ) ≤
      ((b * (l + 1) ^ b : ℕ) : ℝ) := by
    exact_mod_cast h1.trans (Nat.mul_le_mul h2 h4)
  push_cast at h5 ⊢
  exact h5

/-! ## Summing over the cells -/

/-- `‖Σ_{m ∈ S} E_b(m)‖ ≤ Σ_z μ_z #(S ∩ z)` for `S` inside the shell. -/
theorem norm_sum_le_cells {b n l' : ℕ} (hb : 1 ≤ b) (hl : l' ≤ n) {μ : ℕ → ℕ → ℝ} {Eb : ℕ → ℂ}
    (hBad : CellBad b n l' μ Eb) (S : Finset ℕ) (hS : ∀ m ∈ S, b ^ (n - 1) ≤ m ∧ m < b ^ n) :
    ‖∑ m ∈ S, Eb m‖ ≤ ∑ τ ∈ range (b ^ l'), ∑ ρ ∈ range (b ^ l'),
      μ τ ρ * ((S.filter (fun m => m / b ^ (n - l') = τ ∧ m % b ^ l' = ρ)).card : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun m hm => hBad.2 m (hS m hm).1 (hS m hm).2).trans (le_of_eq ?_)
  have hmaps : ∀ m ∈ S, (m / b ^ (n - l'), m % b ^ l') ∈ range (b ^ l') ×ˢ range (b ^ l') := by
    intro m hm
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨?_, Nat.mod_lt _ (pow_pos (by omega) _)⟩
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) _), ← pow_add]
    have : l' + (n - l') = n := by omega
    rw [this]; exact (hS m hm).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_product]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => μ τ ρ), Finset.sum_const, nsmul_eq_mul, mul_comm]
  · congr 3
  · intro m hm
    rw [Finset.mem_filter, Prod.ext_iff] at hm
    simp only at hm
    rw [hm.2.1, hm.2.2]

/-- Per modulus: `‖Δ(q,a)‖ ≤ 2 Z Σ_{u ≤ U_0} τ_{C_0}(u)(b^{n-2l'} gcd(u,b^{l'})/(uq) + 1)`. -/
theorem norm_typeIDisc_le_cells {b n l' : ℕ} (hb : 1 ≤ b) (hl : 2 * l' ≤ n)
    {μ : ℕ → ℕ → ℝ} {Eb : ℕ → ℂ} (hBad : CellBad b n l' μ Eb) (I : Finset ℕ)
    (hI : ∀ m ∈ I, b ^ (n - 1) ≤ m ∧ m < b ^ n) (U0 : ℕ) (α : ℕ → ℂ) (C0 : ℕ)
    (hα : ∀ u, ‖α u‖ ≤ (tauK C0 u : ℝ)) {q : ℕ} (hq : 1 ≤ q) (hqb : Nat.Coprime q b) (a : ℕ) :
    ‖typeIDisc Eb I U0 α q a‖ ≤
      ∑ u ∈ Icc 1 U0, (tauK C0 u : ℝ) * (2 * ((∑ τ ∈ range (b ^ l'), ∑ ρ ∈ range (b ^ l'), μ τ ρ) *
        (((b ^ (n - 2 * l') : ℕ) : ℝ) * (Nat.gcd u (b ^ l') : ℝ) / ((u : ℝ) * q) + 1))) := by
  have hμ := hBad.1
  set Z := ∑ τ ∈ range (b ^ l'), ∑ ρ ∈ range (b ^ l'), μ τ ρ with hZ
  unfold typeIDisc
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (fun u hu => ?_))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun u _ _ => ?_))
  swap
  · have : 0 ≤ Z := Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun ρ _ => hμ τ ρ
    positivity
  rw [Finset.mem_filter, Finset.mem_Icc] at hu
  have hu0 : 0 < u := hu.1.1
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
  set X : ℝ := ((b ^ (n - 2 * l') : ℕ) : ℝ) * (Nat.gcd u (b ^ l') : ℝ) / ((u : ℝ) * q) + 1
  have hXZ : ∀ (c : ℝ) (P : ℕ → Prop) [DecidablePred P],
      (∀ τ ρ, ((I.filter P).filter (fun m => m / b ^ (n - l') = τ ∧ m % b ^ l' = ρ)).card ≤ c * X) →
      ‖∑ m ∈ I.filter P, Eb m‖ ≤ c * (Z * X) := by
    intro c P _ hc
    refine (norm_sum_le_cells hb (by omega) hBad _ fun m hm =>
      hI m (Finset.mem_filter.mp hm).1).trans ?_
    calc _ ≤ ∑ τ ∈ range (b ^ l'), ∑ ρ ∈ range (b ^ l'), μ τ ρ * (c * X) :=
          Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun ρ _ =>
            mul_le_mul_of_nonneg_left (hc τ ρ) (hμ τ ρ)
      _ = c * (Z * X) := by
          rw [hZ, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun ρ _ => by ring
  have hA : ‖∑ m ∈ I.filter (fun m => u ∣ m ∧ m % q = a % q), Eb m‖ ≤ 1 * (Z * X) :=
    hXZ 1 _ fun τ ρ => by
      rw [one_mul]
      exact card_cell_class_le (c := a % q) (τ := τ) (ρ := ρ) hb hl hu0 hq hu.2 hqb _
        fun m hm => by
          simp only [Finset.mem_filter] at hm
          exact ⟨hm.2.1, hm.2.2, hm.1.2.1, hm.1.2.2⟩
  have hB : ‖∑ m ∈ I.filter (fun m => u ∣ m ∧ Nat.Coprime m q), Eb m‖ ≤
      (Nat.totient q : ℝ) * (Z * X) :=
    hXZ _ _ fun τ ρ =>
      card_cell_unit_le (τ := τ) (ρ := ρ) hb hl hu0 hq hu.2 hqb _ fun m hm => by
        simp only [Finset.mem_filter] at hm
        exact ⟨hm.2.1, hm.2.2, hm.1.2.1, hm.1.2.2⟩
  rw [norm_mul]
  refine mul_le_mul (hα u) ?_ (norm_nonneg _) (Nat.cast_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have h2 : (Nat.totient q : ℝ)⁻¹ * ‖∑ m ∈ I.filter (fun m => u ∣ m ∧ Nat.Coprime m q), Eb m‖ ≤
      Z * X := by
    rw [inv_mul_le_iff₀ hφ]; exact hB
  linarith

/-- The summed bound with explicit logarithms. -/
theorem typeISum_cells_le {b n l' : ℕ} (hb : 1 ≤ b) (hl : 2 * l' ≤ n) (W : ℕ)
    (hW : ∀ q, Nat.Coprime q W → Nat.Coprime q b)
    {μ : ℕ → ℕ → ℝ} {Eb : ℕ → ℂ} (hBad : CellBad b n l' μ Eb) (I : Finset ℕ)
    (hI : ∀ m ∈ I, b ^ (n - 1) ≤ m ∧ m < b ^ n) (U0 Q0 : ℕ) (α : ℕ → ℂ) (C0 : ℕ)
    (hα : ∀ u, ‖α u‖ ≤ (tauK C0 u : ℝ)) :
    typeISum W Eb I U0 Q0 α ≤
      2 * (∑ τ ∈ range (b ^ l'), ∑ ρ ∈ range (b ^ l'), μ τ ρ) *
        (((b ^ (n - 2 * l') : ℕ) : ℝ) * Lg Q0 * (((b ^ l').divisors.card : ℝ) * Lg U0) ^ C0 +
          Q0 * (U0 * Lg U0 ^ C0)) := by
  set Z := ∑ τ ∈ range (b ^ l'), ∑ ρ ∈ range (b ^ l'), μ τ ρ with hZ
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun ρ _ => hBad.1 τ ρ
  set M : ℝ := ((b ^ (n - 2 * l') : ℕ) : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  set B := b ^ l' with hB
  have hB0 : 0 < B := pow_pos (by omega) _
  unfold typeISum
  have hq : ∀ q ∈ (Finset.Icc 1 Q0).filter (fun q => Nat.Coprime q W),
      maxUnitNorm q (fun a => typeIDisc Eb I U0 α q a) ≤
        ∑ u ∈ Icc 1 U0, (tauK C0 u : ℝ) * (2 * (Z * (M * (Nat.gcd u B : ℝ) / ((u : ℝ) * q) + 1))) := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    exact maxUnitNorm_le (Finset.sum_nonneg fun u _ => by positivity) fun a _ => by
      have := norm_typeIDisc_le_cells hb hl hBad I hI U0 α C0 hα hq.1.1 (hW q hq.2) a
      rw [← hZ, ← hM, ← hB] at this
      exact this
  clear_value Z M B
  refine (Finset.sum_le_sum hq).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun q _ _ => Finset.sum_nonneg fun u _ => by positivity).trans ?_
  have hexp : ∀ q ∈ Finset.Icc 1 Q0, ∑ u ∈ Finset.Icc 1 U0,
      (tauK C0 u : ℝ) * (2 * (Z * (M * (Nat.gcd u B : ℝ) / ((u : ℝ) * q) + 1))) =
      2 * Z * M * (1 / (q : ℝ)) * ∑ u ∈ Finset.Icc 1 U0, (tauK C0 u : ℝ) * (Nat.gcd u B : ℝ) / u +
        2 * Z * ∑ u ∈ Finset.Icc 1 U0, (tauK C0 u : ℝ) := by
    intro q hq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu0 : (0 : ℝ) < u := by exact_mod_cast (Finset.mem_Icc.mp hu).1
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    field_simp
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have h1 := sum_inv_le_log Q0
  have h2 := sum_tauK_gcd_div_le U0 B C0 hB0
  have h3 := sum_tauK_le U0 C0
  have hs1 : 0 ≤ ∑ u ∈ Finset.Icc 1 U0, (tauK C0 u : ℝ) * (Nat.gcd u B : ℝ) / u :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hs2 : 0 ≤ ∑ q ∈ Finset.Icc 1 Q0, (1 : ℝ) / q := Finset.sum_nonneg fun _ _ => by positivity
  simp only [Nat.add_sub_cancel]
  have e1 : 2 * Z * M * (∑ q ∈ Finset.Icc 1 Q0, (1 : ℝ) / q) *
      ∑ u ∈ Finset.Icc 1 U0, (tauK C0 u : ℝ) * (Nat.gcd u B : ℝ) / u ≤
        2 * Z * M * Lg Q0 * ((B.divisors.card : ℝ) * Lg U0) ^ C0 := by
    unfold Lg at *
    gcongr
  have e2 : (Q0 : ℝ) * (2 * Z * ∑ u ∈ Finset.Icc 1 U0, (tauK C0 u : ℝ)) ≤
      2 * Z * (Q0 * (U0 * Lg U0 ^ C0)) := by
    have : (0 : ℝ) ≤ Q0 := Nat.cast_nonneg _
    have : 0 ≤ 2 * Z := by linarith
    calc (Q0 : ℝ) * (2 * Z * ∑ u ∈ Finset.Icc 1 U0, (tauK C0 u : ℝ))
        = 2 * Z * (Q0 * ∑ u ∈ Finset.Icc 1 U0, (tauK C0 u : ℝ)) := by ring
      _ ≤ 2 * Z * (Q0 * (U0 * Lg U0 ^ C0)) := by gcongr
  nlinarith

/-- **`Node_CellTriv` is proved** (eq:triv-cell summed over cells, l.1816-1828). -/
theorem node_cellTriv (b r C0 : ℕ) : Node_CellTriv b r C0 := by
  intro hb hr hC0
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlog : 0 < Real.log b := Real.log_pos hb1
  set β : ℝ := 1 + Real.log b with hβ
  have hβ1 : 1 ≤ β := by linarith
  set K : ℝ := β ^ (C0 + 1) * (b : ℝ) ^ C0 * (2 : ℝ) ^ (b * C0) with hK
  have hK1 : 1 ≤ K := by
    have h1 : 1 ≤ β ^ (C0 + 1) := one_le_pow₀ hβ1
    have h2 : (1 : ℝ) ≤ (b : ℝ) ^ C0 := one_le_pow₀ hb1.le
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (b * C0) := one_le_pow₀ (by norm_num)
    have := mul_le_mul h1 h2 zero_le_one (by positivity)
    rw [one_mul] at this
    have := mul_le_mul this h3 zero_le_one (by positivity)
    rw [one_mul] at this
    exact this
  refine ⟨2 * K, ((1 + (b + 1) * C0 : ℕ) : ℝ), by positivity, ?_⟩
  intro n hn l' hl μ Eb hBad L R hL hLR hR U0 Q0 α hU hQ hα
  have hW : ∀ q, Nat.Coprime q (radNat (b * r)) → Nat.Coprime q b := fun q h =>
    Nat.Coprime.coprime_dvd_right (Dvd.intro r rfl)
      (coprime_of_coprime_radNat (by positivity) h)
  have hI : ∀ m ∈ Finset.Ico L R, b ^ (n - 1) ≤ m ∧ m < b ^ n := fun m hm => by
    rw [Finset.mem_Ico] at hm; omega
  refine (typeISum_cells_le (by omega) hl _ hW hBad _ hI U0 Q0 α C0 hα).trans ?_
  set x : ℝ := (n : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by show (1 : ℝ) ≤ (n : ℝ); exact_mod_cast hn
  have hLgN : Lg (b ^ n) ≤ β * x := by
    unfold Lg; rw [Nat.cast_pow, Real.log_pow]
    simp only [hβ, hx]; nlinarith
  have hLU : Lg U0 ≤ β * x := (Lg_mono hU).trans hLgN
  have hLQ : Lg Q0 ≤ β * x := (Lg_mono hQ).trans hLgN
  have hLU0 := Lg_nonneg U0
  have hLQ0 := Lg_nonneg Q0
  have hτ : ((b ^ l').divisors.card : ℝ) ≤ (b : ℝ) * (2 * x) ^ b := by
    refine (card_divisors_pow_le b l' (by omega)).trans ?_
    have : (l' : ℝ) + 1 ≤ 2 * x := by
      have : (l' : ℝ) ≤ n := by exact_mod_cast (by omega : l' ≤ n)
      simp only [hx]; linarith
    gcongr
  have hτ0 : (0 : ℝ) ≤ ((b ^ l').divisors.card : ℝ) := Nat.cast_nonneg _
  set Z := ∑ τ ∈ range (b ^ l'), ∑ ρ ∈ range (b ^ l'), μ τ ρ with hZ
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun ρ _ => hBad.1 τ ρ
  set M : ℝ := ((b ^ (n - 2 * l') : ℕ) : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  set P : ℝ := x ^ (1 + (b + 1) * C0) with hP
  have hPr : (n : ℝ) ^ (((1 + (b + 1) * C0 : ℕ) : ℝ)) = P := by
    rw [Real.rpow_natCast]
  have hP1 : 1 ≤ P := one_le_pow₀ hx1
  -- the two terms
  have t1 : M * Lg Q0 * (((b ^ l').divisors.card : ℝ) * Lg U0) ^ C0 ≤ K * P * M := by
    calc M * Lg Q0 * (((b ^ l').divisors.card : ℝ) * Lg U0) ^ C0
        ≤ M * (β * x) * (((b : ℝ) * (2 * x) ^ b) * (β * x)) ^ C0 := by gcongr
      _ = K * P * M := by
          simp only [hK, hP]; rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
          ring_nf
  have t2 : (Q0 : ℝ) * (U0 * Lg U0 ^ C0) ≤ K * P * ((U0 : ℝ) * Q0) := by
    have hUQ0 : (0 : ℝ) ≤ (U0 : ℝ) * Q0 := by positivity
    have h1 : Lg U0 ^ C0 ≤ (β * x) ^ C0 := pow_le_pow_left₀ hLU0 hLU C0
    have h2 : (β * x) ^ C0 ≤ K * P := by
      have hxp : x ^ C0 ≤ P := by
        simp only [hP]; exact pow_le_pow_right₀ hx1 (by nlinarith)
      have hβp : β ^ C0 ≤ K := by
        have : β ^ C0 ≤ β ^ (C0 + 1) := pow_le_pow_right₀ hβ1 (Nat.le_succ _)
        have h2 : (1 : ℝ) ≤ (b : ℝ) ^ C0 * (2 : ℝ) ^ (b * C0) :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb1.le) (one_le_pow₀ (by norm_num))
        simp only [hK]
        calc β ^ C0 ≤ β ^ (C0 + 1) := this
          _ = β ^ (C0 + 1) * 1 := (mul_one _).symm
          _ ≤ β ^ (C0 + 1) * ((b : ℝ) ^ C0 * (2 : ℝ) ^ (b * C0)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := by ring
      rw [mul_pow]
      exact mul_le_mul hβp hxp (by positivity) (by linarith)
    calc (Q0 : ℝ) * (U0 * Lg U0 ^ C0) = ((U0 : ℝ) * Q0) * Lg U0 ^ C0 := by ring
      _ ≤ ((U0 : ℝ) * Q0) * (K * P) := mul_le_mul_of_nonneg_left (h1.trans h2) hUQ0
      _ = K * P * ((U0 : ℝ) * Q0) := by ring
  have hsum : ∑ τ ∈ range (b ^ l'), ∑ ρ ∈ range (b ^ l'), μ τ ρ * (M + (U0 : ℝ) * Q0) =
      Z * (M + (U0 : ℝ) * Q0) := by
    rw [hZ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun τ _ => by rw [Finset.sum_mul]
  rw [hPr, hsum]
  have hK0 : 0 ≤ K * P := by positivity
  nlinarith

end D1220.B3
