import DigitSums.D5TheoremJ
import DigitSums.Inputs

/-!
# D5 §13: every large `n`, by GRH (Theorem `thm:e2a-every`)

Paper: `notes/round4-2026-11-25/papers-staging/D5-prime-plus-integer/prime_plus_integer_every_n.tex`,
Section `sec:e2a-grh` (§13).

Published inputs, as named `Prop`s (never axioms):
* `Inputs.GRH` (the canonical GRH of `Inputs.lean`), cited by the paper as [Alp26];
* `Pra` — Prachar's mean-square theorem for primes in short segments of progressions under GRH,
  [Pra74], in the form quoted by Goldston–Yıldırım [GY98, (1.4)], as the paper quotes it in the
  proof of Lemma `lem:e2a-variance`; `Pra2` is its restriction to the moduli `q = 2^a`, which is
  all the paper uses. `Pra` is a *consequence* of GRH; it is not derivable from `Inputs.GRH`
  with Mathlib (no explicit formula for `ψ(y; q, c)`, no zero counting for Dirichlet
  `L`-functions), so it is taken as its own input.

Proved here (Lean-checked, statement fidelity not yet refereed):
* `lemma_variance` — Lemma `lem:e2a-variance`, from `Pra2`, with `C_V = 3.86 C_P`;
* `lemma_variance3X` — Lemma `lem:e2a-variance3X`, from `Pra2`, with the bound `3.002 C_V`;
* `TheoremE2aEvery` — the statement of Theorem `thm:e2a-every` as printed (main clause and both
  "in particular" clauses; `L₀` existential), and its reduction `theorem_e2a_every_of` to the
  named intermediate statements listed there.
-/

namespace DigitSums.D5EveryGRH

open Finset Real ArithmeticFunction DigitSums Chebyshev MeasureTheory

/-! ## Primes in progressions: `ψ(y; q, c)` and Prachar's mean square -/

/-- `ψ(y; q, c) = Σ_{n ≤ y, n ≡ c (mod q)} Λ(n)` (for `y < 0` the sum is empty: `Λ(0) = 0`). -/
noncomputable def psiAP (q c : ℕ) (y : ℝ) : ℝ :=
  ∑ n ∈ (range (⌊y⌋₊ + 1)).filter (fun n => n % q = c % q), Λ n

/-- The integrand of Prachar's integral: `(ψ(y+h; q, c) - ψ(y; q, c) - h/φ(q))²`. -/
noncomputable def prachSq (q c : ℕ) (h y : ℝ) : ℝ :=
  (psiAP q c (y + h) - psiAP q c y - h / (Nat.totient q : ℝ)) ^ 2

/-- `I(x, h, q) = Σ_{c mod q, (c,q)=1} ∫_x^{2x} (ψ(y+h;q,c) - ψ(y;q,c) - h/φ(q))² dy`, written as a
Lebesgue integral of a non-negative function (`∫⁻`, values in `[0, ∞]`), so that no integrability
side condition enters the statement. -/
noncomputable def prachInt (x h : ℝ) (q : ℕ) : ENNReal :=
  ∑ c ∈ (range q).filter (fun c => Nat.Coprime c q),
    ∫⁻ y in Set.Icc x (2 * x), ENNReal.ofReal (prachSq q c h y)

/-- **[Pra] Prachar's mean-square theorem under GRH**, Prachar (1974) [Pra74], in the form stated
by Goldston and Yıldırım, *Primes in short segments of arithmetic progressions*, Canad. J. Math.
50 (1998) [GY98], display (1.4), as quoted in D5 §13 (proof of Lemma `lem:e2a-variance`):
"under GRH `I(x,h,q) ≤ C_P h x log²(qx)` for `x ≥ 2`, `1 ≤ q ≤ x`, `1 ≤ h ≤ x`, with an absolute
constant `C_P`". The range of validity is the one the paper quotes; it has not been checked against
[GY98] itself (not available here). It is a consequence of GRH (for the characters modulo `q`);
it is not derivable from `Inputs.GRH` with Mathlib. -/
def Pra : Prop :=
  ∃ C_P : ℝ, 0 ≤ C_P ∧ ∀ (x h : ℝ) (q : ℕ), 2 ≤ x → 1 ≤ q → (q : ℝ) ≤ x → 1 ≤ h → h ≤ x →
    prachInt x h q ≤ ENNReal.ofReal (C_P * h * x * Real.log (q * x) ^ 2)

/-- `[Pra]` restricted to the moduli `q = 2^a`, `a ≥ 1`, with the constant named: the only case
used in D5 §13 ("for `ζ` and the characters to the moduli `2^b` only"). -/
def Pra2 (C_P : ℝ) : Prop :=
  0 ≤ C_P ∧ ∀ (x h : ℝ) (a : ℕ), 1 ≤ a → 2 ≤ x → ((2 ^ a : ℕ) : ℝ) ≤ x → 1 ≤ h → h ≤ x →
    prachInt x h (2 ^ a) ≤ ENNReal.ofReal (C_P * h * x * Real.log ((2 ^ a : ℕ) * x) ^ 2)

theorem pra2_of_pra (h : Pra) : ∃ C_P, Pra2 C_P := by
  obtain ⟨C, hC, hb⟩ := h
  exact ⟨C, hC, fun x h' a _ hx hq h1 hx' => hb x h' _ hx (Nat.one_le_two_pow) hq h1 hx'⟩

/-! ## The variance `V'` -/

/-- `A(u) = Σ_{0 ≤ m < M} Λ(u + q m) - 2M·1[u odd]` (Lemma `lem:e2a-variance`). -/
noncomputable def Afun (q M u : ℕ) : ℝ :=
  (∑ m ∈ range M, Λ (u + q * m)) - 2 * M * (if u % 2 = 1 then 1 else 0)

/-- `V'_Y = Σ_{2H ≤ u < Y, u odd} A(u)²`, with `H = qM`. -/
noncomputable def Vvar (q M Y : ℕ) : ℝ :=
  ∑ u ∈ (Ico (2 * (q * M)) Y).filter (fun u => u % 2 = 1), Afun q M u ^ 2

/-- On `[u - q, u)` the increment `ψ(y + qM; q, c) - ψ(y; q, c)` is `Σ_{m<M} Λ(u + qm)` when
`u ≡ c (mod q)`: the integers `≡ c` in `(y, y + qM]` are `u, u + q, …, u + q(M-1)`. -/
theorem psiAP_incr {q M u c : ℕ} (hq : 1 ≤ q) (huq : q ≤ u) (hc : u % q = c % q) {y : ℝ}
    (hy1 : (u : ℝ) - q ≤ y) (hy2 : y < u) :
    psiAP q c (y + ((q * M : ℕ) : ℝ)) - psiAP q c y = ∑ m ∈ range M, Λ (u + q * m) := by
  have hy0 : 0 ≤ y := by
    have : (q : ℝ) ≤ u := by exact_mod_cast huq
    linarith
  set f := ⌊y⌋₊ with hfdef
  have hf1 : u - q ≤ f := by
    apply Nat.le_floor
    push_cast [huq]
    linarith
  have hf2 : f < u := (Nat.floor_lt hy0).2 hy2
  have hfl : ⌊y + ((q * M : ℕ) : ℝ)⌋₊ = f + q * M := Nat.floor_add_natCast hy0 _
  unfold psiAP
  rw [hfl, sum_filter, sum_filter, ← Finset.sum_range_add_sum_Ico _ (show f + 1 ≤ f + q * M + 1 by omega),
    add_sub_cancel_left, ← sum_filter]
  have hset : (Ico (f + 1) (f + q * M + 1)).filter (fun n => n % q = c % q) =
      (range M).image (fun m => u + q * m) := by
    ext n
    simp only [mem_filter, mem_Ico, mem_image, mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hnu : u ≤ n := by
        by_contra hlt
        push Not at hlt
        have hd : (u - n) % q = 0 := Nat.sub_mod_eq_zero_of_mod_eq (by rw [hc, h3])
        have : u - n = 0 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd) (by omega)
        omega
      have hd : (n - u) % q = 0 := Nat.sub_mod_eq_zero_of_mod_eq (by rw [hc, h3])
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hd
      refine ⟨m, ?_, by omega⟩
      have : q * m < q * M := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    · rintro ⟨m, hm, rfl⟩
      have h1 : q * m + q ≤ q * M := by
        have := Nat.mul_le_mul_left q (show m + 1 ≤ M by omega)
        simpa [mul_add] using this
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.add_mul_mod_self_left, hc]
  rw [hset, sum_image]
  intro m₁ _ m₂ _ h
  have : q * m₁ = q * m₂ := by simpa using h
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

theorem totient_two_pow {a : ℕ} (ha : 1 ≤ a) : (Nat.totient (2 ^ a) : ℝ) = 2 ^ (a - 1) := by
  rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
  push_cast; ring

/-- For `q = 2^a` (`a ≥ 1`) and odd `u ≥ q`, on `[u - q, u)` the function
`ψ(y+H;q,c) - ψ(y;q,c) - H/φ(q)` (with `H = qM`, `c = u mod q`) is constant, equal to `A(u)`. -/
theorem prachSq_eq {a M u : ℕ} (ha : 1 ≤ a) (huq : 2 ^ a ≤ u) (hodd : u % 2 = 1) {y : ℝ}
    (hy1 : (u : ℝ) - (2 ^ a : ℕ) ≤ y) (hy2 : y < u) :
    prachSq (2 ^ a) (u % 2 ^ a) ((2 ^ a * M : ℕ) : ℝ) y = Afun (2 ^ a) M u ^ 2 := by
  unfold prachSq Afun
  rw [psiAP_incr (Nat.one_le_two_pow) huq (Nat.mod_mod _ _).symm hy1 hy2, totient_two_pow ha]
  simp only [hodd, ↓reduceIte, mul_one]
  congr 1
  have h2 : (2 : ℝ) ^ a = 2 * 2 ^ (a - 1) := by
    rw [← pow_succ']; congr 1; omega
  push_cast
  rw [h2]
  field_simp

/-- The integrand of `I(·, H, q)` for the residue `c`, as a function into `[0, ∞]`. -/
noncomputable def gfun (q c : ℕ) (h : ℝ) (y : ℝ) : ENNReal := ENNReal.ofReal (prachSq q c h y)

/-- `q A(u)² = ∫_{u-q}^{u} Δ_c(y)² dy`. -/
theorem lintegral_piece {a M u : ℕ} (ha : 1 ≤ a) (huq : 2 ^ a ≤ u) (hodd : u % 2 = 1) :
    ∫⁻ y in Set.Ico ((u : ℝ) - (2 ^ a : ℕ)) u, gfun (2 ^ a) (u % 2 ^ a) ((2 ^ a * M : ℕ) : ℝ) y =
      ENNReal.ofReal (((2 ^ a : ℕ) : ℝ) * Afun (2 ^ a) M u ^ 2) := by
  rw [setLIntegral_congr_fun measurableSet_Ico (g := fun _ => ENNReal.ofReal (Afun (2 ^ a) M u ^ 2))
    (fun y hy => by simp only [gfun]; rw [prachSq_eq ha huq hodd hy.1 hy.2])]
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico, ← ENNReal.ofReal_mul (sq_nonneg _),
    mul_comm]
  congr 2
  ring

theorem Ico_disj {q u u' : ℕ} (_hq : 1 ≤ q) (hne : u ≠ u') (h : u % q = u' % q) :
    Disjoint (Set.Ico ((u : ℝ) - q) u) (Set.Ico ((u' : ℝ) - q) u') := by
  wlog hlt : u < u' generalizing u u'
  · exact (this hne.symm h.symm (by omega)).symm
  have hd : (u' - u) % q = 0 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
  have hle : q ≤ u' - u := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hd)
  have : (u : ℝ) + q ≤ u' := by
    have : u + q ≤ u' := by omega
    exact_mod_cast this
  rw [Set.disjoint_left]
  intro y hy hy'
  exact absurd (lt_of_lt_of_le hy.2 (by linarith [hy'.1])) (lt_irrefl _)

/-- The number of dyadic blocks `[2^i H, 2^{i+1} H)` needed to cover `[H, Y)`. -/
noncomputable def nBlocks (H Y : ℕ) (hH : 1 ≤ H) : ℕ :=
  Nat.find (⟨Y, le_trans (Nat.lt_two_pow_self).le (Nat.le_mul_of_pos_right _ hH)⟩ :
    ∃ N, Y ≤ 2 ^ N * H)

theorem lt_of_lt_nBlocks {H Y : ℕ} (hH : 1 ≤ H) {i : ℕ} (hi : i < nBlocks H Y hH) :
    2 ^ i * H < Y := by
  have := Nat.find_min _ hi
  push Not at this
  exact this

theorem sum_blocks_le {H Y : ℕ} (hH : 1 ≤ H) :
    ∑ i ∈ range (nBlocks H Y hH), 2 ^ i * H ≤ 2 * Y := by
  rw [← sum_mul]
  rcases Nat.eq_zero_or_pos (nBlocks H Y hH) with h0 | hpos
  · rw [h0]; simp
  · have h1 := lt_of_lt_nBlocks hH (show nBlocks H Y hH - 1 < nBlocks H Y hH by omega)
    have hgs : ∑ i ∈ range (nBlocks H Y hH), 2 ^ i < 2 ^ nBlocks H Y hH := by
      have := Nat.geomSum_eq (le_refl 2) (nBlocks H Y hH)
      simp at this
      rw [this]
      exact Nat.sub_lt (Nat.two_pow_pos _) one_pos
    have h2 : 2 ^ nBlocks H Y hH = 2 * 2 ^ (nBlocks H Y hH - 1) := by
      rw [← pow_succ']; congr 1; omega
    calc (∑ i ∈ range (nBlocks H Y hH), 2 ^ i) * H ≤ 2 ^ nBlocks H Y hH * H :=
          Nat.mul_le_mul_right _ hgs.le
      _ = 2 * (2 ^ (nBlocks H Y hH - 1) * H) := by rw [h2]; ring
      _ ≤ 2 * Y := by omega

theorem cover_blocks {H Y : ℕ} (hH : 1 ≤ H) :
    Set.Ico (H : ℝ) Y ⊆ ⋃ i : Fin (nBlocks H Y hH),
      Set.Icc (((2 ^ (i : ℕ) * H : ℕ) : ℝ)) (2 * ((2 ^ (i : ℕ) * H : ℕ) : ℝ)) := by
  intro y hy
  have hy0 : (1 : ℝ) ≤ y / H := by
    rw [le_div_iff₀ (by exact_mod_cast hH)]; linarith [hy.1]
  set i := Nat.log 2 ⌊y / H⌋₊ with hi
  have hfl : 1 ≤ ⌊y / H⌋₊ := Nat.le_floor (by simpa using hy0)
  have hlo : 2 ^ i ≤ ⌊y / H⌋₊ := Nat.pow_log_le_self 2 (by omega)
  have hhi : ⌊y / H⌋₊ < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hlo' : ((2 ^ i : ℕ) : ℝ) * H ≤ y := by
    have : ((2 ^ i : ℕ) : ℝ) ≤ y / H := le_trans (by exact_mod_cast hlo) (Nat.floor_le (by linarith))
    rwa [le_div_iff₀ hHpos] at this
  have hhi' : y < ((2 ^ (i + 1) : ℕ) : ℝ) * H := by
    have : y / H < ((2 ^ (i + 1) : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one (y / H)
      have h3 : (⌊y / H⌋₊ : ℝ) + 1 ≤ ((2 ^ (i + 1) : ℕ) : ℝ) := by exact_mod_cast hhi
      linarith
    rwa [div_lt_iff₀ hHpos] at this
  have hiN : i < nBlocks H Y hH := by
    by_contra hge
    push Not at hge
    have h1 : Y ≤ 2 ^ (nBlocks H Y hH) * H := Nat.find_spec (⟨Y, le_trans (Nat.lt_two_pow_self).le
      (Nat.le_mul_of_pos_right _ hH)⟩ : ∃ N, Y ≤ 2 ^ N * H)
    have h2 : 2 ^ (nBlocks H Y hH) * H ≤ 2 ^ i * H :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hge)
    have : (Y : ℝ) ≤ ((2 ^ i : ℕ) : ℝ) * H := by exact_mod_cast h1.trans h2
    linarith [hy.2]
  refine Set.mem_iUnion.2 ⟨⟨i, hiN⟩, ?_, ?_⟩
  · push_cast at hlo' ⊢; linarith
  · push_cast at hhi' ⊢; rw [pow_succ] at hhi'; linarith

theorem coprime_mod_two_pow {a u : ℕ} (ha : 1 ≤ a) (hodd : u % 2 = 1) :
    Nat.Coprime (u % 2 ^ a) (2 ^ a) := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_two_right, Nat.odd_iff]
  rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]
  exact hodd

/-- **The core of Lemma `lem:e2a-variance`**: `q V'_Y ≤ Σ_i I(2^i H, H, q)`, the sum over the
dyadic blocks covering `[H, Y)`. -/
theorem core_variance {a M Y : ℕ} (ha : 1 ≤ a) (hM : 1 ≤ M) :
    ENNReal.ofReal (((2 ^ a : ℕ) : ℝ) * Vvar (2 ^ a) M Y) ≤
      ∑ i ∈ range (nBlocks (2 ^ a * M) Y (Nat.one_le_iff_ne_zero.2 (by positivity))),
        prachInt (((2 ^ i * (2 ^ a * M) : ℕ) : ℝ)) ((2 ^ a * M : ℕ) : ℝ) (2 ^ a) := by
  set q := 2 ^ a with hqdef
  set H := q * M with hHdef
  have hq1 : 1 ≤ q := Nat.one_le_two_pow
  have hH1 : 1 ≤ H := Nat.one_le_iff_ne_zero.2 (by positivity)
  set S := (Ico (2 * H) Y).filter (fun u => u % 2 = 1) with hS
  set C := (range q).filter (fun c => Nat.Coprime c q) with hC
  set N := nBlocks H Y hH1
  set g : ℕ → ℝ → ENNReal := fun c y => gfun q c (H : ℝ) y with hg
  have hmaps : ∀ u ∈ S, u % q ∈ C := by
    intro u hu
    simp only [hS, mem_filter] at hu
    simp only [hC, mem_filter, mem_range]
    exact ⟨Nat.mod_lt _ (by omega), coprime_mod_two_pow ha hu.2⟩
  have hpiece : ∀ u ∈ S, ENNReal.ofReal ((q : ℝ) * Afun q M u ^ 2) =
      ∫⁻ y in Set.Ico ((u : ℝ) - q) u, g (u % q) y := by
    intro u hu
    simp only [hS, mem_filter, mem_Ico] at hu
    have huq : q ≤ u := by
      have : q ≤ H := Nat.le_mul_of_pos_right _ hM
      omega
    exact (lintegral_piece ha huq hu.2).symm
  unfold Vvar
  rw [mul_sum, ENNReal.ofReal_sum_of_nonneg (fun u _ => by positivity), sum_congr rfl hpiece,
    ← sum_fiberwise_of_maps_to hmaps]
  unfold prachInt
  rw [sum_comm]
  refine sum_le_sum fun c hc => ?_
  have hfib : ∀ u ∈ S.filter (fun u => u % q = c), g (u % q) = g c := by
    intro u hu; rw [(mem_filter.1 hu).2]
  rw [sum_congr rfl (fun u hu => by rw [hfib u hu])]
  rw [← lintegral_biUnion_finset (fun u hu u' hu' hne => Ico_disj hq1 hne
      (by rw [(mem_filter.1 hu).2, (mem_filter.1 hu').2])) (fun _ _ => measurableSet_Ico)]
  have hsub : (⋃ u ∈ S.filter (fun u => u % q = c), Set.Ico ((u : ℝ) - q) u) ⊆
      Set.Ico (H : ℝ) Y := by
    intro y hy
    simp only [Set.mem_iUnion, mem_filter, hS, mem_Ico] at hy
    obtain ⟨u, ⟨⟨⟨h1, h2⟩, -⟩, -⟩, hy⟩ := hy
    have hqH : q ≤ H := Nat.le_mul_of_pos_right _ hM
    have h1' : (2 * H : ℝ) ≤ u := by exact_mod_cast h1
    have h2' : (u : ℝ) ≤ Y := by exact_mod_cast h2.le
    have hqH' : (q : ℝ) ≤ H := by exact_mod_cast hqH
    have h2'' : (u : ℝ) < Y := by exact_mod_cast h2
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  calc ∫⁻ y in ⋃ u ∈ S.filter (fun u => u % q = c), Set.Ico ((u : ℝ) - q) u, g c y
      ≤ ∫⁻ y in Set.Ico (H : ℝ) Y, g c y := lintegral_mono_set hsub
    _ ≤ ∫⁻ y in ⋃ i : Fin N, Set.Icc (((2 ^ (i : ℕ) * H : ℕ) : ℝ)) (2 * ((2 ^ (i : ℕ) * H : ℕ) : ℝ)),
          g c y := lintegral_mono_set (cover_blocks hH1)
    _ ≤ ∑' i : Fin N, ∫⁻ y in Set.Icc (((2 ^ (i : ℕ) * H : ℕ) : ℝ))
          (2 * ((2 ^ (i : ℕ) * H : ℕ) : ℝ)), g c y := lintegral_iUnion_le _ _
    _ = ∑ i ∈ range N, ∫⁻ y in Set.Icc (((2 ^ i * H : ℕ) : ℝ)) (2 * ((2 ^ i * H : ℕ) : ℝ)),
          g c y := by
        rw [tsum_fintype]
        exact Fin.sum_univ_eq_sum_range
          (fun i => ∫⁻ y in Set.Icc (((2 ^ i * H : ℕ) : ℝ)) (2 * ((2 ^ i * H : ℕ) : ℝ)), g c y) N

/-- `q V'_Y ≤ C_P H (2Y) log²(qY)`, from `[Pra]` for `q = 2^a`. -/
theorem variance_general {C_P : ℝ} (hP : Pra2 C_P) {a M Y : ℕ} (ha : 1 ≤ a) (hM : 1 ≤ M) :
    ((2 ^ a : ℕ) : ℝ) * Vvar (2 ^ a) M Y ≤
      C_P * ((2 ^ a * M : ℕ) : ℝ) * (2 * Y) * Real.log (((2 ^ a : ℕ) : ℝ) * Y) ^ 2 := by
  have hcore := core_variance (Y := Y) ha hM
  set q := 2 ^ a with hqdef
  set H := q * M with hHdef
  have hH1 : 1 ≤ H := Nat.one_le_iff_ne_zero.2 (by positivity)
  set N := nBlocks H Y hH1
  have hq2 : 2 ≤ q := by
    rw [hqdef]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hqH : q ≤ H := Nat.le_mul_of_pos_right _ hM
  have hlogY : ∀ i < N, Real.log (q * ((2 ^ i * H : ℕ) : ℝ)) ^ 2 ≤ Real.log (q * Y) ^ 2 := by
    intro i hi
    have hlt := lt_of_lt_nBlocks hH1 hi
    have h1 : (1 : ℝ) ≤ q * ((2 ^ i * H : ℕ) : ℝ) := by
      have : 1 ≤ q * (2 ^ i * H) := Nat.one_le_iff_ne_zero.2 (by positivity)
      exact_mod_cast this
    have h2 : q * ((2 ^ i * H : ℕ) : ℝ) ≤ q * Y := by
      have : q * (2 ^ i * H) ≤ q * Y := Nat.mul_le_mul_left _ hlt.le
      exact_mod_cast this
    exact pow_le_pow_left₀ (Real.log_nonneg h1) (Real.log_le_log (by linarith) h2) 2
  have hstep : ∀ i ∈ range N, prachInt (((2 ^ i * H : ℕ) : ℝ)) (H : ℝ) q ≤
      ENNReal.ofReal (C_P * H * ((2 ^ i * H : ℕ) : ℝ) * Real.log (q * Y) ^ 2) := by
    intro i hi
    have hi' := mem_range.1 hi
    have hx2 : (2 : ℝ) ≤ ((2 ^ i * H : ℕ) : ℝ) := by
      have : 2 ≤ 2 ^ i * H := le_trans hq2 (le_trans hqH (Nat.le_mul_of_pos_left _ (by positivity)))
      exact_mod_cast this
    have hHx : (H : ℝ) ≤ ((2 ^ i * H : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left _ (by positivity)
    have hqx : ((q : ℕ) : ℝ) ≤ ((2 ^ i * H : ℕ) : ℝ) :=
      le_trans (by exact_mod_cast hqH) hHx
    refine le_trans (hP.2 _ _ a ha hx2 hqx (by exact_mod_cast hH1) hHx) ?_
    apply ENNReal.ofReal_le_ofReal
    have := hlogY i hi'
    have h0 : 0 ≤ C_P * H * ((2 ^ i * H : ℕ) : ℝ) := by
      have := hP.1; positivity
    calc C_P * H * ((2 ^ i * H : ℕ) : ℝ) * Real.log (q * ((2 ^ i * H : ℕ) : ℝ)) ^ 2
        ≤ C_P * H * ((2 ^ i * H : ℕ) : ℝ) * Real.log (q * Y) ^ 2 :=
          mul_le_mul_of_nonneg_left this h0
      _ = _ := rfl
  have hsum := le_trans hcore (sum_le_sum hstep)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by have := hP.1; positivity)] at hsum
  have hrhs : 0 ≤ ∑ i ∈ range N, C_P * H * ((2 ^ i * H : ℕ) : ℝ) * Real.log (q * Y) ^ 2 :=
    sum_nonneg (fun i _ => by have := hP.1; positivity)
  rw [ENNReal.ofReal_le_ofReal_iff hrhs] at hsum
  refine le_trans hsum ?_
  rw [← sum_mul, ← mul_sum]
  have hb : (∑ i ∈ range N, ((2 ^ i * H : ℕ) : ℝ)) ≤ 2 * Y := by
    have := sum_blocks_le (Y := Y) hH1
    exact_mod_cast this
  have := hP.1
  have : 0 ≤ C_P * H := by positivity
  calc C_P * H * (∑ i ∈ range N, ((2 ^ i * H : ℕ) : ℝ)) * Real.log (q * Y) ^ 2
      ≤ C_P * H * (2 * Y) * Real.log (q * Y) ^ 2 := by gcongr
    _ = _ := by push_cast; ring

/-- **Lemma `lem:e2a-variance`** (D5 §13, label `lem:e2a-variance`), from `[Pra]` (moduli `2^a`):
for `L ≥ 1`, `X = 2^L`, `q = 2^a` (`a ≥ 1`), `M ≥ 1` with `H = qM ≤ X`,
`V' = Σ_{2H ≤ u < X, u odd} A(u)² ≤ C_V M X L²` with `C_V = 3.86 C_P` (the paper's constant). -/
theorem lemma_variance {C_P : ℝ} (hP : Pra2 C_P) {L a M : ℕ} (hL : 1 ≤ L) (ha : 1 ≤ a)
    (hM : 1 ≤ M) (hHX : 2 ^ a * M ≤ 2 ^ L) :
    Vvar (2 ^ a) M (2 ^ L) ≤ (3.86 * C_P) * M * (2 ^ L : ℝ) * (L : ℝ) ^ 2 := by
  have h := variance_general (Y := 2 ^ L) hP ha hM
  have hq : (0 : ℝ) < ((2 ^ a : ℕ) : ℝ) := by positivity
  have hqX : ((2 ^ a : ℕ) : ℝ) ≤ 2 ^ L := by
    have : 2 ^ a ≤ 2 ^ L := le_trans (Nat.le_mul_of_pos_right _ hM) hHX
    exact_mod_cast this
  have hlog : Real.log (((2 ^ a : ℕ) : ℝ) * ((2 ^ L : ℕ) : ℝ)) ^ 2 ≤ 1.93 * (L : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) * ((2 ^ L : ℕ) : ℝ) := by
      have : 1 ≤ 2 ^ a * 2 ^ L := Nat.one_le_iff_ne_zero.2 (by positivity)
      exact_mod_cast this
    have h2 : ((2 ^ a : ℕ) : ℝ) * ((2 ^ L : ℕ) : ℝ) ≤ 2 ^ (2 * L) := by
      rw [pow_mul', show ((2 : ℝ) ^ L) ^ 2 = 2 ^ L * 2 ^ L by ring]
      push_cast
      push_cast at hqX
      exact mul_le_mul_of_nonneg_right hqX (by positivity)
    have h3 : Real.log (((2 ^ a : ℕ) : ℝ) * ((2 ^ L : ℕ) : ℝ)) ≤ 2 * L * Real.log 2 := by
      calc _ ≤ Real.log ((2 : ℝ) ^ (2 * L)) := Real.log_le_log (by linarith) h2
        _ = 2 * L * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
    have h4 := Real.log_two_lt_d9
    have h5 : 0 ≤ Real.log (((2 ^ a : ℕ) : ℝ) * ((2 ^ L : ℕ) : ℝ)) := Real.log_nonneg h1
    have h6 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc _ ≤ (2 * L * Real.log 2) ^ 2 := pow_le_pow_left₀ h5 h3 2
      _ = 4 * Real.log 2 ^ 2 * (L : ℝ) ^ 2 := by ring
      _ ≤ 1.93 * (L : ℝ) ^ 2 := by
          gcongr
          nlinarith
  have hCP := hP.1
  have key : ((2 ^ a : ℕ) : ℝ) * Vvar (2 ^ a) M (2 ^ L) ≤
      ((2 ^ a : ℕ) : ℝ) * ((3.86 * C_P) * M * (2 ^ L : ℝ) * (L : ℝ) ^ 2) := by
    refine le_trans h ?_
    have : 0 ≤ C_P * ((2 ^ a * M : ℕ) : ℝ) * (2 * ((2 ^ L : ℕ) : ℝ)) := by positivity
    calc _ ≤ C_P * ((2 ^ a * M : ℕ) : ℝ) * (2 * ((2 ^ L : ℕ) : ℝ)) * (1.93 * (L : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hlog this
      _ = _ := by push_cast; ring
  exact le_of_mul_le_mul_left key hq

/-- **Lemma `lem:e2a-variance3X`** (D5 §13, label `lem:e2a-variance3X`), from `[Pra]` (moduli
`2^a`): for `L ≥ 10^4`, with `C_V = 3.86 C_P`,
`V'_{3X} = Σ_{2H ≤ u < 3X, u odd} A(u)² ≤ 3.002 C_V M X L²`. -/
theorem lemma_variance3X {C_P : ℝ} (hP : Pra2 C_P) {L a M : ℕ} (hL : 10 ^ 4 ≤ L) (ha : 1 ≤ a)
    (hM : 1 ≤ M) (hHX : 2 ^ a * M ≤ 2 ^ L) :
    Vvar (2 ^ a) M (3 * 2 ^ L) ≤ 3.002 * (3.86 * C_P) * M * (2 ^ L : ℝ) * (L : ℝ) ^ 2 := by
  have h := variance_general (Y := 3 * 2 ^ L) hP ha hM
  have hq : (0 : ℝ) < ((2 ^ a : ℕ) : ℝ) := by positivity
  have hqX : ((2 ^ a : ℕ) : ℝ) ≤ 2 ^ L := by
    have : 2 ^ a ≤ 2 ^ L := le_trans (Nat.le_mul_of_pos_right _ hM) hHX
    exact_mod_cast this
  have hLr : (10000 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog : 6 * Real.log (((2 ^ a : ℕ) : ℝ) * ((3 * 2 ^ L : ℕ) : ℝ)) ^ 2 ≤
      3.002 * 3.86 * (L : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) * ((3 * 2 ^ L : ℕ) : ℝ) := by
      have : 1 ≤ 2 ^ a * (3 * 2 ^ L) := Nat.one_le_iff_ne_zero.2 (by positivity)
      exact_mod_cast this
    have h2 : ((2 ^ a : ℕ) : ℝ) * ((3 * 2 ^ L : ℕ) : ℝ) ≤ 2 ^ (2 * L + 2) := by
      rw [show 2 * L + 2 = L + L + 2 by ring, pow_add, pow_add]
      push_cast
      push_cast at hqX
      have : (0 : ℝ) ≤ 2 ^ L := by positivity
      nlinarith
    have h3 : Real.log (((2 ^ a : ℕ) : ℝ) * ((3 * 2 ^ L : ℕ) : ℝ)) ≤ (2 * L + 2) * Real.log 2 := by
      calc _ ≤ Real.log ((2 : ℝ) ^ (2 * L + 2)) := Real.log_le_log (by linarith) h2
        _ = (2 * L + 2) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
    have h4 := Real.log_two_lt_d9
    have h5 : 0 ≤ Real.log (((2 ^ a : ℕ) : ℝ) * ((3 * 2 ^ L : ℕ) : ℝ)) := Real.log_nonneg h1
    have h6 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h7 : Real.log (((2 ^ a : ℕ) : ℝ) * ((3 * 2 ^ L : ℕ) : ℝ)) ^ 2 ≤
        ((2 * L + 2) * Real.log 2) ^ 2 := pow_le_pow_left₀ h5 h3 2
    have h8 : Real.log 2 ^ 2 ≤ 0.4805 := by nlinarith
    have h9 : ((2 * (L : ℝ) + 2) * Real.log 2) ^ 2 = (2 * L + 2) ^ 2 * Real.log 2 ^ 2 := by ring
    have h10 : (2 * (L : ℝ) + 2) ^ 2 * Real.log 2 ^ 2 ≤ (2 * L + 2) ^ 2 * 0.4805 :=
      mul_le_mul_of_nonneg_left h8 (by positivity)
    nlinarith
  have hCP := hP.1
  have key : ((2 ^ a : ℕ) : ℝ) * Vvar (2 ^ a) M (3 * 2 ^ L) ≤
      ((2 ^ a : ℕ) : ℝ) * (3.002 * (3.86 * C_P) * M * (2 ^ L : ℝ) * (L : ℝ) ^ 2) := by
    refine le_trans h ?_
    have : 0 ≤ C_P * ((2 ^ a * M : ℕ) : ℝ) * ((2 ^ L : ℕ) : ℝ) := by positivity
    calc _ = C_P * ((2 ^ a * M : ℕ) : ℝ) * ((2 ^ L : ℕ) : ℝ) *
          (6 * Real.log (((2 ^ a : ℕ) : ℝ) * ((3 * 2 ^ L : ℕ) : ℝ)) ^ 2) := by push_cast; ring
      _ ≤ C_P * ((2 ^ a * M : ℕ) : ℝ) * ((2 ^ L : ℕ) : ℝ) * (3.002 * 3.86 * (L : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hlog this
      _ = _ := by push_cast; ring
  exact le_of_mul_le_mul_left key hq

/-! ## Proposition `prop:e2a-gap`: primes in windows -/

/-- `F` *ignores the window* `[a, a+g)` on `[0, X)`: `F(u)` depends only on `u mod 2^a` and
`⌊u / 2^{a+g}⌋`, for `u < X = 2^L`. -/
def IgnoresWindow (L a g : ℕ) (F : ℕ → ℂ) : Prop :=
  ∀ u u', u < 2 ^ L → u' < 2 ^ L → u % 2 ^ a = u' % 2 ^ a → u / 2 ^ (a + g) = u' / 2 ^ (a + g) →
    F u = F u'

theorem sum_range_mul_split {β : Type*} [AddCommMonoid β] (f : ℕ → β) (q N : ℕ) :
    ∑ u ∈ range (q * N), f u = ∑ i ∈ range N, ∑ j ∈ range q, f (j + q * i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [add_comm]

theorem vonMangoldt_le_logB {t X : ℕ} (ht : t < X) : Λ t ≤ Real.log X := by
  rcases Nat.eq_zero_or_pos t with rfl | hpos
  · simp only [ArithmeticFunction.map_zero]; exact Real.log_natCast_nonneg X
  · exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hpos)
      (by exact_mod_cast ht.le))

/-- The shift identity for one `m` (proof of `prop:e2a-gap`): with `X = q 2^g W`,
`‖Σ_{u<X} Λ(u+qm) F(u) - Σ_{u<X} Λ(u) F(u)‖ ≤ 2 m q W log(2X)` for `m ≤ 2^g`. -/
theorem shift_bound {L a g m : ℕ} (hag : a + g ≤ L) (hm : m ≤ 2 ^ g) (F : ℕ → ℂ)
    (hF1 : ∀ u, u < 2 ^ L → ‖F u‖ ≤ 1) (hFi : IgnoresWindow L a g F) :
    ‖∑ u ∈ range (2 ^ L), (Λ (u + 2 ^ a * m) : ℂ) * F u -
        ∑ u ∈ range (2 ^ L), (Λ u : ℂ) * F u‖ ≤
      2 * m * (2 ^ a * 2 ^ (L - a - g) : ℕ) * Real.log (2 * 2 ^ L : ℕ) := by
  set q := 2 ^ a with hq
  set P := 2 ^ g with hP
  set W := 2 ^ (L - a - g) with hW
  set B := Real.log (2 * 2 ^ L : ℕ) with hB
  have hX : 2 ^ L = q * (P * W) := by
    rw [hq, hP, hW, ← pow_add, ← pow_add]; congr 1; omega
  have hq1 : 1 ≤ q := Nat.one_le_two_pow
  have hP1 : 1 ≤ P := Nat.one_le_two_pow
  have hB0 : 0 ≤ B := Real.log_natCast_nonneg _
  -- the decomposition u = j + q (v + P w)
  have hdec : ∀ f : ℕ → ℂ, ∑ u ∈ range (2 ^ L), f u =
      ∑ w ∈ range W, ∑ j ∈ range q, ∑ v ∈ range P, f (j + q * (v + P * w)) := by
    intro f
    rw [hX, sum_range_mul_split _ q (P * W), sum_range_mul_split _ P W]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_comm]
  rw [hdec, hdec, ← sum_sub_distrib]
  have hbd : ∀ w ∈ range W, ∀ j ∈ range q,
      ‖∑ v ∈ range P, (Λ (j + q * (v + P * w) + q * m) : ℂ) * F (j + q * (v + P * w)) -
        ∑ v ∈ range P, (Λ (j + q * (v + P * w)) : ℂ) * F (j + q * (v + P * w))‖ ≤ 2 * m * B := by
    intro w hw j hj
    rw [mem_range] at hw hj
    have hlt : ∀ v < P, j + q * (v + P * w) < 2 ^ L := by
      intro v hv
      rw [hX]
      have : v + P * w + 1 ≤ P * W := by
        have : P * w + P ≤ P * W := by
          have := Nat.mul_le_mul_left P (show w + 1 ≤ W by omega); simpa [mul_add] using this
        omega
      have : q * (v + P * w + 1) ≤ q * (P * W) := Nat.mul_le_mul_left _ this
      nlinarith
    set c := F (j + q * (P * w)) with hc
    have hFv : ∀ v < P, F (j + q * (v + P * w)) = c := by
      intro v hv
      apply hFi _ _ (hlt v hv) (by simpa using hlt 0 hP1)
      · rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
      · rw [pow_add, ← hq, ← hP]
        have h1 : j + q * (v + P * w) = (j + q * v) + (q * P) * w := by ring
        have h2 : j + q * (P * w) = j + (q * P) * w := by ring
        have hjv : j + q * v < q * P := by
          have : q * v + q ≤ q * P := by
            have := Nat.mul_le_mul_left q (show v + 1 ≤ P by omega); simpa [mul_add] using this
          omega
        rw [h1, h2, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt hjv, Nat.div_eq_of_lt (by omega)]
    have hc1 : ‖c‖ ≤ 1 := hF1 _ (by simpa using hlt 0 hP1)
    set φ : ℕ → ℝ := fun v => Λ (j + q * (v + P * w)) with hφ
    have e1 : ∑ v ∈ range P, (Λ (j + q * (v + P * w) + q * m) : ℂ) * F (j + q * (v + P * w)) =
        c * ∑ v ∈ range P, (φ (m + v) : ℂ) := by
      rw [mul_sum]
      refine sum_congr rfl fun v hv => ?_
      rw [hFv v (mem_range.1 hv), mul_comm]
      congr 3
      ring
    have e2 : ∑ v ∈ range P, (Λ (j + q * (v + P * w)) : ℂ) * F (j + q * (v + P * w)) =
        c * ∑ v ∈ range P, (φ v : ℂ) := by
      rw [mul_sum]
      refine sum_congr rfl fun v hv => ?_
      rw [hFv v (mem_range.1 hv), mul_comm]
    have htel : ∑ v ∈ range P, φ (m + v) - ∑ v ∈ range P, φ v =
        ∑ v ∈ range m, φ (P + v) - ∑ v ∈ range m, φ v := by
      have h1 := sum_range_add φ m P
      have h2 := sum_range_add φ P m
      rw [add_comm P m] at h2
      linarith
    have hφB : ∀ v < P + m, φ v ≤ B := by
      intro v hv
      apply vonMangoldt_le_logB
      have : j + q * (v + P * w) < 2 * 2 ^ L := by
        rw [hX]
        have h3 : v + P * w + 1 ≤ P * W + P := by
          have : P * w + P ≤ P * W := by
            have := Nat.mul_le_mul_left P (show w + 1 ≤ W by omega); simpa [mul_add] using this
          omega
        have h4 : q * (v + P * w + 1) ≤ q * (P * W + P) := Nat.mul_le_mul_left _ h3
        have h5 : q * P ≤ q * (P * W) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))
        nlinarith
      exact this
    have hφ0 : ∀ v, 0 ≤ φ v := fun v => vonMangoldt_nonneg
    rw [e1, e2, ← mul_sub, norm_mul]
    have hreal : (∑ v ∈ range P, (φ (m + v) : ℂ)) - ∑ v ∈ range P, (φ v : ℂ) =
        ((∑ v ∈ range m, φ (P + v) - ∑ v ∈ range m, φ v : ℝ) : ℂ) := by
      rw [← htel]; push_cast; rfl
    rw [hreal, Complex.norm_real, Real.norm_eq_abs]
    have hs1 : ∑ v ∈ range m, φ (P + v) ≤ m * B := by
      have := sum_le_card_nsmul (range m) (fun v => φ (P + v)) B
        (fun v hv => hφB _ (by rw [mem_range] at hv; omega))
      simpa using this
    have hs2 : ∑ v ∈ range m, φ v ≤ m * B := by
      have := sum_le_card_nsmul (range m) φ B (fun v hv => hφB _ (by rw [mem_range] at hv; omega))
      simpa using this
    have hs3 : 0 ≤ ∑ v ∈ range m, φ (P + v) := sum_nonneg fun v _ => hφ0 _
    have hs4 : 0 ≤ ∑ v ∈ range m, φ v := sum_nonneg fun v _ => hφ0 _
    have habs : |∑ v ∈ range m, φ (P + v) - ∑ v ∈ range m, φ v| ≤ 2 * m * B := by
      rw [abs_le]; constructor <;> nlinarith
    calc ‖c‖ * |∑ v ∈ range m, φ (P + v) - ∑ v ∈ range m, φ v| ≤ 1 * (2 * m * B) :=
          mul_le_mul hc1 habs (abs_nonneg _) zero_le_one
      _ = 2 * m * B := one_mul _
  calc ‖∑ w ∈ range W, (∑ j ∈ range q, ∑ v ∈ range P, (Λ (j + q * (v + P * w) + q * m) : ℂ) *
          F (j + q * (v + P * w)) -
        ∑ j ∈ range q, ∑ v ∈ range P, (Λ (j + q * (v + P * w)) : ℂ) * F (j + q * (v + P * w)))‖
      ≤ ∑ w ∈ range W, ∑ j ∈ range q, 2 * m * B := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun w hw => ?_)
        rw [← sum_sub_distrib]
        exact (norm_sum_le _ _).trans (sum_le_sum fun j hj => hbd w hw j hj)
    _ = 2 * m * (q * W : ℕ) * B := by
        simp only [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

theorem even_vonMangoldt_sum (L : ℕ) :
    ∑ t ∈ (range (2 * 2 ^ L)).filter (fun t => t % 2 = 0), Λ t ≤ (L + 1) * Real.log 2 := by
  rw [← sum_filter_ne_zero]
  have hsub : ((range (2 * 2 ^ L)).filter (fun t => t % 2 = 0)).filter (fun t => Λ t ≠ 0) ⊆
      (range (L + 1)).image (fun k => 2 ^ k) := by
    intro t ht
    simp only [mem_filter, mem_range] at ht
    obtain ⟨⟨htX, hte⟩, hΛ⟩ := ht
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 (vonMangoldt_ne_zero_iff.1 hΛ)
    have h2 : 2 ∣ p ^ k := Nat.dvd_of_mod_eq_zero hte
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
      (Nat.prime_two.dvd_of_dvd_pow h2)).symm
    subst hp2
    refine mem_image.2 ⟨k, mem_range.2 ?_, rfl⟩
    have : 2 ^ k < 2 ^ (L + 1) := by rw [pow_succ]; omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  calc _ ≤ ∑ t ∈ (range (L + 1)).image (fun k => 2 ^ k), Λ t :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
    _ = ∑ k ∈ range (L + 1), Λ (2 ^ k) :=
        sum_image (fun x _ y _ h => Nat.pow_right_injective (le_refl 2) h)
    _ ≤ ∑ k ∈ range (L + 1), Real.log 2 := by
        refine sum_le_sum fun k _ => ?_
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp only [pow_zero, vonMangoldt_apply_one]; exact (Real.log_pos (by norm_num)).le
        · rw [vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime Nat.prime_two]; norm_cast
    _ = (L + 1) * Real.log 2 := by simp

/-- `C_G = 0.63 C_V^{1/2} + 3.06`, with `C_V = 3.86 C_P` (Proposition `prop:e2a-gap`). -/
noncomputable def CG (C_P : ℝ) : ℝ := 0.63 * Real.sqrt (3.86 * C_P) + 3.06

/-- The averaging identity of the proof of `prop:e2a-gap`:
`Σ Λ F - 2 Σ_{odd} F = M⁻¹ Σ F A - M⁻¹ Σ_{m<M} T_m`. -/
theorem gap_identity (X q M : ℕ) (hM : 1 ≤ M) (F : ℕ → ℂ) :
    ∑ u ∈ range X, (Λ u : ℂ) * F u - 2 * ∑ u ∈ (range X).filter (fun u => u % 2 = 1), F u =
      (M : ℂ)⁻¹ * ∑ u ∈ range X, F u * (Afun q M u : ℂ) -
      (M : ℂ)⁻¹ * ∑ m ∈ range M, (∑ u ∈ range X, (Λ (u + q * m) : ℂ) * F u -
        ∑ u ∈ range X, (Λ u : ℂ) * F u) := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hu : ∀ u, F u * (Afun q M u : ℂ) =
      (∑ m ∈ range M, (Λ (u + q * m) : ℂ) * F u) - 2 * M * (if u % 2 = 1 then F u else 0) := by
    intro u
    unfold Afun
    push_cast
    rw [← sum_mul]
    split_ifs <;> push_cast <;> ring
  have e1 : ∑ u ∈ range X, F u * (Afun q M u : ℂ) =
      (∑ m ∈ range M, ∑ u ∈ range X, (Λ (u + q * m) : ℂ) * F u) -
        2 * M * ∑ u ∈ (range X).filter (fun u => u % 2 = 1), F u := by
    rw [sum_congr rfl (fun u _ => hu u), sum_sub_distrib, sum_comm, ← mul_sum, sum_filter]
  have e2 : ∑ m ∈ range M, (∑ u ∈ range X, (Λ (u + q * m) : ℂ) * F u -
        ∑ u ∈ range X, (Λ u : ℂ) * F u) =
      (∑ m ∈ range M, ∑ u ∈ range X, (Λ (u + q * m) : ℂ) * F u) -
        M * ∑ u ∈ range X, (Λ u : ℂ) * F u := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [← mul_sub, e1, e2]
  field_simp
  ring

/-- The real-exponent facts of `prop:e2a-gap`, with `g' = ⌊2g/3⌋`, `Y = 2^L 2^{-g/3}`. -/
theorem gap_real_facts {L a g : ℕ} (hg : 1 ≤ g) (hag : a + g ≤ L) :
    ((2 ^ (2 * g / 3) * 2 ^ a * 2 ^ (L - a - g) : ℕ) : ℝ) ≤ (2 ^ L : ℝ) * (2 : ℝ) ^ (-(g : ℝ) / 3) ∧
    (1 : ℝ) ≤ (2 ^ L : ℝ) * (2 : ℝ) ^ (-(g : ℝ) / 3) ∧
    (2 ^ L : ℝ) / Real.sqrt ((2 ^ (2 * g / 3) : ℕ) : ℝ) ≤
      1.26 * ((2 ^ L : ℝ) * (2 : ℝ) ^ (-(g : ℝ) / 3)) := by
  set g' := 2 * g / 3 with hg'
  have h3g' : 3 * g' ≤ 2 * g := by omega
  have h3g'' : 2 * g ≤ 3 * g' + 2 := by omega
  have hY : (2 ^ L : ℝ) * (2 : ℝ) ^ (-(g : ℝ) / 3) = (2 : ℝ) ^ ((L : ℝ) - g / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]; ring_nf
  rw [hY]
  have hgr : (3 * g' : ℝ) ≤ 2 * g := by exact_mod_cast h3g'
  have hgr' : (2 * g : ℝ) ≤ 3 * g' + 2 := by exact_mod_cast h3g''
  have hgL : (g : ℝ) ≤ L := by exact_mod_cast (show g ≤ L by omega)
  refine ⟨?_, ?_, ?_⟩
  · have hZ : ((2 ^ g' * 2 ^ a * 2 ^ (L - a - g) : ℕ) : ℝ) = (2 : ℝ) ^ (((g' + a + (L - a - g) : ℕ)) : ℝ) := by
      rw [Real.rpow_natCast]; push_cast; rw [pow_add, pow_add]
    rw [hZ]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : g' + a + (L - a - g) = L - (g - g') := by omega
    rw [this, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    linarith
  · exact Real.one_le_rpow (by norm_num) (by linarith)
  · have hsq : Real.sqrt ((2 ^ g' : ℕ) : ℝ) = (2 : ℝ) ^ ((g' : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]; push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
    rw [hsq, ← Real.rpow_natCast, ← Real.rpow_sub (by norm_num)]
    have h13 : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 1.26 := by
      have h1 : (2 : ℝ) ≤ 1.26 ^ (3 : ℝ) := by norm_num
      calc (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ (1.26 ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
        _ = 1.26 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    calc (2 : ℝ) ^ ((L : ℝ) - g' / 2) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3 + ((L : ℝ) - g / 3)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((L : ℝ) - g / 3) := Real.rpow_add (by norm_num) _ _
      _ ≤ 1.26 * (2 : ℝ) ^ ((L : ℝ) - g / 3) :=
          mul_le_mul_of_nonneg_right h13 (by positivity)

/-- `Σ_{u < X, u odd, u ≥ 2H} |A(u)| ≤ X L √(C_V M)` (Cauchy–Schwarz and Lemma `lem:e2a-variance`). -/
theorem odd_large_bound {C_P : ℝ} (hP : Pra2 C_P) {L a M : ℕ} (hL : 1 ≤ L) (ha : 1 ≤ a)
    (hM : 1 ≤ M) (hHX : 2 ^ a * M ≤ 2 ^ L) :
    ∑ u ∈ (Ico (2 * (2 ^ a * M)) (2 ^ L)).filter (fun u => u % 2 = 1), |Afun (2 ^ a) M u| ≤
      (2 ^ L : ℝ) * L * Real.sqrt (3.86 * C_P * M) := by
  have hV := lemma_variance hP hL ha hM hHX
  set S := (Ico (2 * (2 ^ a * M)) (2 ^ L)).filter (fun u => u % 2 = 1)
  have hcard : (S.card : ℝ) ≤ 2 ^ L := by
    have : S.card ≤ 2 ^ L := (card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun u => |Afun (2 ^ a) M u|)
  simp only [sq_abs] at hcs
  have hVv : ∑ u ∈ S, Afun (2 ^ a) M u ^ 2 = Vvar (2 ^ a) M (2 ^ L) := rfl
  rw [hVv] at hcs
  have h0 : 0 ≤ ∑ u ∈ S, |Afun (2 ^ a) M u| := sum_nonneg fun _ _ => abs_nonneg _
  have hV0 : 0 ≤ Vvar (2 ^ a) M (2 ^ L) := sum_nonneg fun _ _ => sq_nonneg _
  have hCP := hP.1
  have hsq : (∑ u ∈ S, |Afun (2 ^ a) M u|) ^ 2 ≤ ((2 ^ L : ℝ) * L * Real.sqrt (3.86 * C_P * M)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    calc _ ≤ (S.card : ℝ) * Vvar (2 ^ a) M (2 ^ L) := hcs
      _ ≤ (2 ^ L : ℝ) * ((3.86 * C_P) * M * (2 ^ L : ℝ) * (L : ℝ) ^ 2) :=
          mul_le_mul hcard hV hV0 (by positivity)
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ h0 (by positivity) (by norm_num)).1 hsq

/-- Even `u`: `Σ_{u < X even} |A(u)| ≤ M (L+1) log 2`. -/
theorem even_bound {L a M : ℕ} (ha : 1 ≤ a) (hHX : 2 ^ a * M ≤ 2 ^ L) :
    ∑ u ∈ (range (2 ^ L)).filter (fun u => u % 2 = 0), |Afun (2 ^ a) M u| ≤
      M * ((L + 1) * Real.log 2) := by
  have hq2 : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
  have hA : ∀ u ∈ (range (2 ^ L)).filter (fun u => u % 2 = 0),
      |Afun (2 ^ a) M u| = ∑ m ∈ range M, Λ (u + 2 ^ a * m) := by
    intro u hu
    have hu2 : ¬ u % 2 = 1 := by have := (mem_filter.1 hu).2; omega
    unfold Afun
    simp only [hu2, ↓reduceIte, mul_zero, sub_zero]
    exact abs_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg)
  rw [sum_congr rfl hA, sum_comm]
  have hm : ∀ m ∈ range M, ∑ u ∈ (range (2 ^ L)).filter (fun u => u % 2 = 0), Λ (u + 2 ^ a * m) ≤
      (L + 1) * Real.log 2 := by
    intro m hm
    rw [← sum_image (s := (range (2 ^ L)).filter (fun u => u % 2 = 0)) (g := fun u => u + 2 ^ a * m)
      (f := fun t => Λ t) (fun x _ y _ h => by simpa using h)]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg))
      (even_vonMangoldt_sum L)
    intro t ht
    obtain ⟨u, hu, rfl⟩ := mem_image.1 ht
    simp only [mem_filter, mem_range] at hu ⊢
    have hmM : 2 ^ a * m < 2 ^ a * M := Nat.mul_lt_mul_of_pos_left (mem_range.1 hm) (by positivity)
    refine ⟨by omega, ?_⟩
    rw [hq2, mul_assoc, Nat.add_mul_mod_self_left]
    exact hu.2
  calc _ ≤ ∑ m ∈ range M, (L + 1) * Real.log 2 := sum_le_sum hm
    _ = _ := by simp

/-- Odd `u < 2H`: `Σ |A(u)| ≤ H · M · log(2X)` when `log(2X) ≥ 2`. -/
theorem odd_small_bound {L a M : ℕ} (hHX : 2 ^ a * M ≤ 2 ^ L)
    (hB2 : 2 ≤ Real.log (2 * 2 ^ L : ℕ)) :
    ∑ u ∈ (range (2 ^ L)).filter (fun u => u % 2 = 1 ∧ u < 2 * (2 ^ a * M)), |Afun (2 ^ a) M u| ≤
      (2 ^ a * M : ℕ) * (M * Real.log (2 * 2 ^ L : ℕ)) := by
  set B := Real.log (2 * 2 ^ L : ℕ)
  set S := (range (2 ^ L)).filter (fun u => u % 2 = 1 ∧ u < 2 * (2 ^ a * M))
  have hAb : ∀ u ∈ S, |Afun (2 ^ a) M u| ≤ M * B := by
    intro u hu
    simp only [S, mem_filter, mem_range] at hu
    have hS0 : 0 ≤ ∑ m ∈ range M, Λ (u + 2 ^ a * m) := sum_nonneg fun _ _ => vonMangoldt_nonneg
    have hSB : ∑ m ∈ range M, Λ (u + 2 ^ a * m) ≤ M * B := by
      have := sum_le_card_nsmul (range M) (fun m => Λ (u + 2 ^ a * m)) B (fun m hm => by
        apply vonMangoldt_le_logB
        have : 2 ^ a * m < 2 ^ a * M := Nat.mul_lt_mul_of_pos_left (mem_range.1 hm) (by positivity)
        omega)
      simpa using this
    unfold Afun
    simp only [hu.2.1, ↓reduceIte, mul_one]
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> nlinarith
  have hcard : S.card ≤ 2 ^ a * M := by
    have : S.card ≤ (range (2 ^ a * M)).card := by
      apply card_le_card_of_injOn (fun u => u / 2)
      · intro u hu
        simp only [S, coe_filter, Set.mem_setOf_eq, mem_range] at hu
        simp only [coe_range, Set.mem_Iio]; omega
      · intro u hu v hv h
        simp only [S, coe_filter, Set.mem_setOf_eq, mem_range] at hu hv
        simp only at h; omega
    simpa using this
  calc _ ≤ ∑ u ∈ S, M * B := sum_le_sum hAb
    _ = S.card * (M * B) := by simp
    _ ≤ (2 ^ a * M : ℕ) * (M * B) := by
        have : 0 ≤ (M : ℝ) * B := by positivity
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) this

/-- **Proposition `prop:e2a-gap`** (D5 §13, label `prop:e2a-gap`), from `[Pra]` for the moduli
`2^a` (through Lemma `lem:e2a-variance`): with `C_G = 0.63 C_V^{1/2} + 3.06`, `C_V = 3.86 C_P`, for
all integers `L ≥ 2`, `a ≥ 1`, `g ≥ 1` with `a + g ≤ L`, `X = 2^L`, and every `F` with `|F| ≤ 1`
that ignores the window `[a, a+g)`:
`|Σ_{u<X} Λ(u) F(u) - 2 Σ_{u<X odd} F(u)| ≤ 2 C_G L X 2^{-g/3}`. Exactly as printed. -/
theorem prop_gap {C_P : ℝ} (hP : Pra2 C_P) {L a g : ℕ} (hL : 2 ≤ L) (ha : 1 ≤ a) (hg : 1 ≤ g)
    (hag : a + g ≤ L) (F : ℕ → ℂ) (hF1 : ∀ u, u < 2 ^ L → ‖F u‖ ≤ 1)
    (hFi : IgnoresWindow L a g F) :
    ‖∑ u ∈ range (2 ^ L), (Λ u : ℂ) * F u -
        2 * ∑ u ∈ (range (2 ^ L)).filter (fun u => u % 2 = 1), F u‖ ≤
      2 * CG C_P * L * (2 ^ L : ℝ) * (2 : ℝ) ^ (-(g : ℝ) / 3) := by
  set g' := 2 * g / 3 with hg'
  set M := 2 ^ g' with hMdef
  have hM1 : 1 ≤ M := Nat.one_le_two_pow
  have hg'g : g' < g := by omega
  have hHX : 2 ^ a * M ≤ 2 ^ L := by
    rw [hMdef, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  set B := Real.log (2 * 2 ^ L : ℕ) with hB
  have hBeq : B = (L + 1) * Real.log 2 := by
    rw [hB, show 2 * 2 ^ L = 2 ^ (L + 1) by ring, Nat.cast_pow, Real.log_pow]; push_cast; ring
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hB2 : 2 ≤ B := by rw [hBeq]; nlinarith
  have hCP := hP.1
  obtain ⟨hZY, hY1, hXM⟩ := gap_real_facts hg hag
  set Y := (2 ^ L : ℝ) * (2 : ℝ) ^ (-(g : ℝ) / 3) with hYdef
  set Z : ℝ := ((2 ^ g' * 2 ^ a * 2 ^ (L - a - g) : ℕ) : ℝ) with hZdef
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hMpos : (0 : ℝ) < M := by linarith
  rw [gap_identity (2 ^ L) (2 ^ a) M hM1 F]
  -- the shift terms
  have hT : ∀ m ∈ range M, ‖∑ u ∈ range (2 ^ L), (Λ (u + 2 ^ a * m) : ℂ) * F u -
      ∑ u ∈ range (2 ^ L), (Λ u : ℂ) * F u‖ ≤ 2 * Z * B := by
    intro m hm
    have hmM : m < M := mem_range.1 hm
    refine (shift_bound hag (by
      have : M ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg'g.le
      omega) F hF1 hFi).trans ?_
    have hmr : (m : ℝ) ≤ M := by exact_mod_cast hmM.le
    have hB0 : 0 ≤ B := by linarith
    rw [← hB]
    calc 2 * (m : ℝ) * ((2 ^ a * 2 ^ (L - a - g) : ℕ) : ℝ) * B ≤
        2 * (M : ℝ) * ((2 ^ a * 2 ^ (L - a - g) : ℕ) : ℝ) * B := by gcongr
      _ = 2 * Z * B := by rw [hZdef, hMdef]; push_cast; ring
  have hTsum : ‖(M : ℂ)⁻¹ * ∑ m ∈ range M, (∑ u ∈ range (2 ^ L), (Λ (u + 2 ^ a * m) : ℂ) * F u -
      ∑ u ∈ range (2 ^ L), (Λ u : ℂ) * F u)‖ ≤ 2 * Z * B := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (M : ℝ)⁻¹ * ‖_‖ ≤ (M : ℝ)⁻¹ * ∑ m ∈ range M, 2 * Z * B :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum hT)) (by positivity)
      _ = 2 * Z * B := by simp; field_simp
  -- the main term
  have hAsplit : ∑ u ∈ range (2 ^ L), |Afun (2 ^ a) M u| =
      ∑ u ∈ (range (2 ^ L)).filter (fun u => u % 2 = 0), |Afun (2 ^ a) M u| +
      ∑ u ∈ (range (2 ^ L)).filter (fun u => u % 2 = 1 ∧ u < 2 * (2 ^ a * M)), |Afun (2 ^ a) M u| +
      ∑ u ∈ (Ico (2 * (2 ^ a * M)) (2 ^ L)).filter (fun u => u % 2 = 1), |Afun (2 ^ a) M u| := by
    rw [← sum_filter_add_sum_filter_not (range (2 ^ L)) (fun u => u % 2 = 0), add_assoc]
    congr 1
    rw [← sum_filter_add_sum_filter_not _ (fun u => u < 2 * (2 ^ a * M)), filter_filter,
      filter_filter]
    congr 1
    · apply sum_congr _ (fun _ _ => rfl)
      ext u; simp only [mem_filter, mem_range]; omega
    · apply sum_congr _ (fun _ _ => rfl)
      ext u; simp only [mem_filter, mem_range, mem_Ico]; omega
  have hE := even_bound (M := M) ha hHX
  have hO1 := odd_small_bound hHX hB2
  have hO2 := odd_large_bound hP (by omega) ha hM1 hHX
  have hMain : ‖(M : ℂ)⁻¹ * ∑ u ∈ range (2 ^ L), F u * (Afun (2 ^ a) M u : ℂ)‖ ≤
      (L + 1) * Real.log 2 + Z * B + (2 ^ L : ℝ) * L * Real.sqrt (3.86 * C_P) / Real.sqrt M := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : ‖∑ u ∈ range (2 ^ L), F u * (Afun (2 ^ a) M u : ℂ)‖ ≤
        ∑ u ∈ range (2 ^ L), |Afun (2 ^ a) M u| := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun u hu => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (hF1 u (mem_range.1 hu))
    have hqMZ : ((2 ^ a * M : ℕ) : ℝ) ≤ Z := by
      rw [hZdef]
      have : 2 ^ a * M ≤ 2 ^ g' * 2 ^ a * 2 ^ (L - a - g) := by
        rw [hMdef, mul_comm (2 ^ a)]; exact Nat.le_mul_of_pos_right _ (by positivity)
      exact_mod_cast this
    have hsqM : Real.sqrt (3.86 * C_P * M) = Real.sqrt (3.86 * C_P) * Real.sqrt M :=
      Real.sqrt_mul (by positivity) _
    have hsqMpos : 0 < Real.sqrt M := Real.sqrt_pos.2 hMpos
    have hMsq : (M : ℝ)⁻¹ * Real.sqrt M = (Real.sqrt M)⁻¹ := by
      field_simp
      nlinarith [Real.sq_sqrt hMpos.le, Real.mul_self_sqrt hMpos.le]
    calc (M : ℝ)⁻¹ * ‖_‖ ≤ (M : ℝ)⁻¹ * (M * ((L + 1) * Real.log 2) +
          ((2 ^ a * M : ℕ) : ℝ) * (M * B) + (2 ^ L : ℝ) * L * Real.sqrt (3.86 * C_P * M)) := by
          have hsum := h1.trans (le_of_eq hAsplit)
          have : ‖∑ u ∈ range (2 ^ L), F u * (Afun (2 ^ a) M u : ℂ)‖ ≤ M * ((L + 1) * Real.log 2) +
              ((2 ^ a * M : ℕ) : ℝ) * (M * B) + (2 ^ L : ℝ) * L * Real.sqrt (3.86 * C_P * M) := by
            linarith
          exact mul_le_mul_of_nonneg_left this (by positivity)
      _ = (L + 1) * Real.log 2 + ((2 ^ a * M : ℕ) : ℝ) * B +
          (2 ^ L : ℝ) * L * Real.sqrt (3.86 * C_P) * ((M : ℝ)⁻¹ * Real.sqrt M) := by
          rw [hsqM]; field_simp
      _ ≤ _ := by
          rw [hMsq, ← div_eq_mul_inv]
          have hB0 : 0 ≤ B := by linarith
          have := mul_le_mul_of_nonneg_right hqMZ hB0
          linarith
  -- assembly
  refine (norm_sub_le _ _).trans ((add_le_add hMain hTsum).trans ?_)
  have hXM' : (2 ^ L : ℝ) / Real.sqrt M ≤ 1.26 * Y := by simpa [hMdef] using hXM
  have hsc : 0 ≤ Real.sqrt (3.86 * C_P) := Real.sqrt_nonneg _
  have hcs : (2 ^ L : ℝ) * L * Real.sqrt (3.86 * C_P) / Real.sqrt M ≤
      1.26 * Real.sqrt (3.86 * C_P) * L * Y := by
    have : (2 ^ L : ℝ) * L * Real.sqrt (3.86 * C_P) / Real.sqrt M =
        ((2 ^ L : ℝ) / Real.sqrt M) * (L * Real.sqrt (3.86 * C_P)) := by ring
    rw [this]
    have h0 : 0 ≤ (L : ℝ) * Real.sqrt (3.86 * C_P) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hXM' h0]
  rw [hBeq] at *
  unfold CG
  have hY0 : 0 ≤ Y := by linarith
  have hZ0 : 0 ≤ Z := by rw [hZdef]; positivity
  have hLZ : ((L : ℝ) + 1) * Z ≤ ((L : ℝ) + 1) * Y := mul_le_mul_of_nonneg_left hZY (by linarith)
  have hLY : ((L : ℝ) + 1) ≤ ((L : ℝ) + 1) * Y := le_mul_of_one_le_right (by linarith) hY1
  nlinarith

/-! ## Theorem `thm:e2a-every`: the statement, the odd-integer model, and the final step -/

open D5TheoremG D5TheoremJ

/-- **Theorem `thm:e2a-every`** (D5 §13, label `thm:e2a-every`), as printed, with
`L = L(n) = Nat.size n`: there is an `L₀` such that for every `n` with `L ≥ L₀` that is neither
`2^k - 1` with `k` odd nor a power of `4`, `Σ_{p < n prime, s(p) = s(n-p)} log p ≥ n/(17√L)`; in
particular `n = p + m` with `p` prime, `m ≥ 1`, `s(p) = s(m)`, and there are at least
`n/(12 L^{3/2})` such primes. (The paper's explicit thresholds `L₀ = 10^{11.20}`, ... conditional on
a bound for `C_G` are not part of this `Prop`; see `TheoremE2aEveryExplicit`.) -/
def TheoremE2aEvery : Prop :=
  ∃ L₀ : ℕ, ∀ n : ℕ, L₀ ≤ n.size → (¬ ∃ k, Odd k ∧ n = 2 ^ k - 1) → (¬ ∃ j, n = 4 ^ j) →
    (n : ℝ) / (17 * Real.sqrt n.size) ≤
        ∑ p ∈ (range n).filter (fun p => p.Prime ∧ s p = s (n - p)), Real.log p ∧
      (∃ p m : ℕ, p.Prime ∧ 1 ≤ m ∧ p + m = n ∧ s p = s m) ∧
      (n : ℝ) / (12 * (n.size : ℝ) ^ ((3 : ℝ) / 2)) ≤
        (((range n).filter (fun p => p.Prime ∧ s p = s (n - p))).card : ℝ)

/-- The explicit-threshold clause of Theorem `thm:e2a-every`: if `C_G ≤ 10^25` the conclusion holds
for every `n` with `L(n) ≥ 10^{11.20}` (outside the two families). Stated, not proved: its proof is
a 60-digit numerical ledger over `0 ≤ k ≤ 1500` dyadic ranges (out of scope, cf. blueprint D5.15). -/
def TheoremE2aEveryExplicit (L₀ : ℝ) : Prop :=
  ∀ n : ℕ, L₀ ≤ n.size → (¬ ∃ k, Odd k ∧ n = 2 ^ k - 1) → (¬ ∃ j, n = 4 ^ j) →
    (n : ℝ) / (17 * Real.sqrt n.size) ≤
        ∑ p ∈ (range n).filter (fun p => p.Prime ∧ s p = s (n - p)), Real.log p

/-- `S_{n,odd}(α) = 2 Σ_{u < n, u odd} e(α D(u))`. -/
noncomputable def Sodd (n : ℕ) (α : ℝ) : ℂ :=
  2 * ∑ u ∈ (range n).filter (fun u => u % 2 = 1), ee (α * ((s u : ℝ) - s (n - u)))

/-- `N^{(0)}_odd(n)`: the number of odd `u`, `1 ≤ u ≤ n-1`, with `D(u) = 0`. -/
def Nodd (n : ℕ) : ℕ := ((range n).filter (fun u => u % 2 = 1 ∧ Dz n u = 0)).card

theorem Sodd_re (n : ℕ) (α : ℝ) :
    (Sodd n α).re = 2 * ∑ u ∈ (range n).filter (fun u => u % 2 = 1),
      Real.cos (2 * π * α * (Dz n u : ℝ)) := by
  unfold Sodd
  rw [show ∀ z : ℂ, (2 * z).re = 2 * z.re from fun z => by simp [Complex.mul_re],
    Complex.re_sum]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [re_ee]
  unfold Dz; push_cast; ring_nf

/-- `∫_{-1/2}^{1/2} Re S_{n,odd} = 2 N^{(0)}_odd(n)`. -/
theorem Sodd_integral (n : ℕ) :
    ∫ α in (-1 / 2 : ℝ)..(1 / 2), (Sodd n α).re = 2 * (Nodd n : ℝ) := by
  simp_rw [Sodd_re]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun u _ =>
    (by fun_prop : Continuous _).intervalIntegrable _ _)]
  congr 1
  have hf : ∀ u, (fun α : ℝ => Real.cos (2 * π * α * (Dz n u : ℝ))) =
      fun α => Real.cos (2 * π * (Dz n u : ℤ) * α) := fun u => by funext α; ring_nf
  simp_rw [hf, integral_cos_int]
  unfold Nodd
  rw [sum_boole, filter_filter]

/-- **The odd-integer count** used at the end of the proof of `thm:e2a-every` (D5 §13, last
paragraph): for `n` outside the two families, `N^{(0)}_odd(n) ≥ 2^L/(32√L)`. The paper derives it
from Lemma `lem:parity` (Lean: `DigitSums.lemma_parity_III`), the carry classes and the central
binomial bound. Not a published input: an elementary step, not formalized in this file. -/
def OddCount (L₀ : ℕ) : Prop :=
  ∀ n : ℕ, L₀ ≤ n.size → (¬ ∃ k, Odd k ∧ n = 2 ^ k - 1) → (¬ ∃ j, n = 4 ^ j) →
    (2 : ℝ) ^ n.size / (32 * Real.sqrt n.size) ≤ Nodd n

/-- **The error budget** of the proof of `thm:e2a-every` (D5 §13, the ledger: Peak 0 by
Proposition `prop:e2a-csr`, Peak ½ by Proposition B′/Lemma A′ (Case 1) or Proposition
`prop:e2a-cs1` (Case 2), the middle band by Proposition B): for every `n` with `L ≥ L₀`,
`|∫_{-1/2}^{1/2} (S_n(α) - S_{n,odd}(α)) dα| ≤ 0.0030 n/√L`. Stated for the real parts, which is
implied by the paper's (complex) form. Not formalized in this file. -/
def ErrorBudget (L₀ : ℕ) : Prop :=
  ∀ n : ℕ, L₀ ≤ n.size →
    |∫ α in (-1 / 2 : ℝ)..(1 / 2), ((Sn n α).re - (Sodd n α).re)| ≤
      0.0030 * n / Real.sqrt n.size

/-- **Proof of Theorem `thm:e2a-every`, last paragraph** (D5 §13): from the error budget, the
odd-integer count and Rosser–Schoenfeld (`ψ - θ < 1.43√x`, as in the paper's citation [RS]), the
full statement `TheoremE2aEvery` (main bound and both "in particular" clauses). -/
theorem theorem_e2a_every_of {L₁ L₂ : ℕ} (hE : ErrorBudget L₁) (hO : OddCount L₂)
    (hRS : RSpsiTheta) : TheoremE2aEvery := by
  have ev : ∀ᶠ L : ℕ in Filter.atTop, L₁ ≤ L ∧ L₂ ≤ L ∧ 100 ≤ L ∧
      (L : ℝ) ^ 3 / 2 ^ L < 1 / 8000000 :=
    (Filter.eventually_ge_atTop L₁).and ((Filter.eventually_ge_atTop L₂).and
      ((Filter.eventually_ge_atTop 100).and (eventually_pow_div_two_pow (by norm_num))))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨L₀, fun n hn hmer hpow4 => ?_⟩
  obtain ⟨h1, h2, h100, hC⟩ := hL₀ _ hn
  set L := n.size with hLdef
  have hLr : (100 : ℝ) ≤ L := by exact_mod_cast h100
  have hpow : 2 ^ (L - 1) ≤ n := two_pow_pred_le_size (by omega)
  have hpowr : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hpow
  have h2L : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
  have hcube : 4000000 * (L : ℝ) ^ 3 ≤ n := by
    rw [div_lt_iff₀ (by positivity)] at hC
    linarith
  have hnlt : (n : ℝ) < 2 ^ L := by exact_mod_cast Nat.lt_size_self n
  have hL3 : (100 : ℝ) ^ 3 ≤ (L : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hLr 3
  have hLL3 : (L : ℝ) ≤ (L : ℝ) ^ 3 := by
    have h : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ L)]
  have hnpos : (0 : ℝ) < n := by
    have : (0 : ℝ) < 4000000 * (L : ℝ) ^ 3 := by positivity
    linarith
  have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
  -- Jsum ≥ 2 N_odd - 0.003 n/√L ≥ n/(16√L) - 0.003 n/√L
  have hJ : (n : ℝ) / (16 * Real.sqrt L) - 0.0030 * n / Real.sqrt L ≤ Jsum n := by
    have hb := hE n h1
    have hcS : Continuous fun α => (Sodd n α).re := Complex.continuous_re.comp
      (continuous_const.mul (continuous_finsetSum _ fun u _ => continuous_ee_mul _))
    have hcR : Continuous fun α => (Sn n α).re := Complex.continuous_re.comp (continuous_Sn n)
    rw [intervalIntegral.integral_sub (f := fun α => (Sn n α).re) (g := fun α => (Sodd n α).re)
      (hcR.intervalIntegrable _ _) (hcS.intervalIntegrable _ _),
      Jsum_eq_integral, Sodd_integral] at hb
    have hO' := hO n h2 hmer hpow4
    have : (n : ℝ) / (16 * Real.sqrt L) ≤ 2 * (Nodd n : ℝ) := by
      have : (n : ℝ) / (16 * Real.sqrt L) ≤ (2 : ℝ) ^ L / (16 * Real.sqrt L) :=
        div_le_div_of_nonneg_right hnlt.le (by positivity)
      have h' : (2 : ℝ) ^ L / (16 * Real.sqrt L) = 2 * ((2 : ℝ) ^ L / (32 * Real.sqrt L)) := by
        field_simp; ring
      linarith
    have := (abs_le.1 hb).1
    linarith
  -- prime powers
  have hJle := Jsum_le n
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by nlinarith
    linarith
  have hpp : ψ ((n : ℝ) - 1) - θ ((n : ℝ) - 1) ≤ 1.43 * Real.sqrt n := by
    have := hRS _ hn1
    have h' : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
    have h'' := mul_le_mul_of_nonneg_left h' (by norm_num : (0 : ℝ) ≤ 1.43)
    linarith
  -- 1.43 √n ≤ (1/16 - 1/17 - 0.003) n/√L
  have hsmall : 1.43 * Real.sqrt n ≤
      ((n : ℝ) / (16 * Real.sqrt L) - 0.0030 * n / Real.sqrt L) - (n : ℝ) / (17 * Real.sqrt L) := by
    have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
    have hkey : 1.43 * Real.sqrt L ≤ 0.000676 * Real.sqrt n := by
      have hA : 1.43 * Real.sqrt L = Real.sqrt (1.43 ^ 2 * L) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      have hB : 0.000676 * Real.sqrt n = Real.sqrt (0.000676 ^ 2 * n) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      rw [hA, hB]
      apply Real.sqrt_le_sqrt
      have h : (10000 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
      have h' : 10000 * (L : ℝ) ≤ (L : ℝ) ^ 3 := by
        nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ L)]
      nlinarith
    have hrhs : ((n : ℝ) / (16 * Real.sqrt L) - 0.0030 * n / Real.sqrt L) -
        (n : ℝ) / (17 * Real.sqrt L) = (1 / 16 - 1 / 17 - 0.003) * n / Real.sqrt L := by
      field_simp; ring
    rw [hrhs, le_div_iff₀ hsqL]
    have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnpos.le
    have : (0.000676 : ℝ) ≤ 1 / 16 - 1 / 17 - 0.003 := by norm_num
    calc 1.43 * Real.sqrt n * Real.sqrt L = Real.sqrt n * (1.43 * Real.sqrt L) := by ring
      _ ≤ Real.sqrt n * (0.000676 * Real.sqrt n) := mul_le_mul_of_nonneg_left hkey hsqn.le
      _ = 0.000676 * (Real.sqrt n * Real.sqrt n) := by ring
      _ = 0.000676 * n := by rw [hsq]
      _ ≤ (1 / 16 - 1 / 17 - 0.003) * n := by nlinarith
  have hmain : (n : ℝ) / (17 * Real.sqrt L) ≤
      ∑ u ∈ (range n).filter (fun u => u.Prime ∧ Dz n u = 0), Real.log u := by linarith
  have hseteq : (range n).filter (fun u => u.Prime ∧ Dz n u = 0) =
      (range n).filter (fun p => p.Prime ∧ s p = s (n - p)) := by
    apply filter_congr
    intro u _
    unfold Dz
    constructor
    · rintro ⟨hp, h⟩; exact ⟨hp, by omega⟩
    · rintro ⟨hp, h⟩; exact ⟨hp, by omega⟩
  rw [hseteq] at hmain
  refine ⟨hmain, ?_, ?_⟩
  · have hpos : 0 < ∑ p ∈ (range n).filter (fun p => p.Prime ∧ s p = s (n - p)), Real.log p :=
      lt_of_lt_of_le (by positivity) hmain
    obtain ⟨p, hp⟩ := Finset.nonempty_of_sum_ne_zero hpos.ne'
    simp only [mem_filter, mem_range] at hp
    exact ⟨p, n - p, hp.2.1, by omega, by omega, by rw [hp.2.2]⟩
  · set S := (range n).filter (fun p => p.Prime ∧ s p = s (n - p))
    have hle : ∑ p ∈ S, Real.log p ≤ S.card • Real.log n := by
      apply sum_le_card_nsmul
      intro p hp
      simp only [S, mem_filter, mem_range] at hp
      exact Real.log_le_log (by exact_mod_cast hp.2.1.pos) (by exact_mod_cast hp.1.le)
    rw [nsmul_eq_mul] at hle
    have hlogn : Real.log n ≤ 0.7 * L := by
      have := Real.log_le_log hnpos hnlt.le
      rw [Real.log_pow] at this
      have := Real.log_two_lt_d9
      nlinarith
    have h32 : (L : ℝ) ^ ((3 : ℝ) / 2) = L * Real.sqrt L := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by linarith), Real.rpow_one]
    rw [h32, div_le_iff₀ (by positivity)]
    have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have key : (n : ℝ) / (17 * Real.sqrt L) ≤ S.card * (0.7 * L) :=
      hmain.trans (hle.trans (mul_le_mul_of_nonneg_left hlogn hc0))
    rw [div_le_iff₀ (by positivity)] at key
    nlinarith

/-! ## From published inputs -/

/-- **Proposition `prop:e2a-gap` from the published input `[Pra]` alone** (GRH enters only through
`[Pra]`, as in the paper: "Proposition `prop:e2a-gap` ... use[s] GRH and nothing from [MU26]"). -/
theorem prop_gap_of_Pra (h : Pra) : ∃ C_P : ℝ, 0 ≤ C_P ∧
    ∀ {L a g : ℕ}, 2 ≤ L → 1 ≤ a → 1 ≤ g → a + g ≤ L → ∀ F : ℕ → ℂ,
      (∀ u, u < 2 ^ L → ‖F u‖ ≤ 1) → IgnoresWindow L a g F →
      ‖∑ u ∈ range (2 ^ L), (Λ u : ℂ) * F u -
          2 * ∑ u ∈ (range (2 ^ L)).filter (fun u => u % 2 = 1), F u‖ ≤
        2 * CG C_P * L * (2 ^ L : ℝ) * (2 : ℝ) ^ (-(g : ℝ) / 3) := by
  obtain ⟨C_P, hP⟩ := pra2_of_pra h
  exact ⟨C_P, hP.1, fun hL ha hg hag F hF1 hFi => prop_gap hP hL ha hg hag F hF1 hFi⟩

/-- **Theorem `thm:e2a-every`, end-to-end form**: from the published inputs `[Pra]` (not used by
this reduction itself; it feeds the error budget through `prop_gap`) and `[RS]`, plus the two
unformalized steps `ErrorBudget` (the ledger of the proof) and `OddCount` (the integer count). -/
theorem theorem_e2a_every_published (_hPra : Pra) (hRS : RSpsiTheta) {L₁ L₂ : ℕ}
    (hE : ErrorBudget L₁) (hO : OddCount L₂) : TheoremE2aEvery :=
  theorem_e2a_every_of hE hO hRS

end DigitSums.D5EveryGRH

#print axioms DigitSums.D5EveryGRH.pra2_of_pra
#print axioms DigitSums.D5EveryGRH.lemma_variance
#print axioms DigitSums.D5EveryGRH.lemma_variance3X
#print axioms DigitSums.D5EveryGRH.shift_bound
#print axioms DigitSums.D5EveryGRH.gap_identity
#print axioms DigitSums.D5EveryGRH.prop_gap
#print axioms DigitSums.D5EveryGRH.prop_gap_of_Pra
#print axioms DigitSums.D5EveryGRH.Sodd_integral
#print axioms DigitSums.D5EveryGRH.theorem_e2a_every_of
#print axioms DigitSums.D5EveryGRH.theorem_e2a_every_published
