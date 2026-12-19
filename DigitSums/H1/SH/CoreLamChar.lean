import DigitSums.H1.SH.Core
import DigitSums.H1.SH.Counting
import DigitSums.H1.SH.TypeI
import DigitSums.H4P.HL.C_L1c
/-!
# Core estimate of `prop:small-height`: character expansion and regrouping (reusable part)

Paper 1 v4.3, proof of `prop:small-height`, Steps 2, 3 and 8, stated for general coefficients
so that they serve both `f = Λ` and `f = μ`:

* `card_dirichletCharacter`: there are `φ(q)` Dirichlet characters mod `q`.
* `char_expansion_core`: `1_{n ≡ a (q)} e(h n / s)` expanded in characters mod `q` and mod `s`,
  with `|τ(ψ̄)| ≤ √s`; the `n` with `(n, q s) > 1` are kept as an explicit error.
* `primitive_replace`: replacing `χ` by its primitive character `χ*` costs only the `n` with
  `(n, q) > 1`.
* `regroup_primitive`: `χ ↦ (cond χ, χ*)` is injective, so a `q`-weighted sum over characters of a
  nonnegative function of `χ*` is bounded by a sum over primitive characters.
* `combChar`: the character `χ* ψ` modulo `r s` (`(r, s) = 1`), its values, and its
  non-principality unless `r = 1` and `ψ = 1`.
-/

open Finset

noncomputable section

namespace DigitSums.H1.SH

open DigitSums.H1.Spec (e)

namespace CoreLam

open Classical

/-- There are `φ(q)` Dirichlet characters modulo `q ≥ 1` (with values in `ℂ`). -/
lemma card_dirichletCharacter (q : ℕ) [NeZero q] :
    ((Finset.univ : Finset (DirichletCharacter ℂ q)).card : ℝ) = q.totient := by
  have := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [Nat.card_eq_fintype_card] at this
  rw [Finset.card_univ]
  exact_mod_cast this

lemma eH1_eq (x : ℝ) : e x = H4P.SpecHL.e x := rfl

/-- The pointwise expansion: for `n` coprime to `q s`,
`1_{n ≡ a (q)} e(h n/s) = (φ(q)φ(s))⁻¹ ∑_χ ∑_ψ χ̄(a) τ(ψ̄) ψ(h) χ(n) ψ(n)`. -/
lemma pointwise_expansion (q s : ℕ) [NeZero q] [NeZero s] (a : ℕ) (h : ℤ)
    (hh : IsCoprime h (s : ℤ)) (n : ℕ) (hn : Nat.Coprime n (q * s)) :
    (if n ≡ a [MOD q] then e ((h : ℝ) * n / s) else 0)
      = ((q.totient : ℂ) * s.totient)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
          ∑ ψ : DirichletCharacter ℂ s,
            (χ⁻¹ (a : ZMod q) * gaussSum ψ⁻¹ ZMod.stdAddChar * ψ (h : ZMod s)) *
              (χ (n : ZMod q) * ψ (n : ZMod s)) := by
  have hnq : Nat.Coprime n q := Nat.Coprime.coprime_mul_right_right hn
  have hns : Nat.Coprime n s := Nat.Coprime.coprime_mul_left_right hn
  have hnu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).2 hnq
  -- orthogonality mod q
  have hχ : ∑ χ : DirichletCharacter ℂ q, χ⁻¹ (a : ZMod q) * χ (n : ZMod q)
      = if n ≡ a [MOD q] then (q.totient : ℂ) else 0 := by
    rw [DigitSums.H4P.HL.C.sum_inv_mul_eq q _ hnu]
    congr 1
    apply propext
    rw [ZMod.natCast_eq_natCast_iff]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  -- the additive character mod s
  have hψ : e ((h : ℝ) * n / s) = ((s.totient : ℂ))⁻¹ *
      ∑ ψ : DirichletCharacter ℂ s, gaussSum ψ⁻¹ ZMod.stdAddChar * ψ (h : ZMod s) * ψ (n : ZMod s) := by
    have hc : IsCoprime (n : ℤ) (s : ℤ) := Nat.isCoprime_iff_coprime.2 hns
    have := DigitSums.H4P.HL.C.char_expansion_e s h (n : ℤ) hh hc
    rw [eH1_eq]
    have e1 : ((h : ℝ) * ((n : ℤ) : ℝ) / s) = (h : ℝ) * n / s := by push_cast; ring
    rw [e1] at this
    rw [this]
    simp only [Int.cast_natCast]
  have hφq : (q.totient : ℂ) ≠ 0 := DigitSums.H4P.HL.C.totient_ne_zero_complex q
  have hφs : (s.totient : ℂ) ≠ 0 := DigitSums.H4P.HL.C.totient_ne_zero_complex s
  have key : ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ s,
      (χ⁻¹ (a : ZMod q) * gaussSum ψ⁻¹ ZMod.stdAddChar * ψ (h : ZMod s)) *
        (χ (n : ZMod q) * ψ (n : ZMod s))
      = (∑ χ : DirichletCharacter ℂ q, χ⁻¹ (a : ZMod q) * χ (n : ZMod q)) *
        ∑ ψ : DirichletCharacter ℂ s, gaussSum ψ⁻¹ ZMod.stdAddChar * ψ (h : ZMod s) *
          ψ (n : ZMod s) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun ψ _ => ?_
    ring
  rw [key, hχ]
  split_ifs with hna
  · rw [hψ]; field_simp
  · simp

/-- **Character expansion (Step 2), general coefficients.** -/
theorem char_expansion_core (q s : ℕ) [NeZero q] [NeZero s] (a : ℕ) (h : ℤ)
    (hh : IsCoprime h (s : ℤ)) (S : Finset ℕ) (f G : ℕ → ℂ) :
    ‖∑ n ∈ S, (if n ≡ a [MOD q] then f n * G n * e ((h : ℝ) * n / s) else 0)‖
      ≤ Real.sqrt s / ((q.totient : ℝ) * s.totient) *
          ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ s,
            ‖∑ n ∈ S, f n * χ (n : ZMod q) * ψ (n : ZMod s) * G n‖
        + ∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n (q * s)), ‖f n‖ * ‖G n‖ := by
  set c : DirichletCharacter ℂ q → DirichletCharacter ℂ s → ℂ := fun χ ψ =>
    χ⁻¹ (a : ZMod q) * gaussSum ψ⁻¹ ZMod.stdAddChar * ψ (h : ZMod s) with hc
  set R : ℕ → ℂ := fun n => ((q.totient : ℂ) * s.totient)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
      ∑ ψ : DirichletCharacter ℂ s, c χ ψ * (χ (n : ZMod q) * ψ (n : ZMod s)) with hR
  set lhs : ℕ → ℂ := fun n => if n ≡ a [MOD q] then e ((h : ℝ) * n / s) else 0 with hlhs
  have hcop : ∀ n, Nat.Coprime n (q * s) → lhs n = R n := fun n hn =>
    pointwise_expansion q s a h hh n hn
  have hzero : ∀ n, ¬ Nat.Coprime n (q * s) → R n = 0 := by
    intro n hn
    simp only [hR]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun χ _ => Finset.sum_eq_zero fun ψ _ => ?_)
    rw [Nat.coprime_mul_iff_right] at hn
    by_cases h1 : Nat.Coprime n q
    · have h2 : ¬ Nat.Coprime n s := fun h2 => hn ⟨h1, h2⟩
      rw [MulChar.map_nonunit ψ (by rwa [ZMod.isUnit_iff_coprime])]; simp
    · rw [MulChar.map_nonunit χ (by rwa [ZMod.isUnit_iff_coprime])]; simp
  have hlhs1 : ∀ n, ‖lhs n‖ ≤ 1 := by
    intro n; simp only [hlhs]; split_ifs
    · rw [norm_e_eq_one']
    · simp
  have hsplit : ∑ n ∈ S, (if n ≡ a [MOD q] then f n * G n * e ((h : ℝ) * n / s) else 0)
      = ∑ n ∈ S, f n * G n * R n + ∑ n ∈ S, f n * G n * (lhs n - R n) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hlhs]; split_ifs <;> ring
  have hmain : ∑ n ∈ S, f n * G n * R n = ((q.totient : ℂ) * s.totient)⁻¹ *
      ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ s,
        c χ ψ * ∑ n ∈ S, f n * χ (n : ZMod q) * ψ (n : ZMod s) * G n := by
    simp only [hR, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun n _ => ?_
    ring
  have hcb : ∀ χ ψ, ‖c χ ψ‖ ≤ Real.sqrt s := by
    intro χ ψ
    simp only [hc, norm_mul]
    have h1 := DirichletCharacter.norm_le_one χ⁻¹ (a : ZMod q)
    have h2 := K4 s ψ⁻¹
    have h3 := DirichletCharacter.norm_le_one ψ (h : ZMod s)
    calc ‖χ⁻¹ (a : ZMod q)‖ * ‖gaussSum ψ⁻¹ ZMod.stdAddChar‖ * ‖ψ (h : ZMod s)‖
        ≤ 1 * Real.sqrt s * 1 := by gcongr
      _ = Real.sqrt s := by ring
  have hφ : (0 : ℝ) < (q.totient : ℝ) * s.totient := by
    have h1 : 0 < q.totient := Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    have h2 : 0 < s.totient := Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne s))
    positivity
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [hmain, norm_mul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
      div_eq_mul_inv, mul_comm (Real.sqrt s), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun χ _ => (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ψ _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hcb χ ψ) (norm_nonneg _)
  · rw [← Finset.sum_filter_add_sum_filter_not S (fun n => Nat.Coprime n (q * s))]
    rw [Finset.sum_eq_zero (s := S.filter _) (fun n hn => by
      rw [hcop n (Finset.mem_filter.1 hn).2, sub_self, mul_zero]), zero_add]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    rw [hzero n (Finset.mem_filter.1 hn).2, sub_zero, norm_mul, norm_mul]
    calc ‖f n‖ * ‖G n‖ * ‖lhs n‖ ≤ ‖f n‖ * ‖G n‖ * 1 := by gcongr; exact hlhs1 n
      _ = ‖f n‖ * ‖G n‖ := mul_one _

/-- **Primitive characters (Step 3), general coefficients.** Replacing `χ` by `χ*` changes the sum
only at the `n` with `(n, q) > 1`. -/
theorem primitive_replace (q s : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ s) (S : Finset ℕ) (f G : ℕ → ℂ) :
    ‖∑ n ∈ S, f n * χ (n : ZMod q) * ψ (n : ZMod s) * G n‖
      ≤ ‖∑ n ∈ S, f n * χ.primitiveCharacter (n : ZMod χ.conductor) * ψ (n : ZMod s) * G n‖
        + ∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q), ‖f n‖ * ‖G n‖ := by
  have h := DigitSums.H4P.HL.C.primitive_diff_le q χ S (fun n => f n * ψ (n : ZMod s) * G n)
  have e1 : ∑ n ∈ S, f n * χ (n : ZMod q) * ψ (n : ZMod s) * G n
      = ∑ n ∈ S, f n * ψ (n : ZMod s) * G n * χ (n : ZMod q) :=
    Finset.sum_congr rfl fun n _ => by ring
  have e2 : ∑ n ∈ S, f n * χ.primitiveCharacter (n : ZMod χ.conductor) * ψ (n : ZMod s) * G n
      = ∑ n ∈ S, f n * ψ (n : ZMod s) * G n * χ.primitiveCharacter (n : ZMod χ.conductor) :=
    Finset.sum_congr rfl fun n _ => by ring
  rw [e1, e2]
  have hb : ∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q), ‖f n * ψ (n : ZMod s) * G n‖
      ≤ ∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q), ‖f n‖ * ‖G n‖ := by
    refine Finset.sum_le_sum fun n _ => ?_
    rw [norm_mul, norm_mul]
    have := DirichletCharacter.norm_le_one ψ (n : ZMod s)
    calc ‖f n‖ * ‖ψ (n : ZMod s)‖ * ‖G n‖ ≤ ‖f n‖ * 1 * ‖G n‖ := by gcongr
      _ = ‖f n‖ * ‖G n‖ := by ring
  set A := ∑ n ∈ S, f n * ψ (n : ZMod s) * G n * χ (n : ZMod q)
  set B := ∑ n ∈ S, f n * ψ (n : ZMod s) * G n * χ.primitiveCharacter (n : ZMod χ.conductor)
  calc ‖A‖ = ‖B - (B - A)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖B‖ + ‖B - A‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add le_rfl (h.trans hb)

/-- The primitive datum `(cond χ, χ*)` of a character. -/
def primData {q : ℕ} (χ : DirichletCharacter ℂ q) : Σ r : ℕ, DirichletCharacter ℂ r :=
  ⟨χ.conductor, χ.primitiveCharacter⟩

lemma changeLevel_eq_of_sigma_eq {q c1 c2 : ℕ} (p1 : DirichletCharacter ℂ c1)
    (p2 : DirichletCharacter ℂ c2) (h1 : c1 ∣ q) (h2 : c2 ∣ q)
    (h : (⟨c1, p1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨c2, p2⟩) :
    DirichletCharacter.changeLevel h1 p1 = DirichletCharacter.changeLevel h2 p2 := by
  cases h; rfl

lemma primData_injective (q : ℕ) :
    Function.Injective (fun χ : DirichletCharacter ℂ q => primData χ) := by
  intro χ1 χ2 h
  have e1 := DirichletCharacter.changeLevel_primitiveCharacter χ1
  have e2 := DirichletCharacter.changeLevel_primitiveCharacter χ2
  rw [← e1, ← e2]
  exact changeLevel_eq_of_sigma_eq _ _ _ _ h

/-- **Regrouping by primitive characters (Step 8), general nonnegative `Φ`.** -/
theorem regroup_primitive (Qs Rs : Finset ℕ) (hRs : ∀ q ∈ Qs, ∀ r, r ∣ q → r ∈ Rs)
    (w : ℕ → ℝ) (hw : ∀ q, 0 ≤ w q) (Φ : (Σ r : ℕ, DirichletCharacter ℂ r) → ℝ)
    (hΦ : ∀ x, 0 ≤ Φ x) :
    ∑ q ∈ Qs, w q * ∑ χ : DirichletCharacter ℂ q, Φ (primData χ)
      ≤ ∑ r ∈ Rs, (∑ χ' ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
            (fun χ' => χ'.IsPrimitive), Φ ⟨r, χ'⟩) * ∑ q ∈ Qs.filter (r ∣ ·), w q := by
  set Y : ℕ → ℝ := fun r => ∑ χ' ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
      (fun χ' => χ'.IsPrimitive), Φ ⟨r, χ'⟩ with hY
  have hper : ∀ q ∈ Qs, ∑ χ : DirichletCharacter ℂ q, Φ (primData χ)
      ≤ ∑ r ∈ Rs, if r ∣ q then Y r else 0 := by
    intro q hq
    set P : Finset (Σ r : ℕ, DirichletCharacter ℂ r) :=
      (Rs.filter (· ∣ q)).sigma (fun r => (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
        (fun χ' => χ'.IsPrimitive)) with hP
    have hsub : (Finset.univ : Finset (DirichletCharacter ℂ q)).image (fun χ => primData χ) ⊆ P := by
      intro x hx
      obtain ⟨χ, -, rfl⟩ := Finset.mem_image.1 hx
      simp only [hP, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, primData]
      exact ⟨⟨hRs q hq _ (DirichletCharacter.conductor_dvd_level χ),
        DirichletCharacter.conductor_dvd_level χ⟩, DirichletCharacter.primitiveCharacter_isPrimitive χ⟩
    calc ∑ χ : DirichletCharacter ℂ q, Φ (primData χ)
        = ∑ x ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).image (fun χ => primData χ), Φ x := by
          rw [Finset.sum_image fun χ1 _ χ2 _ h => primData_injective q h]
      _ ≤ ∑ x ∈ P, Φ x := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hΦ x
      _ = ∑ r ∈ Rs.filter (· ∣ q), Y r := by rw [hP, Finset.sum_sigma]
      _ = ∑ r ∈ Rs, if r ∣ q then Y r else 0 := by rw [Finset.sum_filter]
  calc ∑ q ∈ Qs, w q * ∑ χ : DirichletCharacter ℂ q, Φ (primData χ)
      ≤ ∑ q ∈ Qs, w q * ∑ r ∈ Rs, (if r ∣ q then Y r else 0) :=
        Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hper q hq) (hw q)
    _ = ∑ r ∈ Rs, Y r * ∑ q ∈ Qs.filter (r ∣ ·), w q := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs <;> ring

/-- The character `χ' ψ` modulo `r s` (both lifted by `changeLevel`). -/
def combChar {r s : ℕ} (χ' : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s) :
    DirichletCharacter ℂ (r * s) :=
  DirichletCharacter.changeLevel (dvd_mul_right r s) χ' *
    DirichletCharacter.changeLevel (dvd_mul_left s r) ψ

lemma combChar_apply {r s : ℕ} (χ' : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s)
    (n : ℕ) : combChar χ' ψ (n : ZMod (r * s)) = χ' (n : ZMod r) * ψ (n : ZMod s) := by
  unfold combChar
  rw [MulChar.mul_apply]
  by_cases hn : Nat.Coprime n (r * s)
  · have hc : IsCoprime (n : ℤ) ((r * s : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 hn
    have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ' (dvd_mul_right r s) hc
    have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ (dvd_mul_left s r) hc
    simp only [Int.cast_natCast] at h1 h2
    rw [h1, h2]
  · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime]), zero_mul]
    rw [Nat.coprime_mul_iff_right] at hn
    by_cases h1 : Nat.Coprime n r
    · have h2 : ¬ Nat.Coprime n s := fun h2 => hn ⟨h1, h2⟩
      rw [MulChar.map_nonunit ψ (by rwa [ZMod.isUnit_iff_coprime]), mul_zero]
    · rw [MulChar.map_nonunit χ' (by rwa [ZMod.isUnit_iff_coprime]), zero_mul]

lemma exists_unit_ne_one {r : ℕ} (χ : DirichletCharacter ℂ r) (h : χ ≠ 1) :
    ∃ u : (ZMod r)ˣ, χ (u : ZMod r) ≠ 1 := by
  by_contra hc
  push Not at hc
  exact h (MulChar.ext fun u => by rw [hc u, MulChar.one_apply u.isUnit])

/-- **Non-principality of `χ' ψ`** for `(r, s) = 1` unless `χ' = 1` and `ψ = 1`. -/
theorem combChar_ne_one {r s : ℕ} [NeZero r] [NeZero s] (hrs : Nat.Coprime r s)
    (χ' : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s) (h : χ' ≠ 1 ∨ ψ ≠ 1) :
    combChar χ' ψ ≠ 1 := by
  intro hω
  have key : ∀ k : ℕ, IsUnit (k : ZMod r) → IsUnit (k : ZMod s) → χ' (k : ZMod r) * ψ (k : ZMod s) = 1 := by
    intro k h1 h2
    have hk : Nat.Coprime k (r * s) := Nat.Coprime.mul_right
      ((ZMod.isUnit_iff_coprime k r).1 h1) ((ZMod.isUnit_iff_coprime k s).1 h2)
    rw [← combChar_apply, hω, MulChar.one_apply ((ZMod.isUnit_iff_coprime k _).2 hk)]
  rcases h with h | h
  · obtain ⟨u, hu⟩ := exists_unit_ne_one χ' h
    obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hrs (u : ZMod r).val 1
    have e1 : (k : ZMod r) = u := by
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hk1, ZMod.natCast_zmod_val]
    have e2 : (k : ZMod s) = 1 := by
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hk2, Nat.cast_one]
    have := key k (by rw [e1]; exact u.isUnit) (by rw [e2]; exact isUnit_one)
    rw [e1, e2, map_one, mul_one] at this
    exact hu this
  · obtain ⟨v, hv⟩ := exists_unit_ne_one ψ h
    obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hrs 1 (v : ZMod s).val
    have e1 : (k : ZMod r) = 1 := by
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hk1, Nat.cast_one]
    have e2 : (k : ZMod s) = v := by
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hk2, ZMod.natCast_zmod_val]
    have := key k (by rw [e1]; exact isUnit_one) (by rw [e2]; exact v.isUnit)
    rw [e1, e2, map_one, one_mul] at this
    exact hv this

lemma primitiveCharacter_ne_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (h : χ ≠ 1) :
    χ.primitiveCharacter ≠ 1 := by
  intro h'
  apply h
  rw [← DirichletCharacter.changeLevel_primitiveCharacter χ, h', DirichletCharacter.changeLevel_one]

lemma apply_eq_one_of_level_eq_one {c : ℕ} (hc : c = 1) (p : DirichletCharacter ℂ c)
    (x : ZMod c) : p x = 1 := by
  subst hc
  rw [DirichletCharacter.level_one p]
  exact MulChar.one_apply (isUnit_of_subsingleton x)

/-- For the principal character mod `q`, the primitive character is `1` everywhere. -/
lemma primitiveCharacter_one_apply {q : ℕ} [NeZero q] (x : ZMod (1 : DirichletCharacter ℂ q).conductor) :
    (1 : DirichletCharacter ℂ q).primitiveCharacter x = 1 :=
  apply_eq_one_of_level_eq_one (DirichletCharacter.conductor_one) _ x

lemma one_apply_nat (s : ℕ) (n : ℕ) :
    (1 : DirichletCharacter ℂ s) (n : ZMod s) = if Nat.Coprime n s then 1 else 0 := by
  split_ifs with h
  · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n s).2 h)
  · exact MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])

end CoreLam

end DigitSums.H1.SH
