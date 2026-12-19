import DigitSums.H4P.HL.E.MajFullDefs

/-!
# `lem:majorant-m4` (v7.6), case (a): the local factors of affine-linear systems

Paper: `P4v76.tex`, proof of `lem:majorant-m4`, l.329: "for every `p > w(X)`, every singleton
satisfies `ω_p({a}) = 1/p` identically (in (a) because the `gcd` of the non-constant coefficients
divides `W^∞` and `(W, p) = 1` …), while for `|V| ≥ 2` the defect `ω_p(V) − p^{−|V|}` is
`O_d(p^{−2})` except when `p ∣ y` or `p` divides a nonzero non-constant coefficient or `2 × 2`
determinant `M` of size `|M| ≤ A^{O_d(C)}`".

The argument written out (no Input):

* A lifted form is `ℓ_a(ξ) = ∑_k W α_{ik} ξ_k + κ_a` over `𝔽_p^{1+m}`. If some `β_j = Wα_{ij}` is
  nonzero mod `p`, then `(ξ, s) ↦ ξ + s e_j` is a bijection `{ℓ = 0} × 𝔽_p → 𝔽_p^{1+m}` (inverse
  `η ↦ (η − (ℓ(η)/β_j) e_j, ℓ(η)/β_j)`), so `#{ℓ = 0} = p^m` (`count_one`). The `gcd` condition
  gives such a `j` for every prime `p > w`.
* For two forms with a `2 × 2` minor `Δ = β_j β'_{j'} − β_{j'} β'_j ≠ 0`, the map
  `(ξ, s, s') ↦ ξ + s e_j + s' e_{j'}` is injective on `{ℓ = ℓ' = 0} × 𝔽_p²` (Cramer), so
  `#{ℓ = ℓ' = 0} ≤ p^{m−1}` (`count_two`). For the two shifts `ν(·)`, `ν(· + y)` of one form the
  lifted forms differ by `W y`, so there is no common zero when `p ∤ y`.
* Hence `ω_p({a}) = 1/p`, and for `|V| ≥ 2`, `ω_p(V) ≤ 1/p²`, `|ω_p(V) − p^{−|V|}| ≤ 1/p²`
  (`K = 1`), off `E = {p > w : p ∣ y or p ∣ Δ_{ii'}}`; `|Δ_{ii'}| ≤ 2A^{2C}`, so
  `∑_{p∈E} 1/p ≤ S_w(y) + L_max² (log 2 + (2C/κ) log 4)/log(w + 1)` (seat r8's `bigPF` bounds).
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R8

namespace H4P.HL.E.MajFull

/-! ## Counting zeros of affine functionals over `𝔽_p` -/

section Count

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]

/-- `ℓ(ξ + s e_j) = ℓ(ξ) + β_j s`. -/
theorem lin_add_single (β : ι → ZMod p) (κ₀ : ZMod p) (ξ : ι → ZMod p) (j : ι) (s : ZMod p) :
    ∑ k, β k * (ξ + Pi.single j s : ι → ZMod p) k + κ₀ = (∑ k, β k * ξ k + κ₀) + β j * s := by
  simp only [Pi.add_apply, mul_add, sum_add_distrib]
  have : ∑ k, β k * (Pi.single j s : ι → ZMod p) k = β j * s := by
    simp [Pi.single_apply]
  rw [this]; ring

/-- **One form**: if `β_j ≠ 0` then `p · #{ℓ = 0} = p^{|ι|}`. -/
theorem count_one (β : ι → ZMod p) (κ₀ : ZMod p) (j : ι) (hj : β j ≠ 0) :
    #(univ.filter fun ξ : ι → ZMod p => ∑ k, β k * ξ k + κ₀ = 0) * p = p ^ Fintype.card ι := by
  set A := univ.filter fun ξ : ι → ZMod p => ∑ k, β k * ξ k + κ₀ = 0 with hA
  have hcard : #(A ×ˢ (univ : Finset (ZMod p))) = #(univ : Finset (ι → ZMod p)) := by
    refine card_nbij' (fun xs => xs.1 + Pi.single j xs.2)
      (fun η => (η - Pi.single j ((∑ k, β k * η k + κ₀) / β j),
        (∑ k, β k * η k + κ₀) / β j)) ?_ ?_ ?_ ?_
    · intro xs _; exact mem_univ _
    · intro η _
      simp only [mem_coe, mem_product, hA, mem_filter, mem_univ, and_true, true_and]
      have h := lin_add_single β κ₀ (η - Pi.single j ((∑ k, β k * η k + κ₀) / β j)) j
        ((∑ k, β k * η k + κ₀) / β j)
      rw [sub_add_cancel] at h
      have h2 : β j * ((∑ k, β k * η k + κ₀) / β j) = ∑ k, β k * η k + κ₀ := by
        field_simp
      rw [h2] at h
      linear_combination -h
    · intro xs hxs
      simp only [mem_coe, mem_product, hA, mem_filter, mem_univ, and_true, true_and] at hxs
      have h := lin_add_single β κ₀ xs.1 j xs.2
      rw [hxs, zero_add] at h
      have h3 : (∑ k, β k * (xs.1 + Pi.single j xs.2 : ι → ZMod p) k + κ₀) / β j = xs.2 := by
        rw [h]; field_simp
      ext1
      · simp only; rw [h3, add_sub_cancel_right]
      · simp only; exact h3
    · intro η _
      simp only [sub_add_cancel]
  rw [card_product, card_univ, ZMod.card] at hcard
  rw [hcard, card_univ, Fintype.card_fun, ZMod.card]

/-- **Two forms with a nonzero `2 × 2` minor**: `p² · #{ℓ₁ = ℓ₂ = 0} ≤ p^{|ι|}`. -/
theorem count_two (β₁ β₂ : ι → ZMod p) (κ₁ κ₂ : ZMod p) (j j' : ι)
    (hΔ : β₁ j * β₂ j' - β₁ j' * β₂ j ≠ 0) :
    #(univ.filter fun ξ : ι → ZMod p =>
        ∑ k, β₁ k * ξ k + κ₁ = 0 ∧ ∑ k, β₂ k * ξ k + κ₂ = 0) * p ^ 2 ≤ p ^ Fintype.card ι := by
  set A := univ.filter fun ξ : ι → ZMod p =>
    ∑ k, β₁ k * ξ k + κ₁ = 0 ∧ ∑ k, β₂ k * ξ k + κ₂ = 0 with hA
  have hjj : j ≠ j' := by
    rintro rfl; apply hΔ; ring
  have hinj : Set.InjOn (fun xs : (ι → ZMod p) × (ZMod p × ZMod p) =>
      xs.1 + Pi.single j xs.2.1 + Pi.single j' xs.2.2)
      ↑(A ×ˢ ((univ : Finset (ZMod p)) ×ˢ (univ : Finset (ZMod p)))) := by
    rintro ⟨ξ, s, s'⟩ hx ⟨η, t, t'⟩ hy heq
    simp only [coe_product, Set.mem_prod, mem_coe, hA, mem_filter] at hx hy
    try simp only at heq
    -- `ξ = η + (t - s) e_j + (t' - s') e_{j'}`
    have hξ : ξ = η + Pi.single j (t - s) + Pi.single j' (t' - s') := by
      rw [Pi.single_sub, Pi.single_sub]
      have := congrArg (fun v => v - Pi.single j s - Pi.single j' s') heq
      try simp only at this
      rw [show ξ + Pi.single j s + Pi.single j' s' - Pi.single j s - Pi.single j' s' = ξ by abel]
        at this
      rw [this]; abel
    have e1 := lin_add_single β₁ κ₁ (η + Pi.single j (t - s)) j' (t' - s')
    have e1' := lin_add_single β₁ κ₁ η j (t - s)
    have e2 := lin_add_single β₂ κ₂ (η + Pi.single j (t - s)) j' (t' - s')
    have e2' := lin_add_single β₂ κ₂ η j (t - s)
    rw [← hξ, e1'] at e1
    rw [← hξ, e2'] at e2
    rw [hx.1.2.1, hy.1.2.1, zero_add] at e1
    rw [hx.1.2.2, hy.1.2.2, zero_add] at e2
    have ha : (β₁ j * β₂ j' - β₁ j' * β₂ j) * (t - s) = 0 := by
      linear_combination (-β₂ j') * e1 + β₁ j' * e2
    have ha' : (β₁ j * β₂ j' - β₁ j' * β₂ j) * (t' - s') = 0 := by
      linear_combination β₂ j * e1 - β₁ j * e2
    have h1 : t - s = 0 := (mul_eq_zero.mp ha).resolve_left hΔ
    have h2 : t' - s' = 0 := (mul_eq_zero.mp ha').resolve_left hΔ
    have hts : s = t := (sub_eq_zero.mp h1).symm
    have hts' : s' = t' := (sub_eq_zero.mp h2).symm
    rw [h1, h2, Pi.single_zero, Pi.single_zero, add_zero, add_zero] at hξ
    rw [hξ, hts, hts']
  have hle := card_le_card_of_injOn _ (fun xs _ => mem_univ _) hinj
  rw [card_product, card_product, card_univ, ZMod.card, card_univ, Fintype.card_fun,
    ZMod.card] at hle
  calc #A * p ^ 2 = #A * (p * p) := by ring
    _ ≤ _ := hle

end Count

/-! ## Affine systems as polynomial systems -/

section Aff

variable {L m : ℕ}

/-- The affine forms `ψ_i = ∑_j α_{ij} z_j + γ_i` as integer polynomials on `ℤ^{1+m}`. -/
noncomputable def affG (α : Fin L → Fin (m + 1) → ℤ) (γ : Fin L → ℤ) :
    Fin L → MvPolynomial (Fin (m + 1)) ℤ :=
  fun i => ∑ j, MvPolynomial.C (α i j) * MvPolynomial.X j + MvPolynomial.C (γ i)

theorem GzG_affG (α : Fin L → Fin (m + 1) → ℤ) (γ : Fin L → ℤ) (i : Fin L)
    (z : Fin (m + 1) → ℤ) : GzG (affG α γ) i z = affVal α γ i z := by
  simp [GzG, affG, affVal]

theorem totalDegree_affG (α : Fin L → Fin (m + 1) → ℤ) (γ : Fin L → ℤ) (i : Fin L) :
    (affG α γ i).totalDegree ≤ 1 := by
  unfold affG
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_X j).le
  · rw [MvPolynomial.totalDegree_C]; exact zero_le_one

theorem formModPG_aff (p w b r : ℕ) (y u : ℤ) (Ntz : ℕ) (α : Fin L → Fin (m + 1) → ℤ)
    (γ : Fin L → ℤ) (jj : Fin L → ℕ) (c : Fin L → ℤ) (a : Fin L × Bool)
    (ξ : Fin (m + 1) → ZMod p) :
    formModPG p w b r y u Ntz (affG α γ) jj c a ξ =
      ∑ k, (((primorial w : ℤ) : ZMod p) * (α a.1 k : ZMod p)) * ξ k +
        (((primorial w : ℤ) : ZMod p) *
          (((u + (if a.2 then y else 0) - c a.1 * Ntz : ℤ) : ZMod p) + (γ a.1 : ZMod p)) +
          ((bJ b r (jj a.1) : ℤ) : ZMod p)) := by
  unfold formModPG affG
  simp only [map_add, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
    MvPolynomial.eval_C, MvPolynomial.eval_X, eq_intCast, map_intCast]
  have hs : ∑ k, (((primorial w : ℕ) : ℤ) : ZMod p) * (α a.1 k : ZMod p) * ξ k =
      (((primorial w : ℕ) : ℤ) : ZMod p) * ∑ k, (α a.1 k : ZMod p) * ξ k := by
    rw [Finset.mul_sum]; simp only [mul_assoc]
  rw [hs]; ring

end Aff

/-! ## The local densities of affine systems -/

section Local

variable {L m : ℕ} {w b r : ℕ} {y u : ℤ} {Ntz : ℕ} {G : Fin L → MvPolynomial (Fin (m + 1)) ℤ}
  {jj : Fin L → ℕ} {c : Fin L → ℤ} {S : Finset (Fin L × Bool)}

theorem omegaSysG_nonneg (p : ℕ) (V : Finset S) : 0 ≤ omegaSysG w b r y u Ntz G jj c S p V := by
  unfold omegaSysG
  split_ifs
  · exact le_rfl
  · positivity

theorem omegaSysG_le_one (p : ℕ) (V : Finset S) : omegaSysG w b r y u Ntz G jj c S p V ≤ 1 := by
  unfold omegaSysG
  split_ifs with h
  · norm_num
  · haveI : NeZero p := ⟨h⟩
    have hp0 : (0 : ℝ) < (p : ℝ) ^ (m + 1) := by
      have : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero h
      positivity
    rw [div_le_one hp0]
    refine le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (le_of_eq ?_)
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    simp

theorem omegaSysG_anti (p : ℕ) {V V' : Finset S} (hVV : V ⊆ V') :
    omegaSysG w b r y u Ntz G jj c S p V' ≤ omegaSysG w b r y u Ntz G jj c S p V := by
  unfold omegaSysG
  split_ifs with h
  · exact le_rfl
  · haveI : NeZero p := ⟨h⟩
    apply div_le_div_of_nonneg_right _ (by positivity)
    norm_cast
    apply card_le_card
    intro xm hxm
    simp only [mem_filter] at hxm ⊢
    exact ⟨hxm.1, fun a ha => hxm.2 a (hVV ha)⟩

/-- The `gcd` condition: a prime `p > w` does not divide every coefficient of `α_i`. -/
theorem exists_coeff_not_dvd {α : Fin (m + 1) → ℤ} {n : ℕ}
    (hg : (univ : Finset (Fin (m + 1))).gcd α ∣ (primorial w : ℤ) ^ n) {p : ℕ} (hp : p.Prime)
    (hw : w < p) : ∃ j, ¬ (p : ℤ) ∣ α j := by
  by_contra h
  push Not at h
  have h1 : (p : ℤ) ∣ (univ : Finset (Fin (m + 1))).gcd α := Finset.dvd_gcd fun j _ => h j
  have h2 : (p : ℤ) ∣ (primorial w : ℤ) := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (h1.trans hg)
  haveI : NeZero p := ⟨hp.ne_zero⟩
  apply H4P.HL.E.R8b.primorial_ne_zero_mod (w := w) hp hw
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact_mod_cast h2

theorem intCast_ne_zero' {p : ℕ} {n : ℤ} (h : ¬ (p : ℤ) ∣ n) : (n : ZMod p) ≠ 0 := by
  rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- **`ω_p({a}) = 1/p`** for affine systems with the `gcd` condition, `p > w` prime. -/
theorem omegaSysG_single_aff {α : Fin L → Fin (m + 1) → ℤ} {γ : Fin L → ℤ}
    (hg : ∀ i, ∃ n : ℕ, (univ : Finset (Fin (m + 1))).gcd (α i) ∣ (primorial w : ℤ) ^ n)
    {p : ℕ} (hp : p.Prime) (hw : w < p) (a : S) :
    omegaSysG w b r y u Ntz (affG α γ) jj c S p {a} = 1 / p := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := hg a.1.1
  obtain ⟨j, hj⟩ := exists_coeff_not_dvd hn hp hw
  have hβ : ((primorial w : ℤ) : ZMod p) * (α a.1.1 j : ZMod p) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast H4P.HL.E.R8b.primorial_ne_zero_mod (w := w) hp hw)
      (intCast_ne_zero' hj)
  have hc := count_one (p := p) (fun k => ((primorial w : ℤ) : ZMod p) * (α a.1.1 k : ZMod p))
    (((primorial w : ℤ) : ZMod p) *
      (((u + (if a.1.2 then y else 0) - c a.1.1 * Ntz : ℤ) : ZMod p) + (γ a.1.1 : ZMod p)) +
      ((bJ b r (jj a.1.1) : ℤ) : ZMod p)) j hβ
  unfold omegaSysG
  rw [dif_neg hp.ne_zero]
  have hfil : (univ.filter fun ξ : Fin (m + 1) → ZMod p =>
      ∀ a' ∈ ({a} : Finset S), formModPG p w b r y u Ntz (affG α γ) jj c a'.1 ξ = 0) =
      univ.filter fun ξ : Fin (m + 1) → ZMod p =>
        ∑ k, (((primorial w : ℤ) : ZMod p) * (α a.1.1 k : ZMod p)) * ξ k +
          (((primorial w : ℤ) : ZMod p) *
            (((u + (if a.1.2 then y else 0) - c a.1.1 * Ntz : ℤ) : ZMod p) + (γ a.1.1 : ZMod p)) +
            ((bJ b r (jj a.1.1) : ℤ) : ZMod p)) = 0 := by
    ext ξ
    simp only [mem_filter, mem_univ, true_and, mem_singleton, forall_eq, formModPG_aff]
  rw [hfil]
  rw [Fintype.card_fin] at hc
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hcR : (#(univ.filter fun ξ : Fin (m + 1) → ZMod p =>
        ∑ k, (((primorial w : ℤ) : ZMod p) * (α a.1.1 k : ZMod p)) * ξ k +
          (((primorial w : ℤ) : ZMod p) *
            (((u + (if a.1.2 then y else 0) - c a.1.1 * Ntz : ℤ) : ZMod p) + (γ a.1.1 : ZMod p)) +
            ((bJ b r (jj a.1.1) : ℤ) : ZMod p)) = 0) : ℝ) * p = (p : ℝ) ^ (m + 1) := by
    exact_mod_cast hc
  rw [div_eq_div_iff (by positivity) hp0.ne', one_mul]
  exact hcR

/-- **Pairs**: `ω_p({a, a'}) ≤ 1/p²` for `a ≠ a'`, `p > w` prime, `p ∤ y`, `p` not dividing the
chosen `2 × 2` minors. -/
theorem omegaSysG_pair_aff {α : Fin L → Fin (m + 1) → ℤ} {γ : Fin L → ℤ} {p : ℕ} (hp : p.Prime)
    (hw : w < p) (hy : ¬ (p : ℤ) ∣ y)
    (hΔ : ∀ i i', i ≠ i' → ∃ j j', ¬ (p : ℤ) ∣ (α i j * α i' j' - α i j' * α i' j))
    (a a' : S) (hne : a ≠ a') :
    omegaSysG w b r y u Ntz (affG α γ) jj c S p {a, a'} ≤ 1 / (p : ℝ) ^ 2 := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  set W' : ZMod p := ((primorial w : ℤ) : ZMod p) with hW'
  have hW : W' ≠ 0 := by rw [hW']; exact H4P.HL.E.R8b.primorial_ne_zero_mod (w := w) hp hw
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold omegaSysG
  rw [dif_neg hp.ne_zero]
  have hfil : (univ.filter fun ξ : Fin (m + 1) → ZMod p =>
      ∀ x ∈ ({a, a'} : Finset S), formModPG p w b r y u Ntz (affG α γ) jj c x.1 ξ = 0) =
      univ.filter fun ξ : Fin (m + 1) → ZMod p =>
        formModPG p w b r y u Ntz (affG α γ) jj c a.1 ξ = 0 ∧
          formModPG p w b r y u Ntz (affG α γ) jj c a'.1 ξ = 0 := by
    ext ξ
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, forall_eq_or_imp,
      forall_eq]
  rw [hfil]
  by_cases hi : a.1.1 = a'.1.1
  · -- the two shifts of one form: no common zero
    have hb : a.1.2 ≠ a'.1.2 := by
      intro hb; apply hne; exact Subtype.ext (Prod.ext hi hb)
    have hyz : (y : ZMod p) ≠ 0 := intCast_ne_zero' hy
    have hempty : (univ.filter fun ξ : Fin (m + 1) → ZMod p =>
        formModPG p w b r y u Ntz (affG α γ) jj c a.1 ξ = 0 ∧
          formModPG p w b r y u Ntz (affG α γ) jj c a'.1 ξ = 0) = ∅ := by
      refine filter_eq_empty_iff.mpr fun ξ _ ⟨h1, h2⟩ => ?_
      rw [formModPG_aff] at h1 h2
      rw [hi] at h1
      have key : W' * ((if a.1.2 then y else 0 : ℤ) : ZMod p) =
          W' * ((if a'.1.2 then y else 0 : ℤ) : ZMod p) := by
        have h := h1.trans h2.symm
        rw [hW']
        push_cast at h ⊢
        linear_combination h
      cases hb1 : a.1.2 <;> cases hb2 : a'.1.2 <;> simp only [hb1, hb2] at hb key
      · simp at hb
      · simp only [Bool.false_eq_true, if_false, if_true, Int.cast_zero, mul_zero] at key
        exact mul_ne_zero hW hyz key.symm
      · simp only [Bool.false_eq_true, if_false, if_true, Int.cast_zero, mul_zero] at key
        exact mul_ne_zero hW hyz key
      · simp at hb
    rw [hempty, card_empty, Nat.cast_zero, zero_div]
    positivity
  · obtain ⟨j, j', hjj'⟩ := hΔ a.1.1 a'.1.1 hi
    have hΔ' : (W' * (α a.1.1 j : ZMod p)) * (W' * (α a'.1.1 j' : ZMod p)) -
        (W' * (α a.1.1 j' : ZMod p)) * (W' * (α a'.1.1 j : ZMod p)) ≠ 0 := by
      have e : (W' * (α a.1.1 j : ZMod p)) * (W' * (α a'.1.1 j' : ZMod p)) -
          (W' * (α a.1.1 j' : ZMod p)) * (W' * (α a'.1.1 j : ZMod p)) =
          W' ^ 2 * (((α a.1.1 j * α a'.1.1 j' - α a.1.1 j' * α a'.1.1 j : ℤ)) : ZMod p) := by
        push_cast; ring
      rw [e]
      exact mul_ne_zero (pow_ne_zero 2 hW) (intCast_ne_zero' hjj')
    have hc := count_two (p := p) (fun k => W' * (α a.1.1 k : ZMod p))
      (fun k => W' * (α a'.1.1 k : ZMod p))
      (W' * (((u + (if a.1.2 then y else 0) - c a.1.1 * Ntz : ℤ) : ZMod p) + (γ a.1.1 : ZMod p)) +
        ((bJ b r (jj a.1.1) : ℤ) : ZMod p))
      (W' * (((u + (if a'.1.2 then y else 0) - c a'.1.1 * Ntz : ℤ) : ZMod p) +
        (γ a'.1.1 : ZMod p)) + ((bJ b r (jj a'.1.1) : ℤ) : ZMod p)) j j' hΔ'
    rw [Fintype.card_fin] at hc
    have hfil2 : (univ.filter fun ξ : Fin (m + 1) → ZMod p =>
        formModPG p w b r y u Ntz (affG α γ) jj c a.1 ξ = 0 ∧
          formModPG p w b r y u Ntz (affG α γ) jj c a'.1 ξ = 0) =
        univ.filter fun ξ : Fin (m + 1) → ZMod p =>
          ∑ k, (W' * (α a.1.1 k : ZMod p)) * ξ k +
            (W' * (((u + (if a.1.2 then y else 0) - c a.1.1 * Ntz : ℤ) : ZMod p) +
              (γ a.1.1 : ZMod p)) + ((bJ b r (jj a.1.1) : ℤ) : ZMod p)) = 0 ∧
          ∑ k, (W' * (α a'.1.1 k : ZMod p)) * ξ k +
            (W' * (((u + (if a'.1.2 then y else 0) - c a'.1.1 * Ntz : ℤ) : ZMod p) +
              (γ a'.1.1 : ZMod p)) + ((bJ b r (jj a'.1.1) : ℤ) : ZMod p)) = 0 := by
      ext ξ
      simp only [mem_filter, mem_univ, true_and, formModPG_aff, hW']
    rw [hfil2]
    beta_reduce at hc
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hc

/-- **The defect bound** for affine systems: `|ω_p(V) − p^{−|V|}| ≤ 1/p²` for `|V| ≥ 2`. -/
theorem omegaSysG_defect_aff {α : Fin L → Fin (m + 1) → ℤ} {γ : Fin L → ℤ} {p : ℕ}
    (hp : p.Prime) (hw : w < p) (hy : ¬ (p : ℤ) ∣ y)
    (hΔ : ∀ i i', i ≠ i' → ∃ j j', ¬ (p : ℤ) ∣ (α i j * α i' j' - α i j' * α i' j))
    (V : Finset S) (hV : 2 ≤ V.card) :
    |omegaSysG w b r y u Ntz (affG α γ) jj c S p V - (1 / (p : ℝ)) ^ V.card| ≤
      1 / (p : ℝ) ^ 2 := by
  classical
  obtain ⟨a, ha, a', ha', hne⟩ := Finset.one_lt_card.mp (by omega : 1 < V.card)
  have hsub : ({a, a'} : Finset S) ⊆ V := by
    intro x hx
    rcases mem_insert.mp hx with h | h
    · rw [h]; exact ha
    · rw [mem_singleton.mp h]; exact ha'
  have h1 := (omegaSysG_anti (w := w) (b := b) (r := r) (y := y) (u := u) (Ntz := Ntz)
    (G := affG α γ) (jj := jj) (c := c) p hsub).trans
    (omegaSysG_pair_aff (b := b) (r := r) (u := u) (Ntz := Ntz) (jj := jj) (c := c) (γ := γ)
      hp hw hy hΔ a a' hne)
  have h0 := omegaSysG_nonneg (w := w) (b := b) (r := r) (y := y) (u := u) (Ntz := Ntz)
    (G := affG α γ) (jj := jj) (c := c) (S := S) p V
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hq0 : 0 ≤ (1 / (p : ℝ)) ^ V.card := by positivity
  have hq1 : (1 / (p : ℝ)) ^ V.card ≤ 1 / (p : ℝ) ^ 2 := by
    rw [one_div_pow]
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ hp1 hV
  rw [abs_le]
  constructor <;> linarith

end Local

/-! ## The exceptional primes and `GYLocal` for affine systems -/

/-- **R8.5 for affine systems**: the local densities of every sub-system satisfy the GY
hypotheses with `K = 1` and an exceptional set of `∑ 1/p ≤ δ`. -/
def LocalFactorsA (d : ℕ) (η Lmax Cc κ : ℝ) (w : ℝ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → EvU d η w fun X H b r =>
    ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X,
    ∀ (u : ℤ) (Ntz L m : ℕ) (jj : Fin L → ℕ) (t : Fin m → ℤ) (M : Fin m → ℕ) (I : Finset ℤ)
      (α : Fin L → Fin (m + 1) → ℤ) (γ : Fin L → ℤ),
      (L : ℝ) ≤ Lmax → AffForms (w X) (Apar κ (w X) ^ Cc) Ntz I t M α γ →
      ∀ (S : Finset (Fin L × Bool)) (c : Fin L → ℤ),
        GYLocal (w X) 1 δ (omegaSysG (w X) b r y u Ntz (affG α γ) jj c S)

open scoped Classical in
/-- **`LocalFactorsA`, PROVED** for `κ > 0`, `C ≥ 0`, `w → ∞`. -/
theorem localFactorsA_of {d : ℕ} {η Lmax Cc κ : ℝ} (hκ : 0 < κ) (hCc : 0 ≤ Cc)
    {w : ℝ → ℕ} (hw : Tendsto w atTop atTop) : LocalFactorsA d η Lmax Cc κ w := by
  intro δ hδ
  set K₁ : ℝ := Real.log 2 + (2 * Cc) / κ * Real.log 4 with hK₁
  have hK₁0 : 0 ≤ K₁ := by
    have : 0 ≤ (2 * Cc) / κ := div_nonneg (by linarith) hκ.le
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  have hsmall := hw.eventually (H4P.HL.E.R8b.ev_small (max Lmax 0 ^ 2 * K₁) δ hδ)
  filter_upwards [hsmall, hw.eventually_ge_atTop 1] with X hsX hw1
  intro H b r _hv y hy u Ntz L m jj t M I α γ hL hA S c
  obtain ⟨hy0, hSy⟩ := H4P.HL.E.R8b.lx_good_shift hy
  choose J J' hJ using hA.nonpar
  set Δ : Fin L → Fin L → ℤ := fun i i' => if h : i ≠ i' then
    α i (J i i' h) * α i' (J' i i' h) - α i (J' i i' h) * α i' (J i i' h) else 1 with hΔdef
  have hΔ0 : ∀ i i', Δ i i' ≠ 0 := by
    intro i i'
    simp only [hΔdef]
    split_ifs with h
    · exact hJ i i' h
    · exact one_ne_zero
  set AC : ℝ := Apar κ (w X) ^ Cc with hACdef
  have hA0 : 0 ≤ Apar κ (w X) := by unfold Apar; positivity
  have hAC2 : AC ^ 2 = Apar κ (w X) ^ (2 * Cc) := by
    rw [hACdef, ← Real.rpow_natCast, ← Real.rpow_mul hA0]; congr 1; push_cast; ring
  have hΔA : ∀ i i', i ≠ i' → |(Δ i i' : ℝ)| ≤ 2 * Apar κ (w X) ^ (2 * Cc) := by
    intro i i' h
    simp only [hΔdef, dif_pos h]
    push_cast
    have e1 := hA.coeff i (J i i' h)
    have e2 := hA.coeff i' (J' i i' h)
    have e3 := hA.coeff i (J' i i' h)
    have e4 := hA.coeff i' (J i i' h)
    have hAC0 : 0 ≤ AC := (abs_nonneg _).trans e1
    calc |(α i (J i i' h) : ℝ) * α i' (J' i i' h) - α i (J' i i' h) * α i' (J i i' h)|
        ≤ |(α i (J i i' h) : ℝ) * α i' (J' i i' h)| + |(α i (J' i i' h) : ℝ) * α i' (J i i' h)| :=
          abs_sub _ _
      _ = |(α i (J i i' h) : ℝ)| * |(α i' (J' i i' h) : ℝ)| +
            |(α i (J' i i' h) : ℝ)| * |(α i' (J i i' h) : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ AC * AC + AC * AC := by gcongr
      _ = 2 * Apar κ (w X) ^ (2 * Cc) := by rw [← hAC2]; ring
  set Epairs : Finset ℕ := ((univ : Finset (Fin L × Fin L)).filter fun ii => ii.1 ≠ ii.2).biUnion
    fun ii => H4P.HL.E.R8b.bigPF (w X) (Δ ii.1 ii.2) with hEpairs
  set E : Finset ℕ := H4P.HL.E.R8b.bigPF (w X) y ∪ Epairs with hE
  have hEp : ∀ p ∈ E, p.Prime ∧ w X < p := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · exact ⟨(H4P.HL.E.R8b.mem_bigPF.mp h).1, (H4P.HL.E.R8b.mem_bigPF.mp h).2.2.2⟩
    · obtain ⟨ii, -, h'⟩ := mem_biUnion.mp h
      exact ⟨(H4P.HL.E.R8b.mem_bigPF.mp h').1, (H4P.HL.E.R8b.mem_bigPF.mp h').2.2.2⟩
  have hEs : ∑ p ∈ E, (1 : ℝ) / p ≤ δ := by
    have hf : ∀ p : ℕ, (0 : ℝ) ≤ 1 / p := fun p => by positivity
    have hlw : 0 < Real.log ((w X : ℝ) + 1) := by
      have : (1 : ℝ) ≤ w X := by exact_mod_cast hw1
      exact Real.log_pos (by linarith)
    have hpairs : ∑ p ∈ Epairs, (1 : ℝ) / p ≤ max Lmax 0 ^ 2 * K₁ / Real.log ((w X : ℝ) + 1) := by
      refine (H4P.HL.E.R8b.sum_biUnion_le' _ _ _ hf).trans ?_
      calc ∑ ii ∈ (univ : Finset (Fin L × Fin L)).filter (fun ii => ii.1 ≠ ii.2),
            ∑ p ∈ H4P.HL.E.R8b.bigPF (w X) (Δ ii.1 ii.2), (1 : ℝ) / p
          ≤ ∑ _ii ∈ (univ : Finset (Fin L × Fin L)).filter (fun ii => ii.1 ≠ ii.2),
              K₁ / Real.log ((w X : ℝ) + 1) := by
            refine sum_le_sum fun ii hii => ?_
            have hne : ii.1 ≠ ii.2 := (mem_filter.mp hii).2
            have := H4P.HL.E.R8b.sum_bigPF_coeff_le hκ (by linarith : (0 : ℝ) ≤ 2 * Cc) hw1
              (hΔ0 _ _) (hΔA _ _ hne)
            simpa [hK₁] using this
        _ ≤ ∑ _ii ∈ (univ : Finset (Fin L × Fin L)), K₁ / Real.log ((w X : ℝ) + 1) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = (L : ℝ) ^ 2 * (K₁ / Real.log ((w X : ℝ) + 1)) := by
            rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
        _ ≤ max Lmax 0 ^ 2 * (K₁ / Real.log ((w X : ℝ) + 1)) := by
            gcongr
            exact hL.trans (le_max_left _ _)
        _ = _ := by ring
    calc ∑ p ∈ E, (1 : ℝ) / p
        ≤ ∑ p ∈ H4P.HL.E.R8b.bigPF (w X) y, (1 : ℝ) / p + ∑ p ∈ Epairs, (1 : ℝ) / p :=
          H4P.HL.E.R8b.sum_union_le' _ _ _ hf
      _ ≤ 1 / Real.sqrt (w X) + max Lmax 0 ^ 2 * K₁ / Real.log ((w X : ℝ) + 1) := by
          rw [H4P.HL.E.R8b.sum_bigPF_eq_SwR]
          exact add_le_add hSy hpairs
      _ ≤ δ := hsX
  refine
    { nonneg := fun p V => omegaSysG_nonneg p V
      le_one := fun p V => omegaSysG_le_one p V
      anti := fun p V V' hVV => omegaSysG_anti p hVV
      single := fun p hp hw' a => omegaSysG_single_aff hA.gcdW hp hw' a
      exc := ⟨E, hEp, hEs, fun p hp hwp hpE V hV => ?_⟩ }
  have hpy : ¬ (p : ℤ) ∣ y := by
    intro hdvd
    apply hpE
    apply mem_union_left
    rw [H4P.HL.E.R8b.mem_bigPF]
    exact ⟨hp, Int.natCast_dvd.mp hdvd, Int.natAbs_ne_zero.mpr hy0, hwp⟩
  have hΔp : ∀ i i', i ≠ i' → ∃ j j', ¬ (p : ℤ) ∣ (α i j * α i' j' - α i j' * α i' j) := by
    intro i i' h
    refine ⟨J i i' h, J' i i' h, fun hdvd => ?_⟩
    apply hpE
    apply mem_union_right
    rw [hEpairs, mem_biUnion]
    refine ⟨(i, i'), mem_filter.mpr ⟨mem_univ _, h⟩, ?_⟩
    rw [H4P.HL.E.R8b.mem_bigPF]
    have hval : Δ i i' = α i (J i i' h) * α i' (J' i i' h) - α i (J' i i' h) * α i' (J i i' h) := by
      simp only [hΔdef, dif_pos h]
    refine ⟨hp, ?_, Int.natAbs_ne_zero.mpr (hΔ0 i i'), hwp⟩
    rw [hval]
    exact Int.natCast_dvd.mp hdvd
  have := omegaSysG_defect_aff (b := b) (r := r) (u := u) (Ntz := Ntz) (jj := jj) (c := c)
    (γ := γ) hp hwp hpy hΔp V hV
  simpa using this

end H4P.HL.E.MajFull
