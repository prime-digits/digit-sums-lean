import Mathlib

/-!
# D1220.EB — progressions from primitive characters (Paper 1, proof of prop:base-endblock, first step)

Paper 1 v4.3, proof of `prop:base-endblock` (l. 1419–1428): "Passing from progressions modulo
`q ≤ D` (`(q,W_0)=1`) to primitive Dirichlet characters `λ mod q̃` (`1<q̃≤D`, `(q̃,W_0)=1`, with
omitted prime powers costing ...), it suffices to bound `Σ`".

This file proves that step for an arbitrary weight `g : ℕ → ℂ` (later `g = Λ f`):

* `Delta_eq` / `norm_Delta_le`: orthogonality,
  `Δ_g(q,c) = φ(q)⁻¹ Σ_{χ≠χ₀} χ(c)⁻¹ S_g(χ)`, hence `|Δ_g(q,c)| ≤ φ(q)⁻¹ Σ_{χ≠χ₀} |S_g(χ)|`;
* `sum_nonprincipal_le`: each non-principal `χ mod q` is induced by a primitive `ψ mod d`,
  `1 < d ∣ q`; the omitted `m` with `(m,q)>1` cost `E_g(q) = Σ_{m<N,(m,q)>1} |g(m)|`;
* `sum_Delta_le`: the sum over `1<q≤D`, `(q,W_0)=1`, of `|Δ_g(q,c_q)|` is at most
  `(Σ_{k≤D} φ(k)⁻¹) · Σ_{1<d≤D,(d,W_0)=1} φ(d)⁻¹ Σ^*_{ψ mod d} |S_g(ψ)| + Σ_q (q/φ(q)) E_g(q)`.

The middle factor is exactly the left side of `prop:base-endblock-char`.
No hypotheses beyond Mathlib.
-/

open Finset
open scoped BigOperators Classical

noncomputable section

namespace D1220.EB

/-- `Δ_g(q,c) = Σ_{m<N, m≡c (q)} g(m) − φ(q)⁻¹ Σ_{m<N, (m,q)=1} g(m)` (Paper 1, l. 66, with
`I = [0,N)` and weight `g = f F`). -/
def Delta (g : ℕ → ℂ) (N q c : ℕ) : ℂ :=
  (∑ m ∈ (range N).filter (fun m => m % q = c % q), g m) -
    ((q.totient : ℂ))⁻¹ * ∑ m ∈ (range N).filter (fun m => Nat.Coprime m q), g m

/-- `S_g(χ) = Σ_{m<N} g(m) χ(m)`. -/
def charSum {d : ℕ} (g : ℕ → ℂ) (N : ℕ) (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ m ∈ range N, g m * χ (m : ZMod d)

/-- `E_g(q) = Σ_{m<N, (m,q)>1} |g(m)|`. -/
def nonCopMass (g : ℕ → ℂ) (N q : ℕ) : ℝ :=
  ∑ m ∈ (range N).filter (fun m => ¬ Nat.Coprime m q), ‖g m‖

/-- `Σ^*_{ψ mod d} |S_g(ψ)|`: the sum over primitive characters modulo `d`. -/
def primSum (g : ℕ → ℂ) (N d : ℕ) : ℝ :=
  ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (fun ψ => ψ.IsPrimitive),
    ‖charSum g N ψ‖

lemma nonCopMass_nonneg (g : ℕ → ℂ) (N q : ℕ) : 0 ≤ nonCopMass g N q :=
  sum_nonneg fun _ _ => norm_nonneg _

lemma primSum_nonneg (g : ℕ → ℂ) (N d : ℕ) : 0 ≤ primSum g N d :=
  sum_nonneg fun _ _ => norm_nonneg _

/-! ### Orthogonality -/

theorem phi_mul_sum_progression (g : ℕ → ℂ) (N q c : ℕ) [NeZero q] (hc : Nat.Coprime c q) :
    ∑ χ : DirichletCharacter ℂ q, χ ((c : ZMod q)⁻¹) * charSum g N χ =
      (q.totient : ℂ) * ∑ m ∈ (range N).filter (fun m => m % q = c % q), g m := by
  have hu : IsUnit (c : ZMod q) := (ZMod.isUnit_iff_coprime c q).2 hc
  simp only [charSum, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (m : ZMod q)
  calc ∑ χ : DirichletCharacter ℂ q, χ (↑c)⁻¹ * (g m * χ ↑m)
        = g m * ∑ χ : DirichletCharacter ℂ q, χ (↑c)⁻¹ * χ ↑m := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun χ _ => by ring
    _ = _ := by
          rw [h]
          by_cases hm : m % q = c % q
          · rw [if_pos ((ZMod.natCast_eq_natCast_iff' c m q).2 hm.symm), if_pos hm]; ring
          · rw [if_neg (fun h' => hm ((ZMod.natCast_eq_natCast_iff' c m q).1 h').symm),
              if_neg hm]; ring

theorem charSum_one (g : ℕ → ℂ) (N q : ℕ) :
    charSum g N (1 : DirichletCharacter ℂ q) =
      ∑ m ∈ (range N).filter (fun m => Nat.Coprime m q), g m := by
  rw [charSum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : Nat.Coprime m q
  · rw [if_pos hm, MulChar.one_apply ((ZMod.isUnit_iff_coprime m q).2 hm), mul_one]
  · rw [if_neg hm, MulChar.map_nonunit _ (fun h => hm ((ZMod.isUnit_iff_coprime m q).1 h)),
      mul_zero]

/-- Orthogonality: `Δ_g(q,c) = φ(q)⁻¹ Σ_{χ ≠ χ₀} χ(c)⁻¹ S_g(χ)` for `(c,q)=1`. -/
theorem Delta_eq (g : ℕ → ℂ) (N q c : ℕ) [NeZero q] (hc : Nat.Coprime c q) :
    Delta g N q c = ((q.totient : ℂ))⁻¹ *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        χ ((c : ZMod q)⁻¹) * charSum g N χ := by
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  have hu : IsUnit ((c : ZMod q)⁻¹) := by
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime c q).2 hc
    rw [← hu, ZMod.inv_coe_unit]; exact (u⁻¹).isUnit
  have h1 := phi_mul_sum_progression g N q c hc
  rw [← Finset.add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ q)),
    MulChar.one_apply hu, one_mul, charSum_one] at h1
  have h2 : ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        χ ((c : ZMod q)⁻¹) * charSum g N χ =
      (q.totient : ℂ) * (∑ m ∈ (range N).filter (fun m => m % q = c % q), g m) -
        ∑ m ∈ (range N).filter (fun m => Nat.Coprime m q), g m := by
    linear_combination h1
  unfold Delta
  rw [h2, mul_sub, ← mul_assoc, inv_mul_cancel₀ hφ, one_mul]

/-- `|Δ_g(q,c)| ≤ φ(q)⁻¹ Σ_{χ≠χ₀} |S_g(χ)|` for `(c,q)=1`. -/
theorem norm_Delta_le (g : ℕ → ℂ) (N q c : ℕ) [NeZero q] (hc : Nat.Coprime c q) :
    ‖Delta g N q c‖ ≤ ((q.totient : ℝ))⁻¹ *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, ‖charSum g N χ‖ := by
  rw [Delta_eq g N q c hc, norm_mul, norm_inv, Complex.norm_natCast]
  gcongr
  refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)

/-! ### Induced characters -/

/-- A character `ψ mod d` and the character it induces modulo `q` (`d ∣ q`) have character sums
differing by at most `E_g(q)`. -/
theorem norm_charSum_changeLevel_le {d q : ℕ} (hd : d ∣ q) (ψ : DirichletCharacter ℂ d)
    (g : ℕ → ℂ) (N : ℕ) :
    ‖charSum g N (DirichletCharacter.changeLevel hd ψ)‖ ≤ ‖charSum g N ψ‖ + nonCopMass g N q := by
  have hdiff : charSum g N (DirichletCharacter.changeLevel hd ψ) - charSum g N ψ =
      ∑ m ∈ (range N).filter (fun m => ¬ Nat.Coprime m q),
        g m * (DirichletCharacter.changeLevel hd ψ (m : ZMod q) - ψ (m : ZMod d)) := by
    rw [charSum, charSum, ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : Nat.Coprime m q
    · rw [if_neg (not_not.2 hm)]
      have hc : IsCoprime (m : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 hm
      have := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd hc
      simp only [Int.cast_natCast] at this
      rw [this]; ring
    · rw [if_pos hm]; ring
  have hE : ‖charSum g N (DirichletCharacter.changeLevel hd ψ) - charSum g N ψ‖ ≤
      nonCopMass g N q := by
    rw [hdiff]
    refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
    have hm' : ¬ Nat.Coprime m q := (mem_filter.1 hm).2
    have h0 : DirichletCharacter.changeLevel hd ψ (m : ZMod q) = 0 :=
      MulChar.map_nonunit _ (fun h => hm' ((ZMod.isUnit_iff_coprime m q).1 h))
    rw [h0, zero_sub, norm_mul, norm_neg]
    exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)
  calc ‖charSum g N (DirichletCharacter.changeLevel hd ψ)‖
      = ‖charSum g N ψ + (charSum g N (DirichletCharacter.changeLevel hd ψ) - charSum g N ψ)‖ := by
        rw [add_sub_cancel]
    _ ≤ ‖charSum g N ψ‖ + ‖charSum g N (DirichletCharacter.changeLevel hd ψ) - charSum g N ψ‖ :=
        norm_add_le _ _
    _ ≤ _ := by gcongr

/-- Number of primitive characters modulo `d`, at most `φ(d)`. -/
lemma card_prim_le (d : ℕ) [NeZero d] :
    ((univ : Finset (DirichletCharacter ℂ d)).filter (fun ψ => ψ.IsPrimitive)).card ≤ d.totient := by
  refine (card_filter_le _ _).trans ?_
  rw [card_univ, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]

/-- Every non-principal `χ mod q` is induced by a primitive character of conductor `d`,
`1 < d ∣ q`. -/
theorem sum_nonprincipal_le (g : ℕ → ℂ) (N q : ℕ) [NeZero q] :
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, ‖charSum g N χ‖ ≤
      ∑ d ∈ q.divisors.filter (1 < ·), primSum g N d + q * nonCopMass g N q := by
  have hq : q ≠ 0 := NeZero.ne q
  -- conductor map
  have hmaps : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
      χ.conductor ∈ q.divisors.filter (1 < ·) := by
    intro χ hχ
    have hne : χ ≠ 1 := (mem_erase.1 hχ).1
    have hdvd := χ.conductor_dvd_level
    refine mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hdvd, hq⟩, ?_⟩
    have h1 : χ.conductor ≠ 1 := fun h => hne ((DirichletCharacter.eq_one_iff_conductor_eq_one).2 h)
    have h0 : χ.conductor ≠ 0 := by
      intro h; rw [h] at hdvd; exact hq (Nat.eq_zero_of_zero_dvd hdvd)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  -- per conductor
  have hper : ∀ d ∈ q.divisors.filter (1 < ·),
      ∑ χ ∈ ((univ : Finset (DirichletCharacter ℂ q)).erase 1).filter (fun χ => χ.conductor = d),
        ‖charSum g N χ‖ ≤ primSum g N d + d.totient * nonCopMass g N q := by
    intro d hd
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors (mem_filter.1 hd).1
    have hd0 : d ≠ 0 := by have := (mem_filter.1 hd).2; omega
    have : NeZero d := ⟨hd0⟩
    set P := (univ : Finset (DirichletCharacter ℂ d)).filter (fun ψ => ψ.IsPrimitive) with hP
    have hsub : ((univ : Finset (DirichletCharacter ℂ q)).erase 1).filter
        (fun χ => χ.conductor = d) ⊆ P.image (DirichletCharacter.changeLevel hdq) := by
      intro χ hχ
      have hc : χ.conductor = d := (mem_filter.1 hχ).2
      subst hc
      refine mem_image.2 ⟨χ.primitiveCharacter, mem_filter.2 ⟨mem_univ _,
        χ.primitiveCharacter_isPrimitive⟩, ?_⟩
      exact χ.changeLevel_primitiveCharacter
    calc ∑ χ ∈ ((univ : Finset (DirichletCharacter ℂ q)).erase 1).filter
            (fun χ => χ.conductor = d), ‖charSum g N χ‖
        ≤ ∑ χ ∈ P.image (DirichletCharacter.changeLevel hdq), ‖charSum g N χ‖ :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
      _ ≤ ∑ ψ ∈ P, ‖charSum g N (DirichletCharacter.changeLevel hdq ψ)‖ :=
          sum_image_le_of_nonneg fun _ _ => norm_nonneg _
      _ ≤ ∑ ψ ∈ P, (‖charSum g N ψ‖ + nonCopMass g N q) :=
          sum_le_sum fun ψ _ => norm_charSum_changeLevel_le hdq ψ g N
      _ = primSum g N d + P.card * nonCopMass g N q := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]; rfl
      _ ≤ primSum g N d + d.totient * nonCopMass g N q := by
          gcongr
          · exact nonCopMass_nonneg g N q
          · exact_mod_cast card_prim_le d
  calc ∑ d ∈ q.divisors.filter (1 < ·),
        ∑ χ ∈ ((univ : Finset (DirichletCharacter ℂ q)).erase 1).filter
          (fun χ => χ.conductor = d), ‖charSum g N χ‖
      ≤ ∑ d ∈ q.divisors.filter (1 < ·), (primSum g N d + d.totient * nonCopMass g N q) :=
        sum_le_sum hper
    _ = ∑ d ∈ q.divisors.filter (1 < ·), primSum g N d +
          (∑ d ∈ q.divisors.filter (1 < ·), (d.totient : ℝ)) * nonCopMass g N q := by
        rw [sum_add_distrib, sum_mul]
    _ ≤ ∑ d ∈ q.divisors.filter (1 < ·), primSum g N d + q * nonCopMass g N q := by
        gcongr
        · exact nonCopMass_nonneg g N q
        · have h := Nat.sum_totient q
          have : ∑ d ∈ q.divisors.filter (1 < ·), d.totient ≤ ∑ d ∈ q.divisors, d.totient :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
          exact_mod_cast h ▸ this

/-! ### Summing over moduli -/

/-- `Σ_{q ≤ D, d ∣ q, q ∈ s} φ(q)⁻¹ ≤ φ(d)⁻¹ Σ_{k ≤ D} φ(k)⁻¹`. -/
theorem sum_multiples_inv_totient_le (s : Finset ℕ) (D d : ℕ) (hd : 0 < d)
    (hs : ∀ q ∈ s, 1 ≤ q ∧ q ≤ D) :
    ∑ q ∈ s.filter (d ∣ ·), ((q.totient : ℝ))⁻¹ ≤
      ((d.totient : ℝ))⁻¹ * ∑ k ∈ Icc 1 D, ((k.totient : ℝ))⁻¹ := by
  have hφd : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.2 hd
  have hstep : ∀ q ∈ s.filter (d ∣ ·),
      ((q.totient : ℝ))⁻¹ ≤ ((d.totient : ℝ))⁻¹ * (((q / d).totient : ℝ))⁻¹ := by
    intro q hq
    obtain ⟨hqs, hdq⟩ := mem_filter.1 hq
    have hq1 := (hs q hqs).1
    obtain ⟨k, rfl⟩ := hdq
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at hq1
      · exact h
    rw [Nat.mul_div_cancel_left k hd]
    have hφk : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.2 hk
    have hsm : (d.totient : ℝ) * k.totient ≤ (d * k).totient := by
      exact_mod_cast Nat.totient_super_multiplicative d k
    rw [← mul_inv]
    exact inv_anti₀ (mul_pos hφd hφk) hsm
  calc ∑ q ∈ s.filter (d ∣ ·), ((q.totient : ℝ))⁻¹
      ≤ ∑ q ∈ s.filter (d ∣ ·), ((d.totient : ℝ))⁻¹ * (((q / d).totient : ℝ))⁻¹ :=
        sum_le_sum hstep
    _ = ((d.totient : ℝ))⁻¹ * ∑ k ∈ (s.filter (d ∣ ·)).image (· / d), ((k.totient : ℝ))⁻¹ := by
        rw [← mul_sum, sum_image]
        intro x hx y hy hxy
        obtain ⟨a, rfl⟩ := (mem_filter.1 hx).2
        obtain ⟨b, rfl⟩ := (mem_filter.1 hy).2
        simp only [Nat.mul_div_cancel_left _ hd] at hxy
        rw [hxy]
    _ ≤ ((d.totient : ℝ))⁻¹ * ∑ k ∈ Icc 1 D, ((k.totient : ℝ))⁻¹ := by
        gcongr
        intro k hk
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hk
        obtain ⟨hqs, a, rfl⟩ := mem_filter.1 hq
        obtain ⟨h1, h2⟩ := hs _ hqs
        rw [Nat.mul_div_cancel_left a hd]
        have ha : 0 < a := by
          rcases Nat.eq_zero_or_pos a with h | h
          · subst h; simp at h1
          · exact h
        refine mem_Icc.2 ⟨ha, le_trans ?_ h2⟩
        exact Nat.le_mul_of_pos_left a hd

/-- **Progressions from primitive characters.**  For any weight `g`, residues `c_q` prime to `q`,
`D` and `W_0`:
`Σ_{1<q≤D,(q,W_0)=1} |Δ_g(q,c_q)| ≤ (Σ_{k≤D} φ(k)⁻¹) Σ_{1<d≤D,(d,W_0)=1} φ(d)⁻¹ Σ^*_{ψ mod d}|S_g(ψ)|
  + Σ_{1<q≤D,(q,W_0)=1} q φ(q)⁻¹ E_g(q)`. -/
theorem sum_Delta_le (g : ℕ → ℂ) (N D W0 : ℕ) (c : ℕ → ℕ) (hc : ∀ q, Nat.Coprime (c q) q) :
    ∑ q ∈ (Icc 2 D).filter (fun q => Nat.Coprime q W0), ‖Delta g N q (c q)‖ ≤
      (∑ k ∈ Icc 1 D, ((k.totient : ℝ))⁻¹) *
        ∑ d ∈ (Icc 2 D).filter (fun d => Nat.Coprime d W0),
          ((d.totient : ℝ))⁻¹ * primSum g N d +
      ∑ q ∈ (Icc 2 D).filter (fun q => Nat.Coprime q W0),
        (q : ℝ) * ((q.totient : ℝ))⁻¹ * nonCopMass g N q := by
  set Qs := (Icc 2 D).filter (fun q => Nat.Coprime q W0) with hQs
  have hQ : ∀ q ∈ Qs, 2 ≤ q ∧ q ≤ D ∧ Nat.Coprime q W0 := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_filter.1 hq
    exact ⟨(mem_Icc.1 h1).1, (mem_Icc.1 h1).2, h2⟩
  -- per modulus
  have hper : ∀ q ∈ Qs, ‖Delta g N q (c q)‖ ≤
      ∑ d ∈ q.divisors.filter (1 < ·), ((q.totient : ℝ))⁻¹ * primSum g N d +
        (q : ℝ) * ((q.totient : ℝ))⁻¹ * nonCopMass g N q := by
    intro q hq
    have hq0 : q ≠ 0 := by have := (hQ q hq).1; omega
    have : NeZero q := ⟨hq0⟩
    have hφ : (0 : ℝ) ≤ ((q.totient : ℝ))⁻¹ := by positivity
    calc ‖Delta g N q (c q)‖
        ≤ ((q.totient : ℝ))⁻¹ *
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, ‖charSum g N χ‖ :=
          norm_Delta_le g N q (c q) (hc q)
      _ ≤ ((q.totient : ℝ))⁻¹ *
            (∑ d ∈ q.divisors.filter (1 < ·), primSum g N d + q * nonCopMass g N q) :=
          mul_le_mul_of_nonneg_left (sum_nonprincipal_le g N q) hφ
      _ = _ := by rw [mul_add, mul_sum]; ring
  calc ∑ q ∈ Qs, ‖Delta g N q (c q)‖
      ≤ ∑ q ∈ Qs, (∑ d ∈ q.divisors.filter (1 < ·), ((q.totient : ℝ))⁻¹ * primSum g N d +
          (q : ℝ) * ((q.totient : ℝ))⁻¹ * nonCopMass g N q) := sum_le_sum hper
    _ = ∑ d ∈ Qs, ∑ q ∈ Qs.filter (d ∣ ·), ((q.totient : ℝ))⁻¹ * primSum g N d +
          ∑ q ∈ Qs, (q : ℝ) * ((q.totient : ℝ))⁻¹ * nonCopMass g N q := by
        rw [sum_add_distrib]
        congr 1
        refine Finset.sum_comm' ?_
        intro q d
        constructor
        · rintro ⟨hq, hd⟩
          obtain ⟨hdiv, h1d⟩ := mem_filter.1 hd
          obtain ⟨hdq, -⟩ := Nat.mem_divisors.1 hdiv
          obtain ⟨h2, hD, hW⟩ := hQ q hq
          refine ⟨mem_filter.2 ⟨hq, hdq⟩, mem_filter.2 ⟨mem_Icc.2 ⟨h1d, ?_⟩, ?_⟩⟩
          · exact le_trans (Nat.le_of_dvd (by omega) hdq) hD
          · exact Nat.Coprime.coprime_dvd_left hdq hW
        · rintro ⟨hq, hd⟩
          obtain ⟨hq', hdq⟩ := mem_filter.1 hq
          obtain ⟨h2, -, -⟩ := hQ d hd
          have hq0 : q ≠ 0 := by have := (hQ q hq').1; omega
          exact ⟨hq', mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hdq, hq0⟩, by omega⟩⟩
    _ ≤ ∑ d ∈ Qs, (∑ k ∈ Icc 1 D, ((k.totient : ℝ))⁻¹) * (((d.totient : ℝ))⁻¹ * primSum g N d) +
          ∑ q ∈ Qs, (q : ℝ) * ((q.totient : ℝ))⁻¹ * nonCopMass g N q := by
        gcongr with d hd
        rw [← sum_mul]
        have hd0 : 0 < d := by have := (hQ d hd).1; omega
        have := sum_multiples_inv_totient_le Qs D d hd0
          (fun q hq => ⟨by have := (hQ q hq).1; omega, (hQ q hq).2.1⟩)
        calc (∑ q ∈ Qs.filter (d ∣ ·), ((q.totient : ℝ))⁻¹) * primSum g N d
            ≤ (((d.totient : ℝ))⁻¹ * ∑ k ∈ Icc 1 D, ((k.totient : ℝ))⁻¹) * primSum g N d :=
              mul_le_mul_of_nonneg_right this (primSum_nonneg g N d)
          _ = _ := by ring
    _ = _ := by rw [← mul_sum]

end D1220.EB
