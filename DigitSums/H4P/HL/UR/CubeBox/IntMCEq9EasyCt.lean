import DigitSums.H4P.HL.UR.CubeBox.IntMCEq9Easy

/-!
# mcL (G3-CORNERS §13.3): the four same-path tests at one scale, from (B)

`MC.easyP_ct` (PROVED): at one scale, from the family base estimate (B) for every integer
polynomial, the failing masses `F1zP` (first test, path `0`, any label), `F2P`, `F3P` (mixed test
at `(0, lab0)`) and `F5P` (the NEW mixed test at `(0, ι ≠ lab0)`) are at most the base bound.
For `F5P` the polynomial is `k₁ g_{lab0} + k₂ g_ι` (`k₁ = l b^{w-B}`, `k₂ = n b^{w-v}`): degree
`d - 1` with leading coefficient `(k₁ + k₂) A₀` if `k₁ + k₂ ≠ 0`, and, if `k₁ + k₂ = 0`
(i.e. `l/U + n/V = 0`), `k₁ (g_{lab0} - g_ι)` of degree `d - 2` with leading coefficient
`k₁ a_d d (ρ_{lab0} - ρ_ι) m^{d-1} (d-1) ≠ 0` (`MC.labG_diff`; non-degeneracy = `ρ` injective).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4.Int H4.IntU
open scoped Classical

namespace MC

/-- the first test on the path `0` (any label). -/
noncomputable def F1zP {q : ℕ} : FTy q := fun ct m ρ _ℓ _N ms _l n v ω ι =>
  smassP ct m ρ ms (fun x M u t t' => (ω ≠ fun _ => false) ∨ T1P ct m ρ ms x M u t t' n v ω ι)

/-- the first test on the paths `ω ≠ 0` (OPEN: needs the family form of `claim_eq9_undo`). -/
noncomputable def F1pP {q : ℕ} : FTy q := fun ct m ρ _ℓ _N ms _l n v ω ι =>
  smassP ct m ρ ms (fun x M u t t' => (ω = fun _ => false) ∨ T1P ct m ρ ms x M u t t' n v ω ι)

theorem F1P_le {q : ℕ} (ct : Ctx) (m : ℕ) (ρ : (Fin q → Bool) → ℤ) (ℓ : ℝ) (N : ℕ)
    (ms : MSched ct.H N q) (l n : ℤ) (v : ℕ) (ω : Fin N → Bool) (ι : Fin q → Bool) :
    F1P ct m ρ ℓ N ms l n v ω ι ≤
      max (F1zP ct m ρ ℓ N ms l n v ω ι) (F1pP ct m ρ ℓ N ms l n v ω ι) := by
  by_cases hω : ω = fun _ => false
  · refine le_trans (le_of_eq ?_) (le_max_left _ _)
    unfold F1P F1zP smassP
    simp [hω]
  · refine le_trans (le_of_eq ?_) (le_max_right _ _)
    unfold F1P F1pP smassP
    simp [hω]

set_option maxHeartbeats 4000000 in
/-- **PROVED**: the four same-path tests at one scale from (B). -/
theorem easyP_ct (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) (hb : 2 ≤ ct.b)
    (hη' : ct.pr.η1 ≤ 1 / 1000) (hη : 0 < ct.pr.η1) (hχ : 0 < ct.pr.χ) (hχ1 : ct.pr.χ ≤ 1)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 1 / 100000) (hlexp : 1 ≤ ct.lexp ℓ) (hν : 100 ≤ ct.ν)
    (hd3 : 3 ≤ ct.P.natDegree) (hP0 : ct.P.leadingCoeff ≠ 0) (hm : 1 ≤ m)
    (hρ : Function.Injective ρ) (hY0 : (0 : ℝ) < ct.Y)
    (hTop : |(((ct.P.leadingCoeff * (m : ℤ) ^ ct.P.natDegree * (ct.P.natDegree : ℤ)) : ℤ) : ℝ)|
      ≤ (ct.Y : ℝ) ^ (0.001 : ℝ))
    (hDiff : ∀ ι : Fin q → Bool, ι ≠ lab0 q →
      |(((ct.P.leadingCoeff * (ct.P.natDegree : ℤ) * (ρ (lab0 q) - ρ ι) *
        (m : ℤ) ^ (ct.P.natDegree - 1) * ((ct.P.natDegree : ℤ) - 1)) : ℤ) : ℝ)|
        ≤ (ct.Y : ℝ) ^ (0.001 : ℝ))
    {N : ℕ} (ms : MSched ct.H N q) (hs : ct.SchedOK ms.s) (l n : ℤ) (hl1 : 1 ≤ |l|)
    (hl2 : |l| ≤ (ct.L ℓ : ℤ) ^ 100) (hn1 : 1 ≤ |n|) (hn2 : |n| ≤ (ct.L ℓ : ℤ) ^ 100)
    (v : ℕ) (hv : v ∈ ct.endpts ℓ) (ω : Fin N → Bool) (ι : Fin q → Bool) (E : ℝ) (hE0 : 0 ≤ E)
    (hbase : ∀ (f : ℤ[X]) (w : ℕ), 1 ≤ f.natDegree → f.natDegree ≤ ct.P.natDegree - 1 →
      (ct.b : ℝ) ^ w ≤ ((ct.b : ℝ) ^ ct.ν) ^ (0.9 : ℝ) →
      |(f.leadingCoeff : ℝ)| * (ct.Y : ℝ) ^ (0.007 : ℝ) ≤ (ct.b : ℝ) ^ w →
      bmassP ct m ρ (fun z => (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        H4.dist1 (((f.eval z : ℤ) : ℝ) / (ct.b : ℝ) ^ w)) ≤ E) :
    F1zP ct m ρ ℓ N ms l n v ω ι ≤ E ∧ F2P ct m ρ ℓ N ms l n v ω ι ≤ E ∧
      F3P ct m ρ ℓ N ms l n v ω ι ≤ E ∧ F5P ct m ρ ℓ N ms l n v ω ι ≤ E := by
  obtain ⟨hv0B, hBA, h3, h4⟩ := claim_eq9_num ct hb hη' hη hχ hχ1 ℓ hℓ hℓ' hlexp hν
  obtain ⟨hv0v, hvA⟩ := claim_eq9_mem_endpts ct ℓ (hv0B.trans hBA) v hv
  have hb0 : (0 : ℝ) < ct.b := by exact_mod_cast (by omega : 0 < ct.b)
  have hβ : (ct.b : ℝ) ≠ 0 := hb0.ne'
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl1
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn1
  have hYp : (0 : ℝ) ≤ (ct.Y : ℝ) ^ (0.008 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hY1 : (0 : ℝ) ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  set d := ct.P.natDegree with hd
  set A0 : ℤ := ct.P.leadingCoeff * (m : ℤ) ^ d * (d : ℤ) with hA0
  -- `b^A ≤ X^{0.9}`
  have hAw : (ct.b : ℝ) ^ ct.A ≤ ((ct.b : ℝ) ^ ct.ν) ^ (0.9 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    refine Real.rpow_le_rpow_of_exponent_le hb1 ?_
    have : (ct.A : ℝ) ≤ 0.9 * ct.ν := by
      unfold Ctx.A Aex; exact Nat.floor_le (by positivity)
    linarith
  -- applying (B)
  have AB : ∀ (Q : ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop) (f : ℤ[X])
      (w : ℕ) (k : ℝ), 1 ≤ f.natDegree → f.natDegree ≤ d - 1 → w ≤ ct.A →
      |(f.leadingCoeff : ℝ)| ≤ |k| * (ct.Y : ℝ) ^ (0.001 : ℝ) →
      |k| * (ct.Y : ℝ) ^ (0.008 : ℝ) ≤ (ct.b : ℝ) ^ w →
      (∀ x M u t t', (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        H4.dist1 (((f.eval ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) : ℤ) : ℝ) /
          (ct.b : ℝ) ^ w) → Q x M u t t') →
      smassP ct m ρ ms Q ≤ E := by
    intro Q f w k hf1 hf2 hw hL hk hQ
    refine (toBaseP ct m ρ ms hs Q _ hQ).trans (hbase f w hf1 hf2 ?_ ?_)
    · exact (pow_le_pow_right₀ hb1 hw).trans hAw
    · exact lead_num _ hY0 _ k _ hL hk
  -- the label polynomials
  have hTop' := fun ι => labG_top ct m ρ hm (by omega) hP0 ι
  have hgd : ∀ ι, (labG ct m ρ ι).natDegree = d - 1 := fun ι => (hTop' ι).2.1
  have hgl : ∀ ι, (labG ct m ρ ι).leadingCoeff = A0 := fun ι => (hTop' ι).2.2
  have hCg : ∀ (k : ℤ), k ≠ 0 → ∀ ι, (Polynomial.C k * labG ct m ρ ι).natDegree = d - 1 ∧
      |((Polynomial.C k * labG ct m ρ ι).leadingCoeff : ℝ)| ≤
        |(k : ℝ)| * (ct.Y : ℝ) ^ (0.001 : ℝ) := by
    intro k hk ι
    obtain ⟨e1, e2⟩ := C_mul_lead k hk (labG ct m ρ ι)
    refine ⟨e1.trans (hgd ι), ?_⟩
    rw [e2, hgl ι]; push_cast
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hTop (abs_nonneg _)
  -- single test bound
  have hsingle : ∀ k : ℤ, |k| ≤ (ct.L ℓ : ℤ) ^ 100 → ∀ w, ct.v0 ℓ ≤ w →
      2 * ((|k| : ℝ) * (ct.Y : ℝ) ^ (0.008 : ℝ)) ≤ (ct.b : ℝ) ^ w := fun k hk w hw =>
    (h4 k hk).trans (pow_le_pow_right₀ hb1 hw)
  -- the mixed-test numerics (as in `claim_eq9_easy_ct`)
  set w := max ct.B v with hw
  have e1 : (ct.b : ℝ) ^ w = (ct.b : ℝ) ^ ct.B * (ct.b : ℝ) ^ (w - ct.B) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_max_left _ _)]
  have e2 : (ct.b : ℝ) ^ w = (ct.b : ℝ) ^ v * (ct.b : ℝ) ^ (w - v) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_max_right _ _)]
  set k1 : ℤ := l * (ct.b : ℤ) ^ (w - ct.B) with hk1
  set k2 : ℤ := n * (ct.b : ℤ) ^ (w - v) with hk2
  have hid : ∀ a a' : ℝ, ((k1 : ℝ) * a + (k2 : ℝ) * a') / (ct.b : ℝ) ^ w =
      l * a / (ct.b : ℝ) ^ ct.B + n * a' / (ct.b : ℝ) ^ v := by
    intro a a'
    have t1 : (l : ℝ) * (ct.b : ℝ) ^ (w - ct.B) * a / (ct.b : ℝ) ^ w
        = l * a / (ct.b : ℝ) ^ ct.B := by rw [e1]; field_simp
    have t2 : (n : ℝ) * (ct.b : ℝ) ^ (w - v) * a' / (ct.b : ℝ) ^ w
        = n * a' / (ct.b : ℝ) ^ v := by rw [e2]; field_simp
    rw [hk1, hk2]; push_cast
    rw [← t1, ← t2]; ring
  have hp1 : (0 : ℝ) < (ct.b : ℝ) ^ (w - ct.B) := by positivity
  have hp2 : (0 : ℝ) < (ct.b : ℝ) ^ (w - v) := by positivity
  have hk1a : |(k1 : ℝ)| = |(l : ℝ)| * (ct.b : ℝ) ^ (w - ct.B) := by
    rw [hk1]; push_cast; rw [abs_mul, abs_of_pos hp1]
  have hk2a : |(k2 : ℝ)| = |(n : ℝ)| * (ct.b : ℝ) ^ (w - v) := by
    rw [hk2]; push_cast; rw [abs_mul, abs_of_pos hp2]
  have a1 : |(k1 : ℝ)| * (ct.Y : ℝ) ^ (0.008 : ℝ) ≤ (ct.b : ℝ) ^ w / 2 := by
    have hlB := hsingle l hl2 ct.B hv0B
    have : (|l| : ℝ) = |(l : ℝ)| := by push_cast; rfl
    rw [hk1a, e1]; rw [this] at hlB; nlinarith
  have a2 : |(k2 : ℝ)| * (ct.Y : ℝ) ^ (0.008 : ℝ) ≤ (ct.b : ℝ) ^ w / 2 := by
    have hnv := hsingle n hn2 v hv0v
    have : (|n| : ℝ) = |(n : ℝ)| := by push_cast; rfl
    rw [hk2a, e2]; rw [this] at hnv; nlinarith
  have hwA : w ≤ ct.A := max_le hBA hvA
  have hk1ne : k1 ≠ 0 := by
    rw [hk1]; exact mul_ne_zero hl0 (pow_ne_zero _ (by exact_mod_cast (by omega : ct.b ≠ 0)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- F1z: the first test on the path `0`
    by_cases hω : ω = fun _ => false
    · obtain ⟨hd1, hl⟩ := hCg n hn0 ι
      refine AB _ (Polynomial.C n * labG ct m ρ ι) v (n : ℝ) (by omega) (by omega) hvA hl ?_ ?_
      · have := hsingle n hn2 v hv0v
        have h' : (|n| : ℝ) = |(n : ℝ)| := by push_cast; rfl
        rw [h'] at this
        have : (0 : ℝ) ≤ |(n : ℝ)| * (ct.Y : ℝ) ^ (0.008 : ℝ) := by positivity
        linarith
      · intro x M u t t' h
        refine Or.inr ?_
        unfold T1P
        rw [hω, aP_zero]
        convert h using 2
        simp only [eval_mul, eval_C]; push_cast; ring
    · exact (smassP_true ct m ρ ms _ fun _ _ _ _ _ => Or.inl hω).le.trans hE0
  · -- F2
    have hsplit : (ct.b : ℝ) ^ ct.B = (ct.b : ℝ) ^ ct.v0 ℓ * (ct.b : ℝ) ^ (ct.B - ct.v0 ℓ) := by
      rw [← pow_add, Nat.add_sub_cancel' hv0B]
    obtain ⟨hd1, hl⟩ := hCg l hl0 (lab0 q)
    refine AB _ (Polynomial.C l * labG ct m ρ (lab0 q)) (ct.B - ct.v0 ℓ) (l : ℝ) (by omega)
      (by omega) (le_trans (Nat.sub_le _ _) hBA) hl ?_ ?_
    · have h := h3 l hl2
      have h' : (|l| : ℝ) = |(l : ℝ)| := by push_cast; rfl
      rw [hsplit, h'] at h
      have hp : (0 : ℝ) < (ct.b : ℝ) ^ ct.v0 ℓ := by positivity
      nlinarith
    · intro x M u t t' h
      unfold T2P
      rw [aP_zero]
      convert h using 2
      simp only [eval_mul, eval_C]; push_cast
      rw [hsplit]; field_simp
  · -- F3: the mixed test at `(0, lab0)`
    by_cases hc : (ω = fun _ => false) ∧ ι = lab0 q
    · obtain ⟨hω, hι⟩ := hc
      by_cases hz : (l : ℝ) / (ct.b : ℝ) ^ ct.B + n / (ct.b : ℝ) ^ v = 0
      · exact (smassP_true ct m ρ ms _ fun _ _ _ _ _ => Or.inr (Or.inl ⟨⟨hω, hι⟩, hz⟩)).le.trans
          hE0
      · have hk0 : k1 + k2 ≠ 0 := by
          intro h0
          apply hz
          have := hid 1 1
          have h0' : (k1 : ℝ) * 1 + (k2 : ℝ) * 1 = 0 := by
            have : ((k1 + k2 : ℤ) : ℝ) = 0 := by rw [h0]; simp
            push_cast at this; linarith
          rw [h0', zero_div] at this
          simp only [mul_one] at this
          linarith
        obtain ⟨hd1, hl⟩ := hCg (k1 + k2) hk0 (lab0 q)
        refine AB _ (Polynomial.C (k1 + k2) * labG ct m ρ (lab0 q)) w ((k1 + k2 : ℤ) : ℝ)
          (by omega) (by omega) hwA hl ?_ ?_
        · have : |((k1 + k2 : ℤ) : ℝ)| ≤ |(k1 : ℝ)| + |(k2 : ℝ)| := by
            push_cast; exact abs_add_le _ _
          nlinarith
        · intro x M u t t' h
          refine Or.inr (Or.inr ?_)
          rw [aP_zero, hω, aP_zero, hι, ← hid]
          convert h using 2
          simp only [eval_mul, eval_C]; push_cast; ring
    · exact (smassP_true ct m ρ ms _ fun _ _ _ _ _ => Or.inl hc).le.trans hE0
  · -- F5: the NEW mixed test at `(0, ι ≠ lab0)`
    by_cases hc : (ω = fun _ => false) ∧ ι ≠ lab0 q
    · obtain ⟨hω, hι⟩ := hc
      set g0 := labG ct m ρ (lab0 q) with hg0
      set gι := labG ct m ρ ι with hgι
      set f : ℤ[X] := Polynomial.C k1 * g0 + Polynomial.C k2 * gι with hf
      have hQ : ∀ x M u t t', (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
          H4.dist1 (((f.eval ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) : ℤ) : ℝ) /
            (ct.b : ℝ) ^ w) →
          (ω ≠ fun _ => false) ∨ ι = lab0 q ∨ T3P ct m ρ ms x M u t t' l n v ω ι := by
        intro x M u t t' h
        refine Or.inr (Or.inr (Or.inr ?_))
        rw [aP_zero, hω, aP_zero, ← hid]
        convert h using 2
        rw [hf]; simp only [eval_add, eval_mul, eval_C]; push_cast; ring
      by_cases hk0 : k1 + k2 = 0
      · -- the degenerate same-path case: degree `d - 2`
        have hk2e : k2 = -k1 := by omega
        have hfe : f = Polynomial.C k1 * (g0 - gι) := by
          rw [hf, hk2e, Polynomial.C_neg]; ring
        have hρι : ρ (lab0 q) ≠ ρ ι := fun h => hι (hρ h).symm
        obtain ⟨hdd, hld⟩ := labG_diff ct m ρ hm hd3 hP0 ι hρι
        obtain ⟨e1', e2'⟩ := C_mul_lead k1 hk1ne (g0 - gι)
        refine AB _ f w (k1 : ℝ) ?_ ?_ hwA ?_
          (by have : (0 : ℝ) < (ct.b : ℝ) ^ w := by positivity
              linarith) hQ
        · rw [hfe, e1', hdd]; omega
        · rw [hfe, e1', hdd]; omega
        · rw [hfe, e2', hld]; push_cast
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have := hDiff ι hι
          push_cast at this
          exact this
      · -- generic: degree `d - 1`, lead `(k₁ + k₂) A₀`
        have hc0 : f.coeff (d - 1) = (k1 + k2) * A0 := by
          rw [hf, coeff_add, coeff_C_mul, coeff_C_mul, (hTop' (lab0 q)).1, (hTop' ι).1, hA0]
          ring
        have hne : (k1 + k2) * A0 ≠ 0 := by
          refine mul_ne_zero hk0 ?_
          rw [← hgl ι]
          intro h0
          rw [leadingCoeff_eq_zero] at h0
          have := hgd ι
          rw [h0, natDegree_zero] at this
          omega
        obtain ⟨hfd, hfl⟩ := natDeg_lead_of f (d - 1) _ hc0 hne (fun j hj => by
          rw [hf, coeff_add, coeff_C_mul, coeff_C_mul, labG_high ct m ρ _ j (by omega),
            labG_high ct m ρ _ j (by omega)]; ring)
        refine AB _ f w ((k1 : ℝ) + k2) (by omega) (by omega) hwA ?_ ?_ hQ
        · rw [hfl]; push_cast
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hTop (abs_nonneg _)
        · have : |(k1 : ℝ) + k2| ≤ |(k1 : ℝ)| + |(k2 : ℝ)| := abs_add_le _ _
          nlinarith
    · refine (smassP_true ct m ρ ms _ fun _ _ _ _ _ => ?_).le.trans hE0
      by_cases hω : ω = fun _ => false
      · exact Or.inr (Or.inl (by by_contra h; exact hc ⟨hω, h⟩))
      · exact Or.inl hω

end MC

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.MC.F1P_le
#print axioms H4P.HL.UR.DC.IntMC.MC.easyP_ct
