import DigitSums.H4P.SpecHL

/-!
# HL2a_UrRescale — blueprint node U2 (the `U^r` rescaling identity, no wraparound)

Paper: `notes/duet/inputs-h4-paper/H4-reframed-v3-r10362.tex` (v3), proof of `thm:ur-uniform`,
lines 645–647:

> For any `M ≥ 4N` (indeed for every `M ≥ 2N - 1`), every supported additive `r`-cube
> `n + ω·h` (`ω ∈ {0,1}^r`) with all vertices in `I ⊂ [N, 2N)` has `h_j ∈ (-N, N)` and lifts
> without wraparound to `ℤ`, giving the exact identity
> `‖F‖_{U^r(ℤ/Mℤ)}^{2^r} = (4N/M)^{r+1} ‖F‖_{U^r(ℤ/(4N)ℤ)}^{2^r}`.

Normalisation: `SpecHL.gowersPow` (normalised expectation over `x ∈ ℤ/Mℤ`, `h ∈ (ℤ/Mℤ)^r`, real
part), `F` placed on `ℤ/Mℤ` by `x ↦ F(x.val)`, as in `SpecHL.ur_uniform`.

What is PROVED here (complete proofs):
* `gowersSum_eq_cubeSum`: for `F : ℕ → ℂ` vanishing off `[N, 2N)` and every `M ≥ 2N`
  (`NeZero M`), the unnormalised Gowers sum over `ℤ/Mℤ` equals the sum over integer cubes
  `x ∈ [N, 2N)`, `h ∈ (-N, N)^r` of `∏_ω 𝒞^{|ω|} F(x + ω·h)` — a quantity independent of `M`.
  The proof is the paper's lift (`lift_vertex`): by induction on `|ω|`, each vertex value
  `v(S ∪ {j}) = v(S) + v({j}) - v(∅)` lies in `[1, 3N-2]` and is `≡` the residue in `[N, 2N)`,
  so it equals it (the difference is `< 2N - 1 ≤ M`). The claim "`h_j ∈ (-N, N)`" is the
  membership of the lifted cube in the box of `cubeSum`.
* `gowersPow_rescale`: `‖F‖_{U^r(ℤ/Mℤ)}^{2^r} = (4N/M)^{r+1} ‖F‖_{U^r(ℤ/4Nℤ)}^{2^r}` for every
  `N ≥ 1` and every `M ≥ 2N` (so for every `M ≥ 4N`, the paper's range: statement as in the
  paper).
* `gowersPow_rescale_Fur`: the same for `F = Fur f₀ b P γ R a a'` of `SpecHL.ur_uniform`
  (`N ≤ a`, `a' ≤ 2N`), in exactly the form used there.

Paper finding (PROVED, `rescale_fails_at_two_N_sub_one`): the parenthetical "indeed for every
`M ≥ 2N - 1`" (line 645) is off by one. At `M = 2N - 1` the point `2N - 1 ∈ [N, 2N)` is
`≡ 0`, so `F` is not faithfully placed on `ℤ/Mℤ`; for `N = 1`, `M = 1`, `F = 1_{\{1\}}` the left
side is `0` and the right side is `1`. The correct range is `M ≥ 2N`. The main claim (`M ≥ 4N`)
is unaffected.
-/

open Finset

namespace H4P.HL2a

open H4P.SpecHL

/-- The unnormalised Gowers sum `∑_{x ∈ ℤ/Mℤ} ∑_{h ∈ (ℤ/Mℤ)^r} ∏_ω 𝒞^{|ω|} F(x + ω·h)`. -/
noncomputable def gowersSum (r M : ℕ) [NeZero M] (F : ZMod M → ℂ) : ℂ :=
  ∑ x : ZMod M, ∑ h : Fin r → ZMod M,
    ∏ ω : Fin r → Bool, conjPow (cubeWeight ω) (F (x + dotZ ω h))

theorem gowersPow_eq (r M : ℕ) [NeZero M] (F : ZMod M → ℂ) :
    gowersPow r M F = (((M : ℂ) ^ (r + 1))⁻¹ * gowersSum r M F).re := rfl

/-- `ω · h` over `ℤ`. -/
def dotI {r : ℕ} (ω : Fin r → Bool) (h : Fin r → ℤ) : ℤ := ∑ i, if ω i then h i else 0

/-- `F` on `ℤ` (zero on negative integers). -/
def Fz (F : ℕ → ℂ) (n : ℤ) : ℂ := if 0 ≤ n then F n.toNat else 0

/-- The integer cube sum over `x ∈ [N, 2N)`, `h ∈ (-N, N)^r`. -/
noncomputable def cubeSum (r N : ℕ) (F : ℕ → ℂ) : ℂ :=
  ∑ x ∈ Ico (N : ℤ) (2 * N), ∑ h ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(N : ℤ)) N),
    ∏ ω : Fin r → Bool, conjPow (cubeWeight ω) (Fz F (x + dotI ω h))

theorem conjPow_ne_zero {k : ℕ} {z : ℂ} (h : conjPow k z ≠ 0) : z ≠ 0 := by
  unfold conjPow at h
  split_ifs at h
  · exact h
  · intro hz; apply h; rw [hz, map_zero]

/-- The indicator vector of a set `S ⊆ Fin r`. -/
def indic {r : ℕ} (S : Finset (Fin r)) : Fin r → Bool := fun i => decide (i ∈ S)

theorem dotZ_indic {r M : ℕ} (S : Finset (Fin r)) (h : Fin r → ZMod M) :
    dotZ (indic S) h = ∑ i ∈ S, h i := by
  unfold dotZ indic
  simp only [decide_eq_true_eq]
  rw [sum_ite_mem, univ_inter]

theorem dotI_indic {r : ℕ} (S : Finset (Fin r)) (h : Fin r → ℤ) :
    dotI (indic S) h = ∑ i ∈ S, h i := by
  unfold dotI indic
  simp only [decide_eq_true_eq]
  rw [sum_ite_mem, univ_inter]

theorem indic_filter {r : ℕ} (ω : Fin r → Bool) : indic (univ.filter (fun i => ω i = true)) = ω := by
  funext i; simp [indic]

theorem dotZ_zero {r M : ℕ} (h : Fin r → ZMod M) : dotZ (fun _ => false) h = 0 := by
  simp [dotZ]

theorem dotI_zero {r : ℕ} (h : Fin r → ℤ) : dotI (fun _ => false) h = 0 := by
  simp [dotI]

/-- Two integers with the same residue mod `M` and distance `< M` are equal. -/
theorem int_eq_of_cast_eq {M : ℕ} {u v : ℤ} (hc : (u : ZMod M) = (v : ZMod M))
    (hd : |v - u| < M) : u = v := by
  have h1 : (M : ℤ) ∣ v - u := (ZMod.intCast_eq_intCast_iff_dvd_sub u v M).1 hc
  have := Int.eq_zero_of_abs_lt_dvd h1 hd
  omega

/-- `val` of the cast of an integer in `[0, M)`. -/
theorem val_intCast_of_lt {M : ℕ} [NeZero M] {z : ℤ} (h0 : 0 ≤ z) (hM : z < M) :
    (((z : ZMod M)).val : ℤ) = z := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- **The lift (v3 line 645).** If every vertex of the cube `(x, h)` in `ℤ/Mℤ` has residue in
`[N, 2N)` and `M ≥ 2N`, then with `x̃ = x.val`, `h̃_i = (x + h_i).val - x.val`, every vertex
`x̃ + ω·h̃` equals the residue `(x + ω·h).val` (no wraparound). -/
theorem lift_vertex {r M N : ℕ} [NeZero M] (hM : 2 * N ≤ M) (x : ZMod M)
    (h : Fin r → ZMod M) (hsup : ∀ ω : Fin r → Bool, N ≤ (x + dotZ ω h).val ∧
      (x + dotZ ω h).val < 2 * N) (ω : Fin r → Bool) :
    (x.val : ℤ) + dotI ω (fun i => ((x + h i).val : ℤ) - x.val) = ((x + dotZ ω h).val : ℤ) := by
  have key : ∀ S : Finset (Fin r), (x.val : ℤ) + ∑ i ∈ S, (((x + h i).val : ℤ) - x.val) =
      ((x + ∑ i ∈ S, h i).val : ℤ) := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | insert j S hj ih =>
      rw [sum_insert hj, sum_insert hj]
      have hS := hsup (indic S)
      have hJ := hsup (indic {j})
      have h0 := hsup (fun _ => false)
      have hT := hsup (indic (insert j S))
      rw [dotZ_indic] at hS hJ hT
      rw [dotZ_zero, add_zero] at h0
      rw [sum_singleton] at hJ
      rw [sum_insert hj] at hT
      have e1 : (x.val : ℤ) + ((((x + h j).val : ℤ) - x.val) + ∑ i ∈ S, (((x + h i).val : ℤ) - x.val))
          = ((x + ∑ i ∈ S, h i).val : ℤ) + ((x + h j).val : ℤ) - x.val := by
        rw [← ih]; ring
      rw [e1]
      refine int_eq_of_cast_eq (M := M) ?_ ?_
      · simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
        ring
      · rw [abs_lt]; constructor <;> omega
  have := key (univ.filter (fun i => ω i = true))
  rw [← dotI_indic, ← dotZ_indic, indic_filter] at this
  exact this

/-- **U2, unnormalised form.** For `F` vanishing off `[N, 2N)` and `M ≥ 2N`, the Gowers sum
over `ℤ/Mℤ` equals the integer cube sum (independent of `M`). -/
theorem gowersSum_eq_cubeSum (r N M : ℕ) [NeZero M] (hM : 2 * N ≤ M) (F : ℕ → ℂ)
    (hF : ∀ n, F n ≠ 0 → N ≤ n ∧ n < 2 * N) :
    gowersSum r M (fun x => F x.val) = cubeSum r N F := by
  unfold gowersSum cubeSum
  rw [← Finset.sum_product', ← Finset.sum_product']
  -- support facts
  have supp_of : ∀ p : ZMod M × (Fin r → ZMod M),
      (∏ ω : Fin r → Bool, conjPow (cubeWeight ω) (F (p.1 + dotZ ω p.2).val)) ≠ 0 →
      ∀ ω : Fin r → Bool, N ≤ (p.1 + dotZ ω p.2).val ∧ (p.1 + dotZ ω p.2).val < 2 * N := by
    intro p hp ω
    exact hF _ (conjPow_ne_zero (prod_ne_zero_iff.1 hp ω (mem_univ _)))
  refine sum_bij_ne_zero (fun p _ _ => ((p.1.val : ℤ), fun i => ((p.1 + p.2 i).val : ℤ) - p.1.val))
    ?_ ?_ ?_ ?_
  · -- membership
    intro p _ hp
    have hs := supp_of p hp
    have h0 := hs (fun _ => false)
    rw [dotZ_zero, add_zero] at h0
    refine mem_product.2 ⟨?_, ?_⟩
    · dsimp only
      exact mem_Ico.2 ⟨by exact_mod_cast h0.1, by omega⟩
    · dsimp only
      refine Fintype.mem_piFinset.2 fun i => mem_Ioo.2 ?_
      have hi := hs (indic {i})
      rw [dotZ_indic, sum_singleton] at hi
      constructor <;> omega
  · -- injectivity
    intro p _ _ q _ _ hpq
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨h1, h2⟩ := hpq
    have hx : p.1 = q.1 := ZMod.val_injective M (by exact_mod_cast h1)
    refine Prod.ext hx (funext fun i => ?_)
    have := congrFun h2 i
    rw [h1] at this
    have h3 : (p.1 + p.2 i).val = (q.1 + q.2 i).val := by omega
    have := ZMod.val_injective M h3
    rw [hx] at this
    exact add_left_cancel this
  · -- surjectivity
    rintro ⟨xt, ht⟩ hmem hne
    obtain ⟨hx, hh⟩ := mem_product.1 hmem
    have hx' := mem_Ico.1 hx
    have hsup : ∀ ω : Fin r → Bool, 0 ≤ xt + dotI ω ht ∧ N ≤ (xt + dotI ω ht).toNat ∧
        (xt + dotI ω ht).toNat < 2 * N := by
      intro ω
      have h1 := prod_ne_zero_iff.1 hne ω (mem_univ _)
      have h2 := conjPow_ne_zero h1
      unfold Fz at h2
      split_ifs at h2 with hnn
      · exact ⟨hnn, hF _ h2⟩
      · exact absurd rfl h2
    have hv : ∀ ω : Fin r → Bool, N ≤ xt + dotI ω ht ∧ xt + dotI ω ht < 2 * N := by
      intro ω
      obtain ⟨h0, h1, h2⟩ := hsup ω
      constructor <;> omega
    refine ⟨((xt : ZMod M), fun i => ((ht i : ℤ) : ZMod M)), mem_product.2 ⟨mem_univ _, mem_univ _⟩,
      ?_, ?_⟩
    · -- the preimage has a nonzero summand: shown after computing the image
      have hval : ∀ ω : Fin r → Bool,
          (((xt : ZMod M) + dotZ ω (fun i => ((ht i : ℤ) : ZMod M))).val : ℤ) = xt + dotI ω ht := by
        intro ω
        have : ((xt : ZMod M) + dotZ ω (fun i => ((ht i : ℤ) : ZMod M))) =
            ((xt + dotI ω ht : ℤ) : ZMod M) := by
          unfold dotZ dotI
          rw [Int.cast_add, Int.cast_sum]
          congr 1; refine sum_congr rfl fun i _ => ?_; split_ifs <;> simp
        rw [this]
        exact val_intCast_of_lt (by have := (hv ω).1; omega) (by have := (hv ω).2; omega)
      intro hz
      apply hne
      rw [← hz]
      dsimp only
      refine prod_congr rfl fun ω _ => ?_
      congr 1
      unfold Fz
      rw [if_pos (hsup ω).1]
      congr 1
      have := hval ω
      omega
    · -- the image is `(xt, ht)`
      have hx0 : (((xt : ZMod M)).val : ℤ) = xt :=
        val_intCast_of_lt (by omega) (by omega)
      refine Prod.ext hx0 (funext fun i => ?_)
      have hi := hv (indic {i})
      rw [dotI_indic, sum_singleton] at hi
      have : (((xt : ZMod M) + ((ht i : ℤ) : ZMod M)).val : ℤ) = xt + ht i := by
        rw [← Int.cast_add]; exact val_intCast_of_lt (by omega) (by omega)
      dsimp only
      rw [this, hx0]; ring
  · -- equality of the summands
    intro p _ hp
    have hs := supp_of p hp
    refine prod_congr rfl fun ω _ => ?_
    congr 1
    have hl := lift_vertex hM p.1 p.2 hs ω
    unfold Fz
    rw [hl, if_pos (by positivity), Int.toNat_natCast]

/-- **U2 (v3 line 647).** For `F : ℕ → ℂ` vanishing off `[N, 2N)` (`N ≥ 1`) and every
`M ≥ 2N` (in particular every `M ≥ 4N`):
`‖F‖_{U^r(ℤ/Mℤ)}^{2^r} = (4N/M)^{r+1} ‖F‖_{U^r(ℤ/4Nℤ)}^{2^r}`. -/
theorem gowersPow_rescale (r N M : ℕ) (hN : 1 ≤ N) [NeZero M] (hM : 2 * N ≤ M)
    (F : ℕ → ℂ) (hF : ∀ n, F n ≠ 0 → N ≤ n ∧ n < 2 * N) :
    haveI : NeZero (4 * N) := ⟨by omega⟩
    gowersPow r M (fun x => F x.val) =
      ((4 * N : ℝ) / M) ^ (r + 1) * gowersPow r (4 * N) (fun x => F x.val) := by
  haveI : NeZero (4 * N) := ⟨by omega⟩
  rw [gowersPow_eq, gowersPow_eq, gowersSum_eq_cubeSum r N M hM F hF,
    gowersSum_eq_cubeSum r N (4 * N) (by omega) F hF]
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
  have h4 : ((4 * N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 4 * N ≠ 0 by omega)
  have : ((M : ℂ) ^ (r + 1))⁻¹ * cubeSum r N F =
      ((((4 * N : ℝ) / M) ^ (r + 1) : ℝ) : ℂ) *
        ((((4 * N : ℕ) : ℂ) ^ (r + 1))⁻¹ * cubeSum r N F) := by
    have h4' : (4 * (N : ℂ)) ≠ 0 := by
      have : ((4 * N : ℕ) : ℂ) = 4 * (N : ℂ) := by push_cast; ring
      rw [← this]; exact h4
    push_cast
    rw [div_pow]
    field_simp
  rw [this, Complex.re_ofReal_mul]

/-- **U2 for the function of `thm:ur-uniform`.** For `N ≥ 1`, `N ≤ a`, `a' ≤ 2N` and every
`M ≥ 2N` (in particular every `M ≥ 4N`), with `F = f₀(n) e(γ s_b(P(n)) + R(n)) 1_{[a,a')}(n)`:
`‖F‖_{U^r(ℤ/Mℤ)}^{2^r} = (4N/M)^{r+1} ‖F‖_{U^r(ℤ/4Nℤ)}^{2^r}`. -/
theorem gowersPow_rescale_Fur (r N M : ℕ) (hN : 1 ≤ N) [NeZero M] (hM : 2 * N ≤ M)
    (f₀ : ℕ → ℝ) (b : ℕ) (P : Polynomial ℤ) (γ : ℝ) (R : Polynomial ℝ) (a a' : ℕ)
    (ha : N ≤ a) (ha' : a' ≤ 2 * N) :
    haveI : NeZero (4 * N) := ⟨by omega⟩
    gowersPow r M (fun x => Fur f₀ b P γ R a a' x.val) =
      ((4 * N : ℝ) / M) ^ (r + 1) * gowersPow r (4 * N) (fun x => Fur f₀ b P γ R a a' x.val) := by
  refine gowersPow_rescale r N M hN hM _ fun n hn => ?_
  unfold Fur at hn
  split_ifs at hn with hI
  · have := mem_Ico.1 hI; omega
  · exact absurd rfl hn

/-! ### The parenthetical range `M ≥ 2N - 1` (v3 line 645) is off by one -/

/-- The point mass at `1`. -/
def pt1 : ℕ → ℂ := fun n => if n = 1 then 1 else 0

/-- **Counterexample (finding U2-F).** `N = 1`, `M = 2N - 1 = 1`, `F = 1_{\{1\}}` (supported in
`[N, 2N) = \{1\}`): `‖F‖_{U^r(ℤ/1ℤ)}^{2^r} = 0`, while
`(4N/M)^{r+1} ‖F‖_{U^r(ℤ/4ℤ)}^{2^r} = 4^{r+1} · 4^{-(r+1)} = 1`. So the identity of v3 line 647
fails at `M = 2N - 1`; it holds for every `M ≥ 2N` (`gowersPow_rescale`). The reason: the point
`2N - 1 ∈ [N, 2N)` is `≡ 0 (mod 2N - 1)`, so `F` is not faithfully placed on `ℤ/(2N-1)ℤ`. -/
theorem rescale_fails_at_two_N_sub_one (r : ℕ) :
    gowersPow r 1 (fun x => pt1 x.val) = 0 ∧
      ((4 * 1 : ℝ) / 1) ^ (r + 1) * gowersPow r 4 (fun x => pt1 x.val) = 1 := by
  constructor
  · rw [gowersPow_eq]
    have : gowersSum r 1 (fun x => pt1 x.val) = 0 := by
      unfold gowersSum
      refine sum_eq_zero fun x _ => sum_eq_zero fun h _ => ?_
      refine prod_eq_zero (i := fun _ => false) (mem_univ _) ?_
      have hv : (x + dotZ (fun _ => false) h).val = 0 := by
        have := ZMod.val_lt (x + dotZ (fun _ => false) h); omega
      dsimp only
      rw [hv]; simp [pt1, conjPow]
    rw [this]; simp
  · have hcs : gowersSum r 4 (fun x => pt1 x.val) = 1 := by
      rw [gowersSum_eq_cubeSum r 1 4 (by norm_num) pt1 (fun n hn => by
        unfold pt1 at hn; split_ifs at hn with h1
        · omega
        · exact absurd rfl hn)]
      unfold cubeSum
      have hI : Ico ((1 : ℕ) : ℤ) (2 * ((1 : ℕ) : ℤ)) = {1} := by ext z; simp; omega
      have hJ : Ioo (-((1 : ℕ) : ℤ)) (1 : ℕ) = {0} := by ext z; simp; omega
      rw [hI, hJ, sum_singleton]
      have hP : Fintype.piFinset (fun _ : Fin r => ({0} : Finset ℤ)) = {fun _ => 0} := by
        ext g; simp [Fintype.mem_piFinset, funext_iff]
      rw [hP, sum_singleton]
      refine prod_eq_one fun ω _ => ?_
      have : dotI ω (fun _ : Fin r => (0 : ℤ)) = 0 := by simp [dotI]
      rw [this, add_zero]
      simp [Fz, pt1, conjPow]
    rw [gowersPow_eq, hcs]
    have : (((4 : ℕ) : ℂ) ^ (r + 1))⁻¹ * 1 = ((((4 : ℝ) ^ (r + 1))⁻¹ : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.ofReal_re]
    have h4 : (4 : ℝ) ^ (r + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp

end H4P.HL2a

#print axioms H4P.HL2a.lift_vertex
#print axioms H4P.HL2a.gowersSum_eq_cubeSum
#print axioms H4P.HL2a.gowersPow_rescale
#print axioms H4P.HL2a.gowersPow_rescale_Fur
#print axioms H4P.HL2a.rescale_fails_at_two_N_sub_one
