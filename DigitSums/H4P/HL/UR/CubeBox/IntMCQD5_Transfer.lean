import DigitSums.H4P.HL.UR.CubeBox.IntMCQD4_CubeZero

/-!
# App. G, d = 2 (MCQD5): the law-to-grid transfer for the shift parameter `MCQ.phiQ` (node 2)

`TermAvgQ` averages `termCfg(MCQ.phiQ)` under the sampling law `MCQ.lawWQ`, while
`TerminalCfgQ` bounds the grid average `cfgCarry`. At `d = 2` the transfer is exact up to a
constant, with no discrepancy estimate:

* `phiQ` depends only on `(x, M, u)` (path `0` has no draws);
* the law of `(x, M)` is uniform (no active slot at `d = 2`, `eq5quad_active_empty`), the draw
  laws have mass `≤ 1`, and `u` is uniform;
* `phiQ = L · frac(n / D)`, `D = Q U = b^{A+B}`, `n = a x + c` with `a = 2 a₂ m ≥ 1`
  (`P' (m z + ρ₀) = 2a₂(m z + ρ₀) + a₁`), so if `L ∣ D` (i.e. `lexp ℓ ≤ A + B`) then
  `phiQ = ((a x + c) mod D) / G` lies on the grid `{j / G : j < G L}` of `cfgCarry`,
  `G = D / L`; and since `D ∣ X`, the map `x ↦ a x + c` on `[X, 2X)` hits each residue mod `D`
  at most `2 a X / D + 1` times.

Main results (no `sorry`):
* `d5_sum_range_mod` : `Σ_{n < D K} f (n % D) = K Σ_{r < D} f r`;
* `d5_sum_Ico_affine_le` : `Σ_{X ≤ x < 2X} f ((a x + c₀) % D) ≤ (2 a T + 1) Σ_{r < D} f r`
  (`X = T D`, `f ≥ 0`, `c₀ < D`);
* `d5_derivative_eval_deg2` : `P'(y) = 2 P₂ y + P₁` for `natDegree P ≤ 2`;
* **`d5_lawPhi_le_grid`** (node 2, PROVED): for every `g ≥ 0`,
  `Σ lawWQ · g(phiQ) ≤ 3 a · (G L)⁻¹ Σ_{j < G L} g(j / G)`, `a = 2 P₂ m`.
  Numerical falsification: `d1220-scripts/mcqd5_transfer_check.py` (no counterexample in 3000
  trials; the sharp constant is `gcd(a, D)`).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCQD2

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCQ
open H4.Int H4.IntQ
open scoped Classical

/-- **PROVED**: a `D`-periodic sum over `D K` consecutive naturals from `0`. -/
theorem d5_sum_range_mod (f : ℕ → ℝ) (D K : ℕ) :
    ∑ n ∈ Finset.range (D * K), f (n % D) = (K : ℝ) * ∑ r ∈ Finset.range D, f r := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have : ∑ x ∈ Finset.range D, f ((D * K + x) % D) = ∑ r ∈ Finset.range D, f r := by
      refine Finset.sum_congr rfl fun x hx => ?_
      congr 1
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.1 hx)]
    rw [this]
    push_cast
    ring

/-- **PROVED**: an affine progression with slope `a ≥ 1` over `[X, 2X)`, `X = T D`, read mod `D`,
hits each residue at most `2 a T + 1` times (as a weighted sum, `f ≥ 0`). -/
theorem d5_sum_Ico_affine_le (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r) (D T a c₀ : ℕ)
    (ha : 1 ≤ a) (hc : c₀ < D) :
    ∑ x ∈ Finset.Ico (T * D) (2 * (T * D)), f ((a * x + c₀) % D)
      ≤ ((2 * a * T + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.range D, f r := by
  have hinj : Set.InjOn (fun x : ℕ => a * x + c₀) (Finset.Ico (T * D) (2 * (T * D)) : Set ℕ) := by
    intro x _ y _ hxy
    have h : a * x = a * y := by simpa using hxy
    exact Nat.eq_of_mul_eq_mul_left (by omega) h
  rw [← Finset.sum_image (f := fun n => f (n % D)) hinj]
  have hsub : (Finset.Ico (T * D) (2 * (T * D))).image (fun x : ℕ => a * x + c₀) ⊆
      Finset.range (D * (2 * a * T + 1)) := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hn
    have hx2 := (Finset.mem_Ico.1 hx).2
    rw [Finset.mem_range]
    have : a * x < a * (2 * (T * D)) := Nat.mul_lt_mul_of_pos_left hx2 (by omega)
    have e : D * (2 * a * T + 1) = a * (2 * (T * D)) + D := by ring
    omega
  calc ∑ n ∈ (Finset.Ico (T * D) (2 * (T * D))).image (fun x : ℕ => a * x + c₀), f (n % D)
      ≤ ∑ n ∈ Finset.range (D * (2 * a * T + 1)), f (n % D) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hf _
    _ = _ := d5_sum_range_mod f D _

/-- **PROVED**: the derivative of a polynomial of degree `≤ 2`. -/
theorem d5_derivative_eval_deg2 (P : ℤ[X]) (hP : P.natDegree ≤ 2) (y : ℤ) :
    (derivative P).eval y = 2 * P.coeff 2 * y + P.coeff 1 := by
  have h1 : (derivative P).natDegree < 2 := by
    have := natDegree_derivative_le P
    omega
  rw [eval_eq_sum_range' h1]
  simp [Finset.sum_range_succ, coeff_derivative]
  ring

/-- **PROVED**: `A + B ≤ ν` at `d = 2` (`A = ⌊.9ν⌋`, `B = ⌊.03ν⌋`). -/
theorem d5_AB_le (ν : ℕ) : Aex ν + BexQ ν ≤ ν := by
  unfold Aex BexQ
  have h1 : ((⌊(0.9 : ℝ) * ν⌋₊ : ℕ) : ℝ) ≤ 0.9 * ν := Nat.floor_le (by positivity)
  have h2 : ((⌊(0.03 : ℝ) * ν⌋₊ : ℕ) : ℝ) ≤ 0.03 * ν := Nat.floor_le (by positivity)
  have h3 : ((⌊(0.9 : ℝ) * ν⌋₊ + ⌊(0.03 : ℝ) * ν⌋₊ : ℕ) : ℝ) ≤ ν := by
    push_cast
    have : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
    linarith
  exact_mod_cast h3


/-- **PROVED** (copy of the draw-mass step of `MCQ.lawMassQ_le`): for fixed `(x, M, u)` the two
draws per step have total mass `≤ 1`. -/
theorem d5_draw_le_one (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) {N : ℕ}
    (ms : MSched ct.H N q) (hs : ct.SchedOK ms.s) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) :
    ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, ∏ i,
      ((MC.labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
          (ct.cornerPos ms.s x M u t t' i) (t i) *
        (MC.labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
          (ct.cornerPos ms.s x M u t t' i) (t' i)) ≤ 1 := by
  have hdw0 : ∀ (ι : Fin q → Bool) (hb : Fin ct.H) (M p : ℕ) (c : ℤ) (t : ℕ),
      0 ≤ (MC.labCtx ct m ρ ι).dwt hb M p c t := fun ι hb M p c t =>
    Finset.prod_nonneg fun _ _ => le_max_left _ _
  have hdl1 : ∀ (ι : Fin q → Bool) (hb : Fin ct.H) (M p : ℕ) (c : ℤ),
      ∑ t ∈ Finset.range (ct.G hb), (MC.labCtx ct m ρ ι).dlaw hb M p c t ≤ 1 := by
    intro ι hb M p c
    unfold Ctx.dlaw
    rw [← Finset.sum_div]
    exact div_le_one_of_le₀ le_rfl (Finset.sum_nonneg fun _ _ => hdw0 _ _ _ _ _ _)
  refine H4.Int.claim_law_mass_abs (fun i => Finset.range (ct.G (ms.s.band i)))
    (fun i => (ms.s.band i : ℕ))
    (fun i t t' => (MC.labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
        (ct.cornerPos ms.s x M u t t' i) (t i) *
      (MC.labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
        (ct.cornerPos ms.s x M u t t' i) (t' i))
    (fun i t t' => mul_nonneg (Ctx.dlaw_nonneg _ _ _ _ _ _) (Ctx.dlaw_nonneg _ _ _ _ _ _)) ?_ ?_
  · intro i t t' t2 t2' h
    have hc : ct.cornerPos ms.s x M u t t' i = ct.cornerPos ms.s x M u t2 t2' i := by
      unfold Ctx.cornerPos
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : ms.s.corner i j = true
      · have hlt := (hs i).2.2.2.2 j hj
        have := h j (Or.inl (by exact_mod_cast hlt))
        simp [hj, this.1, this.2]
      · simp [hj]
    rw [hc, (h i (Or.inr rfl)).1, (h i (Or.inr rfl)).2]
  · intro i t t'
    have hc : ∀ a b, ct.cornerPos ms.s x M u (Function.update t i a) (Function.update t' i b) i
        = ct.cornerPos ms.s x M u t t' i := by
      intro a b
      unfold Ctx.cornerPos
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst hji
        have : ms.s.corner j j = false := by
          by_contra hh
          have := (hs j).2.2.2.2 j (by simpa using hh)
          exact lt_irrefl _ this
        simp [this]
      · simp [Function.update_of_ne hji]
    simp only [hc, Function.update_self]
    rw [← Finset.sum_mul_sum]
    exact mul_le_one₀ (hdl1 _ _ _ _ _) (Finset.sum_nonneg fun _ _ => Ctx.dlaw_nonneg _ _ _ _ _ _)
      (hdl1 _ _ _ _ _)

/-- **PROVED**: the shift parameter does not depend on the draws (path `0`). -/
theorem d5_phiQ_indep (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) {N : ℕ}
    (ms : MSched ct.H N q) (ℓ : ℝ) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) :
    MCQ.phiQ ct m ρ ms ℓ x M u t t' = MCQ.phiQ ct m ρ ms ℓ x M u (fun _ => 0) (fun _ => 0) := by
  unfold MCQ.phiQ Ctx.zc
  simp

/-- **PROVED**: for `L ∣ Q U`, the shift parameter is `((a x + c₀) mod D) / G` with
`a = 2 P₂ m`, `D = Q U = G L`, some `c₀ < D` depending on `(M, u)` only. -/
theorem d5_phiQ_grid (ct : Ctx) (hd : ct.P.natDegree = 2) (hb : 2 ≤ ct.b) {q : ℕ} (m : ℕ)
    (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (ms : MSched ct.H N q) (ℓ : ℝ)
    (hL : ct.lexp ℓ ≤ ct.A + C2.B ct) (hc2 : 0 ≤ ct.P.coeff 2) (M : ℕ) (u : Fin ct.H → ℕ) :
    ∃ c₀ : ℕ, c₀ < ct.b ^ (ct.A + C2.B ct) ∧ ∀ (x : ℕ) (t t' : Fin N → ℕ),
      MCQ.phiQ ct m ρ ms ℓ x M u t t' =
        ((((2 * (ct.P.coeff 2).toNat * m) * x + c₀) % ct.b ^ (ct.A + C2.B ct) : ℕ) : ℝ) /
          ((ct.b ^ (ct.A + C2.B ct - ct.lexp ℓ) : ℕ) : ℝ) := by
  set D : ℕ := ct.b ^ (ct.A + C2.B ct) with hD
  set G : ℕ := ct.b ^ (ct.A + C2.B ct - ct.lexp ℓ) with hG
  have hDpos : 0 < D := pow_pos (by omega) _
  have hGpos : 0 < G := pow_pos (by omega) _
  have hLpos : 0 < ct.L ℓ := pow_pos (by omega) _
  have hDGL : D = G * ct.L ℓ := by
    rw [hD, hG, show ct.L ℓ = ct.b ^ ct.lexp ℓ from rfl, ← pow_add]
    congr 1; omega
  set S : ℤ := ∑ h : Fin ct.H, ct.q h M * (u h : ℤ) with hS
  set a : ℕ := 2 * (ct.P.coeff 2).toNat * m with ha
  have haz : (a : ℤ) = 2 * ct.P.coeff 2 * m := by
    rw [ha]; push_cast; rw [Int.toNat_of_nonneg hc2]
  set c : ℤ := 2 * ct.P.coeff 2 * ((m : ℤ) * S + ρ (lab0 q)) + ct.P.coeff 1 with hc
  refine ⟨(c % (D : ℤ)).toNat, ?_, fun x t t' => ?_⟩
  · have h1 := Int.emod_lt_of_pos c (by exact_mod_cast hDpos : (0 : ℤ) < D)
    have h0 := Int.emod_nonneg c (by exact_mod_cast hDpos.ne' : (D : ℤ) ≠ 0)
    omega
  have hz : ct.zc ms.s (x : ℤ) M u t t' (fun _ => false) = (x : ℤ) + S := by
    unfold Ctx.zc; simp [hS]
  have hn : (derivative ct.P).eval ((m : ℤ) * ct.zc ms.s (x : ℤ) M u t t' (fun _ => false)
      + ρ (lab0 q)) = (a : ℤ) * x + c := by
    rw [hz, d5_derivative_eval_deg2 ct.P hd.le, haz, hc]; ring
  have hden : (ct.Q : ℝ) * (ct.b : ℝ) ^ C2.B ct = ((D : ℕ) : ℝ) := by
    rw [hD, show ct.Q = ct.b ^ ct.A from rfl]; push_cast; rw [pow_add]
  have hmod : ((a : ℤ) * x + c) % (D : ℤ) = (((a * x + (c % (D : ℤ)).toNat) % D : ℕ) : ℤ) := by
    have h0 := Int.emod_nonneg c (by exact_mod_cast hDpos.ne' : (D : ℤ) ≠ 0)
    rw [Int.natCast_mod]
    push_cast
    rw [Int.toNat_of_nonneg h0, Int.add_emod_emod]
  unfold MCQ.phiQ
  rw [hn, hden, Int.fract_div_intCast_eq_div_intCast_mod, hmod]
  have hLr : ((ct.L ℓ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hLpos.ne'
  have hGr : ((G : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hGpos.ne'
  have hDr : ((D : ℕ) : ℝ) = ((G : ℕ) : ℝ) * ((ct.L ℓ : ℕ) : ℝ) := by
    rw [hDGL]; push_cast; ring
  rw [Int.cast_natCast, hDr]
  field_simp

set_option maxHeartbeats 1000000 in
/-- **Node 2 (PROVED): law-to-grid transfer for the shift parameter.** At `d = 2`, with the
uniform `(x, M)`-law (`hjw`, from `eq5quad_active_empty`) and `L ∣ Q U`, the sampling-law
average of any `g ≥ 0` at `MCQ.phiQ` is at most `3 a` times its average on the grid
`{j / G : j < G L}` of `cfgCarry` (`G = Q U / L`, `a = 2 P₂ m`). -/
theorem d5_lawPhi_le_grid (ct : Ctx) (hb : 2 ≤ ct.b) (hd : ct.P.natDegree = 2)
    (hlead : 0 < ct.P.leadingCoeff)
    (hjw : ∀ x : ℕ, x < 4 * ct.Xn → ∀ M, C2.jw ct x M = 1 / (4 * (ct.Xn : ℝ) * (C2.Mset ct).card))
    {q : ℕ} (m : ℕ) (hm : 1 ≤ m) (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (ms : MSched ct.H N q)
    (hs : ct.SchedOK ms.s) (ℓ : ℝ) (hL : ct.lexp ℓ ≤ ct.A + C2.B ct) (g : ℝ → ℝ)
    (hg : ∀ φ, 0 ≤ g φ) :
    ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, ∑ u ∈ ct.ubox,
      ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
        MCQ.lawWQ ct m ρ ms x M u t t' * g (MCQ.phiQ ct m ρ ms ℓ x M u t t')
    ≤ 3 * (2 * (ct.P.coeff 2 : ℝ) * m) *
      (((ct.b ^ (ct.A + C2.B ct - ct.lexp ℓ) * ct.b ^ ct.lexp ℓ : ℕ) : ℝ)⁻¹ *
        ∑ j ∈ Finset.range (ct.b ^ (ct.A + C2.B ct - ct.lexp ℓ) * ct.b ^ ct.lexp ℓ),
          g ((j : ℝ) / ((ct.b ^ (ct.A + C2.B ct - ct.lexp ℓ) : ℕ) : ℝ))) := by
  set G : ℕ := ct.b ^ (ct.A + C2.B ct - ct.lexp ℓ) with hG
  set D : ℕ := ct.b ^ (ct.A + C2.B ct) with hD
  have hDGL : G * ct.b ^ ct.lexp ℓ = D := by
    rw [hD, hG, ← pow_add]; congr 1; omega
  rw [hDGL]
  have hDpos : 0 < D := pow_pos (by omega) _
  have hAB := d5_AB_le ct.ν
  set T : ℕ := ct.b ^ (ct.ν - (ct.A + C2.B ct)) with hT
  have hTpos : 0 < T := pow_pos (by omega) _
  have hXTD : ct.Xn = T * D := by
    show ct.b ^ ct.ν = _
    rw [hT, hD, ← pow_add]; congr 1
    have : ct.A + C2.B ct ≤ ct.ν := hAB
    omega
  have hlc : ct.P.leadingCoeff = ct.P.coeff 2 := by
    rw [Polynomial.leadingCoeff, hd]
  have hc2 : 0 < ct.P.coeff 2 := hlc ▸ hlead
  set a : ℕ := 2 * (ct.P.coeff 2).toNat * m with ha
  have har : (a : ℝ) = 2 * (ct.P.coeff 2 : ℝ) * m := by
    have : ((a : ℤ) : ℝ) = ((2 * ct.P.coeff 2 * m : ℤ) : ℝ) := by
      congr 1; rw [ha]; push_cast; rw [Int.toNat_of_nonneg hc2.le]
    simpa using this
  have ha1 : 1 ≤ a := by
    have : 1 ≤ (ct.P.coeff 2).toNat := by omega
    rw [ha]; nlinarith
  set S : ℝ := ∑ r ∈ Finset.range D, g ((r : ℝ) / (G : ℝ)) with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => hg _
  set w : ℝ := 1 / (4 * (ct.Xn : ℝ) * (C2.Mset ct).card) * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹
    with hw
  have hw0 : 0 ≤ w := by positivity
  set φ0 : ℕ → ℕ → (Fin ct.H → ℕ) → ℝ := fun x M u =>
    MCQ.phiQ ct m ρ ms ℓ x M u (fun _ => 0) (fun _ => 0) with hφ0
  -- step 1: integrate out the draws
  have h1 : ∀ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∀ M ∈ C2.Mset ct, ∀ u ∈ ct.ubox,
      ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
        MCQ.lawWQ ct m ρ ms x M u t t' * g (MCQ.phiQ ct m ρ ms ℓ x M u t t')
      ≤ w * g (φ0 x M u) := by
    intro x hx M _ u _
    have hx4 : x < 4 * ct.Xn := by have := (Finset.mem_Ico.1 hx).2; omega
    have e : ∀ t t', MCQ.lawWQ ct m ρ ms x M u t t' * g (MCQ.phiQ ct m ρ ms ℓ x M u t t')
        = (w * g (φ0 x M u)) * ∏ i,
          ((MC.labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
              (ct.cornerPos ms.s x M u t t' i) (t i) *
            (MC.labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
              (ct.cornerPos ms.s x M u t t' i) (t' i)) := by
      intro t t'
      rw [d5_phiQ_indep ct m ρ ms ℓ x M u t t']
      unfold MCQ.lawWQ
      rw [hjw x hx4 M, hw]
      ring
    simp_rw [e, ← Finset.mul_sum]
    have hgw : 0 ≤ w * g (φ0 x M u) := mul_nonneg hw0 (hg _)
    calc _ ≤ w * g (φ0 x M u) * 1 :=
          mul_le_mul_of_nonneg_left (d5_draw_le_one ct m ρ ms hs x M u) hgw
      _ = _ := mul_one _
  -- step 3: the `x`-sum at fixed `(M, u)`
  have h3 : ∀ M u, ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), g (φ0 x M u)
      ≤ ((2 * a * T + 1 : ℕ) : ℝ) * S := by
    intro M u
    obtain ⟨c₀, hc₀, hφ⟩ := d5_phiQ_grid ct hd hb m ρ ms ℓ hL hc2.le M u
    have e : ∀ x : ℕ, g (φ0 x M u) = (fun r : ℕ => g ((r : ℝ) / (G : ℝ))) ((a * x + c₀) % D) := by
      intro x; simp only [hφ0]; rw [hφ]
    simp_rw [e]
    rw [hXTD]
    exact d5_sum_Ico_affine_le (fun r : ℕ => g ((r : ℝ) / (G : ℝ))) (fun _ => hg _) D T a c₀
      ha1 hc₀
  -- assemble
  have hmass : ((C2.Mset ct).card : ℝ) * (1 / (4 * (ct.Xn : ℝ) * (C2.Mset ct).card))
      ≤ 1 / (4 * (ct.Xn : ℝ)) := by
    by_cases h0 : ((C2.Mset ct).card : ℝ) = 0
    · rw [h0, zero_mul]; positivity
    · exact le_of_eq (by field_simp)
  have hubox : ((ct.ubox).card : ℝ) * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ ≤ 1 := by
    unfold Ctx.ubox
    rw [Fintype.card_piFinset]
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_one₀ (fun h _ => by positivity) fun h _ => ?_
    simp only [Finset.card_range]
    by_cases h0 : (ct.R h : ℝ) = 0
    · simp [h0]
    · rw [mul_inv_cancel₀ h0]
  have hXr : (0 : ℝ) < ct.Xn := by rw [hXTD]; exact_mod_cast Nat.mul_pos hTpos hDpos
  calc _ ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, ∑ u ∈ ct.ubox,
          w * g (φ0 x M u) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun M hM => Finset.sum_le_sum fun u hu =>
          h1 x hx M hM u hu
    _ = w * ∑ M ∈ C2.Mset ct, ∑ u ∈ ct.ubox, ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), g (φ0 x M u) := by
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun M _ => ?_
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
    _ ≤ w * ∑ M ∈ C2.Mset ct, ∑ u ∈ ct.ubox, ((2 * a * T + 1 : ℕ) : ℝ) * S :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u _ =>
          h3 M u) hw0
    _ = (((C2.Mset ct).card : ℝ) * (1 / (4 * (ct.Xn : ℝ) * (C2.Mset ct).card))) *
          (((ct.ubox).card : ℝ) * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
          (((2 * a * T + 1 : ℕ) : ℝ) * S) := by
        simp only [Finset.sum_const, nsmul_eq_mul, hw]
        ring
    _ ≤ (1 / (4 * (ct.Xn : ℝ))) * 1 * (((2 * a * T + 1 : ℕ) : ℝ) * S) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hmass hubox (by positivity)
          (by positivity)) (by positivity)
    _ ≤ 3 * (2 * (ct.P.coeff 2 : ℝ) * m) * (((D : ℕ) : ℝ)⁻¹ * S) := by
        rw [← har, hXTD]
        have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hTpos
        have har1 : (1 : ℝ) ≤ a := by exact_mod_cast ha1
        have hDr : (0 : ℝ) < D := by exact_mod_cast hDpos
        push_cast
        rw [mul_one, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        have key : (2 * (a : ℝ) * T + 1) ≤ 3 * a * T := by nlinarith
        have : (3 * (a : ℝ) * (((D : ℕ) : ℝ)⁻¹ * S)) * (4 * ((T : ℝ) * (D : ℝ))) =
            12 * (a : ℝ) * T * S := by
          field_simp; ring
        rw [this]
        nlinarith

end H4P.HL.UR.DC.IntMCQD2

#print axioms H4P.HL.UR.DC.IntMCQD2.d5_sum_range_mod
#print axioms H4P.HL.UR.DC.IntMCQD2.d5_sum_Ico_affine_le
#print axioms H4P.HL.UR.DC.IntMCQD2.d5_derivative_eval_deg2
#print axioms H4P.HL.UR.DC.IntMCQD2.d5_AB_le
#print axioms H4P.HL.UR.DC.IntMCQD2.d5_draw_le_one
#print axioms H4P.HL.UR.DC.IntMCQD2.d5_phiQ_indep
#print axioms H4P.HL.UR.DC.IntMCQD2.d5_phiQ_grid
#print axioms H4P.HL.UR.DC.IntMCQD2.d5_lawPhi_le_grid
