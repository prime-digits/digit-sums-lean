import DigitSums.H4P.HL.E.T1P34Prod

/-!
# T1P34 (clearing denominators, abstract): [TZ18, Prop. 3.4] for `K' = 0, 1, 2`, repaired

* `clear_gen` : if each of the `U`-type duals `F_j = E_{θ ∈ Θ_j} ∏_{ω ≠ 0} f_{j,ω}(x + ω · V_j(θ))`
  is `δ`-almost invariant under the shifts of the clearing box `□(a S)`, then
  `|E_x ν₀ ∏_j F_j| ≤ #ι δ E|ν₀| + B` whenever `|E_x ν₀ 𝒟_{a S}(F)| ≤ B` for every `1`-bounded tuple
  `F` (`ν₀` arbitrary: `ν₀ = (ν-1)`, `(ν-1) G` or `(ν-1) G G'`).
* `pairing_AD_le` : the repaired `K' = 1` step: for an averaged box dual
  `G = E_{h ∈ H} 𝒟_{b(h) S'}(g)` and any `1`-bounded `F`,
  `|E_x ν₀ G 𝒟_{a S}(F)| ≤ (E_h |‖ν₀‖^{2^{m+D}}_{□(a, b(h); S, S')}|)^{1/2^{m+D}}`
  (product of duals = one dual on `□^{m+D}`, then Gowers–Cauchy–Schwarz, then the power mean).
-/

open Finset

namespace H4P.HL.E.T1Dens

open H4P.HL.E.R9f.CFZBox

theorem prod_avg_eq' {ι β : Type*} [Fintype ι] [DecidableEq ι] (Θ : ι → Finset β)
    (φ : ι → β → ℝ) :
    ∏ j, avg (Θ j) (φ j) = avg (Fintype.piFinset Θ) (fun θ => ∏ j, φ j (θ j)) := by
  unfold avg
  rw [prod_mul_distrib, Fintype.card_piFinset, prod_univ_sum]
  push_cast
  rw [prod_inv_distrib]

theorem abs_prod_sub_prod_le' {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ j, |a j| ≤ 1) (hb : ∀ j, |b j| ≤ 1) :
    |∏ j ∈ s, a j - ∏ j ∈ s, b j| ≤ ∑ j ∈ s, |a j - b j| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    have hpa : |∏ j ∈ s, a j| ≤ 1 := by
      rw [abs_prod]; exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => ha _
    have e : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        (a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hpa (abs_nonneg _)).trans (by simp)
    · rw [abs_mul]
      exact (mul_le_mul (hb i) ih (abs_nonneg _) zero_le_one).trans (by simp)

set_option maxHeartbeats 800000 in
/-- **Clearing denominators, abstract form** (TZ tex l.751–794 up to the final GCS step). -/
theorem clear_gen {N m : ℕ} [NeZero N] {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (hS : ∀ i, (S i).Nonempty) (ν0 : ZMod N → ℝ) (Θ : ι → Finset β)
    (V : ι → β → Fin m → ℤ) (f : ι → (Fin m → Bool) → ZMod N → ℝ)
    (hf : ∀ j ω y, |f j ω y| ≤ 1) {δ : ℝ} (hinv : ∀ j, ShiftInv (Θ j) (V j) a S δ) {B : ℝ}
    (hB : ∀ F : (Fin m → Bool) → ZMod N → ℝ, (∀ ω y, |F ω y| ≤ 1) →
      |avg univ (fun x => ν0 x * boxDualGen a S F x)| ≤ B) :
    |avg univ (fun x => ν0 x * ∏ j, gDual (Θ j) (V j) (f j) x)| ≤
      Fintype.card ι * δ * avg univ (fun x => |ν0 x|) + B := by
  set PP := Fintype.piFinset (fun i => S i ×ˢ S i)
  have hPP : PP.Nonempty := Fintype.piFinset_nonempty.2 fun i => (hS i).product (hS i)
  set hv : (Fin m → ℤ × ℤ) → Fin m → ℤ := fun p i => a i * ((p i).1 - (p i).2)
  set Fh : (Fin m → ℤ × ℤ) → ι → ZMod N → ℝ := fun p j x =>
    avg (Θ j) (fun θ => ∏ ω ∈ (univ : Finset (Fin m → Bool)).erase (fun _ => false),
      f j ω (vtx x (fun i => V j θ i + hv p i) ω))
  have hFh1 : ∀ p j x, |Fh p j x| ≤ 1 := by
    intro p j x
    refine (abs_avg_le _ _).trans ((avg_le_avg fun θ _ => ?_).trans (avg_const_le_one _))
    rw [abs_prod]; exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun ω _ => hf j ω _
  have hFh : ∀ p ∈ PP, ∀ j x, |Fh p j x - gDual (Θ j) (V j) (f j) x| ≤ δ := by
    intro p hp j x
    exact hinv j p hp (fun v => ∏ ω ∈ (univ : Finset (Fin m → Bool)).erase (fun _ => false),
      f j ω (vtx x v ω)) (fun v => by
        rw [abs_prod]; exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun ω _ => hf j ω _)
  have hstep1 : |avg univ (fun x => ν0 x * ∏ j, gDual (Θ j) (V j) (f j) x) -
      avg PP (fun p => avg univ (fun x => ν0 x * ∏ j, Fh p j x))| ≤
      Fintype.card ι * δ * avg univ (fun x => |ν0 x|) := by
    have e : avg univ (fun x => ν0 x * ∏ j, gDual (Θ j) (V j) (f j) x) =
        avg PP (fun _ => avg univ (fun x => ν0 x * ∏ j, gDual (Θ j) (V j) (f j) x)) :=
      (avg_const hPP _).symm
    rw [e, ← avg_sub]
    refine (abs_avg_le _ _).trans ?_
    refine (avg_le_avg fun p hp => ?_).trans (avg_const hPP _).le
    rw [← avg_sub]
    refine (abs_avg_le _ _).trans ?_
    rw [← avg_const_mul]
    refine avg_le_avg fun x _ => ?_
    rw [← mul_sub, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (abs_prod_sub_prod_le' univ _ _ (fun j => abs_gDual_le _ _ _ (hf j) x)
      (fun j => hFh1 p j x)).trans ?_
    refine (sum_le_sum fun j _ => (abs_sub_comm _ _).le.trans (hFh p hp j x)).trans ?_
    simp
  set g : (ι → β) → (Fin m → Bool) → ZMod N → ℝ := fun θ ω y =>
    ∏ j, f j ω (vtx y (V j (θ j)) ω)
  have hg1 : ∀ θ ω y, |g θ ω y| ≤ 1 := by
    intro θ ω y
    rw [abs_prod]; exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => hf j ω _
  have hstep2 : avg PP (fun p => avg univ (fun x => ν0 x * ∏ j, Fh p j x)) =
      avg (Fintype.piFinset Θ) (fun θ =>
        avg univ (fun x => ν0 x * boxDualGen a S (g θ) x)) := by
    have e1 : ∀ p x, ∏ j, Fh p j x = avg (Fintype.piFinset Θ) (fun θ =>
        ∏ ω ∈ (univ : Finset (Fin m → Bool)).erase (fun _ => false),
          g θ ω (cubePt x (hv p) ω)) := by
      intro p x
      simp only [Fh]
      rw [prod_avg_eq']
      refine avg_congr fun θ _ => ?_
      rw [prod_comm]
      refine prod_congr rfl fun ω _ => prod_congr rfl fun j _ => ?_
      rw [vtx_add]
    simp_rw [e1]
    unfold boxDualGen diffAvg
    exact avg_swap3 PP univ (Fintype.piFinset Θ) (fun p x θ =>
      ∏ ω ∈ (univ : Finset (Fin m → Bool)).erase (fun _ => false), g θ ω (cubePt x (hv p) ω)) ν0
  rw [hstep2] at hstep1
  have hbd : |avg (Fintype.piFinset Θ) (fun θ =>
      avg univ (fun x => ν0 x * boxDualGen a S (g θ) x))| ≤ B := by
    refine (abs_avg_le _ _).trans ?_
    have hB0 : 0 ≤ B := by
      have := hB (fun _ _ => 0) (fun _ _ => by simp); exact (abs_nonneg _).trans this
    exact (avg_le_avg fun θ _ => hB (g θ) (hg1 θ)).trans (avg_const_le _ hB0)
  set A := avg univ (fun x => ν0 x * ∏ j, gDual (Θ j) (V j) (f j) x)
  set C := avg (Fintype.piFinset Θ) (fun θ => avg univ (fun x => ν0 x * boxDualGen a S (g θ) x))
  have := abs_add_le (A - C) C
  rw [sub_add_cancel] at this
  exact this.trans (add_le_add hstep1 hbd)

/-- Power mean: `E X^{1/n} ≤ (E X)^{1/n}` for `X ≥ 0`. -/
theorem avg_rpow_inv_le {α : Type*} (S : Finset α) (X : α → ℝ) (hX : ∀ a ∈ S, 0 ≤ X a)
    {n : ℕ} (hn : n ≠ 0) :
    avg S (fun a => X a ^ ((n : ℝ)⁻¹)) ≤ avg S X ^ ((n : ℝ)⁻¹) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [avg, Finset.sum_empty, mul_zero]
    rw [Real.zero_rpow (by positivity)]
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hY0 : 0 ≤ avg S (fun a => X a ^ ((n : ℝ)⁻¹)) :=
    avg_nonneg fun a ha => Real.rpow_nonneg (hX a ha) _
  have key : avg S (fun a => X a ^ ((n : ℝ)⁻¹)) ^ n ≤ avg S X := by
    have h := Real.pow_arith_mean_le_arith_mean_pow S (fun _ => (S.card : ℝ)⁻¹)
      (fun a => X a ^ ((n : ℝ)⁻¹)) (fun _ _ => by positivity)
      (by rw [sum_const, nsmul_eq_mul]; field_simp)
      (fun a ha => Real.rpow_nonneg (hX a ha) _) n
    unfold avg
    rw [mul_sum, mul_sum]
    refine h.trans_eq (sum_congr rfl fun a ha => ?_)
    rw [Real.rpow_inv_natCast_pow (hX a ha) hn]
  calc avg S (fun a => X a ^ ((n : ℝ)⁻¹))
      = (avg S (fun a => X a ^ ((n : ℝ)⁻¹)) ^ n) ^ ((n : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast hY0 hn).symm
    _ ≤ avg S X ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) key (by positivity)

/-- **The repaired `K' = 1` step.** -/
theorem pairing_AD_le {N m D : ℕ} [NeZero N] {ι : Type*} (Hs : Finset ι)
    (a : Fin m → ℤ) (S : Fin m → Finset ℤ) (b : ι → Fin D → ℤ) (S' : Fin D → Finset ℤ)
    (ν0 : ZMod N → ℝ) (G : (Fin D → Bool) → ZMod N → ℝ)
    (hG : ∀ ω, ω ≠ (fun _ => false) → ∀ y, |G ω y| ≤ 1)
    (F : (Fin m → Bool) → ZMod N → ℝ) (hF : ∀ ω y, |F ω y| ≤ 1) :
    |avg univ (fun x => (ν0 x * T1Core.Densify.AD Hs b S' G x) * boxDualGen a S F x)| ≤
      avg Hs (fun h => |boxPow (Fin.append a (b h)) (Fin.append S S') ν0|) ^
        ((2 ^ (m + D) : ℕ) : ℝ)⁻¹ := by
  have e : ∀ x, (ν0 x * T1Core.Densify.AD Hs b S' G x) * boxDualGen a S F x =
      avg Hs (fun h => ν0 x *
        boxDualGen (Fin.append a (b h)) (Fin.append S S') (comb F G) x) := by
    intro x
    unfold T1Core.Densify.AD
    rw [mul_comm (ν0 x), mul_assoc, mul_comm, ← avg_const_mul]
    refine avg_congr fun h _ => ?_
    rw [← boxDualGen_mul_boxDualGen]; ring
  simp_rw [e]
  rw [avg_comm]
  refine (abs_avg_le _ _).trans ?_
  refine le_trans ?_ (avg_rpow_inv_le Hs _ (fun _ _ => abs_nonneg _) (by positivity))
  refine avg_le_avg fun h _ => ?_
  rw [avg_mul_boxDualGen_eq_boxInner]
  exact abs_boxInner_update_le _ _ ν0 (comb F G) (abs_comb_le F G hF hG)

end H4P.HL.E.T1Dens
