import DigitSums.H4P.HL.UR.CubeBox.IntMCHighC

/-!
# G5 (App. G plan): `HCauchyMC` (the §6 Cauchy stage for the corner family), from `MassMC`

Port of `H4.Int.claim_high_bands_deleted_cauchy_ct` (and `lawK_succ`, `reindex`, `mass_stage`,
`mass_le`, `dels_update`, `cauchy_point`, `cauchy_sum`) and of `H4.IntU.hCauchyU_holds`.

The only changes: the draw law of step `k` is the law (8) of its label
(`(labCtx ct m ρ (lab k)).dlaw`, a probability on the same box `[0, G_h)`: `labCtx` keeps
`b, pr, ν, bd`); the phase `FdP` has norm one and its deletions of the first `k` steps do not
read `ω_k` (label by label); the `(x, M)`-mass is that of `W⁺` (`MassMC`, open in thread mcA).
The Cauchy step itself (translate `u_h` by the draw, Cauchy–Schwarz, translate back:
`claim_high_bands_deleted_AB`) is used verbatim.

* `MC.lawKP_succ`, `MC.reindexP`, `MC.massStageP`, `MC.massLeP`, `MC.cauchyPointP`,
  `MC.cauchySumP`, `MC.cauchyCtP` (PROVED);
* **`hCauchyMC_of_mass : MassMC b d q → HCauchyMC b d γ q`** (PROVED, `b ≥ 2`, `d ≥ 3`).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4.Int H4.IntU
open scoped Classical

namespace MC

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

/-- the draw law of step `k` (its label's law (8)) at the outer point. -/
noncomputable def DP {N : ℕ} (ms : MSched ct.H N q) (k : Fin N) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (a : ℕ) : ℝ :=
  (labCtx ct m ρ (ms.lab k)).dlaw (ms.s.band k) M (ms.s.hi k) (ct.cornerPos ms.s x M u t t' k) a

theorem labG_eq (ι : Fin q → Bool) (h : ℕ) : (labCtx ct m ρ ι).G h = ct.G h := rfl

theorem lawKP_zero {N : ℕ} (ms : MSched ct.H N q) (k : Fin N)
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (h : ¬(t k = 0 ∧ t' k = 0)) :
    lawKP ct m ρ ms k x M u t t' = 0 := by
  unfold lawKP
  rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [if_neg (lt_irrefl _), if_neg h]), mul_zero]

theorem lawKP_succ {N : ℕ} (ms : MSched ct.H N q)
    (hOK : ct.SchedOK ms.s) (hsort : ∀ i j : Fin N, i ≤ j → ms.s.band i ≤ ms.s.band j) (k : Fin N)
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (ht : t k = 0) (ht' : t' k = 0)
    (a b : ℕ) :
    lawKP ct m ρ ms ((k : ℕ) + 1) x M u (Function.update t k a) (Function.update t' k b) =
      lawKP ct m ρ ms k x M u t t' * DP ct m ρ ms k x M u t t' a * DP ct m ρ ms k x M u t t' b := by
  unfold lawKP DP
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  rw [if_pos (Nat.lt_succ_self _), if_neg (lt_irrefl _), if_pos ⟨ht, ht'⟩,
    Function.update_self, Function.update_self,
    claim_high_bands_deleted_cornerPos_update ct ms.s k k
      (claim_high_bands_deleted_corner_ne ct ms.s hOK hsort k k le_rfl) x M u t t' a b]
  have hrest : ∏ i ∈ Finset.univ.erase k, (if (i : ℕ) < (k : ℕ) + 1 then
        (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
          (ct.cornerPos ms.s x M u (Function.update t k a) (Function.update t' k b) i)
            (Function.update t k a i) *
        (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
          (ct.cornerPos ms.s x M u (Function.update t k a) (Function.update t' k b) i)
            (Function.update t' k b i)
      else if Function.update t k a i = 0 ∧ Function.update t' k b i = 0 then 1 else 0)
      = ∏ i ∈ Finset.univ.erase k, (if (i : ℕ) < (k : ℕ) then
        (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
          (ct.cornerPos ms.s x M u t t' i) (t i) *
        (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
          (ct.cornerPos ms.s x M u t t' i) (t' i)
      else if t i = 0 ∧ t' i = 0 then 1 else 0) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ k := Finset.ne_of_mem_erase hi
    rw [Function.update_of_ne hne, Function.update_of_ne hne]
    by_cases hlt : (i : ℕ) < k
    · rw [if_pos (by omega), if_pos hlt,
        claim_high_bands_deleted_cornerPos_update ct ms.s i k
          (claim_high_bands_deleted_corner_ne ct ms.s hOK hsort i k (Fin.le_def.2 hlt.le))
          x M u t t' a b]
    · have : ¬ ((i : ℕ) < (k : ℕ) + 1) := by
        have : (i : ℕ) ≠ k := fun h => hne (Fin.ext h)
        omega
      rw [if_neg this, if_neg hlt]
  rw [hrest]
  ring

theorem reindexP (hG : ∀ h, 1 ≤ ct.G h) {N : ℕ} (ms : MSched ct.H N q)
    (hOK : ct.SchedOK ms.s) (hsort : ∀ i j : Fin N, i ≤ j → ms.s.band i ≤ ms.s.band j) (k : Fin N)
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (F : (Fin N → ℕ) → (Fin N → ℕ) → ℝ) :
    ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawKP ct m ρ ms ((k : ℕ) + 1) x M u t t' * F t t' =
      ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawKP ct m ρ ms k x M u t t' *
        ∑ a ∈ Finset.range (ct.G (ms.s.band k)), ∑ b ∈ Finset.range (ct.G (ms.s.band k)),
          DP ct m ρ ms k x M u t t' a * DP ct m ρ ms k x M u t t' b *
            F (Function.update t k a) (Function.update t' k b) := by
  set S : Fin N → Finset ℕ := fun i => Finset.range (ct.G (ms.s.band i)) with hS
  have htb : ct.tbox ms.s = Fintype.piFinset S := rfl
  set S0 := Function.update S k {0} with hS0
  have hmem0 : ∀ t ∈ Fintype.piFinset S0, t k = 0 := by
    intro t ht
    have := (Fintype.mem_piFinset.1 ht) k
    simpa [hS0] using this
  have h0S : (0 : ℕ) ∈ S k := by
    simp only [hS, Finset.mem_range]; exact hG _
  have hSk : S k = Finset.range (ct.G (ms.s.band k)) := rfl
  rw [htb, ← hSk]
  have hLHS : ∑ t ∈ Fintype.piFinset S, ∑ t' ∈ Fintype.piFinset S,
        lawKP ct m ρ ms ((k : ℕ) + 1) x M u t t' * F t t'
      = ∑ t0 ∈ Fintype.piFinset S0, ∑ a ∈ S k, ∑ t0' ∈ Fintype.piFinset S0, ∑ b ∈ S k,
            lawKP ct m ρ ms k x M u t0 t0' * DP ct m ρ ms k x M u t0 t0' a *
              DP ct m ρ ms k x M u t0 t0' b *
                F (Function.update t0 k a) (Function.update t0' k b) := by
    rw [claim_high_bands_deleted_decomp S k]
    refine Finset.sum_congr rfl fun t0 ht0 => Finset.sum_congr rfl fun a _ => ?_
    rw [claim_high_bands_deleted_decomp S k]
    refine Finset.sum_congr rfl fun t0' ht0' => Finset.sum_congr rfl fun b _ => ?_
    rw [lawKP_succ ct m ρ ms hOK hsort k x M u t0 t0' (hmem0 t0 ht0) (hmem0 t0' ht0') a b]
  have hRHS : ∑ t ∈ Fintype.piFinset S, ∑ t' ∈ Fintype.piFinset S,
        lawKP ct m ρ ms k x M u t t' * ∑ a ∈ S k, ∑ b ∈ S k,
          DP ct m ρ ms k x M u t t' a * DP ct m ρ ms k x M u t t' b *
            F (Function.update t k a) (Function.update t' k b)
      = ∑ t0 ∈ Fintype.piFinset S0, ∑ t0' ∈ Fintype.piFinset S0,
          lawKP ct m ρ ms k x M u t0 t0' * ∑ a ∈ S k, ∑ b ∈ S k,
            DP ct m ρ ms k x M u t0 t0' a * DP ct m ρ ms k x M u t0 t0' b *
                F (Function.update t0 k a) (Function.update t0' k b) := by
    rw [claim_high_bands_deleted_decomp S k]
    refine Finset.sum_congr rfl fun t0 ht0 => ?_
    have ht0k := hmem0 t0 ht0
    rw [Finset.sum_eq_single (0 : ℕ)]
    · rw [Function.update_eq_self_iff.2 ht0k.symm, claim_high_bands_deleted_decomp S k]
      refine Finset.sum_congr rfl fun t0' ht0' => ?_
      have ht0k' := hmem0 t0' ht0'
      rw [Finset.sum_eq_single (0 : ℕ)]
      · rw [Function.update_eq_self_iff.2 ht0k'.symm]
      · intro b' _ hb'
        rw [lawKP_zero ct m ρ ms k x M u _ _ (by simp [Function.update_self, hb']), zero_mul]
      · intro h; exact absurd h0S h
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun t' _ => ?_
      rw [lawKP_zero ct m ρ ms k x M u _ _ (by simp [Function.update_self, ha']), zero_mul]
    · intro h; exact absurd h0S h
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun t0 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t0' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem DP_sum (hG : ∀ h, 1 ≤ ct.G h) {N : ℕ} (ms : MSched ct.H N q) (k : Fin N) (x : ℤ)
    (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) :
    ∑ a ∈ Finset.range (ct.G (ms.s.band k)), DP ct m ρ ms k x M u t t' a = 1 :=
  claim_high_bands_deleted_dlaw_sum (labCtx ct m ρ (ms.lab k)) (fun h => hG h) _ _ _ _

theorem DP_nonneg {N : ℕ} (ms : MSched ct.H N q) (k : Fin N) (x : ℤ)
    (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (a : ℕ) : 0 ≤ DP ct m ρ ms k x M u t t' a :=
  claim_high_bands_deleted_dlaw_nonneg _ _ _ _ _ _

theorem lawKP0 {N : ℕ} (ms : MSched ct.H N q) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) :
    lawKP ct m ρ ms 0 x M u t t' =
      jwP ct m ρ x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * (if t = 0 ∧ t' = 0 then 1 else 0) := by
  unfold lawKP
  simp only [Nat.not_lt_zero, if_false]
  rw [Fintype.prod_boole]
  congr 2
  simp [funext_iff, forall_and]

theorem mass0P (hR : ∀ h, 1 ≤ ct.R h) (hG : ∀ h, 1 ≤ ct.G h)
    {N : ℕ} (ms : MSched ct.H N q) (x : ℤ) (M : ℕ) :
    ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
      lawKP ct m ρ ms 0 x M u t t' = jwP ct m ρ x M := by
  have h0t : (0 : Fin N → ℕ) ∈ ct.tbox ms.s := by
    unfold Ctx.tbox; rw [Fintype.mem_piFinset]; intro i
    simp only [Pi.zero_apply, Finset.mem_range]; exact hG _
  have hRne : (∏ h : Fin ct.H, (ct.R h : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun h _ => by have := hR h; positivity
  simp only [lawKP0]
  have hts : ∀ c : ℝ, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
      c * (if t = 0 ∧ t' = 0 then (1 : ℝ) else 0) = c := by
    intro c
    rw [Finset.sum_eq_single (0 : Fin N → ℕ)]
    · rw [Finset.sum_eq_single (0 : Fin N → ℕ)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd h0t h
    · intro b _ hb
      exact Finset.sum_eq_zero fun t' _ => by simp [hb]
    · intro h; exact absurd h0t h
  rw [Finset.sum_congr rfl fun u _ => hts _, Finset.sum_const, nsmul_eq_mul,
    claim_high_bands_deleted_card_ubox, Finset.prod_inv_distrib]
  field_simp

theorem massStageP (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) {N : ℕ} (ms : MSched ct.H N q) (hOK : ct.SchedOK ms.s)
    (hsort : ∀ i j : Fin N, i ≤ j → ms.s.band i ≤ ms.s.band j) (x : ℤ) (M : ℕ) :
    ∀ k ≤ N, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
      lawKP ct m ρ ms k x M u t t' = jwP ct m ρ x M := by
  intro k
  induction k with
  | zero => intro _; exact mass0P ct m ρ hR hG ms x M
  | succ k ih =>
    intro hk
    rw [← ih (by omega)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have e : ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
          lawKP ct m ρ ms (k + 1) x M u t t' * 1 =
        ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawKP ct m ρ ms k x M u t t' *
          ∑ a ∈ Finset.range (ct.G (ms.s.band ⟨k, by omega⟩)),
            ∑ b ∈ Finset.range (ct.G (ms.s.band ⟨k, by omega⟩)),
              DP ct m ρ ms ⟨k, by omega⟩ x M u t t' a *
                DP ct m ρ ms ⟨k, by omega⟩ x M u t t' b * 1 :=
      reindexP ct m ρ hG ms hOK hsort ⟨k, by omega⟩ x M u (fun _ _ => 1)
    simp only [mul_one] at e
    rw [e]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    rw [← Finset.sum_mul_sum, DP_sum ct m ρ hG, mul_one, mul_one]

theorem massLeP (hR : ∀ h, 1 ≤ ct.R h) (hG : ∀ h, 1 ≤ ct.G h)
    (hjw : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, jwP ct m ρ x M ≤ 2) {N : ℕ}
    (ms : MSched ct.H N q) (hOK : ct.SchedOK ms.s)
    (hsort : ∀ i j : Fin N, i ≤ j → ms.s.band i ≤ ms.s.band j) (k : ℕ) (hk : k ≤ N) :
    ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
      ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawKP ct m ρ ms k x M u t t' ≤ 2 := by
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ =>
    massStageP ct m ρ hR hG ms hOK hsort x M k hk]
  rw [show (2 * (ct.Xn : ℤ)) = ((2 * ct.Xn : ℕ) : ℤ) by push_cast; ring,
    claim_high_bands_deleted_Ico_cast]
  refine le_trans ?_ hjw
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
    Finset.sum_nonneg fun M _ => jwP_nonneg ct m ρ _ M
  intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega

theorem delsP_update {N : ℕ} (ms : MSched ct.H N q)
    (hsort : ∀ i j : Fin N, i ≤ j → ms.s.band i ≤ ms.s.band j) (k : Fin N) (ω : Fin N → Bool)
    (ι : Fin q → Bool) :
    delsP ct ms k (Function.update ω k true) ι = delsP ct ms k ω ι := by
  unfold delsP
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  unfold claim_high_bands_deleted_acts
  constructor
  · rintro ⟨hi, ha, hl⟩
    refine ⟨hi, fun j hj => ?_, hl⟩
    have hjk : j ≠ k := by
      rintro rfl
      exact absurd hj (not_lt.2 (hsort i j (Fin.le_def.2 hi.le)))
    rw [ha j hj, Function.update_of_ne hjk]
  · rintro ⟨hi, ha, hl⟩
    refine ⟨hi, fun j hj => ?_, hl⟩
    have hjk : j ≠ k := by
      rintro rfl
      exact absurd hj (not_lt.2 (hsort i j (Fin.le_def.2 hi.le)))
    rw [ha j hj, Function.update_of_ne hjk]

theorem FdP_norm {N : ℕ} (ms : MSched ct.H N q) (kd : ℕ) (ω : Fin N → Bool)
    (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) (n : ℤ) :
    ‖FdP ct m ρ ms kd ω ε γ Rp n‖ = 1 := by
  unfold FdP
  rw [norm_mul, norm_famF, one_mul, norm_prod]
  exact Finset.prod_eq_one fun ι _ => by rw [norm_conjPow, H4.norm_e]

/-- §6 ¶5, one differencing step at a fixed outer point, for the corner family. -/
theorem cauchyPointP (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) (hY : 1 ≤ ct.Y) {N : ℕ} (ms : MSched ct.H N q) (hOK : ct.SchedOK ms.s)
    (hsort : ∀ i j : Fin N, i ≤ j → ms.s.band i ≤ ms.s.band j) (k : Fin N)
    (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X])
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (hu : u ∈ ct.ubox) (t t' : Fin N → ℕ) :
    ‖innerP ct m ρ ms k k (ms.s.band k) ε γ Rp x M u t t'‖ ^ 2 ≤
      ∑ a ∈ Finset.range (ct.G (ms.s.band k)), ∑ b ∈ Finset.range (ct.G (ms.s.band k)),
        DP ct m ρ ms k x M u t t' a * DP ct m ρ ms k x M u t t' b *
          ‖innerP ct m ρ ms ((k : ℕ) + 1) k (ms.s.band k) ε γ Rp x M u
            (Function.update t k a) (Function.update t' k b)‖
      + 16 * (ct.G (ms.s.band k) : ℝ) / ct.R (ms.s.band k) := by
  set h : Fin ct.H := ms.s.band k with hh
  set hc : ℕ := (h : ℕ) with hhc
  set Su : Fin ct.H → Finset ℕ :=
    fun h' => if (h' : ℕ) < hc then {u h'} else Finset.range (ct.R h') with hSu
  have hT : claim_high_bands_deleted_T ct hc u = Fintype.piFinset Su :=
    claim_high_bands_deleted_T_eq ct hc u hu
  have hSuh : Su h = Finset.range (ct.R h) := by simp only [hSu]; exact if_neg (lt_irrefl _)
  set W0 := Fintype.piFinset (Function.update Su h {0}) with hW0
  have hw0 : ∀ w ∈ W0, w h = 0 := by
    intro w hw
    have := (Fintype.mem_piFinset.1 hw) h
    simpa using this
  set Gz : ℤ → (Fin ct.H → ℕ) → ℕ → ℂ := fun c w y =>
    ∏ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
      H4.cpow ω (FdP ct m ρ ms k ω ε γ Rp (ct.zc ms.s x M w t t' ω + c + (ct.Q : ℤ) * y))
    with hGz
  set f : (Fin ct.H → ℕ) × ℕ → ℤ → ℂ := fun p v => Gz (ct.q h M * v) p.1 p.2 with hf
  have hf1 : ∀ p v, ‖f p v‖ ≤ 1 := by
    intro p v
    simp only [hf, hGz]
    rw [norm_prod]
    refine le_of_eq (Finset.prod_eq_one fun ω _ => ?_)
    rw [H4.GCSAux.norm_cpow, FdP_norm]
  have hFdu : ∀ ω n, FdP ct m ρ ms k (Function.update ω k true) ε γ Rp n =
      FdP ct m ρ ms k ω ε γ Rp n := by
    intro ω n
    unfold FdP
    simp only [delsP_update ct ms hsort k ω]
  have hcard : ((((W0 ×ˢ Finset.range ct.Y).card * ct.R h : ℕ) : ℝ)) =
      claim_high_bands_deleted_Pc ct hc * ct.Y := by
    rw [Finset.card_product, Finset.card_range, hW0, Fintype.card_piFinset]
    unfold claim_high_bands_deleted_Pc
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h)]
    rw [Function.update_self, if_pos (le_refl hc)]
    have e : ∏ h' ∈ Finset.univ.erase h, (Function.update Su h {0} h').card =
        ∏ h' ∈ Finset.univ.erase h, (if hc ≤ (h' : ℕ) then ct.R h' else 1) := by
      refine Finset.prod_congr rfl fun h' hh' => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hh')]
      simp only [hSu]
      by_cases hlt : (h' : ℕ) < hc
      · rw [if_pos hlt, if_neg (by omega), Finset.card_singleton]
      · rw [if_neg hlt, if_pos (by omega), Finset.card_range]
    rw [e]
    push_cast
    simp only [Finset.card_singleton, Nat.cast_one, one_mul]
    ring
  have hnorm : ((claim_high_bands_deleted_Pc ct hc * ct.Y : ℝ) : ℂ)⁻¹ =
      ((((W0 ×ˢ Finset.range ct.Y).card * ct.R h : ℕ) : ℂ))⁻¹ := by
    rw [← hcard]; push_cast; rfl
  have hk_inner : innerP ct m ρ ms k k hc ε γ Rp x M u t t' =
      ((((W0 ×ˢ Finset.range ct.Y).card * ct.R h : ℕ) : ℂ))⁻¹ *
        ∑ p ∈ W0 ×ˢ Finset.range ct.Y, ∑ v ∈ Finset.range (ct.R h), f p v := by
    rw [innerP_eq, hnorm, hT]
    refine congrArg (HMul.hMul _) ?_
    rw [claim_high_bands_deleted_decomp Su h, Finset.sum_product]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hSuh, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold SP
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hf, hGz]
    refine Finset.prod_congr rfl fun ω _ => ?_
    rw [claim_high_bands_deleted_zc_coord ct ms.s x M w h (hw0 w hw) v t t' ω]
  have hk1_inner : ∀ a b : ℕ, innerP ct m ρ ms ((k : ℕ) + 1) k hc ε γ Rp x M u
      (Function.update t k a) (Function.update t' k b) =
      ((((W0 ×ˢ Finset.range ct.Y).card * ct.R h : ℕ) : ℂ))⁻¹ *
        ∑ p ∈ W0 ×ˢ Finset.range ct.Y, ∑ v ∈ Finset.range (ct.R h),
          f p v * (starRingEnd ℂ) (f p ((v : ℤ) + a - b)) := by
    intro a b
    rw [innerP_eq, hnorm, hT]
    refine congrArg (HMul.hMul _) ?_
    rw [claim_high_bands_deleted_decomp Su h, Finset.sum_product]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hSuh, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold SP
    refine Finset.sum_congr rfl fun y _ => ?_
    have hsplit := claim_high_bands_deleted_prod_split k (fun ω =>
      H4.cpow ω (FdP ct m ρ ms k ω ε γ Rp
        (ct.zc ms.s x M (Function.update w h v) (Function.update t k a) (Function.update t' k b) ω +
          (ct.Q : ℤ) * y)))
    simp only [claim_high_bands_deleted_Om] at hsplit
    rw [hsplit]
    simp only [hf, hGz]
    rw [map_prod]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun ω hω => ?_
      have hωk : ω k = false := by
        simp only [claim_high_bands_deleted_Om, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        exact hω k le_rfl
      rw [(claim_high_bands_deleted_zc_step ct ms.s x M _ k t t' a b ω hωk).1,
        claim_high_bands_deleted_zc_coord ct ms.s x M w h (hw0 w hw) v t t' ω]
    · refine Finset.prod_congr rfl fun ω hω => ?_
      have hωk : ω k = false := by
        simp only [claim_high_bands_deleted_Om, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        exact hω k le_rfl
      rw [(claim_high_bands_deleted_zc_step ct ms.s x M _ k t t' a b ω hωk).2,
        claim_high_bands_deleted_zc_coord ct ms.s x M w h (hw0 w hw) v t t' ω,
        claim_high_bands_deleted_cpow_update k ω hωk, hFdu]
      have harg : ct.zc ms.s x M w t t' ω + ct.q h M * (v : ℤ) +
          ct.q (ms.s.band k) M * ((a : ℤ) - b) + (ct.Q : ℤ) * y =
          ct.zc ms.s x M w t t' ω + ct.q h M * ((v : ℤ) + a - b) + (ct.Q : ℤ) * y := by
        rw [hh]; ring
      rw [harg]
  have hπ0 : ∀ a, 0 ≤ DP ct m ρ ms k x M u t t' a := fun a => DP_nonneg ct m ρ ms k x M u t t' a
  have hπ1 : ∑ a ∈ Finset.range (ct.G h), DP ct m ρ ms k x M u t t' a = 1 :=
    DP_sum ct m ρ hG ms k x M u t t'
  have hAB := claim_high_bands_deleted_AB (W0 ×ˢ Finset.range ct.Y) (ct.R h) (ct.G h) (hR h)
    (DP ct m ρ ms k x M u t t') hπ0 hπ1 f hf1
  rw [hk_inner]
  simp only [hk1_inner]
  exact hAB

theorem cauchySumP (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) (hY : 1 ≤ ct.Y) {N : ℕ} (ms : MSched ct.H N q) (hOK : ct.SchedOK ms.s)
    (hsort : ∀ i j : Fin N, i ≤ j → ms.s.band i ≤ ms.s.band j) (k : Fin N)
    (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X])
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (hu : u ∈ ct.ubox) :
    ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawKP ct m ρ ms k x M u t t' *
        ‖innerP ct m ρ ms k k (ms.s.band k) ε γ Rp x M u t t'‖ ^ 2
      ≤ ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawKP ct m ρ ms ((k : ℕ) + 1) x M u t t' *
          ‖innerP ct m ρ ms ((k : ℕ) + 1) k (ms.s.band k) ε γ Rp x M u t t'‖
        + (∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawKP ct m ρ ms k x M u t t') *
          (16 * (ct.G (ms.s.band k) : ℝ) / ct.R (ms.s.band k)) := by
  rw [reindexP ct m ρ hG ms hOK hsort k x M u
    (fun t t' => ‖innerP ct m ρ ms ((k : ℕ) + 1) k (ms.s.band k) ε γ Rp x M u t t'‖),
    Finset.sum_mul]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (cauchyPointP ct m ρ hR hG hY ms hOK hsort k ε γ Rp x M u hu t t')
    (lawKP_nonneg ct m ρ ms k x M u t t')

/-- the Cauchy step for the family stage quantity at one scale. -/
theorem cauchyCtP (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) (hY : 1 ≤ ct.Y)
    (hjw : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, jwP ct m ρ x M ≤ 2) {N : ℕ}
    (ms : MSched ct.H N q) (hOK : ct.SchedOK ms.s)
    (hsort : ∀ i j : Fin N, i ≤ j → ms.s.band i ≤ ms.s.band j)
    (k : Fin N) (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) :
    PhiP ct m ρ ms k k (ms.s.band k) ε γ Rp ^ 2 ≤
      2 * (PhiP ct m ρ ms ((k : ℕ) + 1) k (ms.s.band k) ε γ Rp +
        2 * (16 * (ct.G (ms.s.band k) : ℝ) / ct.R (ms.s.band k))) := by
  set E : ℝ := 16 * (ct.G (ms.s.band k) : ℝ) / ct.R (ms.s.band k) with hE
  have hE0 : 0 ≤ E := by positivity
  set W := ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
      ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawKP ct m ρ ms k x M u t t' with hW
  have hW2 : W ≤ 2 := massLeP ct m ρ hR hG hjw ms hOK hsort k k.2.le
  set Q := ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
      ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawKP ct m ρ ms k x M u t t' *
        ‖innerP ct m ρ ms k k (ms.s.band k) ε γ Rp x M u t t'‖ ^ 2 with hQdef
  have hQ0 : 0 ≤ Q :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => Finset.sum_nonneg fun u _ =>
      Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun t' _ =>
        mul_nonneg (lawKP_nonneg ct m ρ ms k x M u t t') (sq_nonneg _)
  have hQ : Q ≤ PhiP ct m ρ ms ((k : ℕ) + 1) k (ms.s.band k) ε γ Rp + W * E := by
    have h1 : Q ≤ ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
        (∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
          lawKP ct m ρ ms ((k : ℕ) + 1) x M u t t' *
            ‖innerP ct m ρ ms ((k : ℕ) + 1) k (ms.s.band k) ε γ Rp x M u t t'‖
        + (∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawKP ct m ρ ms k x M u t t') * E) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u hu =>
        cauchySumP ct m ρ hR hG hY ms hOK hsort k ε γ Rp x M u hu
    refine h1.trans (le_of_eq ?_)
    rw [hW]
    unfold PhiP
    simp only [Finset.sum_add_distrib, Finset.sum_mul]
  have hCS : PhiP ct m ρ ms k k (ms.s.band k) ε γ Rp ^ 2 ≤ W * Q := by
    unfold PhiP
    rw [hW, hQdef, claim_high_bands_deleted_flat, claim_high_bands_deleted_flat,
      claim_high_bands_deleted_flat]
    exact claim_high_bands_deleted_wcs _ _ _ fun p _ =>
      lawKP_nonneg ct m ρ ms k _ _ _ _ _
  have hP1 := PhiP_nonneg ct m ρ ms ((k : ℕ) + 1) k (ms.s.band k) ε γ Rp
  calc _ ≤ W * Q := hCS
    _ ≤ 2 * (PhiP ct m ρ ms ((k : ℕ) + 1) k (ms.s.band k) ε γ Rp + W * E) :=
        mul_le_mul hW2 hQ hQ0 (by norm_num)
    _ ≤ 2 * (PhiP ct m ρ ms ((k : ℕ) + 1) k (ms.s.band k) ε γ Rp + 2 * E) := by
        nlinarith [mul_le_mul_of_nonneg_right hW2 hE0]

end MC

set_option maxHeartbeats 2000000 in
/-- **`HCauchyMC` from `MassMC`** (PROVED): port of `hCauchyU_holds`, with the `S⁺` mass in
place of `claim_mass` and `η` the offset exponent of `MassMC`. -/
theorem hCauchyMC_of_mass (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (q : ℕ)
    (hMa : MassMC b d q) : HCauchyMC b d γ q := by
  have H := regimeU_and hMa (hRatioU_holds b hb d hd)
  intro mm E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := H mm E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H2⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 hη1a hη1b => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H2 η1 hη1a hη1b
  refine ⟨χ0, hχ0, fun χ hχa hχb => ?_⟩
  obtain ⟨⟨cM, hcM, ηM, hηM, hMa'⟩, ⟨cr, hcr, hRa⟩⟩ := G χ hχa hχb
  intro Nmax
  refine ⟨cr, hcr, ηM, hηM, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands _hCPM
  obtain ⟨CM, _, νM, hMν⟩ := hMa' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cr, hCr, νR, hRν⟩ := hRa P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, hL⟩ := claim_high_bands_deleted_small b hb CM cM hcM
  dsimp (config := { zeta := false }) only [withCP] at hMν hRν ⊢
  set pr : Prm := ⟨mm, E, a0, k, CP, η1, χ⟩ with hpr
  refine ⟨2 + 64 * Cr, by linarith, max νM (max νR νL), fun ν hν => ?_⟩
  have hνM : νM ≤ ν := le_trans (le_max_left _ _) hν
  have hνR : νR ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  intro Rp m ρ hFam ε N hN ms hsOK hsINT k hk
  have hb1 : 1 ≤ ct.b := by show 1 ≤ b; omega
  have hη : 0 ≤ ct.pr.η1 := hη1a.le
  have hR := claim_high_bands_deleted_R_one_le ct hb1 hη
  have hG := claim_high_bands_deleted_G_one_le' ct hb1 hη
  have hY : 1 ≤ ct.Y := claim_high_bands_deleted_R_one_le ct hb1 hη _
  have hjw : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M ≤ 2 := by
    have hm := (hMν ν hνM m ρ hFam).1
    have := (abs_le.1 hm).2
    have h3 := hL ν hνL
    linarith
  have hrat := hRν ν hνR (ms.s.band ⟨k, hk⟩) (ms.s.band ⟨k, hk⟩).2
  have hstep := MC.cauchyCtP ct m ρ hR hG hY hjw ms hsOK hsINT.1 ⟨k, hk⟩ ε γ Rp
  have hhc : claim_high_bands_deleted_hc ct ms.s k = (ms.s.band ⟨k, hk⟩ : ℕ) := by
    unfold claim_high_bands_deleted_hc; rw [dif_pos hk]
  rw [hhc]
  have hXc : 0 ≤ ((b : ℝ) ^ ν) ^ (-cr) := Real.rpow_nonneg (by positivity) _
  have hP1 := MC.PhiP_nonneg ct m ρ ms (k + 1) k (ms.s.band ⟨k, hk⟩) ε γ Rp
  have hE : 16 * (ct.G (ms.s.band ⟨k, hk⟩) : ℝ) / ct.R (ms.s.band ⟨k, hk⟩)
      ≤ 16 * (Cr * ((b : ℝ) ^ ν) ^ (-cr)) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hrat (by norm_num)
  refine hstep.trans ?_
  nlinarith [mul_nonneg hCr hP1, mul_nonneg hCr hXc]

/-- **G5 high-band assembly**: with the three structural nodes proved here, `HighMCM` needs only
`MassMC` (thread mcA) and `HCancelMC`. -/
theorem highMCM_of_mass_cancel (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (D q : ℕ)
    (hMa : MassMC b d q) (hNU : HCancelMC b d γ q) : HighMCM b d γ D q :=
  highMCM_of_parts b hb d γ D q (hSchedMC_holds b hb d hd q) (hStartMonoMC_holds b (by omega) d γ q)
    hMa (hCauchyMC_of_mass b hb d hd γ q hMa) hNU (hFinishMC_holds b hb d hd γ q)

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.MC.lawKP_succ
#print axioms H4P.HL.UR.DC.IntMC.MC.reindexP
#print axioms H4P.HL.UR.DC.IntMC.MC.massLeP
#print axioms H4P.HL.UR.DC.IntMC.MC.cauchyPointP
#print axioms H4P.HL.UR.DC.IntMC.MC.cauchyCtP
#print axioms H4P.HL.UR.DC.IntMC.hCauchyMC_of_mass
#print axioms H4P.HL.UR.DC.IntMC.highMCM_of_mass_cancel
