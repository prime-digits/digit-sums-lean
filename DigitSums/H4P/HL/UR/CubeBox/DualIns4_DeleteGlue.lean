import DigitSums.H4P.HL.UR.CubeBox.DualIns4_StepsGlue

/-!
# Q13078 step A (part 2): `delete_GG`, block deletion with the glued retained product

The retained part is `gG = ∏_{(w,B) glued} phi_{(w,B)}`, so no offset hypothesis is needed here.
(`GluedOffsets` is only needed to identify the cube of `gG` with a cube of `g`.)
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQ

open H4.Int H4.IntP

noncomputable section

/-- the retained glued block: product of the factors `(w, B)` with `a_w = a_0`. -/
def claimPQ_block_deletion_gG (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (γ ℓ : ℝ) :
    ℤ → ℂ := fun z =>
  ∏ p ∈ ((Finset.univ : Finset (Fin N → Bool)) ×ˢ (IntQ.C2.endpts ct) ℓ).filter
    (fun p => claimPQ_block_deletion_a ct sp p.1 = claimPQ_block_deletion_a ct sp (fun _ => false)
      ∧ p.2 = (IntQ.C2.B ct)), claimPQ_block_deletion_phi ct sp γ ℓ p z


open scoped Classical in
/-- (a) PROVED from the guard cost and the algebra (block factorization `claimPQ_block_deletion_F0_eq`,
multiplicativity `claim_block_deletion_cube_prod`, pairing `claim_block_deletion_cube_cancel`):
INT §8 ¶1–2, "Delete every block except the retained one by a separate differencing step in y".
For every pair of draw vectors in the support of the laws, the cube of the digit part `F0` agrees
with the cube of the retained block `g` up to a power. -/
theorem claimPQ_block_deletion_delete_GG (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9glue (cts ν K) ℓ sp →
    ∀ τ ∈ Fintype.piFinset (claimPQ_block_deletion_TG (cts ν K) sp ℓ ρ D),
    ∀ τ' ∈ Fintype.piFinset (claimPQ_block_deletion_TG (cts ν K) sp ℓ ρ D),
      ‖avg (cts ν K).Y (claim_block_deletion_cube _ (τ - τ')
          (claimPQ_block_deletion_F0 (cts ν K) sp γ))‖
        ≤ ‖avg (cts ν K).Y (claim_block_deletion_cube _ (τ - τ')
            (claimPQ_block_deletion_gG (cts ν K) sp γ ℓ))‖ + C * ((b : ℝ) ^ ν) ^ (-c))) := by
  refine pregimeQ_mono (pregimeQ_and (claimPQ_block_deletion_guard_G b hb P hd hlead γ hγ D ue hue)
    (claimPQ_block_deletion_Bmem b hb P hd ue hue)) ?_
  rintro pr ⟨hG, hBm⟩ ν1 bands hbands
  obtain ⟨ℓ0, hℓ0, HG⟩ := hG ν1 bands hbands
  have HB := hBm ν1 bands hbands
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨c, hc, C, hC, ν0, HG'⟩ := HG ℓ hℓ hℓ' Nmax ρ hρ hρ'
  obtain ⟨νB, HB'⟩ := HB ℓ hℓ
  refine ⟨c, hc, 2 * C, by positivity, max ν0 νB, ?_⟩
  intro ν hν K hK N hN sp hp τ hτ τ' hτ'
  have hbad := HG' ν (le_trans (le_max_left _ _) hν) K hK N hN sp hp
    τ hτ τ' hτ'
  have hBmem := (HB' ν (le_trans (le_max_right _ _) hν) K hK).2
  have hbct : 2 ≤ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b := hb
  have hφn : ∀ p z, ‖claimPQ_block_deletion_phi (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp γ ℓ p z‖ = 1 :=
    fun p z => by simp only [claimPQ_block_deletion_phi, GCSAux.norm_cpow, H4.norm_e]
  have hsplit := claimPQ_block_deletion_F0_eq (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) hbct sp γ ℓ
  have hF0n : ∀ z, ‖claimPQ_block_deletion_F0 (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp γ z‖ ≤ 1 :=
    fun z => by rw [hsplit, norm_prod]; exact le_of_eq (Finset.prod_eq_one fun p _ => hφn p z)
  have hgn : ∀ z, ‖claimPQ_block_deletion_gG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp γ ℓ z‖ ≤ 1 :=
    fun z => by unfold claimPQ_block_deletion_gG; rw [norm_prod]; exact le_of_eq (Finset.prod_eq_one fun p _ => hφn p z)
  have key := claim_block_deletion_avg_close _ _ _
    (claim_block_deletion_cube_norm _ (τ - τ') _ hF0n) (claim_block_deletion_cube_norm _ (τ - τ') _ hgn)
    _ ?_ _ hbad (by positivity)
  · linarith
  intro y hyY hy
  rw [show claimPQ_block_deletion_F0 (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp γ = fun z => _ from
    funext hsplit, claim_block_deletion_cube_prod, ← Finset.prod_filter_mul_prod_filter_not _
    (fun p => claimPQ_block_deletion_a (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp p.1 = claimPQ_block_deletion_a (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp (fun _ => false) ∧ p.2 = (IntQ.C2.B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)))]
  have hone : ∀ p ∈ ((Finset.univ : Finset (Fin N → Bool)) ×ˢ (IntQ.C2.endpts (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) ℓ).filter
      (fun p => ¬ (claimPQ_block_deletion_a (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp p.1 = claimPQ_block_deletion_a (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp (fun _ => false) ∧ p.2 = (IntQ.C2.B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)))),
      claim_block_deletion_cube _ (τ - τ')
        (claimPQ_block_deletion_phi (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp γ ℓ p) y = 1 := by
    intro p hpdel
    have hpdel' : p ∈ claimPQ_block_deletion_delG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ := by
      exact hpdel
    have hmem : some p ∈ claimPQ_block_deletion_stepsG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ D := by
      unfold claimPQ_block_deletion_stepsG
      exact List.mem_append_left _ (List.mem_map.2 ⟨p, Finset.mem_toList.2 hpdel', rfl⟩)
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 hmem
    refine claim_block_deletion_cube_cancel _ (τ - τ') _ (hφn p) j y fun S hS => ?_
    by_contra hne
    exact hy (Finset.mem_filter.2 ⟨Finset.mem_range.2 hyY, p, hpdel', j, hj, S, hS, hne⟩)
  rw [Finset.prod_eq_one hone, mul_one]
  unfold claimPQ_block_deletion_gG
  rw [claim_block_deletion_cube_prod]


/-- `uniform` for the glued retained product, under the cube identification `hcube`: the cube of
`gG` along `h` equals the cube of the single block `g` along `K'` directions `h'` (for the extended
cube: `h' = (h, s)`).  This is `uniform_glue` read through `hcube`. -/
theorem claimPQ_block_deletion_uniform_GG (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ}
    (sp : claimPQ_block_deletion_Smp N) (γ ℓ θ : ℝ) (hθ : 0 < θ) (hℓ0 : 0 < ℓ)
    (hℓ : ℓ ≤ 1 / 100)
    (hLX : ((ct.b : ℝ) ^ ct.ν) ^ θ ≤ (ct.L ℓ : ℝ)) (hYX : ((ct.b : ℝ) ^ ct.ν) ^ θ ≤ (ct.Y : ℝ))
    (hlB : ct.lexp ℓ ≤ (IntQ.C2.B ct)) (hBA : (IntQ.C2.B ct) ≤ ct.A)
    (hprevB : IntQ.block_deletion_prev ct ℓ (IntQ.C2.B ct) = (IntQ.C2.B ct) - ct.lexp ℓ)
    (hBE : (IntQ.C2.B ct) ∈ (IntQ.C2.endpts ct) ℓ)
    (hp : claimPQ_block_deletion_T9glue ct ℓ sp) (K K' : ℕ) (h : Fin K → ℤ) (h' : Fin K' → ℤ)
    (hcube : ∀ y : ℤ, claim_block_deletion_cube K h (claimPQ_block_deletion_gG ct sp γ ℓ) y =
      claim_block_deletion_cube K' h' (claimPQ_block_deletion_g ct sp γ ℓ) y) :
    ‖avg ct.Y (claim_block_deletion_cube K h (claimPQ_block_deletion_gG ct sp γ ℓ))‖
      ≤ ‖claim_block_deletion_Phi ct.b γ (ct.lexp ℓ) K' (claimPQ_block_deletion_alpha ct sp h')‖
        + 2 ^ (K' + 1) * 14 * ((ct.b : ℝ) ^ ct.ν) ^ (-(θ / 4)) := by
  have e : claim_block_deletion_cube K h (claimPQ_block_deletion_gG ct sp γ ℓ) =
      claim_block_deletion_cube K' h' (claimPQ_block_deletion_g ct sp γ ℓ) := funext hcube
  rw [e]
  exact claimPQ_block_deletion_uniform_glue ct hb sp γ ℓ θ hθ hℓ0 hℓ hLX hYX hlB hBA hprevB hBE hp K' h'

end

end H4.IntPQ

#print axioms H4.IntPQ.claimPQ_block_deletion_delete_GG
#print axioms H4.IntPQ.claimPQ_block_deletion_uniform_GG
