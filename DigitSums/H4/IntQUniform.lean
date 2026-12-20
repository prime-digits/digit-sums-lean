import DigitSums.H4.IntQuadSkeleton
import DigitSums.H4.IntQC_separation_exists
import DigitSums.H4.IntQC_bands_exist
import DigitSums.H4.IntUniform

/-!
# G2 for degree 2 (App. G plan): the quadratic INT assembly with savings chosen before `P`

Port of `H4.IntQ.integers_quadratic_from_claims` (`IntQuadSkeleton`) to the uniform form of
`H4.IntU` (`IntUniform`): every saving is chosen before `P`; only `C_P`, the bands, the thresholds
`ν₀` and the constants `C` come after `P`.

* `RegimeQU d Φ`: `RegimeQ`'s order of choices without `P` and `C_P` (`SepOKQ`, `C_P` slot `0`).
* `H4.IntU.ForPU b d pr Ψ` (degree-generic, reused): `∀ P` of degree `d`, lead `> 0`, `∀ C_P`
  valid for `P`, every band family.
* uniform claims as closed `Prop`s: `SamplingQU`, `HighQU`, `Eq9QU`, `BlockDelQU`, `LawMassQU`;
  `LowQU` (the low word) and `LGrowthQU` are PROVED from them / outright.
* `integers_quadratic_uniform_of_claims`: `∃ c > 0, ∀ P (deg 2, lead > 0), ∃ C ν₀, …` — the bound
  of `H4.integers_quadratic` with `c` before `P`.
-/

open Finset Polynomial
open scoped Classical

namespace H4.IntQU

open H4.Int (Prm Bands lam Aex Dl lmax HaightOK CPOK BandsOK Ctx Sched cubeCarry ForBands
  claim_haight_exists claim_CP_exists final_bound terminal_uniform pow_le_of_le_one')
open H4.IntQ
open H4.IntU (withCP ForPU)

/-- `RegimeQ`'s order of choices without `P` and `C_P` (the `C_P` slot is `0`). -/
def RegimeQU (d : ℕ) (Φ : Prm → Prop) : Prop :=
  ∀ m E, HaightOK d m E → ∀ a0 c0 : ℝ, ∀ l' : ℕ,
    lam d ≤ a0 → a0 ≤ 2 * lam d → 0 < c0 → SepOKQ d m E a0 c0 l' →
    ∃ k0 : ℕ, ∀ k, k0 ≤ k → l' ≤ k → ∃ η0 : ℝ, 0 < η0 ∧ ∀ η1 : ℝ, 0 < η1 → η1 < η0 →
      ∃ χ0 : ℝ, 0 < χ0 ∧ ∀ χ : ℝ, 0 < χ → χ < χ0 → Φ ⟨m, E, a0, k, 0, η1, χ⟩

theorem regimeQU_and {d : ℕ} {Φ Ψ : Prm → Prop} (h1 : RegimeQU d Φ) (h2 : RegimeQU d Ψ) :
    RegimeQU d (fun pr => Φ pr ∧ Ψ pr) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k1, hk1⟩ := h1 m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k2, hk2⟩ := h2 m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨max k1 k2, fun k hk hl => ?_⟩
  obtain ⟨e1, he1, H1⟩ := hk1 k (le_of_max_le_left hk) hl
  obtain ⟨e2, he2, H2⟩ := hk2 k (le_of_max_le_right hk) hl
  refine ⟨min e1 e2, lt_min he1 he2, fun η1 hη hη' => ?_⟩
  obtain ⟨x1, hx1, G1⟩ := H1 η1 hη (lt_of_lt_of_le hη' (min_le_left _ _))
  obtain ⟨x2, hx2, G2⟩ := H2 η1 hη (lt_of_lt_of_le hη' (min_le_right _ _))
  exact ⟨min x1 x2, lt_min hx1 hx2, fun χ hχ hχ' =>
    ⟨G1 χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _)),
      G2 χ hχ (lt_of_lt_of_le hχ' (min_le_right _ _))⟩⟩

theorem regimeQU_mono {d : ℕ} {Φ Ψ : Prm → Prop} (h : RegimeQU d Φ)
    (hm : ∀ pr, Φ pr → Ψ pr) : RegimeQU d Ψ := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := h m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2
  exact ⟨χ0, hχ0, fun χ h3 h4 => hm _ (G χ h3 h4)⟩

theorem regimeQU_pick {d : ℕ} {Φ : Prm → Prop} (h : RegimeQU d Φ) (m : ℕ) (E : Finset ℕ)
    (hE : HaightOK d m E) (a0 c0 : ℝ) (l' : ℕ) (ha1 : lam d ≤ a0) (ha2 : a0 ≤ 2 * lam d)
    (hc0 : 0 < c0) (hs : SepOKQ d m E a0 c0 l') :
    ∃ pr : Prm, Φ pr ∧ pr.m = m ∧ pr.E = E ∧ pr.a0 = a0 ∧ 1 ≤ pr.k := by
  obtain ⟨k0, hk⟩ := h m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨η0, hη0, H⟩ := hk (max k0 (max l' 1)) (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨χ0, hχ0, G⟩ := H (η0 / 2) (half_pos hη0) (by linarith)
  exact ⟨_, G (χ0 / 2) (half_pos hχ0) (by linarith), rfl, rfl, rfl,
    le_trans (le_max_right _ _) (le_max_right _ _)⟩

/-! ## Uniform claims (closed `Prop`s; each is `claimQ_*` with its saving moved before `P`) -/

/-- `claimQ_sampling` with its saving before `P`. -/
def SamplingQU (b : ℕ) (γ : ℝ) (D : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ∃ c : ℝ, 0 < c ∧ ForPU b 2 pr (fun P cts => ∃ C : ℝ, 0 ≤ C ∧
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ Rp : ℝ[X], Rp.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + Rp.eval (n : ℝ))‖
          ≤ 4 * (b : ℝ) ^ ν * C2.model (cts ν) γ Rp a a' + C * ((b : ℝ) ^ ν) ^ (1 - c)))

/-- `claimQ_high_bands_deleted` with `p`, `Nmax` and its saving before `P`. -/
def HighQU (b : ℕ) (γ : ℝ) (D : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ∃ p : ℕ, 1 ≤ p ∧ ∃ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧
    ForPU b 2 pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν → ∀ Rp : ℝ[X], Rp.natDegree ≤ D →
        ∃ N ≤ Nmax, ∃ s : Sched (cts ν).H N, (cts ν).SchedOK s ∧
          (C2.model (cts ν) γ Rp a a') ^ p
            ≤ C * C2.term (cts ν) s γ Rp + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `claimQ_low_word` with its saving before `P` (PROVED below from `Eq9QU`, `BlockDelQU`,
`LawMassQU`). -/
def LowQU (b : ℕ) (γ : ℝ) (D : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ForPU b 2 pr (fun _ cts => ∃ C : ℝ,
    0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], Rp.natDegree ≤ D →
      ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
        C2.term (cts ν) s γ Rp ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `claimQ_eq9` (failing samples): `ℓ0` and the saving before `P`. -/
def Eq9QU (b : ℕ) (γ : ℝ) : Prop :=
  RegimeQU 2 (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 → ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧
    ForPU b 2 pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
        C2.failMass (cts ν) s ℓ ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `claimQ_block_deletion`: `ℓ0`, `Kmax` and the saving before `P`. -/
def BlockDelQU (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∃ Kmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ∃ c : ℝ, 0 < c ∧
    ForPU b 2 pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
        (cts ν).SchedOK s →
        ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ C2.Mset (cts ν), ∀ u ∈ (cts ν).ubox,
        ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, C2.pass9 (cts ν) s ℓ x M u t t' →
          ∃ K', 1 ≤ K' ∧ K' ≤ Kmax ∧
            ((cts ν).tmean s γ Rp x M u t t') ^ (2 ^ K')
              ≤ C * ((cts ν).L ℓ : ℝ) ^ ((K' : ℝ) * ρ) *
                  ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
                    cubeCarry b hb γ ((cts ν).lexp ℓ) K' (fun ω => (κ ω : ℕ))
                + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `claimQ_law_mass` (no saving; regime choices before `P`). -/
def LawMassQU (b : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ForPU b 2 pr (fun _ cts => ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s → C2.lawMass (cts ν) s ≤ 2))

/-! ## The uniform assembly -/

/-- **G2, degree 2**: the bound of `H4.integers_quadratic` with the saving `c` chosen before `P`,
from the three uniform claims. Separation (`claimQ_separation_exists_holds`), bands
(`claimQ_bands_exist_holds`), Haight, `C_P` and `final_bound` are the proved public lemmas. -/
theorem integers_quadratic_uniform_of_claims (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D : ℕ)
    (hS : SamplingQU b γ D) (hH : HighQU b γ D) (hL : LowQU b γ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff →
      ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) := by
  obtain ⟨m, E, hE⟩ := claim_haight_exists 2 (by norm_num)
  obtain ⟨a0, ha1, ha2, c0, hc0, l', hs⟩ :=
    H4.IntQ.claimQ_separation_exists_holds 2 rfl m E hE
  obtain ⟨pr, ⟨⟨c1, hc1, FS⟩, ⟨p, hp, Nmax, c2, hc2, FH⟩, FL⟩, hm, hEE, ha0, hk⟩ :=
    regimeQU_pick (regimeQU_and hS (regimeQU_and hH hL)) m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨c3, hc3, FL'⟩ := FL Nmax
  have hc' : 0 < min c2 c3 := lt_min hc2 hc3
  refine ⟨min c1 (min c2 c3 / p), lt_min hc1 (div_pos hc' (by exact_mod_cast hp)), ?_⟩
  intro P hPd hlead
  obtain ⟨CP, hCP⟩ := claim_CP_exists b hb P
  have hE' : HaightOK P.natDegree (withCP pr CP).m (withCP pr CP).E := by
    show HaightOK P.natDegree pr.m pr.E
    rw [hm, hEE, hPd]; exact hE
  have ha1' : lam P.natDegree ≤ (withCP pr CP).a0 := by
    show lam P.natDegree ≤ pr.a0
    rw [ha0, hPd]; exact ha1
  have ha2' : (withCP pr CP).a0 ≤ 2 * lam P.natDegree := by
    show pr.a0 ≤ 2 * lam P.natDegree
    rw [ha0, hPd]; exact ha2
  obtain ⟨ν1, bands, hbands⟩ :=
    H4.IntQ.claimQ_bands_exist_holds b hb P hPd (withCP pr CP) hE' ha1' ha2' hk
  obtain ⟨C1, hC1, ν01, hS'⟩ := FS P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2', hC2, ν02, hH'⟩ := FH P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C3, hC3, ν03, hL'⟩ := FL' P hPd hlead CP hCP ν1 bands hbands
  refine ⟨4 * (C2' * C3 + C2') ^ ((p : ℝ)⁻¹) + C1, max ν01 (max ν02 ν03), ?_⟩
  intro ν hν a a' ha ha' R hR
  have hν1 : ν01 ≤ ν := le_trans (le_max_left _ _) hν
  have hν2 : ν02 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν3 : ν03 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hX : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have h1 := hS' ν hν1 a a' ha ha' R hR
  obtain ⟨N, hN, s, hs, h2⟩ := hH' ν hν2 a a' ha ha' R hR
  have h3 := hL' ν hν3 R hR N hN s hs
  have h2' : (C2.model (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) γ R a a') ^ p
      ≤ (C2' * C3 + C2') * ((b : ℝ) ^ ν) ^ (-(min c2 c3)) := by
    have e3 : ((b : ℝ) ^ ν) ^ (-c3) ≤ ((b : ℝ) ^ ν) ^ (-(min c2 c3)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_right c2 c3; linarith)
    have e2 : ((b : ℝ) ^ ν) ^ (-c2) ≤ ((b : ℝ) ^ ν) ^ (-(min c2 c3)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_left c2 c3; linarith)
    have := mul_le_mul_of_nonneg_left h3 hC2
    have := mul_le_mul_of_nonneg_left e3 (mul_nonneg hC2 hC3)
    have := mul_le_mul_of_nonneg_left e2 hC2
    nlinarith
  exact final_bound _ _ _ C1 c1 _ _ p hX hp hC1 (by positivity) h1 h2'

/-! ## `claimQ_L_growth` in uniform form (PROVED) -/

def LGrowthQU (b d : ℕ) : Prop :=
  RegimeQU d (fun pr => ∀ ℓ : ℝ, 0 < ℓ → ∃ θ : ℝ, 0 < θ ∧ ForPU b d pr (fun _ cts =>
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ((b : ℝ) ^ ν) ^ θ ≤ ((cts ν).L ℓ : ℝ)))

/-- **PROVED**: `claim_L_growth` holds in the uniform form (the proof of `H4.Int.claim_L_growth`
with the exponent `θ = (min 1 χ)^{2 Hmax} η₁ ℓ / 2`, `Hmax = ⌈4(d+1)/Δ⌉`, computed before `P`). -/
theorem lGrowthQU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 1 ≤ d) : LGrowthQU b d := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 hη1 _ => ⟨1, one_pos, fun χ hχ _ => ?_⟩⟩⟩
  intro ℓ hℓ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hΔ : 0 < Dl d ⟨m, E, a0, k, 0, η1, χ⟩ := by unfold Dl lam; positivity
  set Hmax : ℕ := ⌈4 * ((d : ℝ) + 1) / Dl d ⟨m, E, a0, k, 0, η1, χ⟩⌉₊ with hHmax
  set χm : ℝ := min 1 χ with hχm
  have hχm0 : 0 < χm := lt_min one_pos hχ
  have hχm1 : χm ≤ 1 := min_le_left _ _
  set ηs : ℝ := χm ^ (2 * Hmax) * η1 with hηs
  have hηs : 0 < ηs := by positivity
  set θ : ℝ := ηs * ℓ / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  refine ⟨θ, hθ0, ?_⟩
  intro P hPd _hlead CP _hCP ν1 bands hbands
  set pr : Prm := withCP ⟨m, E, a0, k, 0, η1, χ⟩ CP with hpr
  have hDl : Dl P.natDegree pr = Dl d ⟨m, E, a0, k, 0, η1, χ⟩ := by rw [hPd]; rfl
  have hHb : ∀ ν, ν1 ≤ ν → CP ≤ ν → 1 ≤ ν → (bands ν).H ≤ Hmax := by
    intro ν hν hCPν hν1
    obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hbands ν hν
    have tele : ∀ n, n < (bands ν).H → ∑ h ∈ Finset.range (n + 1),
        (((bands ν).top h : ℝ) - (bands ν).bot h) = (bands ν).top n - (bands ν).bot 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
        ring
    have hsum := tele ((bands ν).H - 1) (by omega)
    rw [show (bands ν).H - 1 + 1 = (bands ν).H by omega, htop, hbot] at hsum
    have hlow : ∀ h ∈ Finset.range (bands ν).H,
        Dl P.natDegree pr * ν / 4 ≤ ((bands ν).top h : ℝ) - (bands ν).bot h :=
      fun h hh => (hlen h (Finset.mem_range.1 hh)).1
    have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
    rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
    have hCPr : (CP : ℝ) ≤ ν := by exact_mod_cast hCPν
    have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
    have hCPpr : pr.CP = CP := rfl
    rw [hCPpr, hDl, hPd] at hcn
    push_cast at hcn hA
    have key : ((bands ν).H : ℝ) * (Dl d ⟨m, E, a0, k, 0, η1, χ⟩ * ν) ≤
        4 * (((d : ℝ) + 1) * ν) := by
      nlinarith
    have hle : ((bands ν).H : ℝ) ≤ 4 * ((d : ℝ) + 1) / Dl d ⟨m, E, a0, k, 0, η1, χ⟩ := by
      rw [le_div_iff₀ hΔ]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  have hηH : ∀ ν, ν1 ≤ ν → CP ≤ ν → 1 ≤ ν →
      ηs ≤ χ ^ (2 * (bands ν).H) * η1 := by
    intro ν h1 h2 h3
    have hH := hHb ν h1 h2 h3
    apply mul_le_mul_of_nonneg_right _ hη1.le
    calc χm ^ (2 * Hmax) ≤ χm ^ (2 * (bands ν).H) := pow_le_of_le_one' hχm0.le hχm1 (by omega)
      _ ≤ χ ^ (2 * (bands ν).H) := pow_le_pow_left₀ hχm0.le (min_le_right _ _) _
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  have tend : ∀ s : ℝ, 0 < s → ∀ K : ℝ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → K ≤ ((b : ℝ) ^ ν) ^ s := by
    intro s hs K
    have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ s) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hs).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
    exact Filter.eventually_atTop.1 (ht.eventually_ge_atTop K)
  obtain ⟨νa, hνa⟩ := tend ηs hηs 2
  obtain ⟨νc, hνc⟩ := tend θ hθ0 ((2 : ℝ) ^ ℓ * b)
  refine ⟨max (max ν1 (max CP 1)) (max νa νc), fun ν hν => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνc' : νc ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  set ηH : ℝ := χ ^ (2 * (bands ν).H) * η1 with hηHdef
  have hηle : ηs ≤ ηH := hηH ν hν1 hνCP hνone
  have h2 : 2 ≤ X ^ ηs := hνa ν hνa'
  set Y : ℕ := ⌊X ^ ηH⌋₊ with hYdef
  have hXη : X ^ ηs ≤ X ^ ηH := Real.rpow_le_rpow_of_exponent_le hX1 hηle
  have hY : X ^ ηs / 2 ≤ (Y : ℝ) := by
    have := Nat.sub_one_lt_floor (X ^ ηH)
    linarith
  have hYpos : (0 : ℝ) < Y := by linarith
  set n : ℕ := ⌊ℓ * Real.logb b Y⌋₊ with hn
  have hn' : ℓ * Real.logb b Y - 1 ≤ (n : ℝ) := (Nat.sub_one_lt_floor _).le
  have hL : ((b : ℝ) ^ (n : ℕ)) ≥ (Y : ℝ) ^ ℓ / b := by
    rw [← Real.rpow_natCast]
    calc (Y : ℝ) ^ ℓ / b = (b : ℝ) ^ (ℓ * Real.logb b Y - 1) := by
          rw [Real.rpow_sub hb0, Real.rpow_one, mul_comm, Real.rpow_mul hb0.le,
            Real.rpow_logb hb0 hb1.ne' hYpos]
      _ ≤ (b : ℝ) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1.le hn'
  have hYl : (X ^ ηs / 2) ^ ℓ ≤ (Y : ℝ) ^ ℓ := Real.rpow_le_rpow (by positivity) hY hℓ.le
  rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hX0.le] at hYl
  have hc := hνc ν hνc'
  have hsplit : X ^ (ηs * ℓ) = X ^ θ * X ^ θ := by
    rw [← Real.rpow_add hX0]; congr 1; rw [hθ]; ring
  have hgoal : X ^ θ ≤ (b : ℝ) ^ (n : ℕ) := by
    have h2l : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    have hXθ : 0 ≤ X ^ θ := by positivity
    have : X ^ θ * ((2 : ℝ) ^ ℓ * b) ≤ X ^ (ηs * ℓ) := by
      rw [hsplit]; exact mul_le_mul_of_nonneg_left hc hXθ
    have h3 : X ^ θ ≤ X ^ (ηs * ℓ) / 2 ^ ℓ / b := by
      rw [le_div_iff₀ hb0, le_div_iff₀ h2l]; nlinarith
    calc X ^ θ ≤ X ^ (ηs * ℓ) / 2 ^ ℓ / b := h3
      _ ≤ (Y : ℝ) ^ ℓ / b := by gcongr
      _ ≤ _ := hL
  simpa [Ctx.L, Ctx.lexp, Ctx.Y, Ctx.R, Ctx.η, Ctx.H, Ctx.Xr, hpr, withCP] using hgoal

/-! ## The low word in uniform form (PROVED from `Eq9QU`, `BlockDelQU`, `LawMassQU`) -/

set_option maxHeartbeats 2000000 in
/-- **PROVED** (conditional on `Eq9QU`, `BlockDelQU`, `LawMassQU`): `LowQU` (the proof of
`claimQ_low_word_of` with every exponent chosen before `P`). -/
theorem lowQU_of (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (h9U : Eq9QU b γ) (hbdU : BlockDelQU b hb γ D) (hlmU : LawMassQU b) : LowQU b γ D := by
  have hR := regimeQU_and h9U (regimeQU_and hbdU
    (regimeQU_and hlmU (lGrowthQU_holds b hb 2 (by norm_num))))
  intro m Eh hEh a0 c0 l' ha1 ha2 hc0 hsep
  obtain ⟨k0, hk⟩ := hR m Eh hEh a0 c0 l' ha1 ha2 hc0 hsep
  refine ⟨k0, fun k hk0 hl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk0 hl
  refine ⟨η0, hη0, fun η1 hη1a hη1b => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 hη1a hη1b
  refine ⟨χ0, hχ0, fun χ hχa hχb => ?_⟩
  obtain ⟨⟨ℓ0, hℓ0, H9⟩, ⟨ℓ1, hℓ1, HB⟩, hlm, hLg⟩ := G χ hχa hχb
  intro Nmax
  have hℓpos : 0 < min ℓ0 ℓ1 / 2 := half_pos (lt_min hℓ0 hℓ1)
  have hℓ0' : min ℓ0 ℓ1 / 2 < ℓ0 := by have := min_le_left ℓ0 ℓ1; linarith
  have hℓ1' : min ℓ0 ℓ1 / 2 < ℓ1 := by have := min_le_right ℓ0 ℓ1; linarith
  set ℓ := min ℓ0 ℓ1 / 2 with hℓ
  obtain ⟨c9, hc9, H9'⟩ := H9 ℓ hℓpos hℓ0' Nmax
  obtain ⟨Kmax, HB'⟩ := HB ℓ hℓpos hℓ1' Nmax
  obtain ⟨c5, hc5, C5, hC5, HT⟩ := terminal_uniform b hb γ hγ Kmax
  have hρpos : 0 < min (1 / 20) (c5 / (2 * (Kmax + 1))) := lt_min (by norm_num) (by positivity)
  have hρ1 : min (1 / 20) (c5 / (2 * (Kmax + 1))) < 1 / 10 :=
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set ρ := min (1 / 20 : ℝ) (c5 / (2 * (Kmax + 1))) with hρ
  obtain ⟨cB, hcB, HB''⟩ := HB' ρ hρpos hρ1
  obtain ⟨θ, hθ, HL⟩ := hLg ℓ hℓpos
  set Nκ : ℝ := (((Kmax + 1) ^ (2 ^ Kmax) : ℕ) : ℝ) with hNκ
  have hc6 : 0 < min (θ * c5 / 2) cB := lt_min (by positivity) hcB
  set c6 := min (θ * c5 / 2) cB with hc6def
  set q : ℝ := (((2 ^ Kmax : ℕ) : ℝ))⁻¹ with hq
  have hq0 : 0 < q := by positivity
  refine ⟨min c9 (c6 * q), lt_min hc9 (mul_pos hc6 hq0), ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C9, hC9, ν9, H9''⟩ := H9' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨CB, hCB, νB, HB3⟩ := HB'' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL'⟩ := HL P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νM, HM⟩ := hlm P hPd hlead CP hCP ν1 bands hbands Nmax
  dsimp (config := { zeta := false }) only [withCP] at H9'' HB3 HL' HM ⊢
  set pr : Prm := ⟨m, Eh, a0, k, CP, η1, χ⟩ with hpr
  set E : ℝ := CB * Nκ * C5 + CB with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨C9 + 2 * E ^ q, add_nonneg hC9 (by positivity), max ν9 (max νB (max νL νM)), ?_⟩
  intro ν hν Rp hRp N hN s hs
  have hν9 : ν9 ≤ ν := le_trans (le_max_left _ _) hν
  have hνB : νB ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνL : νL ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνM : νM ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  revert s
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  intro s hs
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0 : ℝ) < b := by linarith
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  set ε' : ℝ := (E * X ^ (-c6)) ^ q with hε'
  have hε'0 : 0 ≤ ε' := by positivity
  -- the bound at passing samples
  have hLr : X ^ θ ≤ (ct.L ℓ : ℝ) := HL' ν hνL
  have hXθ : 0 < X ^ θ := by positivity
  have hLr1 : 1 ≤ (ct.L ℓ : ℝ) := le_trans (Real.one_le_rpow hX hθ.le) hLr
  have hLpos : 0 < (ct.L ℓ : ℝ) := by linarith
  have hLb : (ct.L ℓ : ℝ) = (b : ℝ) ^ (ct.lexp ℓ) := by unfold Ctx.L; push_cast; rfl
  have hpass : ∀ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∀ M ∈ C2.Mset ct, ∀ u ∈ ct.ubox,
      ∀ t ∈ ct.tbox s, ∀ t' ∈ ct.tbox s, C2.pass9 ct s ℓ x M u t t' →
        ct.tmean s γ Rp x M u t t' ≤ ε' := by
    intro x hx M hM u hu t ht t' ht' hp
    obtain ⟨K', hK1, hK2, hbd'⟩ := HB3 ν hνB Rp hRp N hN s hs x hx M hM u hu t ht t' ht' hp
    -- sum over carry arrays
    have hsum : ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
        cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ))
          ≤ Nκ * (C5 * (ct.L ℓ : ℝ) ^ (-c5)) := by
      have hterm : ∀ κ : (Fin K' → Bool) → Fin (K' + 1),
          cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ)) ≤ C5 * (ct.L ℓ : ℝ) ^ (-c5) := by
        intro κ
        refine (HT K' hK1 hK2 (ct.lexp ℓ) _).trans (le_of_eq ?_)
        rw [hLb, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
        congr 2; ring
      refine (Finset.sum_le_card_nsmul _ _ _ fun κ _ => hterm κ).trans ?_
      rw [nsmul_eq_mul, Finset.card_univ]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [hNκ]
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      exact_mod_cast Nat.pow_le_pow_of_le (by omega) (Nat.pow_le_pow_right (by norm_num) hK2)
        |>.trans (Nat.pow_le_pow_left (by omega) _)
    have hK'ρ : (K' : ℝ) * ρ ≤ c5 / 2 := by
      have hK : (K' : ℝ) ≤ Kmax := by exact_mod_cast hK2
      have hρle : ρ ≤ c5 / (2 * (Kmax + 1)) := min_le_right _ _
      have hpos : (0 : ℝ) < 2 * (Kmax + 1) := by positivity
      have : ρ * (2 * (Kmax + 1)) ≤ c5 := by
        have := (le_div_iff₀ hpos).1 hρle; linarith
      nlinarith [hρpos.le]
    have hLρ : (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * (ct.L ℓ : ℝ) ^ (-c5) ≤ X ^ (-c6) := by
      rw [← Real.rpow_add hLpos]
      calc (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ + -c5) ≤ (ct.L ℓ : ℝ) ^ (-(c5 / 2)) :=
            Real.rpow_le_rpow_of_exponent_le hLr1 (by linarith)
        _ ≤ (X ^ θ) ^ (-(c5 / 2)) := Real.rpow_le_rpow_of_nonpos hXθ hLr (by linarith)
        _ = X ^ (-(θ * c5 / 2)) := by rw [← Real.rpow_mul hX0.le]; congr 1; ring
        _ ≤ X ^ (-c6) := Real.rpow_le_rpow_of_exponent_le hX
            (by have := min_le_left (θ * c5 / 2) cB; linarith)
    have hX6b : X ^ (-cB) ≤ X ^ (-c6) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_right (θ * c5 / 2) cB; linarith)
    have h1 := mul_le_mul_of_nonneg_left hsum
      (show 0 ≤ CB * (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) by positivity)
    have h3 := mul_le_mul_of_nonneg_left hLρ (show 0 ≤ CB * Nκ * C5 by positivity)
    have h4 := mul_le_mul_of_nonneg_left hX6b hCB
    have hEX : E * X ^ (-c6) = CB * Nκ * C5 * X ^ (-c6) + CB * X ^ (-c6) := by rw [hE]; ring
    have h2 : CB * (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * (Nκ * (C5 * (ct.L ℓ : ℝ) ^ (-c5)))
        = CB * Nκ * C5 * ((ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * (ct.L ℓ : ℝ) ^ (-c5)) := by ring
    have htm : (ct.tmean s γ Rp x M u t t') ^ (2 ^ K') ≤ E * X ^ (-c6) := by
      rw [hEX]; linarith
    have ht0 : 0 ≤ ct.tmean s γ Rp x M u t t' := norm_nonneg _
    have ht1 := ct.tmean_le_one s γ Rp x M u t t'
    have htm' : (ct.tmean s γ Rp x M u t t') ^ (2 ^ Kmax) ≤ E * X ^ (-c6) :=
      (pow_le_of_le_one' ht0 ht1 (Nat.pow_le_pow_right (by norm_num) hK2)).trans htm
    have hroot := Real.pow_rpow_inv_natCast ht0 (by positivity : (2 ^ Kmax : ℕ) ≠ 0)
    rw [← hroot]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast htm') hq0.le
  have hterm : C2.term ct s γ Rp ≤ C2.failMass ct s ℓ + ε' * C2.lawMass ct s := by
    have hle : C2.term ct s γ Rp ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct,
        ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
          ((if C2.pass9 ct s ℓ x M u t t' then 0 else C2.lawW ct s x M u t t')
            + ε' * C2.lawW ct s x M u t t') := by
      unfold C2.term
      gcongr with x hx M hM u hu t ht t' ht'
      have hw := C2.lawW_nonneg ct s x M u t t'
      have h1 := ct.tmean_le_one s γ Rp x M u t t'
      split_ifs with hp
      · have := hpass x hx M hM u hu t ht t' ht' hp
        nlinarith
      · nlinarith
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hle
    unfold C2.failMass C2.lawMass
    exact hle
  have hfail := H9'' ν hν9 N hN s hs
  have hmass := HM ν hνM N hN s hs
  have hε'eq : ε' = E ^ q * X ^ (-c6 * q) := by
    rw [hε', Real.mul_rpow hE0 (by positivity), ← Real.rpow_mul hX0.le]
  have hc : min c9 (c6 * q) ≤ c9 := min_le_left _ _
  have hc' : min c9 (c6 * q) ≤ c6 * q := min_le_right _ _
  have e9 : X ^ (-c9) ≤ X ^ (-(min c9 (c6 * q))) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have e6 : X ^ (-c6 * q) ≤ X ^ (-(min c9 (c6 * q))) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hEq0 : 0 ≤ E ^ q := by positivity
  have k1 := mul_le_mul_of_nonneg_left e9 hC9
  have k2 := mul_le_mul_of_nonneg_left e6 hEq0
  have k3 := mul_le_mul_of_nonneg_left hmass hε'0
  rw [hε'eq] at k3
  nlinarith

/-! ## The uniform assembly from the open uniform nodes -/

/-- **G2, degree 2, current state**: the quadratic integer bound with `c` before `P`, from
`SamplingQU`, `HighQU`, `Eq9QU`, `BlockDelQU`, `LawMassQU` (low word and `L` growth proved). -/
theorem integers_quadratic_uniform_of_open (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (hS : SamplingQU b γ D) (hH : HighQU b γ D) (h9 : Eq9QU b γ) (hbd : BlockDelQU b hb γ D)
    (hlm : LawMassQU b) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff →
      ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) :=
  integers_quadratic_uniform_of_claims b hb γ D hS hH (lowQU_of b hb γ hγ D h9 hbd hlm)

end H4.IntQU

#print axioms H4.IntQU.regimeQU_and
#print axioms H4.IntQU.regimeQU_mono
#print axioms H4.IntQU.regimeQU_pick
#print axioms H4.IntQU.integers_quadratic_uniform_of_claims
#print axioms H4.IntQU.lGrowthQU_holds
#print axioms H4.IntQU.lowQU_of
#print axioms H4.IntQU.integers_quadratic_uniform_of_open
