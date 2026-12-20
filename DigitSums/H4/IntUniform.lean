import DigitSums.H4.IntAll

/-!
# G2 (App. G plan): the INT assembly with savings chosen before `P`

`H4.Int.integers_from_claims` picks its saving after `P`, because every INT claim is stated
inside `Regime b P` and `ForBands b P`.  The G2 audit (APPG-PLAN.md §4) found that, in the proofs
read so far, `P` enters only the thresholds `ν₀` (through `C_P`, the leading coefficient and
coefficient sums), never a saving or a regime choice.

This file states the three INT claims the assembly uses with the savings quantified **before**
`P` (`SamplingU`, `HighU`, `LowU`: closed `Prop`s, the open G2 node), with the order of choices
`RegimeU` that no longer mentions `P` or `C_P`, and proves the uniform assembly
`integers_uniform_of_claims` from them (no `sorry`).
-/

open Finset Polynomial
open scoped Classical

namespace H4.IntU

open H4.Int

/-- insert `C_P` into INT choices made before `P`. -/
def withCP (pr : Prm) (CP : ℕ) : Prm := ⟨pr.m, pr.E, pr.a0, pr.k, CP, pr.η1, pr.χ⟩

/-- INT's order of choices without `P` and `C_P`: Haight data and a separated offset (these
depend only on `d`), then `k` large, `η₁` small, `χ` small. The `C_P` slot is `0`. -/
def RegimeU (d : ℕ) (Φ : Prm → Prop) : Prop :=
  ∀ m E, HaightOK d m E → ∀ a0 c0 : ℝ, ∀ l' : ℕ,
    lam d ≤ a0 → a0 ≤ 2 * lam d → 0 < c0 → SepOK d m E a0 c0 l' →
    ∃ k0 : ℕ, ∀ k, k0 ≤ k → l' ≤ k → ∃ η0 : ℝ, 0 < η0 ∧ ∀ η1 : ℝ, 0 < η1 → η1 < η0 →
      ∃ χ0 : ℝ, 0 < χ0 ∧ ∀ χ : ℝ, 0 < χ → χ < χ0 → Φ ⟨m, E, a0, k, 0, η1, χ⟩

theorem regimeU_and {d : ℕ} {Φ Ψ : Prm → Prop} (h1 : RegimeU d Φ) (h2 : RegimeU d Ψ) :
    RegimeU d (fun pr => Φ pr ∧ Ψ pr) := by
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

theorem regimeU_pick {d : ℕ} {Φ : Prm → Prop} (h : RegimeU d Φ) (m : ℕ) (E : Finset ℕ)
    (hE : HaightOK d m E) (a0 c0 : ℝ) (l' : ℕ) (ha1 : lam d ≤ a0) (ha2 : a0 ≤ 2 * lam d)
    (hc0 : 0 < c0) (hs : SepOK d m E a0 c0 l') :
    ∃ pr : Prm, Φ pr ∧ pr.m = m ∧ pr.E = E ∧ pr.a0 = a0 ∧ 1 ≤ pr.k := by
  obtain ⟨k0, hk⟩ := h m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨η0, hη0, H⟩ := hk (max k0 (max l' 1)) (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨χ0, hχ0, G⟩ := H (η0 / 2) (half_pos hη0) (by linarith)
  exact ⟨_, G (χ0 / 2) (half_pos hχ0) (by linarith), rfl, rfl, rfl,
    le_trans (le_max_right _ _) (le_max_right _ _)⟩

/-- for every `P` of degree `d` with positive leading coefficient, every `C_P` valid for it and
every band family: the place where `P` enters, after the savings. -/
def ForPU (b d : ℕ) (pr : Prm) (Ψ : ℤ[X] → (ℕ → Ctx) → Prop) : Prop :=
  ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → ∀ CP : ℕ, CPOK b P CP →
    ForBands b P (withCP pr CP) (Ψ P)

/-- `claim_sampling` with its saving before `P` (open G2 node). -/
def SamplingU (b d : ℕ) (γ : ℝ) (D : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ c : ℝ, 0 < c ∧ ForPU b d pr (fun P cts => ∃ C : ℝ, 0 ≤ C ∧
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ Rp : ℝ[X], Rp.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + Rp.eval (n : ℝ))‖
          ≤ 4 * (b : ℝ) ^ ν * (cts ν).model γ Rp a a' + C * ((b : ℝ) ^ ν) ^ (1 - c)))

/-- `claim_high_bands_deleted` with `p`, `Nmax` and its saving before `P` (open G2 node). -/
def HighU (b d : ℕ) (γ : ℝ) (D : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ p : ℕ, 1 ≤ p ∧ ∃ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν → ∀ Rp : ℝ[X], Rp.natDegree ≤ D →
        ∃ N ≤ Nmax, ∃ s : Sched (cts ν).H N, (cts ν).SchedOK s ∧
          ((cts ν).model γ Rp a a') ^ p ≤ C * (cts ν).term s γ Rp + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `claim_low_word` with its saving before `P` (open G2 node). -/
def LowU (b d : ℕ) (γ : ℝ) (D : ℕ) : Prop :=
  RegimeU d (fun pr => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ForPU b d pr (fun _ cts => ∃ C : ℝ,
    0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], Rp.natDegree ≤ D →
      ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
        (cts ν).term s γ Rp ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- **G2 assembly**: the INT bound (1) with the saving `c` chosen before `P`, from the three
uniform claims.  Everything else it uses is proved in `IntAll` (Haight, separation, `C_P`,
bands, `final_bound`). -/
theorem integers_uniform_of_claims (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (D : ℕ)
    (hS : SamplingU b d γ D) (hH : HighU b d γ D) (hL : LowU b d γ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) := by
  obtain ⟨m, E, hE⟩ := claim_haight_exists d (by omega)
  obtain ⟨a0, ha1, ha2, c0, hc0, l', hs⟩ := claim_separation_exists d hd m E hE
  obtain ⟨pr, ⟨⟨c1, hc1, FS⟩, ⟨p, hp, Nmax, c2, hc2, FH⟩, FL⟩, hm, hEE, ha0, hk⟩ :=
    regimeU_pick (regimeU_and hS (regimeU_and hH hL)) m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨c3, hc3, FL'⟩ := FL Nmax
  have hc' : 0 < min c2 c3 := lt_min hc2 hc3
  refine ⟨min c1 (min c2 c3 / p), lt_min hc1 (div_pos hc' (by exact_mod_cast hp)), ?_⟩
  intro P hPd hlead
  obtain ⟨CP, hCP⟩ := claim_CP_exists b hb P
  have hd' : 3 ≤ P.natDegree := hPd ▸ hd
  have hE' : HaightOK P.natDegree (withCP pr CP).m (withCP pr CP).E := by
    show HaightOK P.natDegree pr.m pr.E
    rw [hm, hEE, hPd]; exact hE
  have ha1' : lam P.natDegree ≤ (withCP pr CP).a0 := by
    show lam P.natDegree ≤ pr.a0
    rw [ha0, hPd]; exact ha1
  have ha2' : (withCP pr CP).a0 ≤ 2 * lam P.natDegree := by
    show pr.a0 ≤ 2 * lam P.natDegree
    rw [ha0, hPd]; exact ha2
  obtain ⟨ν1, bands, hbands⟩ := claim_bands_exist b hb P hd' (withCP pr CP) hE' ha1' ha2' hk
  obtain ⟨C1, hC1, ν01, hS'⟩ := FS P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, ν02, hH'⟩ := FH P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C3, hC3, ν03, hL'⟩ := FL' P hPd hlead CP hCP ν1 bands hbands
  refine ⟨4 * (C2 * C3 + C2) ^ ((p : ℝ)⁻¹) + C1, max ν01 (max ν02 ν03), ?_⟩
  intro ν hν a a' ha ha' R hR
  have hν1 : ν01 ≤ ν := le_trans (le_max_left _ _) hν
  have hν2 : ν02 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν3 : ν03 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hX : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have h1 := hS' ν hν1 a a' ha ha' R hR
  obtain ⟨N, hN, s, hs, h2⟩ := hH' ν hν2 a a' ha ha' R hR
  have h3 := hL' ν hν3 R hR N hN s hs
  have h2' : ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).model γ R a a') ^ p
      ≤ (C2 * C3 + C2) * ((b : ℝ) ^ ν) ^ (-(min c2 c3)) := by
    have e3 : ((b : ℝ) ^ ν) ^ (-c3) ≤ ((b : ℝ) ^ ν) ^ (-(min c2 c3)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_right c2 c3; linarith)
    have e2 : ((b : ℝ) ^ ν) ^ (-c2) ≤ ((b : ℝ) ^ ν) ^ (-(min c2 c3)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_left c2 c3; linarith)
    have := mul_le_mul_of_nonneg_left h3 hC2
    have := mul_le_mul_of_nonneg_left e3 (mul_nonneg hC2 hC3)
    have := mul_le_mul_of_nonneg_left e2 hC2
    nlinarith
  exact final_bound _ _ _ C1 c1 _ _ p hX hp hC1 (by positivity) h1 h2'

/-! ### First claim in uniform form: `claim_L_growth` (recipe check) -/

/-- `claim_L_growth` with its exponent `θ` chosen before `P`. -/
def LGrowthU (b d : ℕ) : Prop :=
  RegimeU d (fun pr => ∀ ℓ : ℝ, 0 < ℓ → ∃ θ : ℝ, 0 < θ ∧ ForPU b d pr (fun _ cts =>
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ((b : ℝ) ^ ν) ^ θ ≤ ((cts ν).L ℓ : ℝ)))

/-- **PROVED**: `claim_L_growth` holds in the uniform form (the proof of `H4.Int.claim_L_growth`
with the exponent `θ = (min 1 χ)^{2 Hmax} η₁ ℓ / 2`, `Hmax = ⌈4(d+1)/Δ⌉`, computed before `P`). -/
theorem lGrowthU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) : LGrowthU b d := by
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

/-! ### `claim_eq6` in uniform form (recipe, mechanical port of `claim_eq6_proof`) -/

/-- `claim_eq6` with its regime choices before `P` (it has no saving). -/
def Eq6U (b d : ℕ) : Prop :=
  RegimeU d (fun pr => ForPU b d pr (fun P cts => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ x : ℤ, 0 ≤ x → x < 4 * ((cts ν).Xn : ℤ) → ∀ M ∈ (cts ν).Mset, (cts ν).W 1 x M ≠ 0 →
      ∀ h : Fin (cts ν).H, ∀ (u : Fin (cts ν).H → ℤ) (y : ℤ),
        (∀ i, (|u i| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        (|y| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10) →
        let z : ℤ := x + ∑ i : Fin (cts ν).H, (if i = h then 0 else (cts ν).q i M * u i)
          + ((cts ν).Q : ℤ) * y
        dist1 (((P.eval (z + (cts ν).q h M * u h) - P.eval z
            - (cts ν).q h M * u h * (derivative P).eval z : ℤ) : ℝ) / (b : ℝ) ^ ((cts ν).bd.p h))
          ≤ ((b : ℝ) ^ ν) ^ (-(15 * (cts ν).Δ))))

theorem eq6U_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) : Eq6U b d := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  have hm2 : 2 ≤ m := claim_eq6_m_ge _ m E hd hE
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlam : 0 < lam d := by unfold lam; positivity
  set K : ℝ := 2 * lam d * ((d : ℝ) + 15) / c0 with hK
  refine ⟨⌈K⌉₊, fun k hk hl' => ⟨1, one_pos, fun η1 hη1 _ => ⟨1, one_pos, fun χ hχ _ => ?_⟩⟩⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  dsimp (config := { zeta := false }) only [withCP] at hbands ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hmk : (0 : ℝ) < (m : ℝ) ^ k := by positivity
  have hΔdef : Dl P.natDegree pr = 2 * lam P.natDegree / (m : ℝ) ^ k := rfl
  have hΔ : 0 < Dl P.natDegree pr := by rw [hΔdef]; positivity
  have hkK : K < (m : ℝ) ^ k := by
    have h1 : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ k ≤ (m : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hmR k
    have h3 : K ≤ (k : ℝ) := (Nat.le_ceil K).trans (by exact_mod_cast hk)
    linarith
  have hgap : (P.natDegree : ℝ) * Dl P.natDegree pr / 10 + 15 * Dl P.natDegree pr < c0 := by
    have h1 : 2 * lam P.natDegree * ((P.natDegree : ℝ) + 15) < (m : ℝ) ^ k * c0 :=
      (div_lt_iff₀ hc0).1 hkK
    have h2 : Dl P.natDegree pr * ((P.natDegree : ℝ) + 15) < c0 := by
      rw [hΔdef, div_mul_eq_mul_div, div_lt_iff₀ hmk]
      linarith
    have h3 : (P.natDegree : ℝ) * Dl P.natDegree pr ≥ 0 := by positivity
    nlinarith
  set Δ : ℝ := Dl P.natDegree pr with hΔset
  set Hmax : ℕ := ⌈4 * ((P.natDegree : ℝ) + 1) / Δ⌉₊ with hHmax
  set KP : ℝ := claim_eq6_KP P with hKPdef
  have hKP0 : 0 ≤ KP := claim_eq6_KP_nonneg P
  set K0 : ℝ := (P.natDegree : ℝ) * ((P.natDegree : ℝ) * (((Hmax : ℝ) + 1) ^ P.natDegree)) with hK0
  have hK00 : 0 ≤ K0 := by positivity
  set K1 : ℝ := K0 * P.natDegree with hK1
  set K2 : ℝ := K0 * P.natDegree * 2 ^ P.natDegree * KP with hK2
  have hK1p : 0 ≤ K1 := by positivity
  have hK2p : 0 ≤ K2 := by positivity
  obtain ⟨νa, hνa⟩ := claim_eq6_tend b hb (4.8 * Δ) (by positivity) (2 * K1)
  obtain ⟨νb, hνb⟩ := claim_eq6_tend b hb (c0 - (P.natDegree : ℝ) * Δ / 10 - 15 * Δ)
    (by linarith) (2 * K2)
  obtain ⟨νc, hνc⟩ : ∃ νc : ℕ, ∀ ν : ℕ, νc ≤ ν → ((P.natDegree : ℝ) + 1) < c0 * ν := by
    refine ⟨⌈((P.natDegree : ℝ) + 1) / c0⌉₊ + 1, fun ν hν => ?_⟩
    have h1 : ((P.natDegree : ℝ) + 1) / c0 ≤ ⌈((P.natDegree : ℝ) + 1) / c0⌉₊ := Nat.le_ceil _
    have h2 : (⌈((P.natDegree : ℝ) + 1) / c0⌉₊ : ℝ) + 1 ≤ ν := by exact_mod_cast hν
    have := (div_le_iff₀ hc0).1 h1
    nlinarith
  refine ⟨max (max ν1 (max CP 1)) (max νa (max νb νc)),
    fun ν hν x hx0 hx4 M hM hW h u y hu hy' => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνb' : νb ≤ ν :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hν
  have hνc' : νc ≤ ν :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hν
  have hband := hbands ν hν1
  have hH : (bands ν).H ≤ Hmax := claim_eq6_Hbound P pr ν (bands ν) hνone hνCP hΔ hband
  have hex := fun i : Fin (bands ν).H => (hband.2.2.2.2 i i.2).2.2.2.2
  choose ll hll0 hll1 ee hee ee' hee' hpe hae using hex
  have hppos : ∀ i : Fin (bands ν).H, 0 < (bands ν).p i := by
    intro i
    obtain ⟨hl1, _, hl3, _⟩ := hband.2.2.2.2 i i.2
    have h1 : (0 : ℝ) < Dl P.natDegree pr * ν / 4 := by
      have : (0 : ℝ) < ν := by exact_mod_cast hνone
      positivity
    have h2 : (bands ν).bot i < (bands ν).top i := by
      exact_mod_cast (by linarith : ((bands ν).bot i : ℝ) < (bands ν).top i)
    omega
  have hy : claim_eq6_Hyps (⟨b, P, pr, ν, bands ν⟩ : Ctx) c0 l' :=
    { hd3 := hd, hb := hb, hν := hνone, hc0 := hc0, hSep := hs, hk := hl', ha1 := ha1,
      hνc := hνc ν hνc', hΔ := hΔ, hm := hE.1, ll := ll, ee := ee, ee' := ee',
      hll := fun i => ⟨hll0 i, hll1 i⟩, hee := hee, hee' := hee', hp := hpe, ha := hae,
      hppos := hppos }
  have hW' : ∀ τ ∈ (⟨b, P, pr, ν, bands ν⟩ : Ctx).active,
      H4.dist1 ((⟨b, P, pr, ν, bands ν⟩ : Ctx).phi τ x M) <
        (⟨b, P, pr, ν, bands ν⟩ : Ctx).sig τ := by
    intro τ hτ
    have h1 := Finset.prod_ne_zero_iff.1 hW τ hτ
    have hpos : 0 < (⟨b, P, pr, ν, bands ν⟩ : Ctx).sig τ := by
      unfold Ctx.sig
      apply Real.rpow_pos_of_pos
      have : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
      unfold Ctx.Xr; simp only; linarith
    rw [one_mul] at h1
    exact claim_eq6_ptent _ _ hpos h1
  have hde : (⟨b, P, pr, ν, bands ν⟩ : Ctx).d = (P.natDegree - 2) + 2 := by
    show P.natDegree = _; omega
  have core := claim_eq6_core (⟨b, P, pr, ν, bands ν⟩ : Ctx) c0 l' hy Hmax hH (P.natDegree - 2) hde
    x hx0 hx4 M hM hW' h u y hu hy'
    ((∑ i : Fin (⟨b, P, pr, ν, bands ν⟩ : Ctx).H, (if i = h then 0 else
        (⟨b, P, pr, ν, bands ν⟩ : Ctx).q i M * u i)) +
      ((⟨b, P, pr, ν, bands ν⟩ : Ctx).Q : ℤ) * y)
    ((⟨b, P, pr, ν, bands ν⟩ : Ctx).q h M * u h) rfl rfl
  intro z
  have hzS : z = x + ((∑ i : Fin (⟨b, P, pr, ν, bands ν⟩ : Ctx).H, (if i = h then 0 else
        (⟨b, P, pr, ν, bands ν⟩ : Ctx).q i M * u i)) +
      ((⟨b, P, pr, ν, bands ν⟩ : Ctx).Q : ℤ) * y) := by
    show (x + _) + _ = _
    rw [add_assoc]
    congr 2
  rw [hzS]
  refine core.trans ?_
  have hfin := claim_eq6_final ((b : ℝ) ^ ν) Δ c0 K1 K2 P.natDegree
    (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))) hΔ hK1p hK2p (hνa ν hνa') (hνb ν hνb')
  have heq : (P.natDegree : ℝ) * ((P.natDegree : ℝ) * (((Hmax : ℝ) + 1) ^ P.natDegree *
      claim_eq6_B (⟨b, P, pr, ν, bands ν⟩ : Ctx) c0)) =
      K1 * ((b : ℝ) ^ ν) ^ (-(19.8 * Δ)) +
        K2 * (((b : ℝ) ^ ν) ^ ((P.natDegree : ℝ) * Δ / 10) * ((b : ℝ) ^ ν) ^ (-c0)) := by
    unfold claim_eq6_B
    have e1 : (⟨b, P, pr, ν, bands ν⟩ : Ctx).d = P.natDegree := rfl
    have e2 : (⟨b, P, pr, ν, bands ν⟩ : Ctx).Xr = (b : ℝ) ^ ν := rfl
    have e3 : (⟨b, P, pr, ν, bands ν⟩ : Ctx).Δ = Δ := rfl
    simp only [e1, e2, e3, hK1, hK2, hK0, hKPdef]
    ring
  exact le_of_eq_of_le heq hfin

example : type_of% @claim_eq6_proof = type_of% @claim_eq6 := rfl


/-! ### `claim_eq4` in uniform form: the leaf lemmas `count`, `mode`, then `variance` -/

theorem eq4_countU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (m : ℕ)
    (E : Finset ℕ) (hE : HaightOK d m E) (a0 : ℝ) (ha1 : lam d ≤ a0)
    (ha2 : a0 ≤ 2 * lam d) :
    ∃ Cρ : ℝ, 0 ≤ Cρ ∧ ∀ P : ℤ[X], P.natDegree = d → ∀ CP : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ η1 χ : ℝ,
      ∀ ν1 : ℕ, ∀ bands : ℕ → Bands,
      (∀ ν, ν1 ≤ ν → BandsOK P ⟨m, E, a0, k, CP, η1, χ⟩ ν (bands ν)) →
      ∃ ν2 : ℕ, ∀ ν, ν2 ≤ ν →
        ∑ τ ∈ (claim_eq4_ct b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν).active,
          10 * ((τ.1 : ℝ) + τ.2.1) * (claim_eq4_ct b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν).Δ
          ≤ Cρ * (1 / 10 : ℝ) ^ k := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam0 : 0 < lam d := by unfold lam; positivity
  have ha0 : 0 ≤ a0 := by linarith
  have hm : 1 ≤ m := hE.1
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set M' := ((nfold E d).image (· % m)).card with hM'
  have hM'm : 10 * d * M' < m := hE.2.2.2.2
  set cL : ℕ := (Icc (0 : ℤ) (lmax d)).card with hcL
  set Cρ : ℝ := ((d : ℝ) + 1) ^ 2 * cL * ((d : ℝ) + 1) * ((d : ℝ) + 2) * (10 * d * (2 * lam d))
    with hCρ
  refine ⟨Cρ, by positivity, fun P hPd CP k hk η1 χ ν1 bands hbands => ?_⟩
  subst hPd
  set d := P.natDegree with hdd
  refine ⟨max ν1 1, fun ν hν => ?_⟩
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  set ct := claim_eq4_ct b P pr bands ν with hct
  have hν1 : ν1 ≤ ν := le_trans (le_max_left _ _) hν
  have hνone : 1 ≤ ν := le_trans (le_max_right _ _) hν
  have hB : BandsOK ct.P ct.pr ct.ν ct.bd := hbands ν hν1
  set mk : ℝ := (m : ℝ) ^ k with hmk
  have hmk0 : 0 < mk := by positivity
  set U : Finset ℕ := (range (d + 1)).biUnion (fun r => nfold (digitSet m E k) r) with hU
  set T : Finset (((ℕ × ℕ) × (ℤ × ℕ)) × ℕ) :=
    ((range (d + 1) ×ˢ range (d + 1)) ×ˢ (Icc (0 : ℤ) (lmax d) ×ˢ U)) ×ˢ range (d + 2) with hT
  set f : (((ℕ × ℕ) × (ℤ × ℕ)) × ℕ) → ℕ × ℕ × ℤ := fun q =>
    (q.1.1.1, q.1.1.2, ⌈(ν : ℝ) * (2 * lam d * q.1.2.1 - q.1.1.1 * a0 - 0.9 * q.1.1.2
      - lam d * q.1.2.2 / mk)⌉ + (q.2 : ℤ)) with hf
  have hsub : ct.slots ⊆ T.image f := by
    intro τ hτ
    obtain ⟨hr2, hrj, l, hl0, hll, σ, hσ, hlo, hhi⟩ :=
      ct.claim_eq4_slot_near hB hνone ha0 hm (by show 1 ≤ P.natDegree; omega) hτ
    have hrj' : τ.1 + τ.2.1 ≤ d := hrj
    set x : ℝ := (ν : ℝ) * (2 * lam d * l - τ.1 * a0 - 0.9 * τ.2.1 - lam d * σ / mk) with hx
    have hlo' : x ≤ τ.2.2 := hlo
    have hhi' : (τ.2.2 : ℝ) ≤ x + ((d : ℝ) + 1) := hhi
    set c := ⌈x⌉ with hc
    have hc1 : c ≤ τ.2.2 := Int.ceil_le.mpr hlo'
    have hc2 : τ.2.2 - c ≤ d + 1 := by
      have h1 : x ≤ (c : ℝ) := Int.le_ceil x
      have h2 : ((τ.2.2 - c : ℤ) : ℝ) ≤ ((d + 1 : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h2
    rw [Finset.mem_image]
    refine ⟨(((τ.1, τ.2.1), (l, σ)), (τ.2.2 - c).toNat), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (show τ.1 < d + 1 by omega),
          Finset.mem_range.mpr (show τ.2.1 < d + 1 by omega)⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hl0, hll⟩,
          Finset.mem_biUnion.mpr ⟨τ.1, Finset.mem_range.mpr (by omega), hσ⟩⟩⟩,
        Finset.mem_range.mpr (show (τ.2.2 - c).toNat < d + 2 by omega)⟩
    · simp only [hf]
      rw [Int.toNat_of_nonneg (by omega)]
      ext
      · rfl
      · rfl
      · simp only [← hc]; ring
  have hcardT : (T.card : ℝ) ≤ ((d : ℝ) + 1) ^ 2 * cL * (((d : ℝ) + 1) * ((d : ℝ) * M') ^ k)
      * ((d : ℝ) + 2) := by
    have hUc : (U.card : ℝ) ≤ ((d : ℝ) + 1) * ((d : ℝ) * M') ^ k := by
      have h1 : U.card ≤ ∑ r ∈ range (d + 1), (nfold (digitSet m E k) r).card :=
        Finset.card_biUnion_le
      have h2 : ∀ r ∈ range (d + 1), (nfold (digitSet m E k) r).card ≤ (d * M') ^ k := by
        intro r hr
        exact nfold_digitSet_card_le m d r k hm (by omega) E hE.2.1 hE.2.2.1
          (by have := Finset.mem_range.mp hr; omega)
      have h3 := h1.trans (Finset.sum_le_sum h2)
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h3
      have : ((U.card : ℕ) : ℝ) ≤ ((d + 1) * (d * M') ^ k : ℕ) := by exact_mod_cast h3
      push_cast at this; exact this
    rw [hT, Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product,
      Finset.card_range, Finset.card_range]
    push_cast
    rw [← hcL]
    have : (0 : ℝ) ≤ cL := Nat.cast_nonneg _
    have : ((d : ℝ) + 1) * ((d : ℝ) + 1) = ((d : ℝ) + 1) ^ 2 := by ring
    calc ((d : ℝ) + 1) * ((d : ℝ) + 1) * ((cL : ℝ) * (U.card : ℝ)) * ((d : ℝ) + 2)
        ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1) * ((cL : ℝ) * (((d : ℝ) + 1) * ((d : ℝ) * M') ^ k))
          * ((d : ℝ) + 2) := by gcongr
      _ = _ := by ring
  have hcardA : (ct.active.card : ℝ) ≤ T.card := by
    have : ct.active.card ≤ T.card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans
        ((Finset.card_le_card hsub).trans Finset.card_image_le)
    exact_mod_cast this
  have hΔ : ct.Δ = 2 * lam d / mk := rfl
  have hterm : ∀ τ ∈ ct.active, 10 * ((τ.1 : ℝ) + τ.2.1) * ct.Δ ≤ 10 * d * (2 * lam d / mk) := by
    intro τ hτ
    have := (ct.claim_eq4_mem_active hτ).2
    have h : (τ.1 : ℝ) + τ.2.1 ≤ d := by exact_mod_cast this
    rw [hΔ]
    have : 0 ≤ 2 * lam d / mk := by positivity
    nlinarith
  calc ∑ τ ∈ ct.active, 10 * ((τ.1 : ℝ) + τ.2.1) * ct.Δ
      ≤ ∑ τ ∈ ct.active, 10 * (d : ℝ) * (2 * lam d / mk) := Finset.sum_le_sum hterm
    _ = (ct.active.card : ℝ) * (10 * d * (2 * lam d / mk)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((d : ℝ) + 1) ^ 2 * cL * (((d : ℝ) + 1) * ((d : ℝ) * M') ^ k) * ((d : ℝ) + 2))
          * (10 * d * (2 * lam d / mk)) := by
        gcongr
        exact hcardA.trans hcardT
    _ = Cρ * (((d : ℝ) * M') ^ k / mk) := by rw [hCρ]; field_simp
    _ ≤ Cρ * (1 / 10 : ℝ) ^ k := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hmk, ← div_pow]
        apply pow_le_pow_left₀ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        have : ((10 * d * M' : ℕ) : ℝ) < m := by exact_mod_cast hM'm
        push_cast at this
        linarith

set_option maxHeartbeats 8000000 in

theorem eq4_modeU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (κ : ℝ) (hκ : 0 < κ) :
    ∃ κ' : ℝ, 0 < κ' ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → ∀ (pr : Prm) (bands : ℕ → Bands) (A ν1 : ℕ),
      (∀ ν, ν1 ≤ ν → (claim_eq4_ct b P pr bands ν).active.card ≤ A ∧
        (claim_eq4_ct b P pr bands ν).claim_eq4_SepD κ) →
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ n ∈ (claim_eq4_ct b P pr bands ν).claim_eq4_box
            ⌊(claim_eq4_ct b P pr bands ν).Xr ^ (κ / 4)⌋₊,
          ¬ (claim_eq4_ct b P pr bands ν).zeroMode n → ∀ n' : _ → ℤ,
          ‖((range (4 * (claim_eq4_ct b P pr bands ν).Xn)).card : ℂ)⁻¹ *
            (((claim_eq4_ct b P pr bands ν).Mset.card : ℂ) ^ 2)⁻¹ *
            ∑ x ∈ range (4 * (claim_eq4_ct b P pr bands ν).Xn),
              ∑ m ∈ (claim_eq4_ct b P pr bands ν).Mset, ∑ m' ∈ (claim_eq4_ct b P pr bands ν).Mset,
                Spec.e ((claim_eq4_ct b P pr bands ν).claim_eq4_Phi n x m -
                  (claim_eq4_ct b P pr bands ν).claim_eq4_Phi n' x m')‖
            ≤ (claim_eq4_ct b P pr bands ν).Xr ^ (-κ') := by
  obtain ⟨C0, K, hC0, hK, IB⟩ := inverse_box 3 d 2 (by norm_num)
  refine ⟨min κ (mu d) / 4 / K, by
    have : 0 < mu d := by
      have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
      unfold mu lam; split_ifs <;> positivity
    positivity, ?_⟩
  intro P hPd hlead pr bands A ν1 hyp
  subst hPd
  have hlead' : (0 : ℝ) < (P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  have hμ : 0 < mu P.natDegree := by
    have hd3 : (3 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
    unfold mu lam; split_ifs <;> positivity
  obtain ⟨νa, ha⟩ := claim_eq4_eventually_large b hb (min κ (mu P.natDegree) / 4 / K) 2 (by positivity)
  obtain ⟨νb, hb'⟩ := claim_eq4_eventually_large b hb (3 * mu P.natDegree / 4) (2 * C0 + 3) (by positivity)
  obtain ⟨νc, hc'⟩ := claim_eq4_eventually_large b hb (κ / 2)
    (2 * C0 * A * (2 ^ P.natDegree * (P.leadingCoeff : ℝ)) + 1) (by positivity)
  obtain ⟨νd, hd'⟩ := claim_eq4_eventually_large b hb (3 * κ / 4) (C0 * 2 ^ P.natDegree + 1) (by positivity)
  refine ⟨max (max ν1 νa) (max (max νb νc) νd), ?_⟩
  intro ν hν n hn hnz n'
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνa : νa ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνb : νb ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hνc : νc ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hνd : νd ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  obtain ⟨hcardA, hsep⟩ := hyp ν hν1
  exact Ctx.claim_eq4_mode_ct (claim_eq4_ct b P pr bands ν) hb hd hlead κ hκ C0 K hC0 hK IB A hcardA hsep
    (ha ν hνa) (hb' ν hνb) (hc' ν hνc) (hd' ν hνd) n hn hnz n'


/-- the variance part of INT (4), uniform form. -/
def Eq4VarU (b d : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ c1 : ℝ, 0 < c1 ∧ ForPU b d pr (fun P cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ w ∈ ({1, 4} : Finset ℝ),
          ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            (((cts ν).Mset.card : ℝ)⁻¹ * ∑ M ∈ (cts ν).Mset, (cts ν).W w x M - (cts ν).Z w) ^ 2
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1)))

theorem eq4_varianceU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) : Eq4VarU b d := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨κ', hκ', Hmode⟩ := eq4_modeU b hb d hd (c0 / 2) (by positivity)
  obtain ⟨Cρ, hCρ, Hcount⟩ := eq4_countU b hb d hd m E hE a0 ha1 ha2
  have hζ0 : 0 < c0 / 2 / 4 := by positivity
  set mn : ℝ := min κ' (c0 / 2 / 4) with hmn
  have hmn0 : 0 < mn := lt_min hκ' hζ0
  have hmn1 : mn ≤ κ' := min_le_left _ _
  have hmn2 : mn ≤ c0 / 2 / 4 := min_le_right _ _
  obtain ⟨k1, hk1⟩ := exists_pow_lt_of_lt_one (show 0 < mn / 16 / (Cρ + 1) by positivity)
    (show (1 / 10 : ℝ) < 1 by norm_num)
  refine ⟨max k1 1, fun k hk hl => ⟨1, one_pos, fun η1 _ _ => ⟨1, one_pos, fun χ _ _ => ?_⟩⟩⟩
  refine ⟨mn / 2, by positivity, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hk1' : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hρk : Cρ * (1 / 10 : ℝ) ^ k ≤ mn / 16 := by
    have h1 : (1 / 10 : ℝ) ^ k ≤ (1 / 10) ^ k1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_left _ _) hk)
    have h2 : (1 / 10 : ℝ) ^ k1 * (Cρ + 1) < mn / 16 := by
      rwa [lt_div_iff₀ (by positivity)] at hk1
    have h3 : (0 : ℝ) ≤ (1 / 10) ^ k := by positivity
    nlinarith
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  obtain ⟨ν2, hcnt⟩ := Hcount P rfl CP k hk1' η1 χ ν1 bands hbands
  obtain ⟨ν3, hsep⟩ := claim_eq4_sepD b hb P hd pr hE ha1 ha2 c0 hc0 l' hs hl hk1' ν1 bands hbands
  have hm1 : 1 ≤ m := hE.1
  have hΔ0 : 0 < Dl P.natDegree pr := by
    unfold Dl lam
    have : (3 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
    have : (1 : ℝ) ≤ (pr.m : ℝ) := by exact_mod_cast hm1
    positivity
  set A : ℕ := ⌈Cρ / (20 * Dl P.natDegree pr)⌉₊ with hA
  have hcard : ∀ ν, max ν2 ν3 ≤ ν → (claim_eq4_ct b P pr bands ν).active.card ≤ A := by
    intro ν hν
    have hsum := hcnt ν (le_trans (le_max_left _ _) hν)
    set ct := claim_eq4_ct b P pr bands ν
    have hΔ : ct.Δ = Dl P.natDegree pr := rfl
    have hlow := Finset.card_nsmul_le_sum ct.active
      (fun τ => 10 * ((τ.1 : ℝ) + τ.2.1) * ct.Δ) (20 * Dl P.natDegree pr) (fun τ hτ => by
        have := (ct.claim_eq4_mem_active hτ).1
        have h2 : (2 : ℝ) ≤ τ.1 := by exact_mod_cast this
        have h3 : (0 : ℝ) ≤ τ.2.1 := Nat.cast_nonneg _
        rw [hΔ]; nlinarith)
    rw [nsmul_eq_mul] at hlow
    have hp : (1 / 10 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hc : (ct.active.card : ℝ) ≤ Cρ / (20 * Dl P.natDegree pr) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    exact_mod_cast hc.trans (Nat.le_ceil _)
  obtain ⟨ν4, Hm⟩ := Hmode P rfl hlead pr bands A (max ν2 ν3)
    (fun ν hν => ⟨hcard ν hν, hsep ν (le_trans (le_max_right _ _) hν)⟩)
  -- smallness of the tent widths
  set q : ℝ := (b : ℝ) ^ (-(20 * Dl P.natDegree pr)) with hq
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by linarith) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb1 (by linarith)
  obtain ⟨ν5, hν5⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 8 by norm_num) hq1
  set C : ℝ := 1 with hCdef
  have hC : (0 : ℝ) ≤ C := zero_le_one
  refine ⟨2 * C + 8 * (A : ℝ) ^ 2, by positivity,
    max (max ν4 (max ν2 ν3)) ν5, fun ν hν w hw => ?_⟩
  have hν4 : ν4 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν23 : max ν2 ν3 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν5' : ν5 ≤ ν := le_trans (le_max_right _ _) hν
  set ct := claim_eq4_ct b P pr bands ν with hct
  change ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn),
      ((ct.Mset.card : ℝ)⁻¹ * ∑ M ∈ ct.Mset, ct.W w x M - ct.Z w) ^ 2
    ≤ (2 * C + 8 * (A : ℝ) ^ 2) * ct.Xr ^ (-(mn / 2))
  have hbc : 2 ≤ ct.b := hb
  have hw' : w = 1 ∨ w = 4 := by simpa using hw
  have hw1 : 1 ≤ w := by rcases hw' with h | h <;> rw [h] <;> norm_num
  have hw4 : w ≤ 4 := by rcases hw' with h | h <;> rw [h] <;> norm_num
  have hY1 := ct.claim_eq4_Xr_ge_one hbc
  have hY0 : 0 < ct.Xr := by linarith
  have hσ : ∀ τ : ct.active, w * ct.sig τ.1 ≤ 1 / 2 := by
    intro τ
    have h2 : (2 : ℝ) ≤ τ.1.1 := by exact_mod_cast (ct.claim_eq4_mem_active τ.2).1
    have h3 : (0 : ℝ) ≤ τ.1.2.1 := Nat.cast_nonneg _
    have hle : ct.sig τ.1 ≤ ct.Xr ^ (-(20 * Dl P.natDegree pr)) := by
      unfold Ctx.sig
      apply Real.rpow_le_rpow_of_exponent_le hY1
      have : ct.Δ = Dl P.natDegree pr := rfl
      rw [this]; nlinarith
    have hXq : ct.Xr ^ (-(20 * Dl P.natDegree pr)) = q ^ ν := by
      show ((b : ℝ) ^ ν) ^ (-(20 * Dl P.natDegree pr)) = _
      rw [hq, ← Real.rpow_natCast ((b : ℝ) ^ _), ← Real.rpow_natCast (b : ℝ) ν,
        ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith), mul_comm]
    have hqν : q ^ ν ≤ q ^ ν5 := pow_le_pow_of_le_one hq0 hq1.le hν5'
    have hs0 := (ct.claim_eq4_sig_pos hbc τ.1).le
    nlinarith
  have hM := ct.claim_eq4_Mset_nonempty hbc
  have hX : 0 < ct.Xn := pow_pos (by omega) _
  set N : ℕ := ⌊ct.Xr ^ (c0 / 2 / 4)⌋₊ with hN
  set β : ℝ := C * ct.Xr ^ (-κ') with hβ
  have hβ0 : 0 ≤ β := mul_nonneg hC (Real.rpow_nonneg hY0.le _)
  have hpair : ∀ n ∈ ct.claim_eq4_box N \ (ct.claim_eq4_box N).filter ct.zeroMode,
      ∀ n' ∈ ct.claim_eq4_box N \ (ct.claim_eq4_box N).filter ct.zeroMode,
      ‖((range (4 * ct.Xn)).card : ℂ)⁻¹ * ((ct.Mset.card : ℂ) ^ 2)⁻¹ *
        ∑ x ∈ range (4 * ct.Xn), ∑ m ∈ ct.Mset, ∑ m' ∈ ct.Mset,
          Spec.e (ct.claim_eq4_Phi n x m - ct.claim_eq4_Phi n' x m')‖ ≤ β := by
    intro n hn n' _
    have hn1 : n ∈ ct.claim_eq4_box N := (Finset.mem_sdiff.mp hn).1
    have hn2 : ¬ ct.zeroMode n := fun h =>
      (Finset.mem_sdiff.mp hn).2 (Finset.mem_filter.mpr ⟨hn1, h⟩)
    refine (Hm ν hν4 n hn1 hn2 n').trans (le_of_eq ?_)
    rw [hβ, hCdef, one_mul]
  have hcore := ct.claim_eq4_core hbc w (by linarith) hσ N β hβ0 hM hX hpair
  refine hcore.trans ?_
  have hmass0 : 0 ≤ ct.claim_eq4_mass w :=
    Finset.prod_nonneg fun τ _ => (inv_pos.mpr (mul_pos (by linarith)
      (ct.claim_eq4_sig_pos hbc τ.1))).le
  have hmass : ct.claim_eq4_mass w ≤ ct.Xr ^ (mn / 16) := by
    refine (ct.claim_eq4_mass_le hbc w hw1).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le hY1
    exact (hcnt ν (le_trans (le_max_left _ _) hν23)).trans hρk
  have hε0 : 0 ≤ ct.claim_eq4_mass w - ct.claim_eq4_tmass w N := by
    linarith [ct.claim_eq4_tmass_le hbc w (by linarith) hσ N]
  have hε : ct.claim_eq4_mass w - ct.claim_eq4_tmass w N
      ≤ (A : ℝ) * ct.claim_eq4_mass w ^ 3 / ((N : ℝ) + 1) := by
    refine (ct.claim_eq4_eps_le hbc w hw1 hσ N).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast hcard ν hν23
  have hNb : ct.Xr ^ (c0 / 2 / 4) ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  exact claim_eq4_final_arith ct.Xr _ _ β C A ((N : ℝ) + 1) (mn / 16) (c0 / 2 / 4) κ' (mn / 2)
    hY1 hmass0 hmass hε0 hε (by positivity) hNb hC rfl (by linarith) (by linarith)


theorem regimeU_mono {d : ℕ} {Φ Ψ : Prm → Prop} (h : RegimeU d Φ) (hΦΨ : ∀ pr, Φ pr → Ψ pr) :
    RegimeU d Ψ := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := h m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2
  exact ⟨χ0, hχ0, fun χ hχ hχ' => hΦΨ _ (G χ hχ hχ')⟩

/-- INT eq. (4) (with `Z⁺ ≤ Z`, `Z ≥ 1`), uniform form. -/
def Eq4U (b d : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ c1 : ℝ, 0 < c1 ∧ ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        (∀ w ∈ ({1, 4} : Finset ℝ),
          ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            (((cts ν).Mset.card : ℝ)⁻¹ * ∑ M ∈ (cts ν).Mset, (cts ν).W w x M - (cts ν).Z w) ^ 2
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1)) ∧
        (cts ν).Z 4 ≤ (cts ν).Z 1 ∧ 1 ≤ (cts ν).Z 1))

theorem eq4U_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) : Eq4U b d := by
  refine regimeU_mono (eq4_varianceU b hb d hd) ?_
  intro pr ⟨c1, hc1, F⟩
  refine ⟨c1, hc1, fun P hPd hlead CP hCP ν1 bands hbands => ?_⟩
  obtain ⟨C, hC, ν0, hν⟩ := F P hPd hlead CP hCP ν1 bands hbands
  exact ⟨C, hC, ν0, fun ν hν0 => ⟨hν ν hν0, Ctx.claim_eq4_Z_four_le _ hb, Ctx.claim_eq4_Z_one_le _ hb⟩⟩

/-- INT §5 ¶1 (mass and marginal), uniform form. -/
def MassU (b d : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ c : ℝ, 0 < c ∧ ForPU b d pr (fun P cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        |∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, (cts ν).jw x M - 1|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c) ∧
        ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            |∑ M ∈ (cts ν).Mset, (cts ν).jw x M - ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

theorem massU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) : MassU b d := by
  refine regimeU_mono (eq4U_holds b hb d hd) ?_
  intro pr ⟨c1, hc1, F⟩
  refine ⟨c1 / 2, by positivity, fun P hPd hlead CP hCP ν1 bands hB => ?_⟩
  obtain ⟨C, hC, ν0, H⟩ := F P hPd hlead CP hCP ν1 bands hB
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ν0, fun ν hν => ?_⟩
  obtain ⟨h4, -, hZ1⟩ := H ν hν
  have h4' := h4 1 (by simp)
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hXn : ct.Xn = b ^ ν := rfl
  have hNpos : 0 < 4 * ct.Xn := by
    rw [hXn]; have : 0 < b ^ ν := pow_pos (by omega) _; omega
  set Z := ct.Z 1 with hZdef
  set f : ℕ → ℝ := fun x => (ct.Mset.card : ℝ)⁻¹ * ∑ M ∈ ct.Mset, ct.W 1 (x : ℤ) M with hf
  have hjw : ∀ x ∈ Finset.range (4 * ct.Xn),
      ∑ M ∈ ct.Mset, ct.jw (x : ℤ) M = f x / Z / ((4 * ct.Xn : ℕ) : ℝ) := by
    intro x hx
    have hx' : 0 ≤ (x : ℤ) ∧ (x : ℤ) < 4 * (ct.Xn : ℤ) := by
      rw [Finset.mem_range] at hx
      constructor
      · positivity
      · exact_mod_cast hx
    simp only [Ctx.jw, Ctx.Wext, if_pos hx', hf]
    rw [← Finset.sum_div, ← Finset.sum_div]
    push_cast
    have hZ0 : ct.Z 1 ≠ 0 := by have : (1:ℝ) ≤ ct.Z 1 := hZ1; linarith
    have hX0 : (ct.Xn : ℝ) ≠ 0 := by
      have : 0 < ct.Xn := by rw [hXn]; exact pow_pos (by omega) _
      exact_mod_cast this.ne'
    by_cases hc : (ct.Mset.card : ℝ) = 0
    · simp [hc]
    · field_simp
      rfl
  have hS : ((((4 * ct.Xn : ℕ)) : ℝ))⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn), (f x - Z) ^ 2
      ≤ C * ((b : ℝ) ^ ν) ^ (-c1) := h4'
  obtain ⟨hm1, hm2⟩ := claim_mass_core (4 * ct.Xn) hNpos f Z _ hZ1 hS
  have hsq : Real.sqrt (C * ((b : ℝ) ^ ν) ^ (-c1))
      = Real.sqrt C * ((b : ℝ) ^ ν) ^ (-(c1 / 2)) := by
    rw [Real.sqrt_mul hC, Real.sqrt_eq_rpow (((b : ℝ) ^ ν) ^ (-c1)),
      ← Real.rpow_mul (by positivity)]
    congr 2
    ring
  rw [hsq] at hm1 hm2
  have hNr : (0 : ℝ) < ((4 * ct.Xn : ℕ) : ℝ) := by exact_mod_cast hNpos
  constructor
  · have e1 : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw (x : ℤ) M - 1
        = ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn), (f x / Z - 1) := by
      rw [Finset.sum_congr rfl hjw, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← Finset.sum_div]
      field_simp
    rw [e1]; exact hm1
  · have e2 : ∀ x ∈ Finset.range (4 * ct.Xn),
        |∑ M ∈ ct.Mset, ct.jw (x : ℤ) M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹|
          = ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * |f x / Z - 1| := by
      intro x hx
      rw [hjw x hx]
      have : f x / Z / ((4 * ct.Xn : ℕ) : ℝ) - ((4 * ct.Xn : ℕ) : ℝ)⁻¹
          = ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * (f x / Z - 1) := by ring
      rw [this, abs_mul, abs_of_pos (inv_pos.mpr hNr)]
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum]
    exact hm2


/-- INT §5 (stability), uniform form. -/
def StabilityU (b d : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ c2 : ℝ, 0 < c2 ∧ ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ (u : Fin (cts ν).H → ℕ → ℤ) (y : ℕ → ℤ),
        (∀ h M, (|u h M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        (∀ M, (|y M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        ∑ x ∈ Finset.Ico (-((cts ν).Xn : ℤ)) (5 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset,
          |(cts ν).Wext 1 (x + ∑ h : Fin (cts ν).H, (cts ν).q h M * u h M + ((cts ν).Q : ℤ) * y M) M
            - (cts ν).Wext 1 x M| / (cts ν).Z 1 / (4 * ((cts ν).Xn : ℝ) * (cts ν).Mset.card)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c2)))

set_option maxHeartbeats 1000000 in
theorem stabilityU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) : StabilityU b d := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k1, hk1⟩ := eq4U_holds b hb d hd m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k2, hk2⟩ := massU_holds b hb d hd m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨max (max k1 k2) (⌈1 / c0⌉₊ + 1), fun k hk hl => ?_⟩
  obtain ⟨e1, he1, H1⟩ := hk1 k (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk)) hl
  obtain ⟨e2, he2, H2⟩ := hk2 k (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk)) hl
  refine ⟨min e1 e2, lt_min he1 he2, fun η1 hη hη' => ?_⟩
  obtain ⟨x1, hx1, G1⟩ := H1 η1 hη (lt_of_lt_of_le hη' (min_le_left _ _))
  obtain ⟨x2, hx2, G2⟩ := H2 η1 hη (lt_of_lt_of_le hη' (min_le_right _ _))
  refine ⟨min x1 x2, lt_min hx1 hx2, fun χ hχ hχ' => ?_⟩
  have F1 := G1 χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  have F2 := G2 χ hχ (lt_of_lt_of_le hχ' (min_le_right _ _))
  obtain ⟨c1, hc1, F1'⟩ := F1
  obtain ⟨cm, hcm, F2'⟩ := F2
  have hΔU : 0 < Dl d ⟨m, E, a0, k, 0, η1, χ⟩ := by
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
    have hd0' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    unfold Dl lam; positivity
  refine ⟨min (min (9 * Dl d ⟨m, E, a0, k, 0, η1, χ⟩) 0.05) cm,
    lt_min (lt_min (by positivity) (by norm_num)) hcm, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  obtain ⟨C1, hC1, ν01, hE4⟩ := F1' P rfl hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, ν02, hMs⟩ := F2' P rfl hlead CP hCP ν1 bands hbands
  dsimp (config := { zeta := false }) only [withCP] at hbands hE4 hMs
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  set d := P.natDegree with hdd
  have hd1 : 1 ≤ d := by omega
  have hm2 : 2 ≤ m := claim_stability_m_ge d m E hd1 hE
  have hm1 : 1 ≤ m := by omega
  have hEm : ∀ x ∈ E, x < m := hE.2.1
  have hlam : 0 < lam d := claim_stability_lam_pos d hd1
  have hmk1 : (1 : ℝ) ≤ (m : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hm1)
  have hΔ : 0 < Dl d pr := claim_stability_Dl_pos d hd1 pr hm1
  have hΔle : Dl d pr ≤ 2 * lam d := by
    unfold Dl; exact div_le_self (by positivity) hmk1
  have hΔc : 20 * (d : ℝ) * Dl d pr ≤ c0 := by
    have hk' : ⌈1 / c0⌉₊ + 1 ≤ k := le_trans (le_max_right _ _) hk
    have hkc : 1 / c0 < k := by
      have h1 := Nat.le_ceil (1 / c0)
      have h2 : ((⌈1 / c0⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk'
      push_cast at h2; linarith
    have hmk : (k : ℝ) ≤ (m : ℝ) ^ k := by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      have : 2 ^ k ≤ m ^ k := Nat.pow_le_pow_left hm2 k
      exact_mod_cast (by omega : k ≤ m ^ k)
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    have e : 20 * (d : ℝ) * Dl d pr = 0.04 / (m : ℝ) ^ k := by
      unfold Dl lam; rw [show pr.m = m from rfl, show pr.k = k from rfl]; field_simp; ring
    rw [e, div_le_iff₀ (by linarith)]
    have : 1 < c0 * k := by rwa [div_lt_iff₀' hc0] at hkc
    nlinarith
  set Δ := Dl d pr with hΔdef
  rw [show Dl d ⟨m, E, a0, k, 0, η1, χ⟩ = Δ from rfl]
  set Hn : ℕ := ⌊4 * ((d : ℝ) + CP) / Δ⌋₊ with hHndef
  set K := claim_stability_Kc P
  have hK0 : 0 ≤ K := claim_stability_Kc_nonneg P
  set Cst : ℝ := 2 ^ (2 * d) * (2 + 2 ^ d * K) with hCst
  set Nc : ℕ := (d + 1) ^ 2 * (Hn + 1) ^ d
  set T1 : ℝ := 2 * (8 ^ Nc * ((Nc : ℝ) * (((Hn : ℝ) + 1) * (d * Cst)))) with hT1
  have hT10 : 0 ≤ T1 := by positivity
  obtain ⟨νa, hνa⟩ := claim_stability_eventually b hb (9 * Δ) (by positivity) (((Hn : ℝ) + 1) * (d * Cst))
  obtain ⟨νb, hνb⟩ := claim_stability_eventually b hb 0.05 (by norm_num) (2 * ((Hn : ℝ) + 1))
  obtain ⟨νc, hνcdef⟩ : ∃ n : ℕ, n = ⌈((d : ℝ) + 1) / c0⌉₊ + 1 := ⟨_, rfl⟩
  refine ⟨T1 * (1 + Real.sqrt C1) + 2 * ((Hn : ℝ) + 2) + Cm * 2, by positivity,
    max (max (max ν1 ν01) (max ν02 1)) (max (max νa νb) νc), fun ν hν u y hu hy => ?_⟩
  have hν1' : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hν)
  have hν01 : ν01 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hν)
  have hν02 : ν02 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hν)
  have hνone : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hν)
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hν)
  have hνb' : νb ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hν)
  have hνc' : νc ≤ ν := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hν)
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hB : BandsOK ct.P ct.pr ct.ν ct.bd := hbands ν hν1'
  set X := (b : ℝ) ^ ν with hX
  have hXr : ct.Xr = X := rfl
  have hX1 : 1 ≤ X := claim_stability_Xr_ge ct hb
  have hX0 : 0 < X := by linarith
  -- H ≤ Hn
  have hHn : ct.H ≤ Hn := by
    have h1 := claim_stability_H_bound ct.P ct.pr ct.ν ct.bd hB
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hνone
    apply Nat.le_floor
    rw [le_div_iff₀ hΔ]
    change ((bands ν).H : ℝ) * (Δ * ν / 4) ≤ d * ν + CP at h1
    have : ((bands ν).H : ℝ) * Δ / 4 * ν ≤ ((d : ℝ) + CP) * ν := by
      have hCP : (0 : ℝ) ≤ CP := by positivity
      nlinarith
    have := le_of_mul_le_mul_right this (by linarith)
    change ((bands ν).H : ℝ) * Δ ≤ 4 * ((d : ℝ) + CP)
    linarith
  have hνc0 : ((d : ℝ) + 1) < c0 * ν := by
    have h1 : ((d : ℝ) + 1) / c0 < ν := by
      have h1 := Nat.le_ceil (((d : ℝ) + 1) / c0)
      have h2 : ((⌈((d : ℝ) + 1) / c0⌉₊ + 1 : ℕ) : ℝ) ≤ ν := by rw [← hνcdef]; exact_mod_cast hνc'
      push_cast at h2; linarith
    rwa [div_lt_iff₀ hc0, mul_comm] at h1
  have hsmall : ((Hn : ℝ) + 1) * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * claim_stability_Kc ct.P))
      * ct.Xr ^ (-(9 * ct.Δ))) ≤ 1 := by
    have h1 := hνa ν hνa'
    change ((Hn : ℝ) + 1) * (d * Cst * X ^ (-(9 * Δ))) ≤ 1
    rw [Real.rpow_neg hX0.le]
    have hpos : 0 < X ^ (9 * Δ) := Real.rpow_pos_of_pos hX0 _
    rw [← mul_assoc, ← mul_assoc, mul_inv_le_iff₀ hpos, one_mul]
    linarith
  have hSX : 2 * ((Hn : ℝ) + 1) * ct.Xr ^ (0.95 : ℝ) ≤ ct.Xr := by
    have h1 := hνb ν hνb'
    rw [hXr]
    calc 2 * ((Hn : ℝ) + 1) * X ^ (0.95 : ℝ) ≤ X ^ (0.05 : ℝ) * X ^ (0.95 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = X := by rw [← Real.rpow_add hX0, show (0.05 : ℝ) + 0.95 = 1 by norm_num, Real.rpow_one]
  obtain ⟨h4all, hZ4, hZ1⟩ := hE4 ν hν01
  have h4 := h4all 4 (by simp)
  have hmass := (hMs ν hν02).2
  have hmain := claim_stability_main ct hb hd hB c0 l' hs hl ha1 ha2 hEm hm1 hΔ hΔle hΔc Hn hHn hνone
    hνc0 hsmall hSX _ h4 hZ4 hZ1 _ hmass u y hu hy
  refine hmain.trans ?_
  -- final arithmetic
  rw [hXr]
  set c2 := min (min (9 * Δ) 0.05) cm
  have hc2a : c2 ≤ 9 * Δ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc2b : c2 ≤ 0.05 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hc2c : c2 ≤ cm := min_le_right _ _
  have hXa : X ^ (-(9 * Δ)) ≤ X ^ (-c2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXb : X ^ (-(0.05 : ℝ)) ≤ X ^ (-c2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXc : X ^ (-cm) ≤ X ^ (-c2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXc1 : X ^ (-c1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
  have hsq : Real.sqrt (C1 * X ^ (-c1)) ≤ Real.sqrt C1 := Real.sqrt_le_sqrt (by nlinarith [Real.rpow_nonneg hX0.le (-c1)])
  have hX95 : X ^ (0.95 : ℝ) = X ^ (-(0.05 : ℝ)) * X := by
    rw [← Real.rpow_add_one hX0.ne']; norm_num
  have hX95' : 1 ≤ X ^ (0.95 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
  change 2 * (8 ^ Nc * ((Nc : ℝ) * (((Hn : ℝ) + 1) * (d * Cst * X ^ (-(9 * Δ)))))) *
      (1 + Real.sqrt (C1 * X ^ (-c1))) + 2 * ((2 * (2 * ((Hn : ℝ) + 1) * X ^ (0.95 : ℝ)) + 2) / (4 * X)
        + Cm * X ^ (-cm)) ≤ (T1 * (1 + Real.sqrt C1) + 2 * ((Hn : ℝ) + 2) + Cm * 2) * X ^ (-c2)
  have e1 : 2 * (8 ^ Nc * ((Nc : ℝ) * (((Hn : ℝ) + 1) * (d * Cst * X ^ (-(9 * Δ))))))
      = T1 * X ^ (-(9 * Δ)) := by rw [hT1]; ring
  rw [e1]
  have hsq0 := Real.sqrt_nonneg (C1 * X ^ (-c1))
  have hp1 : T1 * X ^ (-(9 * Δ)) * (1 + Real.sqrt (C1 * X ^ (-c1))) ≤ T1 * X ^ (-c2) * (1 + Real.sqrt C1) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hXa hT10) (by linarith) (by positivity) (by positivity)
  have hp2 : (2 * (2 * ((Hn : ℝ) + 1) * X ^ (0.95 : ℝ)) + 2) / (4 * X) ≤ ((Hn : ℝ) + 2) * X ^ (-c2) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : ((Hn : ℝ) + 2) * X ^ (-(0.05 : ℝ)) * (4 * X) = 4 * ((Hn : ℝ) + 2) * X ^ (0.95 : ℝ) := by
      rw [hX95]; ring
    have h2 : ((Hn : ℝ) + 2) * X ^ (-(0.05 : ℝ)) * (4 * X) ≤ ((Hn : ℝ) + 2) * X ^ (-c2) * (4 * X) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXb (by positivity)) (by positivity)
    nlinarith
  have hp3 : Cm * X ^ (-cm) ≤ Cm * X ^ (-c2) := mul_le_mul_of_nonneg_left hXc hCm
  nlinarith

set_option maxHeartbeats 2000000 in
theorem eq5_modeU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) :
    ∃ τ0 : ℝ, 0 < τ0 ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → ∀ pr : Prm, HaightOK P.natDegree pr.m pr.E →
      lam P.natDegree ≤ pr.a0 → pr.a0 ≤ 2 * lam P.natDegree →
      ∃ νm : ℕ, ∀ ν, νm ≤ ν → ∀ bd : Bands, BandsOK P pr ν bd →
        ∀ n : (Ctx.mk b P pr ν bd).active → ℤ,
        (∀ τ, (|n τ| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (1 / 10 : ℝ)) →
        ∀ h < bd.H, ∀ v : ℤ, v ≠ 0 → (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.01 : ℝ) →
        ‖∑ x ∈ Finset.range (4 * (Ctx.mk b P pr ν bd).Xn), ∑ M ∈ (Ctx.mk b P pr ν bd).Mset,
            Spec.e (∑ τ : (Ctx.mk b P pr ν bd).active,
                (n τ : ℝ) * (Ctx.mk b P pr ν bd).phi τ.1 x M +
              claim_eq5_psi (Ctx.mk b P pr ν bd) h v x M)‖
          ≤ (4 * (Ctx.mk b P pr ν bd).Xn : ℕ) * ((Ctx.mk b P pr ν bd).Mset.card : ℝ) *
              ((b : ℝ) ^ ν) ^ (-τ0) := by
  obtain ⟨C, K, hC, hK, Hbox⟩ := claim_eq5_box2 d
  have hd3 : 3 ≤ d := hd
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  have hlam0 : 0 < lam d := by unfold lam; positivity
  have hlam1 : lam d ≤ 1 / 3000 := by
    unfold lam; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hμ0 : 0 < mu d := by unfold mu; split_ifs <;> [norm_num; exact hlam0]
  have hμ1 : mu d ≤ 1 / 20 := by unfold mu; split_ifs <;> [norm_num; linarith]
  set θ : ℝ := mu d / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 40 := by rw [hθ]; linarith
  refine ⟨θ / K, by positivity, ?_⟩
  intro P hPd hlead pr hE ha1 ha2
  subst hPd
  set d := P.natDegree with hdd
  set cB := claim_eq5_cntB d pr.m pr.E pr.k with hcB
  have hcB1 : 1 ≤ cB := claim_eq5_cntB_one d pr.m pr.E pr.k (by omega) hE.2.2.1
  set Kw : ℝ := ∑ j ∈ Finset.range 2,
    |(((d - 3 + (2 + j)).choose (2 + j) : ℕ) : ℝ) * (P.coeff (d - 3 + (2 + j)) : ℝ)| with hKw
  have hKw0 : 0 ≤ Kw := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set c' : ℤ := (hasseDeriv 2 (derivative P)).coeff (d - 3) with hc'
  have hc'0 : c' ≠ 0 := by
    rw [hc', hasseDeriv_coeff, coeff_derivative, show d - 3 + 2 + 1 = d by omega]
    refine mul_ne_zero ?_ (mul_ne_zero ?_ ?_)
    · exact_mod_cast (Nat.choose_pos (by omega)).ne'
    · exact hlead.ne'
    · have : (0 : ℤ) < ((d - 3 + 2 : ℕ) : ℤ) + 1 := by positivity
      exact_mod_cast this.ne'
  have hc'1 : (1 : ℝ) ≤ |(c' : ℝ)| := by
    have := Int.one_le_abs hc'0
    rw [← Int.cast_abs]; exact_mod_cast this
  have hb1 : 1 ≤ b := by omega
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  obtain ⟨ν1, H1⟩ := claim_eq5_large b hb (θ / K) (by positivity) 2
  obtain ⟨ν2, H2⟩ := claim_eq5_large b hb (1 - θ) (by linarith) C
  obtain ⟨ν3, H3⟩ := claim_eq5_large b hb (mu d) hμ0 3
  obtain ⟨ν4, H4⟩ := claim_eq5_large b hb θ hθ0 (2 * C)
  obtain ⟨ν5, H5⟩ := claim_eq5_large b hb (298 / 1000) (by norm_num) (2 * cB * Kw * b)
  obtain ⟨ν6, H6⟩ := claim_eq5_large b hb (13 / 1000) (by norm_num) (4 * C * |(c' : ℝ)| * b)
  obtain ⟨ν7, H7⟩ := claim_eq5_large b hb (1 / 40) (by norm_num) (8 * C + 1)
  refine ⟨ν1 + ν2 + ν3 + ν4 + ν5 + ν6 + ν7 + 2, ?_⟩
  intro ν hν bd hB n hn h hh v hv0 hv
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hbR
  have hX0 : 0 < X := by linarith
  have hT2 : 2 ≤ X ^ (θ / K) := H1 ν (by omega)
  have hCX : C ≤ X ^ (1 - θ) := H2 ν (by omega)
  have hY3 : 3 ≤ X ^ (mu d) := H3 ν (by omega)
  have h2C : 2 * C ≤ X ^ θ := H4 ν (by omega)
  have hW5 : 2 * cB * Kw * b ≤ X ^ (298 / 1000 : ℝ) := H5 ν (by omega)
  have hW6 : 4 * C * |(c' : ℝ)| * b ≤ X ^ (13 / 1000 : ℝ) := H6 ν (by omega)
  have hW7 : 8 * C + 1 ≤ X ^ (1 / 40 : ℝ) := H7 ν (by omega)
  have hν2 : 2 ≤ ν := by omega
  have hνR : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  -- rpow helpers
  have rp : ∀ s t : ℝ, X ^ s * X ^ t = X ^ (s + t) := fun s t => (Real.rpow_add hX0 s t).symm
  have rmono : ∀ s t : ℝ, s ≤ t → X ^ s ≤ X ^ t := fun s t hst =>
    Real.rpow_le_rpow_of_exponent_le hX1 hst
  have rpos : ∀ s : ℝ, 0 < X ^ s := fun s => Real.rpow_pos_of_pos hX0 s
  -- B
  set bB : ℝ := (b : ℝ) ^ (Ctx.mk b P pr ν bd).B with hbB
  have hbB0 : 0 < bB := by positivity
  have hBhalf : bB ≤ X ^ (1 / 2 : ℝ) := by
    apply claim_eq5_powle b ν _ hb1
    show ((Bex d ν : ℕ) : ℝ) ≤ 1 / 2 * ν
    unfold Bex; split_ifs
    · exact (Nat.floor_le (by positivity)).trans (by nlinarith)
    · exact (Nat.floor_le (by positivity)).trans (by nlinarith)
  have hB3 : d = 3 → bB ≤ X ^ (1 / 20 : ℝ) := by
    intro h3
    apply claim_eq5_powle b ν _ hb1
    show ((Bex d ν : ℕ) : ℝ) ≤ 1 / 20 * ν
    unfold Bex; rw [if_pos h3]
    exact (Nat.floor_le (by positivity)).trans (by nlinarith)
  have hBlow : X ^ (1 / 20 : ℝ) ≤ b * bB := by
    have : X ^ (1 / 20 : ℝ) ≤ (b : ℝ) ^ ((Ctx.mk b P pr ν bd).B + 1) := by
      apply claim_eq5_powge b ν _ hb1
      show 1 / 20 * (ν : ℝ) ≤ ((Bex d ν + 1 : ℕ) : ℝ)
      push_cast
      unfold Bex; split_ifs
      · have := Nat.lt_floor_add_one ((0.05 : ℝ) * ν); nlinarith
      · have := Nat.lt_floor_add_one ((0.5 : ℝ) * ν); nlinarith
    rw [pow_succ] at this; linarith [mul_comm (b : ℝ) bB]
  -- the M-range
  set Y : ℝ := X ^ (mu d) with hY
  set p : ℕ := ⌈Y⌉₊ with hp
  set q : ℕ := ⌊2 * Y⌋₊ with hq
  have hMset : (Ctx.mk b P pr ν bd).Mset = Finset.Icc p q := rfl
  have hp1 : (p : ℝ) < Y + 1 := Nat.ceil_lt_add_one (by linarith)
  have hq1 : 2 * Y < q + 1 := Nat.lt_floor_add_one _
  have hpq : p ≤ q + 1 := by
    have : (p : ℝ) < (q : ℝ) + 1 + 1 := by linarith
    have : p < q + 2 := by exact_mod_cast this
    have : (p : ℝ) ≤ q := by
      have h1 : (p : ℝ) < q + 1 := by linarith
      have : p < q + 1 := by exact_mod_cast h1
      exact_mod_cast (by omega : p ≤ q)
    exact_mod_cast (by exact_mod_cast this : p ≤ q).trans (Nat.le_succ q)
  set Lr : ℕ := q + 1 - p with hLr
  have hLrR : (Lr : ℝ) = q + 1 - p := by rw [hLr]; push_cast [hpq]; ring
  have hLr_lo : Y / 2 ≤ (Lr : ℝ) := by rw [hLrR]; linarith
  have hcard : (Ctx.mk b P pr ν bd).Mset.card = Lr := by rw [hMset, Nat.card_Icc]
  set Lx : ℕ := 4 * (Ctx.mk b P pr ν bd).Xn with hLx
  have hLxR : (Lx : ℝ) = 4 * X := by rw [hLx]; unfold Ctx.Xn; push_cast; rfl
  -- box hypotheses
  set T : ℝ := X ^ (θ / K) with hT
  have hTK : T ^ K = X ^ θ := by
    rw [hT, ← Real.rpow_mul hX0.le]; congr 1; field_simp
  have hCT_Lx : C * T ^ K ≤ Lx := by
    rw [hTK, hLxR]
    have : C * X ^ θ ≤ X ^ (1 - θ) * X ^ θ :=
      mul_le_mul_of_nonneg_right hCX (rpos θ).le
    rw [rp] at this; simp only [sub_add_cancel, Real.rpow_one] at this; linarith
  have hCT_Lr : C * T ^ K ≤ Lr := by
    rw [hTK]
    have hYθ : Y = X ^ θ * X ^ θ := by rw [rp, hY]; congr 1; rw [hθ]; ring
    have : 2 * C * X ^ θ ≤ X ^ θ * X ^ θ := mul_le_mul_of_nonneg_right h2C (rpos θ).le
    linarith
  have hpLr : (p : ℝ) ≤ 2 * (Lr : ℝ) := by rw [hLrR]; linarith
  -- the coefficient of `x^{d-3} M^2`
  set cf : ℕ → ℕ → ℝ := claim_eq5_cf (Ctx.mk b P pr ν bd) n h v with hcf
  set G : ℝ := (v : ℝ) * (b : ℝ) ^ (2 * bd.a h) / bB * (c' : ℝ) with hG
  set wt : ℝ := ∑ τ : (Ctx.mk b P pr ν bd).active, (if τ.1.1 = 2 then (n τ : ℝ) / (b : ℝ) ^ τ.1.2.2 *
      ((hasseDeriv (τ.1.1 + τ.1.2.1) P).coeff (d - 3) : ℝ) else 0) with hwt
  have hcfe : cf (d - 3) 2 = wt + G := by
    rw [hcf, claim_eq5_cf, if_pos rfl]
  have hv1 : (1 : ℝ) ≤ |(v : ℝ)| := by
    have := Int.one_le_abs hv0
    rw [← Int.cast_abs]; exact_mod_cast this
  have hvX : |(v : ℝ)| ≤ X ^ (1 / 100 : ℝ) := by
    have e : (1 / 100 : ℝ) = 0.01 := by norm_num
    rw [e]; exact hv
  have ha_le := claim_eq5_a_le P pr ν bd hE ha1 ha2 hB h hh
  have hba1 : (1 : ℝ) ≤ (b : ℝ) ^ (2 * bd.a h) := one_le_pow₀ hbR
  have hba2 : (b : ℝ) ^ (2 * bd.a h) ≤ X ^ (1 / 500 : ℝ) := by
    apply claim_eq5_powle b ν _ hb1
    push_cast; nlinarith
  have hGlo : 1 / bB ≤ |G| := by
    rw [hG, abs_mul, abs_div, abs_mul, abs_of_pos hbB0, abs_of_pos (by positivity : (0:ℝ) < (b : ℝ) ^ (2 * bd.a h))]
    rw [div_le_iff₀ hbB0]
    have : 1 ≤ |(v : ℝ)| * (b : ℝ) ^ (2 * bd.a h) := by nlinarith
    field_simp
    nlinarith
  have hGhi : |G| ≤ X ^ (1 / 100 : ℝ) * X ^ (1 / 500 : ℝ) * |(c' : ℝ)| / bB := by
    rw [hG, abs_mul, abs_div, abs_mul, abs_of_pos hbB0, abs_of_pos (by positivity : (0:ℝ) < (b : ℝ) ^ (2 * bd.a h))]
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hbB0.le
    have := mul_le_mul hvX hba2 (by positivity) (rpos _).le
    nlinarith [abs_nonneg (c' : ℝ)]
  -- the weight terms
  have hwt : |wt| ≤ cB * (X ^ (1 / 10 : ℝ) * Kw * b / X ^ (898 / 1000 : ℝ)) := by
    have h0 := claim_eq5_wt (Ctx.mk b P pr ν bd) hb1 hE ha1 ha2 hB hlam1 hd3 n
      (X ^ (1 / 10 : ℝ)) Kw (rpos _).le
      (fun τ => hn τ)
      (fun j hj => by
        rw [hKw]
        exact Finset.single_le_sum (f := fun j => |(((d - 3 + (2 + j)).choose (2 + j) : ℕ) : ℝ) *
          (P.coeff (d - 3 + (2 + j)) : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 hj))
      hKw0
    refine h0.trans ?_
    exact mul_le_mul_of_nonneg_right (claim_eq5_count b P pr ν bd hE ha1 ha2 hν2 hB hd)
      (by positivity)
  have hwt2 : |wt| ≤ 1 / (2 * bB) := by
    refine hwt.trans ?_
    have key : 2 * cB * Kw * b * X ^ (1 / 10 : ℝ) * X ^ (1 / 2 : ℝ) ≤ X ^ (898 / 1000 : ℝ) := by
      have := mul_le_mul_of_nonneg_right hW5 (rpos (1 / 10 + 1 / 2 : ℝ)).le
      rw [rp, ← rp (1 / 10) (1 / 2)] at this
      have e : (298 / 1000 : ℝ) + (1 / 10 + 1 / 2) = 898 / 1000 := by norm_num
      rw [e] at this; linarith [mul_assoc (2 * cB * Kw * b) (X ^ (1 / 10 : ℝ)) (X ^ (1 / 2 : ℝ))]
    rw [mul_div_assoc', div_le_div_iff₀ (rpos _) (by positivity)]
    have : 2 * cB * Kw * b * X ^ (1 / 10 : ℝ) * bB ≤ 2 * cB * Kw * b * X ^ (1 / 10 : ℝ) * X ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hBhalf (by positivity)
    nlinarith
  have hcf_lo : 1 / (2 * bB) ≤ |cf (d - 3) 2| := by
    rw [hcfe]
    have := abs_sub_abs_le_abs_sub G (-wt)
    rw [abs_neg, sub_neg_eq_add, add_comm G wt] at this
    have e : 1 / (2 * bB) = 1 / bB - 1 / (2 * bB) := by field_simp; ring
    linarith
  have hcf_hi : |cf (d - 3) 2| ≤ 2 * |G| := by
    rw [hcfe]
    have e : 1 / (2 * bB) ≤ 1 / bB := by
      apply one_div_le_one_div_of_le hbB0; linarith
    linarith [abs_add_le wt G]
  -- contradiction from the inverse theorem
  by_contra hcon
  push_neg at hcon
  have hS : ((Lx : ℝ) * (Lr : ℝ)) / T ≤
      ‖∑ x ∈ Finset.range Lx, ∑ M ∈ Finset.Icc p q,
        Spec.e (∑ i ∈ Finset.range (d + 1), ∑ l ∈ Finset.range (d + 1),
          cf i l * (x : ℝ) ^ i * (M : ℝ) ^ l)‖ := by
    have hrw : ∑ x ∈ Finset.range Lx, ∑ M ∈ Finset.Icc p q,
          Spec.e (∑ i ∈ Finset.range (d + 1), ∑ l ∈ Finset.range (d + 1),
            cf i l * (x : ℝ) ^ i * (M : ℝ) ^ l)
        = ∑ x ∈ Finset.range (4 * (Ctx.mk b P pr ν bd).Xn), ∑ M ∈ (Ctx.mk b P pr ν bd).Mset,
            Spec.e (∑ τ : (Ctx.mk b P pr ν bd).active, (n τ : ℝ) * (Ctx.mk b P pr ν bd).phi τ.1 x M + claim_eq5_psi (Ctx.mk b P pr ν bd) h v x M) := by
      rw [hMset]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
      rw [claim_eq5_phase (Ctx.mk b P pr ν bd) (by show 2 ≤ P.natDegree; omega) n h v x M]
      rfl
    rw [hrw]
    refine le_trans (le_of_eq ?_) hcon.le
    rw [hcard, hT, div_eq_mul_inv, ← Real.rpow_neg hX0.le]
  obtain ⟨Q, hQ1, hQ, hdist⟩ := Hbox Lx p q T cf hT2 hCT_Lx hCT_Lr hpLr hS (d - 3) 2
    (by omega) (by omega) (by norm_num)
  rw [hTK] at hQ hdist
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  -- `Q cf` is small
  have hsmall : |(Q : ℝ) * cf (d - 3) 2| ≤ 1 / 2 := by
    rw [abs_mul, Nat.abs_cast]
    have h1 : 1 / bB ≤ b / X ^ (1 / 20 : ℝ) := by
      rw [div_le_div_iff₀ hbB0 (rpos _)]; linarith
    have hXθ : X ^ θ ≤ X ^ (1 / 40 : ℝ) := rmono _ _ hθ1
    calc (Q : ℝ) * |cf (d - 3) 2| ≤ (C * X ^ θ) * (2 * (X ^ (1 / 100 : ℝ) * X ^ (1 / 500 : ℝ) *
          |(c' : ℝ)| / bB)) :=
          mul_le_mul hQ (hcf_hi.trans (by linarith)) (abs_nonneg _) (by positivity)
      _ = 2 * C * |(c' : ℝ)| * (X ^ θ * X ^ (1 / 100 : ℝ) * X ^ (1 / 500 : ℝ)) * (1 / bB) := by ring
      _ ≤ 2 * C * |(c' : ℝ)| * (X ^ (1 / 40 : ℝ) * X ^ (1 / 100 : ℝ) * X ^ (1 / 500 : ℝ)) *
            (b / X ^ (1 / 20 : ℝ)) := by
          gcongr
      _ = 2 * C * |(c' : ℝ)| * b * X ^ (37 / 1000 : ℝ) / X ^ (1 / 20 : ℝ) := by
          have e : X ^ (1 / 40 : ℝ) * X ^ (1 / 100 : ℝ) * X ^ (1 / 500 : ℝ) = X ^ (37 / 1000 : ℝ) := by
            rw [rp, rp]; congr 1; norm_num
          rw [e]; ring
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ (rpos (1 / 20 : ℝ))]
          have e : X ^ (1 / 20 : ℝ) = X ^ (13 / 1000 : ℝ) * X ^ (37 / 1000 : ℝ) := by
            rw [rp]; congr 1; norm_num
          rw [e]
          have := mul_le_mul_of_nonneg_right hW6 (rpos (37 / 1000 : ℝ)).le
          linarith
  have hdl : |cf (d - 3) 2| ≤ dist1 ((Q : ℝ) * cf (d - 3) 2) := by
    rw [ib_dist1_eq_abs _ hsmall, abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _) hQR
  have hmain : 1 / (2 * bB) ≤ C * X ^ θ * (((Lx : ℝ) ^ (d - 3))⁻¹ * ((Lr : ℝ) ^ 2)⁻¹) :=
    hcf_lo.trans (hdl.trans hdist)
  have hLx1 : X ^ (d - 3) ≤ (Lx : ℝ) ^ (d - 3) :=
    pow_le_pow_left₀ hX0.le (by rw [hLxR]; linarith) _
  have hY0 : 0 < Y := by positivity
  have hLr2 : Y ^ 2 / 4 ≤ (Lr : ℝ) ^ 2 := by
    have h0 : 0 ≤ Y / 2 := by positivity
    calc Y ^ 2 / 4 = (Y / 2) ^ 2 := by ring
      _ ≤ (Lr : ℝ) ^ 2 := pow_le_pow_left₀ h0 hLr_lo 2
  have hX3 : 0 < X ^ (d - 3) := by positivity
  have hfin : X ^ (d - 3) * Y ^ 2 ≤ 8 * C * X ^ θ * bB := by
    have hLxp : 0 < (Lx : ℝ) ^ (d - 3) := lt_of_lt_of_le hX3 hLx1
    have hLrp : 0 < (Lr : ℝ) ^ 2 := lt_of_lt_of_le (by positivity) hLr2
    have hpos : 0 < (Lx : ℝ) ^ (d - 3) * (Lr : ℝ) ^ 2 := mul_pos hLxp hLrp
    have e1 : C * X ^ θ * (((Lx : ℝ) ^ (d - 3))⁻¹ * ((Lr : ℝ) ^ 2)⁻¹)
        = C * X ^ θ / ((Lx : ℝ) ^ (d - 3) * (Lr : ℝ) ^ 2) := by
      rw [div_eq_mul_inv, mul_inv]
    rw [e1, le_div_iff₀ hpos] at hmain
    have h2 : (Lx : ℝ) ^ (d - 3) * (Lr : ℝ) ^ 2 ≤ 2 * bB * (C * X ^ θ) := by
      have h := mul_le_mul_of_nonneg_left hmain (by positivity : (0 : ℝ) ≤ 2 * bB)
      rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h
    have h3 : X ^ (d - 3) * (Y ^ 2 / 4) ≤ (Lx : ℝ) ^ (d - 3) * (Lr : ℝ) ^ 2 :=
      mul_le_mul hLx1 hLr2 (by positivity) hLxp.le
    linarith
  have hY2 : Y ^ 2 = X ^ (2 * mu d) := by
    rw [hY, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; congr 1; push_cast; ring
  rw [hY2] at hfin
  rcases eq_or_lt_of_le hd3 with h3 | h4
  · -- d = 3
    have hdd3 : d = 3 := h3.symm
    have hbB3 := hB3 hdd3
    have hμ3 : mu d = 1 / 20 := by unfold mu; rw [if_pos hdd3]; norm_num
    have hθ3 : θ = 1 / 40 := by rw [hθ, hμ3]; norm_num
    rw [hμ3, hθ3] at hfin
    have hd0 : d - 3 = 0 := by omega
    rw [hd0, pow_zero, one_mul] at hfin
    have h5 : X ^ (2 * (1 / 20) : ℝ) ≤ 8 * C * X ^ (1 / 40 : ℝ) * X ^ (1 / 20 : ℝ) :=
      hfin.trans (mul_le_mul_of_nonneg_left hbB3 (by positivity))
    rw [mul_assoc, rp] at h5
    have e : X ^ (2 * (1 / 20) : ℝ) = X ^ (1 / 40 : ℝ) * X ^ (1 / 40 + 1 / 20 : ℝ) := by
      rw [rp]; congr 1; norm_num
    rw [e] at h5
    have h6 := le_of_mul_le_mul_right h5 (rpos (1 / 40 + 1 / 20 : ℝ))
    linarith
  · -- d ≥ 4
    have hX1' : X ≤ X ^ (d - 3) := by
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ (d - 3) := pow_le_pow_right₀ hX1 (by omega)
    have hY1 : 1 ≤ X ^ (2 * mu d) := Real.one_le_rpow hX1 (by positivity)
    have hXθ : X ^ θ ≤ X ^ (1 / 40 : ℝ) := rmono _ _ hθ1
    have h5 : X ≤ 8 * C * X ^ (1 / 40 : ℝ) * X ^ (1 / 2 : ℝ) := by
      have a1 : X ≤ X ^ (d - 3) * X ^ (2 * mu d) :=
        calc X ≤ X ^ (d - 3) := hX1'
          _ = X ^ (d - 3) * 1 := (mul_one _).symm
          _ ≤ X ^ (d - 3) * X ^ (2 * mu d) := mul_le_mul_of_nonneg_left hY1 hX3.le
      have a2 : 8 * C * X ^ θ * bB ≤ 8 * C * X ^ (1 / 40 : ℝ) * X ^ (1 / 2 : ℝ) := by
        gcongr
      linarith
    rw [mul_assoc, rp] at h5
    have e : X = X ^ (1 / 40 : ℝ) * X ^ (1 / 40 + 1 / 2 : ℝ) * X ^ (18 / 40 : ℝ) := by
      rw [rp, rp, show (1 / 40 + (1 / 40 + 1 / 2) + 18 / 40 : ℝ) = 1 by norm_num, Real.rpow_one]
    have h6 : X ^ (1 / 40 : ℝ) * X ^ (1 / 40 + 1 / 2 : ℝ) ≤ X := by
      calc X ^ (1 / 40 : ℝ) * X ^ (1 / 40 + 1 / 2 : ℝ)
          ≤ X ^ (1 / 40 : ℝ) * X ^ (1 / 40 + 1 / 2 : ℝ) * X ^ (18 / 40 : ℝ) :=
            le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hX1 (by norm_num))
        _ = X := e.symm
    have h7 := le_of_mul_le_mul_right (h6.trans h5) (rpos (1 / 40 + 1 / 2 : ℝ))
    linarith


set_option maxHeartbeats 2000000 in
theorem eq5_scaleU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) :
    ∃ β0 : ℝ, 0 < β0 ∧ ∃ c1 : ℝ, 0 < c1 ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → ∀ pr : Prm, HaightOK P.natDegree pr.m pr.E →
      lam P.natDegree ≤ pr.a0 → pr.a0 ≤ 2 * lam P.natDegree → 1 ≤ pr.k →
      10 * P.natDegree * (2 * lam P.natDegree / (pr.m : ℝ) ^ pr.k) *
          claim_eq5_cntB P.natDegree pr.m pr.E pr.k ≤ β0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ bd : Bands,
        BandsOK P pr ν bd → 1 ≤ (Ctx.mk b P pr ν bd).Z 1 →
        ∀ h < (Ctx.mk b P pr ν bd).H, ∀ v : ℤ, v ≠ 0 →
        (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.01 : ℝ) →
        ‖∑ x ∈ Finset.range (4 * (Ctx.mk b P pr ν bd).Xn), ∑ M ∈ (Ctx.mk b P pr ν bd).Mset,
            ((Ctx.mk b P pr ν bd).jw x M : ℂ) *
            Spec.e (v * ((Ctx.mk b P pr ν bd).q h M : ℝ) ^ 2 *
              (((hasseDeriv 2 (derivative P)).eval (x : ℤ) : ℤ) : ℝ) /
                (b : ℝ) ^ (Ctx.mk b P pr ν bd).B)‖
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1) := by
  obtain ⟨τ0, hτ0, Hmode⟩ := eq5_modeU b hb d hd
  refine ⟨min (τ0 / 2) (1 / 40), by positivity, min (1 / 40) (τ0 / 2), by positivity, ?_⟩
  intro P hPd hlead pr hE ha1 ha2 hk hβ
  subst hPd
  obtain ⟨νm, Hm⟩ := Hmode P rfl hlead pr hE ha1 ha2
  set β0 : ℝ := min (τ0 / 2) (1 / 40) with hβ0def
  have hβ0a : β0 ≤ τ0 / 2 := min_le_left _ _
  have hβ0b : β0 ≤ 1 / 40 := min_le_right _ _
  have hβ00 : 0 < β0 := by positivity
  set d := P.natDegree with hdd
  set Δ : ℝ := 2 * lam d / (pr.m : ℝ) ^ pr.k with hΔ
  set cB := claim_eq5_cntB d pr.m pr.E pr.k with hcB
  have hm : 1 ≤ pr.m := hE.1
  have hcB1 : 1 ≤ cB := claim_eq5_cntB_one d pr.m pr.E pr.k (by omega) hE.2.2.1
  have hΔ0 : 0 < Δ := by
    rw [hΔ]; unfold lam
    have : (0 : ℝ) < pr.m := by exact_mod_cast hm
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity
  have hdΔ : 10 * d * Δ ≤ β0 := by
    have : 10 * (d : ℝ) * Δ * 1 ≤ 10 * d * Δ * cB :=
      mul_le_mul_of_nonneg_left hcB1 (by positivity)
    linarith
  obtain ⟨ν1, hν1⟩ := claim_eq5_large b hb (20 * Δ) (by positivity) 2
  obtain ⟨ν2, hν2⟩ := claim_eq5_large b hb (1 / 10) (by norm_num) 2
  refine ⟨2 * cB + 1, by positivity,
    max νm (max ν1 (max ν2 2)), ?_⟩
  intro ν hν bd hB hZ h hh v hv0 hv
  have hνm : νm ≤ ν := le_trans (le_max_left _ _) hν
  have hν1' : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν2' : ν2 ≤ ν := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hν
  have hν3 : 2 ≤ ν := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hν
  set ct : Ctx := ⟨b, P, pr, ν, bd⟩ with hct
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hX0 : 0 < X := by linarith
  have hXΔ : 2 ≤ X ^ (20 * Δ) := hν1 ν hν1'
  have hX10 : 2 ≤ X ^ (1 / 10 : ℝ) := hν2 ν hν2'
  have hcard : ((ct.active.card : ℕ) : ℝ) ≤ cB := claim_eq5_count b P pr ν bd hE ha1 ha2 hν3 hB hd
  -- exponents of the tents
  set ex : ct.active → ℝ := fun τ => 10 * ((τ.1.1 : ℝ) + τ.1.2.1) * Δ with hex
  have hex1 : ∀ τ : ct.active, 20 * Δ ≤ ex τ ∧ ex τ ≤ 10 * d * Δ := by
    intro τ
    obtain ⟨h1, h2⟩ := claim_eq5_active_rj ct τ.1 τ.2
    have h1' : (2 : ℝ) ≤ τ.1.1 := by exact_mod_cast h1
    have h2' : (τ.1.1 : ℝ) + τ.1.2.1 ≤ d := by exact_mod_cast h2
    have h3 : (0 : ℝ) ≤ τ.1.2.1 := Nat.cast_nonneg _
    constructor
    · simp only [hex]; nlinarith
    · simp only [hex]; nlinarith
  set σ : ct.active → ℝ := fun τ => 1 * ct.sig τ.1 with hσ
  have hσe : ∀ τ : ct.active, σ τ = X ^ (-(ex τ)) := fun τ => by
    simp only [hσ, one_mul]; rfl
  have hσ0 : ∀ τ, 0 < σ τ := fun τ => by rw [hσe]; exact Real.rpow_pos_of_pos hX0 _
  have hσinv : ∀ τ, (σ τ)⁻¹ = X ^ (ex τ) := fun τ => by
    rw [hσe, Real.rpow_neg hX0.le, inv_inv]
  have hσ1 : ∀ τ, σ τ ≤ 1 / 2 := fun τ => by
    have h2 : 2 ≤ X ^ (ex τ) :=
      hXΔ.trans (Real.rpow_le_rpow_of_exponent_le hX1 (hex1 τ).1)
    have := hσinv τ
    have hp := hσ0 τ
    rw [← this] at h2
    rw [le_div_iff₀ (by norm_num)]
    have : σ τ * (σ τ)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
    nlinarith
  have hσle : ∀ τ, (σ τ)⁻¹ ≤ X ^ β0 := fun τ => by
    rw [hσinv]
    exact Real.rpow_le_rpow_of_exponent_le hX1 ((hex1 τ).2.trans
      (by have : (10 * d * Δ) ≤ β0 := hdΔ; linarith))
  -- the product of all inverse widths
  have hprod : ∏ τ, (σ τ)⁻¹ ≤ X ^ β0 := by
    simp_rw [hσinv]
    rw [← Real.rpow_sum_of_pos hX0]
    apply Real.rpow_le_rpow_of_exponent_le hX1
    calc ∑ τ, ex τ ≤ ∑ _τ : ct.active, 10 * (d : ℝ) * Δ :=
          Finset.sum_le_sum fun τ _ => (hex1 τ).2
      _ = (ct.active.card : ℝ) * (10 * d * Δ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      _ ≤ cB * (10 * d * Δ) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ β0 := by linarith
  have hsumsq : ∑ τ, (σ τ)⁻¹ ^ 2 ≤ cB * (X ^ β0) ^ 2 := by
    calc ∑ τ, (σ τ)⁻¹ ^ 2 ≤ ∑ _τ : ct.active, (X ^ β0) ^ 2 :=
          Finset.sum_le_sum fun τ _ =>
            pow_le_pow_left₀ (inv_nonneg.2 (hσ0 τ).le) (hσle τ) 2
      _ = (ct.active.card : ℝ) * (X ^ β0) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      _ ≤ cB * (X ^ β0) ^ 2 := mul_le_mul_of_nonneg_right hcard (by positivity)
  -- truncation level
  set N : ℕ := ⌊X ^ (1 / 10 : ℝ)⌋₊ with hN
  have hNlt : X ^ (1 / 10 : ℝ) < N + 1 := Nat.lt_floor_add_one _
  have hNle : (N : ℝ) ≤ X ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < N + 1 := by linarith
    have : (0 : ℝ) < N := by linarith
    exact_mod_cast this
  have hNinv : (1 : ℝ) / N ≤ 2 * X ^ (-(1 / 10 : ℝ)) := by
    rw [Real.rpow_neg hX0.le, div_le_iff₀ (by exact_mod_cast hN1)]
    have hp : 0 < X ^ (1 / 10 : ℝ) := by positivity
    rw [mul_assoc, mul_comm, mul_assoc]
    have : X ^ (1 / 10 : ℝ) ≤ 2 * N := by linarith
    calc (1 : ℝ) = (X ^ (1 / 10 : ℝ))⁻¹ * X ^ (1 / 10 : ℝ) := by field_simp
      _ ≤ (X ^ (1 / 10 : ℝ))⁻¹ * (2 * N) := by gcongr
      _ = _ := by ring
  set eb : ℝ := (∑ τ, (σ τ)⁻¹ ^ 2) / N * ∏ τ, (σ τ)⁻¹ with heb
  have heb : eb ≤ 2 * cB * X ^ (-(1 / 40 : ℝ)) := by
    have e1 : eb ≤ (cB * (X ^ β0) ^ 2) * (2 * X ^ (-(1 / 10 : ℝ))) * X ^ β0 := by
      rw [heb, div_eq_mul_one_div]
      apply mul_le_mul _ hprod (Finset.prod_nonneg fun τ _ => (inv_nonneg.2 (hσ0 τ).le))
        (by positivity)
      exact mul_le_mul hsumsq hNinv (by positivity) (by positivity)
    have e2 : (X ^ β0) ^ 2 * X ^ (-(1 / 10 : ℝ)) * X ^ β0 ≤ X ^ (-(1 / 40 : ℝ)) := by
      rw [sq, ← Real.rpow_add hX0, ← Real.rpow_add hX0, ← Real.rpow_add hX0]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    calc eb ≤ _ := e1
      _ = 2 * cB * ((X ^ β0) ^ 2 * X ^ (-(1 / 10 : ℝ)) * X ^ β0) := by ring
      _ ≤ 2 * cB * X ^ (-(1 / 40 : ℝ)) := by gcongr
  -- the Fourier expansion at each point
  set box := Fintype.piFinset (fun _ : ct.active => Finset.Icc (-(N : ℤ)) N) with hbox
  set a : (ct.active → ℤ) → ℝ := fun n => ∏ τ, ptentCoeff (σ τ) (n τ) with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => Finset.prod_nonneg fun τ _ => ptentCoeff_nonneg _ _
  have hmass : ∑ n ∈ box, a n ≤ X ^ β0 := (claim_eq5_mass σ hσ0 hσ1 N).trans hprod
  set Tr : ℤ → ℕ → ℂ := fun x M =>
    ∑ n ∈ box, (a n : ℂ) * Spec.e (∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 x M) with hTr
  have hW : ∀ (x : ℤ) (M : ℕ), ‖((ct.W 1 x M : ℝ) : ℂ) - Tr x M‖ ≤ eb := by
    intro x M
    have hWp : ct.W 1 x M = ∏ τ : ct.active, ptent (σ τ) (ct.phi τ.1 x M) := by
      unfold Ctx.W
      rw [← Finset.prod_coe_sort]
    rw [hWp]
    exact claim_eq5_trunc σ (fun τ => ct.phi τ.1 x M) hσ0 hσ1 N hN1
  -- the modes
  have hnb : ∀ n ∈ box, ∀ τ, (|n τ| : ℝ) ≤ X ^ (1 / 10 : ℝ) := by
    intro n hn τ
    have := Fintype.mem_piFinset.1 hn τ
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 this
    have : |n τ| ≤ (N : ℤ) := abs_le.2 ⟨h1, h2⟩
    have : (|n τ| : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
    linarith
  set K : ℝ := ((4 * ct.Xn : ℕ) : ℝ) * (ct.Mset.card : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  have hmode : ∀ n ∈ box, ‖∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
      Spec.e (∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 x M + claim_eq5_psi ct h v x M)‖
      ≤ K * X ^ (-τ0) := fun n hn =>
    Hm ν hνm bd hB n (hnb n hn) h hh v hv0 hv
  -- the main sum
  set S : ℂ := ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
      ((ct.W 1 x M : ℝ) : ℂ) * Spec.e (claim_eq5_psi ct h v x M) with hS
  have hsplit : S = ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        (((ct.W 1 x M : ℝ) : ℂ) - Tr x M) * Spec.e (claim_eq5_psi ct h v x M) +
      ∑ n ∈ box, (a n : ℂ) * ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        Spec.e (∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 x M + claim_eq5_psi ct h v x M) := by
    have hTe : ∀ (x : ℤ) (M : ℕ), Tr x M * Spec.e (claim_eq5_psi ct h v x M) =
        ∑ n ∈ box, (a n : ℂ) *
          Spec.e (∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 x M + claim_eq5_psi ct h v x M) := by
      intro x M
      rw [hTr, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [H4.e_add]; ring
    have h2 : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        Tr x M * Spec.e (claim_eq5_psi ct h v x M) =
        ∑ n ∈ box, (a n : ℂ) * ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
          Spec.e (∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 x M + claim_eq5_psi ct h v x M) := by
      simp_rw [hTe, Finset.mul_sum]
      have hc : ∀ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ∑ n ∈ box, (a n : ℂ) *
            Spec.e (∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 (x : ℤ) M +
              claim_eq5_psi ct h v (x : ℤ) M)
          = ∑ n ∈ box, ∑ M ∈ ct.Mset, (a n : ℂ) *
            Spec.e (∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 (x : ℤ) M +
              claim_eq5_psi ct h v (x : ℤ) M) := fun x _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hc]
      exact Finset.sum_comm
    rw [← h2, hS, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun M _ => ?_
    ring
  have hSb : ‖S‖ ≤ K * (2 * cB * X ^ (-(1 / 40 : ℝ))) + X ^ β0 * (K * X ^ (-τ0)) := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ x ∈ Finset.range (4 * ct.Xn), ‖∑ M ∈ ct.Mset,
            (((ct.W 1 x M : ℝ) : ℂ) - Tr x M) * Spec.e (claim_eq5_psi ct h v x M)‖
          ≤ ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, eb := by
            refine Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun M _ => ?_)
            rw [norm_mul, H4.norm_e, mul_one]; exact hW x M
        _ = K * eb := by
            rw [Finset.sum_const, Finset.sum_const, Finset.card_range, hK]
            simp only [nsmul_eq_mul]; push_cast; ring
        _ ≤ K * (2 * cB * X ^ (-(1 / 40 : ℝ))) := mul_le_mul_of_nonneg_left heb hK0
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ box, ‖(a n : ℂ) * ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
            Spec.e (∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 x M + claim_eq5_psi ct h v x M)‖
          ≤ ∑ n ∈ box, a n * (K * X ^ (-τ0)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha0 n)]
            exact mul_le_mul_of_nonneg_left (hmode n hn) (ha0 n)
        _ = (∑ n ∈ box, a n) * (K * X ^ (-τ0)) := by rw [Finset.sum_mul]
        _ ≤ X ^ β0 * (K * X ^ (-τ0)) :=
            mul_le_mul_of_nonneg_right hmass (by positivity)
  -- back to the normalized weight
  have hZ0 : 0 < ct.Z 1 := by linarith
  have hgoal : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ((ct.jw x M : ℝ) : ℂ) *
        Spec.e (v * (ct.q h M : ℝ) ^ 2 *
          (((hasseDeriv 2 (derivative P)).eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ ct.B)
      = (((ct.Z 1 * K)⁻¹ : ℝ) : ℂ) * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    have hx' : (0 : ℤ) ≤ (x : ℤ) ∧ (x : ℤ) < 4 * (ct.Xn : ℤ) := by
      have := Finset.mem_range.1 hx
      constructor
      · positivity
      · exact_mod_cast this
    have hj : ct.jw x M = ct.W 1 x M * (ct.Z 1 * K)⁻¹ := by
      unfold Ctx.jw Ctx.Wext
      rw [if_pos hx', hK]
      push_cast
      field_simp
    rw [hj]
    unfold claim_eq5_psi
    push_cast
    ring
  rw [hgoal, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hZK : (ct.Z 1 * K)⁻¹ * K ≤ 1 := by
    rcases eq_or_lt_of_le hK0 with h0 | h0
    · rw [← h0]; simp
    · rw [mul_inv, mul_assoc, inv_mul_cancel₀ h0.ne', mul_one]
      exact inv_le_one_of_one_le₀ hZ
  have hc1 : X ^ (-(1 / 40 : ℝ)) ≤ X ^ (-(min (1 / 40) (τ0 / 2))) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by
      have := min_le_left (1 / 40 : ℝ) (τ0 / 2); linarith)
  have hc2 : X ^ β0 * X ^ (-τ0) ≤ X ^ (-(min (1 / 40) (τ0 / 2))) := by
    rw [← Real.rpow_add hX0]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by
      have := min_le_right (1 / 40 : ℝ) (τ0 / 2); linarith)
  have hfin : ‖S‖ ≤ K * ((2 * cB + 1) * X ^ (-(min (1 / 40) (τ0 / 2)))) := by
    refine hSb.trans ?_
    have : K * (2 * cB * X ^ (-(1 / 40 : ℝ))) + X ^ β0 * (K * X ^ (-τ0))
        = K * (2 * cB * X ^ (-(1 / 40 : ℝ)) + X ^ β0 * X ^ (-τ0)) := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_left _ hK0
    have h2cB : 0 ≤ 2 * cB := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hc1 h2cB]
  calc (ct.Z 1 * K)⁻¹ * ‖S‖ ≤ (ct.Z 1 * K)⁻¹ * (K * ((2 * cB + 1) *
          X ^ (-(min (1 / 40) (τ0 / 2))))) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = ((ct.Z 1 * K)⁻¹ * K) * ((2 * cB + 1) * X ^ (-(min (1 / 40) (τ0 / 2)))) := by ring
    _ ≤ 1 * ((2 * cB + 1) * X ^ (-(min (1 / 40) (τ0 / 2)))) :=
        mul_le_mul_of_nonneg_right hZK (by positivity)
    _ = _ := one_mul _

/-- INT eq. (5), uniform form. -/
def Eq5U (b d : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ c1 : ℝ, 0 < c1 ∧ ForPU b d pr (fun P cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ h < (cts ν).H, ∀ v : ℤ, v ≠ 0 →
        (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.01 : ℝ) →
        ‖∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, ((cts ν).jw x M : ℂ) *
            Spec.e (v * ((cts ν).q h M : ℝ) ^ 2 *
              (((hasseDeriv 2 (derivative P)).eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ (cts ν).B)‖
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1)))

theorem eq5U_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) : Eq5U b d := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨β0, hβ0, c1, hc1, Hs⟩ := eq5_scaleU b hb d hd
  obtain ⟨k1, hk1⟩ := claim_eq5_kchoice d m E (by omega) hE β0 hβ0
  obtain ⟨k2, hk2⟩ := eq4U_holds b hb d hd m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨max k1 (max k2 1), fun k hk hl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk2 k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk) hl
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2
  refine ⟨χ0, hχ0, fun χ hχ hχ' => ?_⟩
  refine ⟨c1, hc1, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨_, _, F⟩ := G χ hχ hχ'
  obtain ⟨_, _, ν0', hZ⟩ := F P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  obtain ⟨C, hC, ν0, Hν⟩ := Hs P rfl hlead ⟨m, E, a0, k, CP, η1, χ⟩ hE ha1 ha2
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk)
    (hk1 k (le_trans (le_max_left _ _) hk))
  refine ⟨C, hC, max ν0 (max ν0' ν1), fun ν hν => ?_⟩
  exact Hν ν (le_trans (le_max_left _ _) hν) (bands ν)
    (hbands ν (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν))
    (hZ ν (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν)).2.2

set_option maxHeartbeats 2000000 in
theorem guard_countU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → ∀ CP : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ l : ℕ, (ν : ℝ) ≤ l →
      (l : ℝ) ≤ P.natDegree * ν + CP - ε * ν → ∀ η : ℝ, 0 ≤ η →
      (((Finset.range (4 * b ^ ν)).filter (fun n : ℕ =>
          dist1 (((P.eval (n : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l) ≤ η)).card : ℝ) / (4 * (b : ℝ) ^ ν)
        ≤ 2 * η + 12 * ((b : ℝ) ^ ν) ^ (-τ) := by
  obtain ⟨Cp, Kp, hCp, hKp, hPAC⟩ := H4.poly_arc_count d hd
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set τ : ℝ := ε / (2 * (2 * Kp + d + 1)) with hτ
  have hden : 0 < 2 * (2 * Kp + d + 1) := by positivity
  have hτ0 : 0 < τ := by positivity
  -- exponent facts
  have hτd : (2 * Kp + d) * τ ≤ ε / 2 := by
    rw [hτ, mul_div_assoc', div_le_div_iff₀ hden (by norm_num)]; nlinarith
  have hs1 : 0 < 1 - 2 * τ * Kp := by
    have : 2 * τ * Kp ≤ (2 * Kp + d) * τ := by nlinarith
    linarith
  have hs2 : 0 < 1 - (2 * Kp + 1) * τ := by
    have : (2 * Kp + 1) * τ ≤ (2 * Kp + d) * τ := by nlinarith
    linarith
  refine ⟨τ, hτ0, ?_⟩
  intro P hPd hlead CP
  subst hPd
  set d := P.natDegree with hdd
  have had : (0 : ℝ) < (P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  obtain ⟨νa, hνa⟩ := claim_guard_tend b hb (2 * τ) (by positivity) 2
  obtain ⟨νb, hνb⟩ := claim_guard_tend b hb _ hs1 Cp
  obtain ⟨νc, hνc⟩ := claim_guard_tend b hb _ hs2 (Cp * P.leadingCoeff + 1)
  obtain ⟨νd, hνd⟩ := claim_guard_tend b hb (ε / 2) (by positivity) (Cp * (b : ℝ) ^ CP + 1)
  refine ⟨max (max νa νb) (max νc νd), fun ν hν l hl1 hl2 η hη => ?_⟩
  have hνa' := hνa ν (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν)
  have hνb' := hνb ν (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν)
  have hνc' := hνc ν (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν)
  have hνd' := hνd ν (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  set T : ℝ := X ^ (2 * τ) with hT
  set H' : ℕ := ⌊X ^ τ⌋₊ with hH'
  have hXτ1 : 1 ≤ X ^ τ := Real.one_le_rpow hX1 hτ0.le
  have hH'1 : 1 ≤ H' := (Nat.one_le_floor_iff _).2 hXτ1
  have hH'le : (H' : ℝ) ≤ X ^ τ := Nat.floor_le (by positivity)
  have hH'lt : X ^ τ < (H' : ℝ) + 1 := Nat.lt_floor_add_one _
  have hTK : T ^ Kp = X ^ (2 * τ * Kp) := by
    rw [hT, ← Real.rpow_mul hX0.le]
  have hNr : ((4 * b ^ ν : ℕ) : ℝ) = 4 * X := by push_cast; rfl
  have hCT : Cp * T ^ Kp ≤ X := by
    rw [hTK]
    calc Cp * X ^ (2 * τ * Kp) ≤ X ^ (1 - 2 * τ * Kp) * X ^ (2 * τ * Kp) :=
          mul_le_mul_of_nonneg_right hνb' (by positivity)
      _ = X := by rw [← Real.rpow_add hX0]; simp
  -- `b^l` bounds
  have hbl : X ≤ (b : ℝ) ^ l := by
    rw [hX]; exact pow_le_pow_right₀ hb1.le (by exact_mod_cast hl1)
  have hbl2 : (b : ℝ) ^ l ≤ X ^ d * (b : ℝ) ^ CP * (X ^ ε)⁻¹ := by
    have h1 : (b : ℝ) ^ ((d : ℝ) * ν) = X ^ d := by
      rw [mul_comm, Real.rpow_mul hb0.le, Real.rpow_natCast, Real.rpow_natCast]
    have h2 : (b : ℝ) ^ (ε * ν) = X ^ ε := by
      rw [mul_comm, Real.rpow_mul hb0.le, Real.rpow_natCast]
    have h3 : (b : ℝ) ^ ((CP : ℕ) : ℝ) = (b : ℝ) ^ CP := Real.rpow_natCast _ _
    calc (b : ℝ) ^ l = (b : ℝ) ^ ((l : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (b : ℝ) ^ ((d : ℝ) * ν + CP - ε * ν) := Real.rpow_le_rpow_of_exponent_le hb1.le hl2
      _ = _ := by rw [Real.rpow_sub hb0, Real.rpow_add hb0, h1, h2, h3, div_eq_mul_inv]
  have hcard := hPAC (4 * b ^ ν) H' T η 0 (fun i => (P.coeff i : ℝ) / (b : ℝ) ^ l) hνa'
    (by rw [hNr]; linarith) hH'1 hη (by
      intro q hq1 hqle
      have hqle' : (q : ℝ) ≤ Cp * X ^ ((2 * Kp + 1) * τ) := by
        refine hqle.trans ?_
        rw [hTK, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hCp.le
        calc X ^ (2 * τ * Kp) * (H' : ℝ) ≤ X ^ (2 * τ * Kp) * X ^ τ :=
              mul_le_mul_of_nonneg_left hH'le (by positivity)
          _ = _ := by rw [← Real.rpow_add hX0]; ring_nf
      -- q * a_d < b^l
      have hqa : (q : ℝ) * P.leadingCoeff < X := by
        calc (q : ℝ) * P.leadingCoeff ≤ Cp * X ^ ((2 * Kp + 1) * τ) * P.leadingCoeff :=
              mul_le_mul_of_nonneg_right hqle' had.le
          _ < (Cp * P.leadingCoeff + 1) * X ^ ((2 * Kp + 1) * τ) := by
              have : 0 < X ^ ((2 * Kp + 1) * τ) := by positivity
              nlinarith
          _ ≤ X ^ (1 - (2 * Kp + 1) * τ) * X ^ ((2 * Kp + 1) * τ) :=
              mul_le_mul_of_nonneg_right hνc' (by positivity)
          _ = X := by rw [← Real.rpow_add hX0]; simp
      have hcd : (q : ℝ) * ((P.coeff d : ℝ) / (b : ℝ) ^ l)
          = (((q * P.leadingCoeff : ℤ)) : ℝ) / ((b ^ l : ℕ) : ℝ) := by
        rw [Polynomial.leadingCoeff]; push_cast; ring
      have hfr := claim_guard_dist1_frac (q * P.leadingCoeff) (b ^ l)
        (mul_pos (by exact_mod_cast hq1) hlead) (by
          have : (((q * P.leadingCoeff : ℤ)) : ℝ) < ((b ^ l : ℕ) : ℝ) := by
            push_cast; linarith
          exact_mod_cast this)
      show _ < dist1 ((q : ℝ) * ((P.coeff d : ℝ) / (b : ℝ) ^ l))
      rw [hcd]
      refine lt_of_lt_of_le ?_ hfr
      -- Cp T^Kp H'^d / N^d < 1 / b^l
      have hblpos : (0 : ℝ) < (b : ℝ) ^ l := by positivity
      have hnum : Cp * T ^ Kp * (H' : ℝ) ^ d ≤ Cp * X ^ (ε / 2) := by
        rw [hTK, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hCp.le
        calc X ^ (2 * τ * Kp) * (H' : ℝ) ^ d ≤ X ^ (2 * τ * Kp) * (X ^ τ) ^ d :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hH'le d) (by positivity)
          _ = X ^ ((2 * Kp + d) * τ) := by
              rw [← Real.rpow_natCast (X ^ τ) d, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]
              ring_nf
          _ ≤ X ^ (ε / 2) := Real.rpow_le_rpow_of_exponent_le hX1 hτd
      have hNd : X ^ d ≤ ((4 * b ^ ν : ℕ) : ℝ) ^ d := by
        rw [hNr]; exact pow_le_pow_left₀ hX0.le (by linarith) d
      have hXd : 0 < X ^ d := by positivity
      have hXe : X ^ ε = X ^ (ε / 2) * X ^ (ε / 2) := by
        rw [← Real.rpow_add hX0]; ring_nf
      have hkey : Cp * X ^ (ε / 2) * (b : ℝ) ^ l < X ^ d := by
        have h1 : Cp * X ^ (ε / 2) * (b : ℝ) ^ l
            ≤ Cp * X ^ (ε / 2) * (X ^ d * (b : ℝ) ^ CP * (X ^ ε)⁻¹) :=
          mul_le_mul_of_nonneg_left hbl2 (by positivity)
        have h2 : Cp * X ^ (ε / 2) * (X ^ d * (b : ℝ) ^ CP * (X ^ ε)⁻¹)
            = X ^ d * (Cp * (b : ℝ) ^ CP) / X ^ (ε / 2) := by
          rw [hXe]; field_simp
        have h3 : X ^ d * (Cp * (b : ℝ) ^ CP) / X ^ (ε / 2) < X ^ d := by
          rw [div_lt_iff₀ (by positivity)]
          have : Cp * (b : ℝ) ^ CP < X ^ (ε / 2) := by linarith
          exact mul_lt_mul_of_pos_left this hXd
        linarith
      have hpos : (0 : ℝ) < ((4 * b ^ ν : ℕ) : ℝ) ^ d := by positivity
      rw [div_lt_div_iff₀ hpos (by positivity)]
      push_cast
      calc Cp * T ^ Kp * (H' : ℝ) ^ d * (b : ℝ) ^ l ≤ Cp * X ^ (ε / 2) * (b : ℝ) ^ l :=
            mul_le_mul_of_nonneg_right hnum hblpos.le
        _ < X ^ d := hkey
        _ ≤ _ := by rw [one_mul]; push_cast at hNd; exact hNd)
  -- identify the filter
  have hfil : ((Finset.range (4 * b ^ ν)).filter (fun n : ℕ =>
          dist1 (((P.eval (n : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l) ≤ η))
      = (Finset.range (4 * b ^ ν)).filter (fun t : ℕ =>
          dist1 (∑ i ∈ Finset.range (d + 1), (fun i => (P.coeff i : ℝ) / (b : ℝ) ^ l) i *
            (t : ℝ) ^ i - 0) ≤ η) := by
    refine Finset.filter_congr fun t _ => ?_
    have : (((P.eval (t : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l) = ∑ i ∈ Finset.range (d + 1),
        (fun i => (P.coeff i : ℝ) / (b : ℝ) ^ l) i * (t : ℝ) ^ i - 0 := by
      rw [Polynomial.eval_eq_sum_range, sub_zero]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [this]
  rw [hfil]
  rw [hNr] at hcard
  have h4X : 0 < 4 * X := by linarith
  rw [div_le_iff₀ h4X]
  -- bound the error terms
  have hH1 : (8 : ℝ) / ((H' : ℝ) + 1) ≤ 8 * X ^ (-τ) := by
    rw [Real.rpow_neg hX0.le, div_le_iff₀ (by positivity)]
    calc (8 : ℝ) = 8 * (X ^ τ)⁻¹ * X ^ τ := by field_simp
      _ ≤ 8 * (X ^ τ)⁻¹ * ((H' : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hH'lt.le (by positivity)
  have hlog : 1 + Real.log H' ≤ 2 * X ^ τ := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H' by exact_mod_cast hH'1)
    linarith
  have hT2 : T = X ^ τ * X ^ τ := by rw [hT, ← Real.rpow_add hX0]; ring_nf
  have hH2 : 2 * (1 + Real.log H') / T ≤ 4 * X ^ (-τ) := by
    rw [div_le_iff₀ (by positivity), hT2, Real.rpow_neg hX0.le]
    have : 4 * (X ^ τ)⁻¹ * (X ^ τ * X ^ τ) = 4 * X ^ τ := by field_simp
    rw [this]; linarith
  have e1 : 8 * (4 * X) / ((H' : ℝ) + 1) = 4 * X * (8 / ((H' : ℝ) + 1)) := by ring
  have e2 : 2 * (4 * X) * (1 + Real.log H') / T = 4 * X * (2 * (1 + Real.log H') / T) := by ring
  calc _ ≤ 2 * η * (4 * X) + 8 * (4 * X) / ((H' : ℝ) + 1) + 2 * (4 * X) * (1 + Real.log H') / T :=
        hcard
    _ ≤ 2 * η * (4 * X) + 4 * X * (8 * X ^ (-τ)) + 4 * X * (4 * X ^ (-τ)) := by
        rw [e1, e2]
        have := mul_le_mul_of_nonneg_left hH1 h4X.le
        have := mul_le_mul_of_nonneg_left hH2 h4X.le
        linarith
    _ = (2 * η + 12 * X ^ (-τ)) * (4 * X) := by ring

/-- INT §6 ¶3 (guards), uniform form. -/
def GuardU (b d : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 → c4 < c40 → ∃ c : ℝ, 0 < c ∧
    ForPU b d pr (fun P cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ l : ℕ, (1.79 : ℝ) * ν ≤ l →
          (l : ℝ) + (cts ν).wd ((cts ν).H - 1) ≤ P.natDegree * ν + (cts ν).pr.CP →
          ∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, (cts ν).jw x M *
            ((((cts ν).ubox ×ˢ Finset.range (cts ν).Y).filter (fun uy =>
              dist1 (((P.eval ((cts ν).pos x M uy.1 uy.2) : ℤ) : ℝ) / (b : ℝ) ^ l)
                ≤ ((b : ℝ) ^ ν) ^ (-c4))).card : ℝ) /
              ((∏ h : Fin (cts ν).H, ((cts ν).R h : ℝ)) * (cts ν).Y)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

set_option maxHeartbeats 2000000 in
theorem guardU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) : GuardU b d := by
  have hms := regimeU_and (massU_holds b hb d hd) (stabilityU_holds b hb d hd)
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := hms m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set Δk : ℝ := 2 * lam d / (m : ℝ) ^ k with hΔk
  have hΔk0 : 0 < Δk := by rw [hΔk]; unfold lam; positivity
  refine ⟨min η0 (min (1 / 2) (Δk / 10)), lt_min hη0 (lt_min (by norm_num) (by positivity)),
    fun η1 hη1 hη1' => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 hη1 (lt_of_lt_of_le hη1' (min_le_left _ _))
  have hη1h : η1 ≤ 1 / 2 :=
    (lt_of_lt_of_le hη1' (le_trans (min_le_right _ _) (min_le_left _ _))).le
  have hη1Δ : η1 ≤ Δk / 10 :=
    (lt_of_lt_of_le hη1' (le_trans (min_le_right _ _) (min_le_right _ _))).le
  refine ⟨min χ0 1, lt_min hχ0 one_pos, fun χ hχ hχ' => ?_⟩
  obtain ⟨⟨cm, hcm, Gm⟩, ⟨c2, hc2, Gs⟩⟩ := G χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  have hχ1 : χ ≤ 1 := (lt_of_lt_of_le hχ' (min_le_right _ _)).le
  set HmaxU : ℕ := ⌈4 * ((d : ℝ) + 1) / Δk⌉₊ with hHmaxU
  set εU : ℝ := χ * χ ^ (2 * HmaxU) * η1 with hεU
  have hεU0 : 0 < εU := by positivity
  have hεU1 : εU ≤ 1 := by
    have h1 : χ * χ ^ (2 * HmaxU) ≤ 1 := mul_le_one₀ hχ1 (by positivity) (pow_le_one₀ hχ.le hχ1)
    calc εU ≤ 1 * η1 := mul_le_mul_of_nonneg_right h1 hη1.le
      _ ≤ 1 := by linarith
  obtain ⟨τ, hτ, Hg0⟩ := guard_countU b hb d (by omega) εU hεU0 hεU1
  refine ⟨1, one_pos, fun c4 hc4 _ => ?_⟩
  set c : ℝ := min (min c4 τ) (min cm c2) with hc
  have hc0 : 0 < c := lt_min (lt_min hc4 hτ) (lt_min hcm hc2)
  refine ⟨c, hc0, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  obtain ⟨Cm, hCm, νm, Hm⟩ := Gm P rfl hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, νs, Hs⟩ := Gs P rfl hlead CP hCP ν1 bands hbands
  obtain ⟨νg, Hg⟩ := Hg0 P rfl hlead CP
  dsimp (config := { zeta := false }) only [withCP] at hbands Hm Hs ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hΔ : 0 < Dl P.natDegree pr := hΔk0
  -- the band count is bounded (as in `claim_L_growth`)
  set Hmax : ℕ := ⌈4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr⌉₊ with hHmax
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
    push_cast at hcn hA
    have key : ((bands ν).H : ℝ) * (Dl P.natDegree pr * ν) ≤ 4 * (((P.natDegree : ℝ) + 1) * ν) := by
      nlinarith
    have hle : ((bands ν).H : ℝ) ≤ 4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr := by
      rw [le_div_iff₀ hΔ]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  -- the guard margin `ε`
  set ε : ℝ := χ * χ ^ (2 * Hmax) * η1 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    have h1 : χ * χ ^ (2 * Hmax) ≤ 1 := mul_le_one₀ hχ1 (by positivity) (pow_le_one₀ hχ.le hχ1)
    calc ε ≤ 1 * η1 := mul_le_mul_of_nonneg_right h1 hη1.le
      _ ≤ 1 := by linarith
  have hεε : ε = εU := rfl
  refine ⟨2 + 12 + Cm + C2, by positivity,
    max (max ν1 (max CP 1)) (max νg (max νm νs)), fun ν hν l hl1 hl2 => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνg : νg ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνm : νm ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνs : νs ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  -- `η_h ≤ η₁ ≤ Δ/10`, so the box coordinates are within the stability range
  have hRb : ∀ h : ℕ, (ct.R h : ℝ) ≤ X ^ (Δk / 10) := by
    intro h
    have hηh : ct.η h ≤ Δk / 10 := by
      show χ ^ (2 * h) * η1 ≤ Δk / 10
      have : χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1
      nlinarith
    calc (ct.R h : ℝ) ≤ X ^ ct.η h := Nat.floor_le (Real.rpow_nonneg hX0.le _)
      _ ≤ X ^ (Δk / 10) := Real.rpow_le_rpow_of_exponent_le hX1 hηh
  have hstab : ∀ u ∈ ct.ubox, ∀ y < ct.Y, ∑ x ∈ Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), ∑ M ∈ ct.Mset,
        |ct.Wext 1 (ct.pos x M u y) M - ct.Wext 1 x M| / ct.Z 1 /
          (4 * (ct.Xn : ℝ) * ct.Mset.card) ≤ C2 * X ^ (-c2) := by
    intro u hu y hy
    rw [Ctx.ubox, Fintype.mem_piFinset] at hu
    refine Hs ν hνs (fun h _ => (u h : ℤ)) (fun _ => (y : ℤ)) (fun h _ => ?_) (fun _ => ?_)
    · have h1 : ((u h : ℤ) : ℝ) ≤ ct.R h := by
        have := Finset.mem_range.1 (hu h)
        exact_mod_cast this.le
      rw [abs_of_nonneg (by positivity)]
      exact h1.trans (hRb h)
    · have h1 : ((y : ℤ) : ℝ) ≤ ct.Y := by exact_mod_cast hy.le
      rw [abs_of_nonneg (by positivity)]
      exact h1.trans (hRb _)
  have hmass := (Hm ν hνm).2
  -- the lower edge is at distance `≥ εν` below the top
  have hwd : ε * ν ≤ ct.wd (ct.H - 1) := by
    show χ * χ ^ (2 * Hmax) * η1 * ν ≤ χ * (χ ^ (2 * ((bands ν).H - 1)) * η1) * ν
    have hH := hHb ν hν1 hνCP hνone
    have : χ ^ (2 * Hmax) ≤ χ ^ (2 * ((bands ν).H - 1)) :=
      pow_le_pow_of_le_one hχ.le hχ1 (by omega)
    have hνr : (0 : ℝ) ≤ ν := by positivity
    have := mul_le_mul_of_nonneg_left this hχ.le
    have := mul_le_mul_of_nonneg_right this hη1.le
    have := mul_le_mul_of_nonneg_right this hνr
    nlinarith
  have hl1' : (ν : ℝ) ≤ l := by
    have : (0 : ℝ) ≤ ν := by positivity
    linarith
  have hl2' : (l : ℝ) ≤ P.natDegree * ν + CP - ε * ν := by
    have : (l : ℝ) + ct.wd (ct.H - 1) ≤ P.natDegree * ν + CP := hl2
    linarith
  have hcount := Hg ν hνg l hl1' hl2' (X ^ (-c4)) (by positivity)
  have hmain := claim_guard_main ct l (X ^ (-c4)) (Cm * X ^ (-cm)) (C2 * X ^ (-c2))
    (2 * X ^ (-c4) + 12 * X ^ (-τ)) hmass hstab hcount (by positivity)
  refine le_trans hmain ?_
  have hpow : ∀ a : ℝ, c ≤ a → X ^ (-a) ≤ X ^ (-c) := fun a ha =>
    Real.rpow_le_rpow_of_exponent_le hX1 (neg_le_neg ha)
  have e1 := hpow c4 (le_trans (min_le_left _ _) (min_le_left _ _))
  have e2 := hpow τ (le_trans (min_le_left _ _) (min_le_right _ _))
  have e3 := hpow cm (le_trans (min_le_right _ _) (min_le_left _ _))
  have e4 := hpow c2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have f3 := mul_le_mul_of_nonneg_left e3 hCm
  have f4 := mul_le_mul_of_nonneg_left e4 hC2
  nlinarith

/-- INT §6 (Cauchy step), uniform form: `c40` before `P` and `CP`. -/
def CauchyU (b d : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 → c4 < c40 →
    ForPU b d pr (fun P cts => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ x : ℤ, 0 ≤ x → x < 4 * ((cts ν).Xn : ℤ) → ∀ M ∈ (cts ν).Mset, (cts ν).W 1 x M ≠ 0 →
      ∀ (hh : Fin (cts ν).H) (lo hi : ℕ), (cts ν).bd.bot hh ≤ lo → hi ≤ (cts ν).bd.top hh →
        (cts ν).wd hh ≤ (hi : ℝ) - lo → (hi : ℝ) - lo ≤ 3 * (cts ν).wd hh →
      ∀ (v : Fin (cts ν).H → ℤ), (∀ i, (|v i| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 20)) →
      ∀ (uh : ℤ), (|uh| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 20) →
      ∀ (ul : Fin (cts ν).H → ℕ), (∀ i, ul i < (cts ν).R i) → ∀ y < (cts ν).Y,
      ∀ Δt : ℤ, |Δt| < (cts ν).G hh →
        let c : ℤ := x + ∑ i : Fin (cts ν).H, (if i < hh then (cts ν).q i M * v i else 0)
        let n : ℤ := c + (cts ν).q hh M * uh
          + ∑ i : Fin (cts ν).H, (if hh < i then (cts ν).q i M * (ul i : ℤ) else 0)
          + ((cts ν).Q : ℤ) * y
        (∀ α ∈ (cts ν).monos hh, dist1 ((cts ν).fco hh M hi c α * Δt) ≤ 2 * (cts ν).dco hh α) →
        ((b : ℝ) ^ ν) ^ (-c4) < dist1 (((P.eval n : ℤ) : ℝ) / (b : ℝ) ^ lo) →
        H4.word b lo hi (P.eval (n + (cts ν).q hh M * Δt)) = H4.word b lo hi (P.eval n)))

set_option maxHeartbeats 2000000 in
theorem cauchyU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) : CauchyU b d := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := eq6U_holds b hb d hd m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk0 hl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk0 hl
  have hm : 1 ≤ m := hE.1
  have hlam : 0 < lam d := by
    unfold lam
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  set Δ0 : ℝ := 2 * lam d / (m : ℝ) ^ k with hΔ0
  have hΔ0pos : 0 < Δ0 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  refine ⟨min η0 (Δ0 / 20), lt_min hη0 (by positivity), fun η1 hη1pos hη1lt => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 hη1pos (lt_of_lt_of_le hη1lt (min_le_left _ _))
  have hη1Δ : η1 ≤ Δ0 / 20 := (hη1lt.trans_le (min_le_right _ _)).le
  refine ⟨min χ0 1, lt_min hχ0 one_pos, fun χ hχpos hχlt => ?_⟩
  have eq6 := G χ hχpos (lt_of_lt_of_le hχlt (min_le_left _ _))
  have hχ1 : χ ≤ 1 := (hχlt.trans_le (min_le_right _ _)).le
  set C0 : ℕ := ⌈4 * ((d : ℝ) + 1) / Δ0⌉₊ with hC0
  set c40 : ℝ := χ ^ (2 * C0 + 1) * η1 / 2 with hc40
  have hc40pos : 0 < c40 := by positivity
  refine ⟨c40, hc40pos, fun c4 hc4 hc4lt => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hB
  subst hPd
  obtain ⟨ν6, h6⟩ := eq6 P rfl hlead CP hCP ν1 bands hB
  dsimp (config := { zeta := false }) only [withCP] at hB h6 ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hDl : Dl P.natDegree pr = Δ0 := rfl
  have hHb0 : ∀ ν, ν1 ≤ ν → CP ≤ ν → 1 ≤ ν → (bands ν).H ≤ C0 := by
    intro ν hν hCPν hν1
    obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hB ν hν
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
    push_cast at hcn hA
    have hΔ : 0 < Dl P.natDegree pr := by rw [hDl]; exact hΔ0pos
    have key : ((bands ν).H : ℝ) * (Dl P.natDegree pr * ν) ≤ 4 * (((P.natDegree : ℝ) + 1) * ν) := by
      nlinarith
    have hle : ((bands ν).H : ℝ) ≤ 4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr := by
      rw [le_div_iff₀ hΔ]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    rw [hDl] at hle
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  have hHb : ∀ ν, max ν1 (max CP 1) ≤ ν → (bands ν).H ≤ C0 := fun ν hν =>
    hHb0 ν (le_trans (le_max_left _ _) hν) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν)
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν)
  set d : ℕ := P.natDegree with hdd
  obtain ⟨n1, hn1⟩ := claim_cauchy_step_large b hb c4 (4 * ((d * d ^ (C0 + 1) : ℕ) : ℝ)) hc4
  obtain ⟨n2, hn2⟩ := claim_cauchy_step_large b hb Δ0 4 hΔ0pos
  obtain ⟨n3, hn3⟩ := claim_cauchy_step_large b hb (Δ0 / 20) 2 (by positivity)
  refine ⟨max (max ν1 ν6) (max (max CP 1) (max n1 (max n2 n3))), fun ν hν => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν6 : ν6 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνCP1 : max CP 1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν01 : 1 ≤ ν := le_trans (le_max_right _ _) hνCP1
  have hνn1 : n1 ≤ ν := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hν
  have hνn2 : n2 ≤ ν := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hν
  have hνn3 : n3 ≤ ν := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hν
  have hHν : (bands ν).H ≤ C0 := hHb ν (max_le hν1 hνCP1)
  have hd0 : 1 ≤ d := by omega
  have hKmono : (d * d ^ ((bands ν).H + 1) : ℕ) ≤ d * d ^ (C0 + 1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd0 (by omega))
  have hKR : (((d * d ^ ((bands ν).H + 1) : ℕ)) : ℝ) ≤ ((d * d ^ (C0 + 1) : ℕ) : ℝ) := by
    exact_mod_cast hKmono
  have hc40le : c40 ≤ η1 / 2 := by
    have : χ ^ (2 * C0 + 1) ≤ 1 := pow_le_one₀ hχpos.le hχ1
    rw [hc40]; nlinarith
  refine claim_cauchy_step_nu (⟨b, P, pr, ν, bands ν⟩ : Ctx) hb (by show P.natDegree ≠ 0; omega) c4 hc4 (hB ν hν1)
    ?_ hη1pos ?_ hχpos hχ1 ?_ ?_ ?_ ?_ ?_ (h6 ν hν6)
  · show 0 < Dl P.natDegree pr
    rw [hDl]; exact hΔ0pos
  · show η1 ≤ Dl P.natDegree pr / 20
    rw [hDl]; exact hη1Δ
  · intro h
    show 2 * c4 ≤ χ * (χ ^ (2 * (h : ℕ)) * η1)
    have hhC : (h : ℕ) ≤ C0 := le_trans (Nat.le_of_lt h.isLt) hHν
    have h1 : χ ^ (2 * C0 + 1) ≤ χ ^ (2 * (h : ℕ) + 1) :=
      pow_le_pow_of_le_one hχpos.le hχ1 (by omega)
    have : χ * (χ ^ (2 * (h : ℕ)) * η1) = χ ^ (2 * (h : ℕ) + 1) * η1 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right h1 hη1pos.le
    rw [hc40] at hc4lt
    linarith
  · show c4 ≤ 10 * Dl P.natDegree pr
    rw [hDl]; linarith
  · show 4 * (((d * d ^ ((bands ν).H + 1) : ℕ) : ℝ)) ≤ ((b : ℝ) ^ ν) ^ c4
    have := hn1 ν hνn1
    linarith
  · show 4 ≤ ((b : ℝ) ^ ν) ^ (Dl P.natDegree pr)
    rw [hDl]; exact hn2 ν hνn2
  · show 2 ≤ ((b : ℝ) ^ ν) ^ (Dl P.natDegree pr / 20)
    rw [hDl]; exact hn3 ν hνn3

set_option maxHeartbeats 2000000 in
theorem samplingU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) : SamplingU b d γ D := by
  have hreg := regimeU_and (massU_holds b hb d hd) (stabilityU_holds b hb d hd)
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := hreg m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk0 hkl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk0 hkl
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hd3' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hlamd : 0 < lam d := by unfold lam; positivity
  have hlam'd : lam d ≤ 1 / 3000 := by
    unfold lam
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set Δ : ℝ := 2 * lam d / (m : ℝ) ^ k with hΔdef
  have hΔ : 0 < Δ := by positivity
  refine ⟨min η0 (min (Δ / 10) (1 / 1000)),
    lt_min hη0 (lt_min (by positivity) (by norm_num)), fun η1 h1 h2 => ?_⟩
  have h2a : η1 < η0 := lt_of_lt_of_le h2 (min_le_left _ _)
  have h2b : η1 < Δ / 10 := lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_left _ _))
  have h2c : η1 < 1 / 1000 := lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2a
  refine ⟨min χ0 1, lt_min hχ0 one_pos, fun χ hχ hχ' => ?_⟩
  obtain ⟨⟨cm, hcm, Gm⟩, ⟨c2, hc2, Gs⟩⟩ := G χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  have hχ1 : χ ≤ 1 := (lt_of_lt_of_le hχ' (min_le_right _ _)).le
  have hc : 0 < min (min cm c2) (1 / 20) := lt_min (lt_min hcm hc2) (by norm_num)
  refine ⟨min (min cm c2) (1 / 20), hc, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd3 : (3 : ℝ) ≤ P.natDegree := hd3'
  have hlam : 0 < lam P.natDegree := hlamd
  have hlam' : lam P.natDegree ≤ 1 / 3000 := hlam'd
  obtain ⟨Cm, hCm, νm, HM⟩ := Gm P rfl hlead CP hCP ν1 bands hbands
  obtain ⟨Cs, hCs, νs, HS⟩ := Gs P rfl hlead CP hCP ν1 bands hbands
  dsimp (config := { zeta := false }) only [withCP] at hbands HM HS ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hDl : Dl P.natDegree pr = Δ := rfl
  set HB : ℝ := 4 * ((P.natDegree : ℝ) + 1) / Δ with hHB
  have hHB0 : 0 ≤ HB := by positivity
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  have tend : ∀ s : ℝ, 0 < s → ∀ K : ℝ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → K ≤ ((b : ℝ) ^ ν) ^ s := by
    intro s hs K
    have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ s) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hs).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
    exact Filter.eventually_atTop.1 (ht.eventually_ge_atTop K)
  obtain ⟨νa, hνa⟩ := tend 0.049 (by norm_num) 2
  obtain ⟨νb, hνb⟩ := tend 0.849 (by norm_num) (4 * HB + 1)
  refine ⟨8 * Cm + 4 * Cs + 8, by positivity,
    max (max ν1 (max CP 1)) (max (max νm νs) (max νa νb)), ?_⟩
  intro ν hν a a' ha ha' Rp hRp
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνm : νm ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hνs : νs ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hνa' : νa ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνb' : νb ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hXr : ct.Xr = X := rfl
  have hXnr : (ct.Xn : ℝ) = X := by simp [Ctx.Xn, ct, X]
  have hXn1 : 1 ≤ ct.Xn := by
    have : (1 : ℝ) ≤ ct.Xn := by rw [hXnr]; exact hX1
    exact_mod_cast this
  have hBν := hbands ν hν1
  have hctΔ : ct.Δ = Δ := rfl
  -- coordinates
  have hηle : ∀ h : ℕ, ct.η h ≤ η1 := by
    intro h
    show χ ^ (2 * h) * η1 ≤ η1
    have : χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1
    nlinarith
  have hη0' : ∀ h : ℕ, 0 ≤ ct.η h := fun h => by
    show 0 ≤ χ ^ (2 * h) * η1
    positivity
  have hRle : ∀ h : ℕ, (ct.R h : ℝ) ≤ X ^ η1 := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hX0.le _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 (hηle h)
  have hR1 : ∀ h : ℕ, 1 ≤ ct.R h := by
    intro h
    exact Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hX1 (hη0' h))
  have hXηΔ : X ^ η1 ≤ X ^ (Δ / 10) := Real.rpow_le_rpow_of_exponent_le hX1 h2b.le
  have hXη3 : X ^ η1 ≤ X ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 h2c.le
  have hu : ∀ u ∈ ct.ubox, ∀ h, (u h : ℝ) ≤ ct.Xr ^ (ct.Δ / 10) := by
    intro u hu h
    rw [Ctx.ubox, Fintype.mem_piFinset] at hu
    have h1 : u h < ct.R h := Finset.mem_range.1 (hu h)
    have h2 : (u h : ℝ) ≤ ct.R h := by exact_mod_cast h1.le
    rw [hXr, hctΔ]
    calc (u h : ℝ) ≤ ct.R h := h2
      _ ≤ X ^ η1 := hRle h
      _ ≤ X ^ (Δ / 10) := hXηΔ
  have huX : ∀ u ∈ ct.ubox, ∀ h, (u h : ℝ) ≤ X ^ (1 / 1000 : ℝ) := by
    intro u hu h
    rw [Ctx.ubox, Fintype.mem_piFinset] at hu
    have h1 : u h < ct.R h := Finset.mem_range.1 (hu h)
    have h2 : (u h : ℝ) ≤ ct.R h := by exact_mod_cast h1.le
    calc (u h : ℝ) ≤ ct.R h := h2
      _ ≤ X ^ η1 := hRle h
      _ ≤ X ^ (1 / 1000 : ℝ) := hXη3
  have hy : ∀ y < ct.Y, (y : ℝ) ≤ ct.Xr ^ (ct.Δ / 10) := by
    intro y hy
    have h2 : (y : ℝ) ≤ ct.Y := by exact_mod_cast hy.le
    rw [hXr, hctΔ]
    calc (y : ℝ) ≤ ct.Y := h2
      _ ≤ X ^ η1 := hRle ct.H
      _ ≤ X ^ (Δ / 10) := hXηΔ
  have hyX : ∀ y < ct.Y, (y : ℝ) ≤ X ^ (1 / 1000 : ℝ) := by
    intro y hy
    have h2 : (y : ℝ) ≤ ct.Y := by exact_mod_cast hy.le
    calc (y : ℝ) ≤ ct.Y := h2
      _ ≤ X ^ η1 := hRle ct.H
      _ ≤ X ^ (1 / 1000 : ℝ) := hXη3
  -- sizes of `b^{a_h}`, `M`, `Q`, `H`
  have hal : ∀ h : Fin ct.H, (b : ℝ) ^ (ct.bd.a h) ≤ X ^ (1 / 1000 : ℝ) := by
    intro h
    obtain ⟨-, -, -, -, l, -, -, e, he, e', -, -, hae⟩ := hBν.2.2.2.2 h h.2
    apply claim_sampling_powle b ν _ (by omega)
    have hemk : (e : ℝ) < (m : ℝ) ^ k := by
      exact_mod_cast claim_sampling_digitSet_lt m E k hE.2.1 e he
    have hmk : (0 : ℝ) < (m : ℝ) ^ k := by positivity
    have hfr : (e : ℝ) / (m : ℝ) ^ k ≤ 1 := (div_le_one hmk).2 hemk.le
    have hfr0 : 0 ≤ (e : ℝ) / (m : ℝ) ^ k := by positivity
    have hν0 : (0 : ℝ) ≤ ν := by positivity
    have hlo : 0 ≤ (a0 + lam P.natDegree * e / (m : ℝ) ^ k) * ν := by
      have : 0 ≤ lam P.natDegree * e / (m : ℝ) ^ k := by positivity
      nlinarith
    show ((bands ν).a h : ℝ) ≤ 1 / 1000 * ν
    rw [hae]
    refine (Nat.floor_le hlo).trans ?_
    have : lam P.natDegree * e / (m : ℝ) ^ k ≤ lam P.natDegree := by
      rw [mul_div_assoc]; nlinarith
    nlinarith
  have hMle : ∀ M ∈ ct.Mset, (M : ℝ) ≤ 2 * X ^ (1 / 20 : ℝ) := by
    intro M hM
    rw [Ctx.Mset, Finset.mem_Icc] at hM
    have h1 : (M : ℝ) ≤ 2 * ct.Xr ^ mu ct.d :=
      (Nat.cast_le.2 hM.2).trans (Nat.floor_le (by unfold Ctx.Xr; positivity))
    have hmu : mu ct.d ≤ 1 / 20 := by
      unfold mu
      split_ifs
      · norm_num
      · show lam P.natDegree ≤ 1 / 20
        linarith
    rw [hXr] at h1
    have := Real.rpow_le_rpow_of_exponent_le hX1 hmu
    linarith
  have hQ : (ct.Q : ℝ) ≤ X ^ (0.9 : ℝ) := by
    show ((b ^ Aex ν : ℕ) : ℝ) ≤ X ^ (0.9 : ℝ)
    push_cast
    apply claim_sampling_powle b ν _ (by omega)
    exact Nat.floor_le (by positivity)
  have hHle : (ct.H : ℝ) ≤ HB := by
    rw [hHB, ← hDl]
    exact claim_sampling_Hbound P pr ν (bands ν) hBν (by rw [hDl]; exact hΔ) hνCP hνone
  -- the shift bound
  have hXa := hνa ν hνa'
  have hXb := hνb ν hνb'
  have hS : ∀ M ∈ ct.Mset, ∀ u ∈ ct.ubox, ∀ y < ct.Y,
      ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y : ℤ) : ℝ) < ct.Xr ^ (0.95 : ℝ) ∧
      ∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y ≤ ct.Xn := by
    intro M hM u hu y hy
    have hterm : ∀ h : Fin ct.H, ((ct.q h M * (u h : ℤ) : ℤ) : ℝ) ≤ 2 * X ^ (0.052 : ℝ) := by
      intro h
      have e1 : ((ct.q h M * (u h : ℤ) : ℤ) : ℝ) = (b : ℝ) ^ (ct.bd.a h) * M * u h := by
        unfold Ctx.q; push_cast; rfl
      rw [e1]
      have hp : X ^ (1 / 1000 : ℝ) * (2 * X ^ (1 / 20 : ℝ)) * X ^ (1 / 1000 : ℝ)
          = 2 * X ^ (0.052 : ℝ) := by
        rw [show (0.052 : ℝ) = 1 / 1000 + 1 / 20 + 1 / 1000 by norm_num,
          Real.rpow_add hX0, Real.rpow_add hX0]
        ring
      rw [← hp]
      have hu0 : (0 : ℝ) ≤ u h := by positivity
      have hM0 : (0 : ℝ) ≤ M := by positivity
      exact mul_le_mul (mul_le_mul (hal h) (hMle M hM) hM0 (by positivity)) (huX u hu h) hu0
        (by positivity)
    have hsum : ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) : ℤ) : ℝ) ≤ HB * (2 * X ^ (0.052 : ℝ)) := by
      rw [Int.cast_sum]
      calc ∑ h : Fin ct.H, ((ct.q h M * (u h : ℤ) : ℤ) : ℝ)
          ≤ ∑ h : Fin ct.H, 2 * X ^ (0.052 : ℝ) := Finset.sum_le_sum fun h _ => hterm h
        _ = (ct.H : ℝ) * (2 * X ^ (0.052 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ HB * (2 * X ^ (0.052 : ℝ)) := mul_le_mul_of_nonneg_right hHle (by positivity)
    have hQy : (((ct.Q : ℤ) * y : ℤ) : ℝ) ≤ X ^ (0.901 : ℝ) := by
      push_cast
      have hp : X ^ (0.9 : ℝ) * X ^ (1 / 1000 : ℝ) = X ^ (0.901 : ℝ) := by
        rw [← Real.rpow_add hX0]; norm_num
      rw [← hp]
      exact mul_le_mul (hQ) (hyX y hy) (by positivity) (by positivity)
    have hsplit1 : X ^ (0.901 : ℝ) = X ^ (0.849 : ℝ) * X ^ (0.052 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have hsplit2 : X ^ (0.95 : ℝ) = X ^ (0.049 : ℝ) * X ^ (0.901 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have hp52 : 0 < X ^ (0.052 : ℝ) := by positivity
    have hp901 : 0 < X ^ (0.901 : ℝ) := by positivity
    have k1 : HB * (2 * X ^ (0.052 : ℝ)) ≤ X ^ (0.901 : ℝ) / 2 := by
      rw [hsplit1]
      have := mul_le_mul_of_nonneg_right hXb hp52.le
      nlinarith
    have k2 : 2 * X ^ (0.901 : ℝ) ≤ X ^ (0.95 : ℝ) := by
      rw [hsplit2]; exact mul_le_mul_of_nonneg_right hXa hp901.le
    have hlt : ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y : ℤ) : ℝ)
        < X ^ (0.95 : ℝ) := by
      rw [Int.cast_add]
      linarith
    refine ⟨by rw [hXr]; exact hlt, ?_⟩
    have h95 : X ^ (0.95 : ℝ) ≤ X := by
      calc X ^ (0.95 : ℝ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        _ = X := Real.rpow_one X
    have : ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y : ℤ) : ℝ) ≤ ((ct.Xn : ℤ) : ℝ) := by
      rw [Int.cast_natCast, hXnr]; linarith
    exact_mod_cast this
  -- the sampling step at scale `ν`
  have hmain := claim_sampling_at ct γ Rp a a' hXn1 ha ha' (Cm * X ^ (-cm)) (Cs * X ^ (-c2))
    (HM ν hνm).2 (fun u y hu hy => HS ν hνs u y hu hy) hu hy hS hR1 (hR1 _)
  have hF : ∑ n ∈ Ico a a', ct.F γ Rp n
      = ∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + Rp.eval (n : ℝ)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [Ctx.F, ct]
  rw [hF, hXnr, hXr] at hmain
  refine hmain.trans ?_
  set c := min (min cm c2) (1 / 20 : ℝ) with hcdef
  have hcm' : c ≤ cm := (min_le_left _ _).trans (min_le_left _ _)
  have hc2' : c ≤ c2 := (min_le_left _ _).trans (min_le_right _ _)
  have hc20 : c ≤ 1 / 20 := min_le_right _ _
  have ex : ∀ t : ℝ, c ≤ t → X * X ^ (-t) ≤ X ^ (1 - c) := by
    intro t ht
    rw [show X * X ^ (-t) = X ^ (1 - t) by
      rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have e1 := ex cm hcm'
  have e2 := ex c2 hc2'
  have hceil : (⌈X ^ (0.95 : ℝ)⌉₊ : ℝ) ≤ 2 * X ^ (1 - c) := by
    have h1 : (⌈X ^ (0.95 : ℝ)⌉₊ : ℝ) < X ^ (0.95 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : X ^ (0.95 : ℝ) ≤ X ^ (1 - c) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have h3 : 1 ≤ X ^ (1 - c) := Real.one_le_rpow hX1 (by linarith)
    linarith
  have k1 := mul_le_mul_of_nonneg_left e1 hCm
  have k2 := mul_le_mul_of_nonneg_left e2 hCs
  have hrw : 4 * X * (2 * (Cm * X ^ (-cm)) + Cs * X ^ (-c2))
      = 8 * (Cm * (X * X ^ (-cm))) + 4 * (Cs * (X * X ^ (-c2))) := by ring
  rw [hrw]
  nlinarith

/-- `claim_law_mass`, uniform form. -/
def LawMassU (b d : ℕ) : Prop :=
  RegimeU d (fun pr => ForPU b d pr (fun _ cts => ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s → (cts ν).lawMass s ≤ 2))

theorem lawMassU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) : LawMassU b d := by
  have h := regimeU_and (eq4U_holds b hb d hd) (massU_holds b hb d hd)
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := h m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2
  refine ⟨χ0, hχ0, fun χ hχ hχ' => ?_⟩
  obtain ⟨⟨c1, hc1, G1⟩, ⟨c, hc, G2⟩⟩ := G χ hχ hχ'
  intro P hPd hlead CP hCP ν1 bands hbands Nmax
  obtain ⟨C1, hC1, ν01, H1⟩ := G1 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν02, H2⟩ := G2 P hPd hlead CP hCP ν1 bands hbands
  dsimp (config := { zeta := false }) only [withCP] at H1 H2 ⊢
  have hlim : Filter.Tendsto (fun ν : ℕ => C * ((b : ℝ) ^ ν) ^ (-c)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun ν : ℕ => (b : ℝ) ^ ν) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hb)
    have h2 := (tendsto_rpow_neg_atTop hc).comp h1
    simpa using h2.const_mul C
  obtain ⟨ν03, H3⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds one_pos))
  refine ⟨max (max ν01 ν02) ν03, fun ν hν N _ s hs => ?_⟩
  have hν1 : ν01 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν2 : ν02 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν3 : ν03 ≤ ν := le_trans (le_max_right _ _) hν
  have hZ := (H1 ν hν1).2.2
  have hm := (H2 ν hν2).1
  have hl := claim_law_mass_ctx _ (by linarith) s hs
  have h3 := H3 ν hν3
  have hmm : (∑ x ∈ Finset.range (4 * ((⟨b, P, ⟨m, E, a0, k, CP, η1, χ⟩, ν, bands ν⟩ : Ctx)).Xn),
      ∑ M ∈ (⟨b, P, ⟨m, E, a0, k, CP, η1, χ⟩, ν, bands ν⟩ : Ctx).Mset,
        (⟨b, P, ⟨m, E, a0, k, CP, η1, χ⟩, ν, bands ν⟩ : Ctx).jw x M) ≤ 2 := by
    have := (abs_le.1 hm).2
    linarith
  exact le_trans hl hmm

/-- `claim_eq9` (failing samples), uniform form: `ℓ0` and the saving before `P` (open G2 node). -/
def Eq9U (b d : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 → ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
        (cts ν).failMass s ℓ ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `claim_block_deletion`, uniform form: `ℓ0`, `Kmax` and the saving before `P` (open G2 node). -/
def BlockDelU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (D : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∃ Kmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ∃ c : ℝ, 0 < c ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
        (cts ν).SchedOK s →
        ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
        ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
          ∃ K', 1 ≤ K' ∧ K' ≤ Kmax ∧
            ((cts ν).tmean s γ Rp x M u t t') ^ (2 ^ K')
              ≤ C * ((cts ν).L ℓ : ℝ) ^ ((K' : ℝ) * ρ) *
                  ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
                    cubeCarry b hb γ ((cts ν).lexp ℓ) K' (fun ω => (κ ω : ℕ))
                + C * ((b : ℝ) ^ ν) ^ (-c)))

set_option maxHeartbeats 2000000 in
/-- **PROVED** (conditional on `Eq9U`, `BlockDelU`): `LowU` (the proof of `claim_low_word`,
with every exponent chosen before `P`; `law_mass`, `L_growth` and `terminal_uniform` are proved). -/
theorem lowU_of_eq9_blockDel (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (h9U : Eq9U b d) (hbdU : BlockDelU b hb d γ D) : LowU b d γ D := by
  have hR := regimeU_and h9U (regimeU_and hbdU
    (regimeU_and (lawMassU_holds b hb d hd) (lGrowthU_holds b hb d hd)))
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
  have hpass : ∀ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∀ M ∈ ct.Mset, ∀ u ∈ ct.ubox,
      ∀ t ∈ ct.tbox s, ∀ t' ∈ ct.tbox s, ct.pass9 s ℓ x M u t t' →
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
  have hterm : ct.term s γ Rp ≤ ct.failMass s ℓ + ε' * ct.lawMass s := by
    have hle : ct.term s γ Rp ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
        ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
          ((if ct.pass9 s ℓ x M u t t' then 0 else ct.lawW s x M u t t')
            + ε' * ct.lawW s x M u t t') := by
      unfold Ctx.term
      gcongr with x hx M hM u hu t ht t' ht'
      have hw := ct.lawW_nonneg s x M u t t'
      have h1 := ct.tmean_le_one s γ Rp x M u t t'
      split_ifs with hp
      · have := hpass x hx M hM u hu t ht t' ht' hp
        nlinarith
      · nlinarith
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hle
    unfold Ctx.failMass Ctx.lawMass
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

/-- **G2, current state**: the INT bound (1) with the saving chosen before `P`, from the three
remaining open uniform nodes `HighU`, `Eq9U`, `BlockDelU` (sampling, law mass, `L` growth, Cauchy
step, guard and the low-word assembly are proved above). -/
theorem integers_uniform_of_open (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (hH : HighU b d γ D) (h9U : Eq9U b d) (hbdU : BlockDelU b hb d γ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) :=
  integers_uniform_of_claims b hb d hd γ D (samplingU_holds b hb d hd γ hγ D) hH
    (lowU_of_eq9_blockDel b hb d hd γ hγ D h9U hbdU)

/-! ### `claim_high_bands_deleted` (INT §6), uniform form

The assembly is ported below; its five inputs are the open uniform nodes. -/

/-- schedule existence with `Nmax` before `P` (open). -/
def HSchedU (b d : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ Nmax : ℕ, ForPU b d pr (fun _ cts => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∃ N ≤ Nmax, ∃ s : Sched (cts ν).H N, (cts ν).SchedOK s ∧
        claim_high_bands_deleted_INT (cts ν) s))

/-- basic facts (no constants; open). -/
def HBasicsU (b d : ℕ) (γ : ℝ) : Prop :=
  RegimeU d (fun pr => ForPU b d pr (fun _ cts => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      0 ≤ (cts ν).Z 1 ∧ (∀ h, 1 ≤ (cts ν).R h) ∧ (∀ h, 1 ≤ (cts ν).G h) ∧ 1 ≤ (cts ν).Y ∧
      (∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, (cts ν).jw x M ≤ 2) ∧
      ∀ (a a' : ℕ) (Rp : ℝ[X]), 0 ≤ (cts ν).model γ Rp a a' ∧ (cts ν).model γ Rp a a' ≤ 2))

/-- the §6 Cauchy stage with the saving before `P` (open). -/
def HCauchyU (b d : ℕ) (γ : ℝ) : Prop :=
  RegimeU d (fun pr => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ForPU b d pr (fun _ cts => ∃ C : ℝ, 1 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
        (cts ν).SchedOK s → claim_high_bands_deleted_INT (cts ν) s → ∀ k < N,
          claim_high_bands_deleted_Phi (cts ν) s k k (claim_high_bands_deleted_hc (cts ν) s k) γ Rp ^ 2
            ≤ C * claim_high_bands_deleted_Phi (cts ν) s (k + 1) k
                (claim_high_bands_deleted_hc (cts ν) s k) γ Rp + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- the §6 cancellation stage with the saving before `P` (open). -/
def HCancelU (b d : ℕ) (γ : ℝ) : Prop :=
  RegimeU d (fun pr => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
        (cts ν).SchedOK s → claim_high_bands_deleted_INT (cts ν) s → ∀ k < N,
          claim_high_bands_deleted_Phi (cts ν) s (k + 1) k (claim_high_bands_deleted_hc (cts ν) s k) γ Rp
            ≤ claim_high_bands_deleted_Phi (cts ν) s (k + 1) (k + 1)
                (claim_high_bands_deleted_hc (cts ν) s k) γ Rp + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- the §6 finish (no constants; open). -/
def HFinishU (b d : ℕ) (γ : ℝ) : Prop :=
  RegimeU d (fun pr => ForPU b d pr (fun _ cts => ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ Rp : ℝ[X], ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
        (cts ν).SchedOK s → claim_high_bands_deleted_INT (cts ν) s →
          claim_high_bands_deleted_Phi (cts ν) s N N (cts ν).H γ Rp ≤ (cts ν).term s γ Rp))

set_option maxHeartbeats 2000000 in
/-- **PROVED** (conditional on the five §6 nodes): `HighU` (the proof of
`claim_high_bands_deleted`, with `p = 2^Nmax`, `Nmax` and `c = min c3 c4` before `P`). -/
theorem highU_of_parts (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (D : ℕ)
    (hSU : HSchedU b d) (hBU : HBasicsU b d γ) (hCU : HCauchyU b d γ) (hNU : HCancelU b d γ)
    (hFU : HFinishU b d γ) : HighU b d γ D := by
  have H := regimeU_and hSU (regimeU_and hBU (regimeU_and hCU (regimeU_and hNU hFU)))
  intro m Eh hEh a0 c0 l' ha1 ha2 hc0' hsep
  obtain ⟨k0, hk⟩ := H m Eh hEh a0 c0 l' ha1 ha2 hc0' hsep
  refine ⟨k0, fun k hk0 hl => ?_⟩
  obtain ⟨η0, hη0, H1⟩ := hk k hk0 hl
  refine ⟨η0, hη0, fun η1 hη1a hη1b => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H1 η1 hη1a hη1b
  refine ⟨χ0, hχ0, fun χ hχa hχb => ?_⟩
  obtain ⟨⟨Nmax, hS⟩, hBa, hCa, hCn, hF⟩ := G χ hχa hχb
  obtain ⟨c3, hc3, hCa'⟩ := hCa Nmax
  obtain ⟨c4, hc4, hCn'⟩ := hCn Nmax
  set c : ℝ := min c3 c4 with hc
  have hc0 : 0 < c := lt_min hc3 hc4
  refine ⟨2 ^ Nmax, Nat.one_le_two_pow, Nmax, c, hc0, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νS, hSν⟩ := hS P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νB, hBν⟩ := hBa P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C3, hC3, ν3, h3⟩ := hCa' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C4, hC4, ν4, h4⟩ := hCn' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νF, hFν⟩ := hF P hPd hlead CP hCP ν1 bands hbands Nmax
  set cts : ℕ → Ctx := fun ν => ⟨b, P, withCP ⟨m, Eh, a0, k, 0, η1, χ⟩ CP, ν, bands ν⟩ with hcts
  set Cs : ℝ := C3 * (1 + C4) with hCs
  have hCs1 : 1 ≤ Cs := by nlinarith
  set GG : ℝ := claim_high_bands_deleted_G Cs Nmax with hGG
  have hGG1 : 1 ≤ GG := claim_high_bands_deleted_G_one_le Cs hCs1 Nmax
  refine ⟨2 ^ (2 ^ Nmax) * GG, by positivity,
    max νS (max νB (max ν3 (max ν4 νF))), ?_⟩
  intro ν hν a a' ha ha' Rp _hRp
  have hνS : νS ≤ ν := le_trans (le_max_left _ _) hν
  have hνB : νB ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν3 : ν3 ≤ ν := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hν4 : ν4 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hν
  have hνF : νF ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hν
  obtain ⟨N, hN, s, hsOK, hsINT⟩ := hSν ν hνS
  obtain ⟨hZ, hR, hG, hY, _, hmod⟩ := hBν ν hνB
  refine ⟨N, hN, s, hsOK, ?_⟩
  -- the scale
  have hb1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  set E : ℝ := ((b : ℝ) ^ ν) ^ (-c) with hE
  have hE0 : 0 ≤ E := Real.rpow_nonneg (by positivity) _
  have hE1 : E ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb1 (by linarith)
  have hE3 : ((b : ℝ) ^ ν) ^ (-c3) ≤ E :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by simp only [neg_le_neg_iff]; exact min_le_left _ _)
  have hE4 : ((b : ℝ) ^ ν) ^ (-c4) ≤ E :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by simp only [neg_le_neg_iff]; exact min_le_right _ _)
  -- the stage sequence
  set Φ : ℕ → ℝ := fun k => claim_high_bands_deleted_Phi (cts ν) s k k
    (claim_high_bands_deleted_hc (cts ν) s k) γ Rp with hΦ
  have hΦ0 : ∀ k, 0 ≤ Φ k := fun k => claim_high_bands_deleted_Phi_nonneg _ hZ s _ _ _ γ Rp
  have hstep : ∀ k < N, Φ k ^ 2 ≤ Cs * (Φ (k + 1) + E) := by
    intro k hk
    have e3 := h3 ν hν3 Rp N hN s hsOK hsINT k hk
    have e4 := h4 ν hν4 Rp N hN s hsOK hsINT k hk
    have hmono : claim_high_bands_deleted_Phi (cts ν) s (k + 1) (k + 1)
        (claim_high_bands_deleted_hc (cts ν) s k) γ Rp ≤ Φ (k + 1) := by
      apply claim_high_bands_deleted_mono (cts ν) hZ hR hY s _ _ _ _ γ Rp
      · unfold claim_high_bands_deleted_hc
        rw [dif_pos hk]
        by_cases hk1 : k + 1 < N
        · rw [dif_pos hk1]
          exact hsINT.1 _ _ (Fin.mk_le_mk.2 (by omega))
        · rw [dif_neg hk1]; exact le_of_lt (s.band ⟨k, hk⟩).2
      · intro i hi
        unfold claim_high_bands_deleted_hc
        rw [dif_pos hk]
        exact hsINT.1 _ _ (Fin.mk_le_mk.2 (by omega))
    have hC4E : C4 * ((b : ℝ) ^ ν) ^ (-c4) ≤ C4 * E := mul_le_mul_of_nonneg_left hE4 hC4
    have hC3E : C3 * ((b : ℝ) ^ ν) ^ (-c3) ≤ C3 * E :=
      mul_le_mul_of_nonneg_left hE3 (by linarith)
    have hΦk1 := hΦ0 (k + 1)
    calc Φ k ^ 2 ≤ C3 * claim_high_bands_deleted_Phi (cts ν) s (k + 1) k
            (claim_high_bands_deleted_hc (cts ν) s k) γ Rp + C3 * ((b : ℝ) ^ ν) ^ (-c3) := e3
      _ ≤ C3 * (Φ (k + 1) + C4 * E) + C3 * E := by
          have := mul_le_mul_of_nonneg_left (e4.trans (add_le_add hmono le_rfl))
            (by linarith : (0 : ℝ) ≤ C3)
          nlinarith
      _ ≤ Cs * (Φ (k + 1) + E) := by
          rw [hCs]; nlinarith [mul_nonneg hC4 hΦk1, mul_nonneg (by linarith : (0:ℝ) ≤ C3) hΦk1]
  have hit := claim_high_bands_deleted_iter Φ Cs E hCs1 hE0 hE1 hΦ0 N hstep N 0 (by omega)
  -- start and finish
  have hstart : (cts ν).model γ Rp a a' ≤ Φ 0 := by
    refine (claim_high_bands_deleted_start (cts ν) (show 1 ≤ b by omega) hZ hR hG s γ Rp a a' ha ha').trans ?_
    exact claim_high_bands_deleted_mono (cts ν) hZ hR hY s 0 0 0 _ γ Rp (Nat.zero_le _)
      (fun i hi => absurd hi (Nat.not_lt_zero _))
  have hfin : Φ N ≤ (cts ν).term s γ Rp := by
    have := hFν ν hνF Rp N hN s hsOK hsINT
    simp only [hΦ, claim_high_bands_deleted_hc, lt_irrefl, dif_neg, not_false_eq_true]
    exact this
  have hlift := claim_high_bands_deleted_lift _ _ (hmod a a' Rp).1 (hmod a a' Rp).2 hstart N Nmax hN
  have hGN : claim_high_bands_deleted_G Cs N ≤ GG := claim_high_bands_deleted_G_mono Cs hCs1 hN
  simp only [zero_add] at hit
  have hterm0 : 0 ≤ (cts ν).term s γ Rp := (hΦ0 N).trans hfin
  calc (cts ν).model γ Rp a a' ^ 2 ^ Nmax ≤ 2 ^ (2 ^ Nmax) * Φ 0 ^ (2 ^ N) := hlift
    _ ≤ 2 ^ (2 ^ Nmax) * (claim_high_bands_deleted_G Cs N * (Φ N + E)) :=
        mul_le_mul_of_nonneg_left hit (by positivity)
    _ ≤ 2 ^ (2 ^ Nmax) * (GG * ((cts ν).term s γ Rp + E)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hGN (add_le_add hfin le_rfl) (add_nonneg (hΦ0 N) hE0) (by linarith)
    _ = 2 ^ (2 ^ Nmax) * GG * (cts ν).term s γ Rp + 2 ^ (2 ^ Nmax) * GG * E := by ring

theorem hBasicsU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) : HBasicsU b d γ := by
  have H := regimeU_and (eq4U_holds b hb d hd) (massU_holds b hb d hd)
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := H m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H2⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H2 η1 h1 h2
  refine ⟨χ0, hχ0, fun χ h3 h4 => ?_⟩
  obtain ⟨⟨c1, hc1, G1⟩, ⟨c, hc, G2⟩⟩ := G χ h3 h4
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C1, hC1, ν2, h4'⟩ := G1 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν3, h5⟩ := G2 P hPd hlead CP hCP ν1 bands hbands
  dsimp (config := { zeta := false }) only [withCP] at h4' h5 ⊢
  obtain ⟨ν4, h6⟩ := claim_high_bands_deleted_small b hb C c hc
  refine ⟨max ν2 (max ν3 ν4), fun ν hν => ?_⟩
  have hν2 : ν2 ≤ ν := le_trans (le_max_left _ _) hν
  have hν3 : ν3 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν4 : ν4 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set ct : Ctx := ⟨b, P, ⟨m, E, a0, k, CP, η1, χ⟩, ν, bands ν⟩ with hct
  have hb1 : 1 ≤ ct.b := by simp only [hct]; omega
  have hη : 0 ≤ ct.pr.η1 := by simp only [hct]; linarith
  have hZ : 0 ≤ ct.Z 1 := by linarith [(h4' ν hν2).2.2]
  have hjw : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M ≤ 2 := by
    have hm := (h5 ν hν3).1
    have hsm := h6 ν hν4
    have := (abs_le.1 hm).2
    simp only [hct] at this ⊢
    linarith
  refine ⟨hZ, claim_high_bands_deleted_R_one_le ct hb1 hη,
    claim_high_bands_deleted_G_one_le' ct hb1 hη, claim_high_bands_deleted_R_one_le ct hb1 hη _,
    hjw, fun a a' Rp => ?_⟩
  have hterm : ∀ x ∈ Finset.range (4 * ct.Xn), ∀ M ∈ ct.Mset,
      0 ≤ ct.jw x M * (if (a : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ a'
          then 1 else 0) *
        ‖((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
          ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y, ct.F γ Rp (ct.pos x M u y)‖ ∧
      ct.jw x M * (if (a : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ a'
          then 1 else 0) *
        ‖((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
          ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y, ct.F γ Rp (ct.pos x M u y)‖ ≤ ct.jw x M := by
    intro x _ M _
    have hj := claim_high_bands_deleted_jw_nonneg ct hZ x M
    have hn := claim_high_bands_deleted_avg_le_one ct (fun u y => ct.F γ Rp (ct.pos x M u y))
      (fun u y => by unfold Ctx.F; rw [H4.norm_e])
    have hi0 : (0 : ℝ) ≤ (if (a : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ a'
          then 1 else 0) := by split_ifs <;> norm_num
    have hi1 : (if (a : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ a'
          then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    refine ⟨by positivity, ?_⟩
    calc _ ≤ ct.jw x M * 1 * 1 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hi1 hj) hn (norm_nonneg _) (by positivity)
      _ = ct.jw x M := by ring
  constructor
  · unfold Ctx.model
    exact Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun M hM => (hterm x hx M hM).1
  · have hle : ct.model γ Rp a a' ≤
        ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M := by
      unfold Ctx.model
      exact Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun M hM => (hterm x hx M hM).2
    exact hle.trans hjw

theorem hbound_explicitU (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (pr : Prm)
    (hm : 1 ≤ pr.m) (ν1 : ℕ) (bands : ℕ → Bands)
    (hbands : ∀ ν, ν1 ≤ ν → BandsOK P pr ν (bands ν)) :
    ∀ ν, ν1 ≤ ν → pr.CP ≤ ν → 1 ≤ ν →
      (bands ν).H ≤ ⌈4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr⌉₊ := by
  have hd0 : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
  have hm1 : (1 : ℝ) ≤ pr.m := by exact_mod_cast hm
  have hΔ : 0 < Dl P.natDegree pr := by unfold Dl lam; positivity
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
  have hCPr : (pr.CP : ℝ) ≤ ν := by exact_mod_cast hCPν
  have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
  push_cast at hcn hA
  have key : ((bands ν).H : ℝ) * (Dl P.natDegree pr * ν) ≤
      4 * (((P.natDegree : ℝ) + 1) * ν) := by nlinarith
  have hle : ((bands ν).H : ℝ) ≤ 4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr := by
    rw [le_div_iff₀ hΔ]
    have hν0 : (0 : ℝ) < ν := by linarith
    nlinarith
  exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))

set_option maxHeartbeats 2000000 in
theorem hSchedU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) : HSchedU b d := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  have hm : (0 : ℝ) < m := by exact_mod_cast hE.1
  have hd0' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨0, fun k _ _ => ⟨2 * lam d / (m : ℝ) ^ k / 80, by unfold lam; positivity,
    fun η1 hη1 hη1' => ⟨1, one_pos, fun χ hχ hχ1 => ?_⟩⟩⟩
  set Δ : ℝ := 2 * lam d / (m : ℝ) ^ k with hΔe'
  have hΔ : 0 < Δ := by rw [hΔe']; unfold lam; positivity
  set Hmax : ℕ := ⌈4 * ((d : ℝ) + 1) / Δ⌉₊ with hHmaxdef
  set cs : ℝ := χ ^ (2 * Hmax + 1) * η1 with hcs
  have hcs0 : 0 < cs := by positivity
  set Kn : ℕ := ⌈3 * Δ / cs⌉₊ with hKn
  refine ⟨claim_high_bands_deleted_Bk Kn Hmax, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  dsimp (config := { zeta := false }) only [withCP] at hbands ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hΔdef : Δ = Dl P.natDegree pr := rfl
  have hΔe : Δ = 2 * lam P.natDegree / (m : ℝ) ^ k := rfl
  have hηΔ : η1 ≤ Δ / 80 := by rw [hΔe]; exact hη1'.le
  have hHmax : ∀ ν, ν1 ≤ ν → CP ≤ ν → 1 ≤ ν → (bands ν).H ≤ Hmax :=
    hbound_explicitU P hd pr hE.1 ν1 bands hbands
  refine ⟨max (max ν1 (max CP 1)) (max ⌈2 / cs⌉₊ (⌈80 / (19 * Δ)⌉₊ + 1)), fun ν hν => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνc : ⌈2 / cs⌉₊ ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνd : ⌈80 / (19 * Δ)⌉₊ + 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hH := hHmax ν hν1 hνCP hνone
  have hBOK := hbands ν hν1
  obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hBOK
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hνr : (0 : ℝ) < ν := by exact_mod_cast (by omega : 0 < ν)
  -- word widths
  have hwd_lo : ∀ h : Fin ct.H, cs * ν ≤ ct.wd h := by
    intro h
    show χ ^ (2 * Hmax + 1) * η1 * ν ≤ χ * (χ ^ (2 * (h : ℕ)) * η1) * ν
    have hh : (h : ℕ) ≤ Hmax := by have := h.2; have : ct.H = (bands ν).H := rfl; omega
    have : χ ^ (2 * Hmax + 1) ≤ χ * χ ^ (2 * (h : ℕ)) := by
      rw [pow_succ, mul_comm]
      apply mul_le_mul_of_nonneg_left _ hχ.le
      exact pow_le_of_le_one' hχ.le hχ1.le (by omega)
    have := mul_le_mul_of_nonneg_right this hη1.le
    nlinarith
  have hwd_hi : ∀ h : Fin ct.H, ct.wd h ≤ Δ / 80 * ν := by
    intro h
    show χ * (χ ^ (2 * (h : ℕ)) * η1) * ν ≤ Δ / 80 * ν
    have h1 : χ ^ (2 * (h : ℕ)) ≤ 1 := pow_le_one₀ hχ.le hχ1.le
    have h2 : χ * (χ ^ (2 * (h : ℕ)) * η1) ≤ η1 := by
      have : χ ^ (2 * (h : ℕ)) * η1 ≤ η1 := by nlinarith
      nlinarith
    nlinarith
  have hwd2 : ∀ h : Fin ct.H, 2 ≤ ct.wd h := by
    intro h
    have := hwd_lo h
    have h2 : 2 / cs ≤ ν := (Nat.le_ceil _).trans (by exact_mod_cast hνc)
    have : 2 ≤ cs * ν := by rw [div_le_iff₀ hcs0] at h2; linarith
    linarith
  set ω0 : Fin ct.H → ℕ := fun h => ⌈ct.wd h⌉₊ with hω0
  have hω0lo : ∀ h : Fin ct.H, ct.wd h ≤ ω0 h := fun h => Nat.le_ceil _
  have hω0hi : ∀ h : Fin ct.H, (ω0 h : ℝ) < ct.wd h + 1 := fun h =>
    Nat.ceil_lt_add_one (by linarith [hwd2 h])
  have hω01 : ∀ h : Fin ct.H, 1 ≤ ω0 h := fun h => by
    have := hω0lo h; have := hwd2 h
    exact_mod_cast (show (1 : ℝ) ≤ ω0 h by linarith)
  have hlenlo : ∀ h : Fin ct.H, Δ * ν / 4 ≤ ((bands ν).top h : ℝ) - (bands ν).bot h :=
    fun h => (hlen h h.2).1
  have hfit : ∀ h : Fin ct.H, (bands ν).bot h + ω0 h ≤ (bands ν).top h := by
    intro h
    have h1 := hω0hi h
    have h2 := hwd_hi h
    have h3 := hlenlo h
    have h4 : 80 / (19 * Δ) < ν := by
      have := Nat.le_ceil (80 / (19 * Δ))
      have : ((⌈80 / (19 * Δ)⌉₊ : ℕ) : ℝ) + 1 ≤ ν := by exact_mod_cast hνd
      linarith
    have h5 : 80 < 19 * Δ * ν := by
      rw [div_lt_iff₀ (by positivity)] at h4; linarith
    have : ((bands ν).bot h : ℝ) + ω0 h ≤ (bands ν).top h := by nlinarith
    exact_mod_cast this
  set nW : Fin ct.H → ℕ := fun h => ((bands ν).top h - (bands ν).bot h) / ω0 h with hnW
  have hWd := fun h : Fin ct.H => claim_high_bands_deleted_words ((bands ν).bot h) ((bands ν).top h)
    (ω0 h) (hω01 h) (hfit h)
  have hnWK : ∀ h, nW h ≤ Kn := by
    intro h
    have h1 : nW h * ω0 h ≤ (bands ν).top h - (bands ν).bot h := Nat.div_mul_le_self _ _
    have h2 := (hlen h h.2).2.1
    rw [← hΔdef] at h2
    have h3 : ((bands ν).top h - (bands ν).bot h : ℕ) = ((bands ν).top h : ℝ) - (bands ν).bot h := by
      have := hfit h; push_cast [Nat.cast_sub (by omega : (bands ν).bot h ≤ (bands ν).top h)]; ring
    have h4 : (nW h : ℝ) * ω0 h ≤ 3 * Δ * ν := by
      have : ((nW h * ω0 h : ℕ) : ℝ) ≤ ((((bands ν).top h - (bands ν).bot h : ℕ)) : ℝ) := by
        exact_mod_cast h1
      push_cast at this; rw [h3] at this; linarith
    have h5 : cs * ν ≤ ω0 h := (hwd_lo h).trans (hω0lo h)
    have h6 : (nW h : ℝ) * (cs * ν) ≤ 3 * Δ * ν :=
      le_trans (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)) h4
    have h7 : (nW h : ℝ) ≤ 3 * Δ / cs := by
      rw [le_div_iff₀ hcs0]; nlinarith
    exact_mod_cast h7.trans (Nat.le_ceil _)
  set st := claim_high_bands_deleted_stg nW ct.H with hst
  obtain ⟨J1, J2, J3, J4, J5⟩ := claim_high_bands_deleted_Inv_stg nW ct.H le_rfl
  have hN : st.S ≤ claim_high_bands_deleted_Bk Kn Hmax :=
    (claim_high_bands_deleted_stg_S nW Kn hnWK ct.H).trans (claim_high_bands_deleted_Bk_mono Kn hH)
  set sch : Sched ct.H st.S := ⟨st.band,
    fun i => claim_high_bands_deleted_wlo ((bands ν).bot (st.band i)) (ω0 (st.band i)) (st.word i),
    fun i => claim_high_bands_deleted_whi ((bands ν).bot (st.band i)) ((bands ν).top (st.band i))
      (ω0 (st.band i)) (st.word i), st.corner⟩ with hsch
  have hwp : ∀ i : Fin st.S, (bands ν).bot (st.band i) ≤ sch.lo i ∧ sch.lo i + ω0 (st.band i) ≤ sch.hi i ∧
      sch.hi i < sch.lo i + 2 * ω0 (st.band i) ∧ sch.hi i ≤ (bands ν).top (st.band i) :=
    fun i => (hWd (st.band i)).2.1 (st.word i) (J4 i)
  refine ⟨st.S, hN, sch, ?_, ?_⟩
  · intro i
    obtain ⟨w1, w2, w3, w4⟩ := hwp i
    refine ⟨w1, by have := hω01 (st.band i); omega, w4, ?_, fun j hj => J3 i j hj⟩
    have : ((sch.lo i + ω0 (st.band i) : ℕ) : ℝ) ≤ sch.hi i := by exact_mod_cast w2
    push_cast at this
    have := hω0lo (st.band i)
    show ct.wd (st.band i) ≤ (sch.hi i : ℝ) - sch.lo i
    linarith
  · refine ⟨J2, ?_, ?_⟩
    · intro i
      obtain ⟨w1, w2, w3, w4⟩ := hwp i
      have h1 : (sch.hi i : ℝ) < sch.lo i + 2 * ω0 (st.band i) := by exact_mod_cast w3
      have h2 := hω0hi (st.band i)
      have h3 := hwd2 (st.band i)
      show (sch.hi i : ℝ) - sch.lo i ≤ 3 * ct.wd (st.band i)
      linarith
    · intro ω
      have hmemd : ∀ w, w ∈ claim_high_bands_deleted_dels ct sch st.S ω ↔
          ∃ i : Fin st.S, claim_high_bands_deleted_actsS st i ω ∧ (sch.lo i, sch.hi i) = w := by
        intro w
        unfold claim_high_bands_deleted_dels
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, ⟨_, ha⟩, rfl⟩; exact ⟨i, ha, rfl⟩
        · rintro ⟨i, ha, rfl⟩; exact ⟨i, ⟨i.2, ha⟩, rfl⟩
      constructor
      · intro w hw
        obtain ⟨i, _, rfl⟩ := (hmemd w).1 hw
        obtain ⟨w1, w2, w3, w4⟩ := hwp i
        have hb := claim_high_bands_deleted_bot_ge P pr ν (bands ν) ⟨hH1, hbot, htop, hcont, hlen⟩
          (st.band i) (st.band i).2
        have ht := claim_high_bands_deleted_top_le P pr ν (bands ν) ⟨hH1, hbot, htop, hcont, hlen⟩
          (st.band i) (st.band i).2
        have := hω01 (st.band i)
        exact ⟨by show 2 * Aex ν ≤ _; omega, by omega, by show _ ≤ P.natDegree * ν + pr.CP; omega⟩
      · intro mm hm1 hm2
        obtain ⟨hb, ⟨hbH, hb1, hb2⟩, hbu⟩ := claim_high_bands_deleted_bands_tile P pr ν (bands ν)
          ⟨hH1, hbot, htop, hcont, hlen⟩ mm hm1 hm2
        set hbF : Fin ct.H := ⟨hb, hbH⟩ with hhbF
        obtain ⟨wi, ⟨hwi, hwi1, hwi2⟩, hwiu⟩ := (hWd hbF).2.2 mm hb1 hb2
        obtain ⟨i, hact, hbi, hwdi⟩ := J5 ω hbF (by have := hbF.2; exact this) wi hwi
        refine ⟨(sch.lo i, sch.hi i), ⟨(hmemd _).2 ⟨i, hact, rfl⟩, ?_, ?_⟩, ?_⟩
        · show claim_high_bands_deleted_wlo _ _ (st.word i) ≤ mm
          rw [hbi, hwdi]; exact hwi1
        · show mm < claim_high_bands_deleted_whi _ _ _ (st.word i)
          rw [hbi, hwdi]; exact hwi2
        · rintro w' ⟨hw', hw'1, hw'2⟩
          obtain ⟨i', _, rfl⟩ := (hmemd w').1 hw'
          obtain ⟨v1, v2, v3, v4⟩ := hwp i'
          have hband' : (st.band i' : ℕ) = hb := hbu (st.band i') ⟨(st.band i').2,
            le_trans v1 hw'1, lt_of_lt_of_le hw'2 v4⟩
          have hbF' : st.band i' = hbF := Fin.ext hband'
          have hword' : st.word i' = wi := by
            refine hwiu (st.word i') ⟨?_, ?_, ?_⟩
            · have := J4 i'; rw [hbF'] at this; exact this
            · have : sch.lo i' ≤ mm := hw'1
              simp only [hsch] at this; rw [hbF'] at this; exact this
            · have : mm < sch.hi i' := hw'2
              simp only [hsch] at this; rw [hbF'] at this; exact this
          show (sch.lo i', sch.hi i') = (sch.lo i, sch.hi i)
          simp only [hsch]
          rw [hbF', hword', hbi, hwdi]

/-- the range of the evaluation points (no constants). -/
def HRangeU (b d : ℕ) : Prop :=
  RegimeU d (fun pr => ForPU b d pr (fun P cts => ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, ∀ x ∈ Finset.Ico ((cts ν).Xn : ℤ) (2 * (cts ν).Xn),
      ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox, ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s,
      ∀ ω : Fin N → Bool, ∀ y < (cts ν).Y,
        0 ≤ P.eval ((cts ν).zc s x M u t t' ω + ((cts ν).Q : ℤ) * y) ∧
        P.eval ((cts ν).zc s x M u t t' ω + ((cts ν).Q : ℤ) * y)
          < (b : ℤ) ^ (P.natDegree * ν + (cts ν).pr.CP)))

set_option maxHeartbeats 2000000 in
theorem hRangeU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) : HRangeU b d := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨0, fun k _ _ => ⟨1 / 100, by norm_num, fun η1 hη1 hη1' =>
    ⟨1, one_pos, fun χ hχ hχ1 => ?_⟩⟩⟩
  intro P hPd hlead CP hCP ν1 bands hbands Nmax
  subst hPd
  dsimp (config := { zeta := false }) only [withCP] at hbands ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  set d := P.natDegree with hdd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hΔ : 0 < Dl d pr := by
    unfold Dl lam; simp only [hpr]; positivity
  set Hmax : ℕ := ⌈4 * ((d : ℝ) + 1) / Dl d pr⌉₊ with hHmax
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
        Dl d pr * ν / 4 ≤ ((bands ν).top h : ℝ) - (bands ν).bot h :=
      fun h hh => (hlen h (Finset.mem_range.1 hh)).1
    have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
    rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
    have hCPr : (CP : ℝ) ≤ ν := by exact_mod_cast hCPν
    have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
    push_cast at hcn hA
    have key : ((bands ν).H : ℝ) * (Dl d pr * ν) ≤ 4 * (((d : ℝ) + 1) * ν) := by
      nlinarith
    have hle : ((bands ν).H : ℝ) ≤ 4 * ((d : ℝ) + 1) / Dl d pr := by
      rw [le_div_iff₀ hΔ]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  -- exponents
  have hlam : lam d ≤ 1 / 3000 := by
    unfold lam
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hlam0 : 0 ≤ lam d := by unfold lam; positivity
  have hmu : mu d ≤ 1 / 20 := by
    unfold mu; split_ifs
    · norm_num
    · linarith
  have hmu0 : 0 ≤ mu d := by unfold mu; split_ifs <;> [norm_num; exact hlam0]
  set e1 : ℝ := 3 * lam d + mu d with he1
  have he1le : e1 + η1 ≤ 0.91 := by rw [he1]; linarith
  have he2le : (0.9 : ℝ) + η1 ≤ 0.91 := by linarith
  set K : ℝ := 2 * (Hmax : ℝ) + 2 * Nmax + 1 with hK
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht1 : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ (0.09 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨νa, hνa⟩ := Filter.eventually_atTop.1 (ht1.eventually_ge_atTop (2 * K))
  obtain ⟨r0, hr0⟩ := claim_high_bands_deleted_P_nonneg P (by omega) hlead
  have ht2 : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν)) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hb1
  obtain ⟨νr, hνr⟩ := Filter.eventually_atTop.1 (ht2.eventually_ge_atTop (2 * |r0|))
  refine ⟨max (max ν1 (max CP 1)) (max νa νr), fun ν hν => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνr' : νr ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hH := hHb ν hν1 hνCP hνone
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  intro N hN s x hx M hM u hu t ht t' ht' ω y hy
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hXr : ct.Xr = X := rfl
  have hBOK := hbands ν hν1
  -- the pieces
  have hq : ∀ h : Fin ct.H, (ct.q h M : ℝ) ≤ 2 * X ^ e1 := by
    intro h
    have ha := claim_high_bands_deleted_a_le P pr ν (bands ν) hE ha1 ha2 hBOK h h.2
    have hbp : (b : ℝ) ^ ((bands ν).a h) ≤ X ^ (3 * lam d) :=
      claim_high_bands_deleted_rpow_nat b (by omega) _ ν _ ha
    have hMle : (M : ℝ) ≤ 2 * X ^ (mu d) := by
      have := (Finset.mem_Icc.1 hM).2
      have h2 : (0 : ℝ) ≤ 2 * X ^ (mu d) := by positivity
      exact (Nat.cast_le.2 this).trans (Nat.floor_le h2)
    show (((b : ℤ) ^ ((bands ν).a h) * (M : ℤ) : ℤ) : ℝ) ≤ 2 * X ^ e1
    push_cast
    rw [he1, Real.rpow_add hX0]
    calc (b : ℝ) ^ ((bands ν).a h) * M ≤ X ^ (3 * lam d) * (2 * X ^ (mu d)) :=
          mul_le_mul hbp hMle (by positivity) (by positivity)
      _ = 2 * (X ^ (3 * lam d) * X ^ (mu d)) := by ring
  have hηh : ∀ h : ℕ, ct.η h ≤ η1 := by
    intro h
    show χ ^ (2 * h) * η1 ≤ η1
    have : χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1.le
    nlinarith
  have hηh0 : ∀ h : ℕ, 0 ≤ ct.η h := fun h => by
    show 0 ≤ χ ^ (2 * h) * η1
    positivity
  have hXrn : 0 ≤ ct.Xr := by rw [hXr]; exact hX0.le
  have hR : ∀ h : ℕ, (ct.R h : ℝ) ≤ X ^ η1 := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 (hηh h)
  have hG : ∀ h : ℕ, (ct.G h : ℝ) ≤ X ^ η1 := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [hηh h, hηh0 h])
  have hQ : (ct.Q : ℝ) ≤ X ^ (0.9 : ℝ) := by
    show ((b ^ Aex ν : ℕ) : ℝ) ≤ X ^ (0.9 : ℝ)
    push_cast
    apply claim_high_bands_deleted_rpow_nat b (by omega)
    exact Nat.floor_le (by positivity)
  have hE1 : X ^ (e1 + η1) ≤ X ^ (0.91 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 he1le
  have hE2 : X ^ ((0.9 : ℝ) + η1) ≤ X ^ (0.91 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 he2le
  -- the displacement
  have hS1 : |((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) : ℤ) : ℝ)| ≤ Hmax * (2 * X ^ (0.91 : ℝ)) := by
    push_cast
    calc _ ≤ ∑ h : Fin ct.H, |(ct.q h M : ℝ) * (u h : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h : Fin ct.H, 2 * X ^ (0.91 : ℝ) := by
          refine Finset.sum_le_sum fun h _ => ?_
          have hu' : (u h : ℝ) ≤ X ^ η1 := by
            have := (Fintype.mem_piFinset.1 hu) h
            exact (Nat.cast_le.2 (Finset.mem_range.1 this).le).trans (hR h)
          have hq0 : (0 : ℝ) ≤ ct.q h M := by
            show (0 : ℝ) ≤ (((b : ℤ) ^ ((bands ν).a h) * (M : ℤ) : ℤ) : ℝ)
            push_cast; positivity
          rw [abs_of_nonneg (mul_nonneg hq0 (Nat.cast_nonneg _))]
          calc (ct.q h M : ℝ) * u h ≤ 2 * X ^ e1 * X ^ η1 :=
                mul_le_mul (hq h) hu' (Nat.cast_nonneg _) (by positivity)
            _ = 2 * X ^ (e1 + η1) := by rw [mul_assoc, ← Real.rpow_add hX0]
            _ ≤ 2 * X ^ (0.91 : ℝ) := by linarith
      _ = ct.H * (2 * X ^ (0.91 : ℝ)) := by simp
      _ ≤ Hmax * (2 * X ^ (0.91 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hH
  have hS2 : |((∑ i : Fin N, (if ω i then ct.q (s.band i) M * ((t i : ℤ) - t' i) else 0) : ℤ) : ℝ)|
      ≤ Nmax * (2 * X ^ (0.91 : ℝ)) := by
    push_cast
    calc _ ≤ ∑ i : Fin N, |(if ω i then (ct.q (s.band i) M : ℝ) * ((t i : ℝ) - t' i) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, 2 * X ^ (0.91 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · have hti : (t i : ℝ) ≤ X ^ η1 :=
              (Nat.cast_le.2 (Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht) i)).le).trans (hG _)
            have hti' : (t' i : ℝ) ≤ X ^ η1 :=
              (Nat.cast_le.2 (Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht') i)).le).trans (hG _)
            have hd' : |(t i : ℝ) - t' i| ≤ X ^ η1 := by
              rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (t i),
                Nat.cast_nonneg (α := ℝ) (t' i)]
            have hq0 : (0 : ℝ) ≤ ct.q (s.band i) M := by
              show (0 : ℝ) ≤ (((b : ℤ) ^ ((bands ν).a (s.band i)) * (M : ℤ) : ℤ) : ℝ)
              push_cast; positivity
            rw [abs_mul, abs_of_nonneg hq0]
            calc (ct.q (s.band i) M : ℝ) * |(t i : ℝ) - t' i| ≤ 2 * X ^ e1 * X ^ η1 :=
                  mul_le_mul (hq _) hd' (abs_nonneg _) (by positivity)
              _ = 2 * X ^ (e1 + η1) := by rw [mul_assoc, ← Real.rpow_add hX0]
              _ ≤ 2 * X ^ (0.91 : ℝ) := by linarith
          · simp; positivity
      _ = N * (2 * X ^ (0.91 : ℝ)) := by simp
      _ ≤ Nmax * (2 * X ^ (0.91 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hN
  have hS3 : |(((ct.Q : ℤ) * (y : ℤ) : ℤ) : ℝ)| ≤ X ^ (0.91 : ℝ) := by
    push_cast
    rw [abs_of_nonneg (by positivity)]
    have hy' : (y : ℝ) ≤ X ^ η1 := (Nat.cast_le.2 hy.le).trans (hR _)
    calc (ct.Q : ℝ) * y ≤ X ^ (0.9 : ℝ) * X ^ η1 :=
          mul_le_mul hQ hy' (Nat.cast_nonneg _) (by positivity)
      _ = X ^ ((0.9 : ℝ) + η1) := by rw [Real.rpow_add hX0]
      _ ≤ _ := hE2
  -- the position
  set n : ℤ := ct.zc s x M u t t' ω + (ct.Q : ℤ) * y with hn
  have hnx : |(n : ℝ) - x| ≤ K * X ^ (0.91 : ℝ) := by
    have e : (n : ℝ) - x = ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) : ℤ) : ℝ) +
        ((∑ i : Fin N, (if ω i then ct.q (s.band i) M * ((t i : ℤ) - t' i) else 0) : ℤ) : ℝ) +
        (((ct.Q : ℤ) * (y : ℤ) : ℤ) : ℝ) := by
      rw [hn]; unfold Ctx.zc; push_cast; ring
    rw [e]
    calc _ ≤ |((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) : ℤ) : ℝ)| +
          |((∑ i : Fin N, (if ω i then ct.q (s.band i) M * ((t i : ℤ) - t' i) else 0) : ℤ) : ℝ)| +
          |(((ct.Q : ℤ) * (y : ℤ) : ℤ) : ℝ)| := abs_add_three _ _ _
      _ ≤ Hmax * (2 * X ^ (0.91 : ℝ)) + Nmax * (2 * X ^ (0.91 : ℝ)) + X ^ (0.91 : ℝ) := by
          linarith
      _ = K * X ^ (0.91 : ℝ) := by rw [hK]; ring
  have hsmall : K * X ^ (0.91 : ℝ) ≤ X / 2 := by
    have h1 := hνa ν hνa'
    have hsplit : X = X ^ (0.91 : ℝ) * X ^ (0.09 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have h91 : 0 ≤ X ^ (0.91 : ℝ) := by positivity
    have : K * X ^ (0.91 : ℝ) * 2 ≤ X ^ (0.91 : ℝ) * X ^ (0.09 : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 h91]
    rw [← hsplit] at this
    linarith
  have hxr : (ct.Xn : ℝ) = X := by show ((b ^ ν : ℕ) : ℝ) = X; push_cast; rfl
  have hx1 : X ≤ (x : ℝ) := by
    have := (Finset.mem_Ico.1 hx).1
    rw [← hxr]; exact_mod_cast this
  have hx2 : (x : ℝ) < 2 * X := by
    have := (Finset.mem_Ico.1 hx).2
    rw [← hxr]; exact_mod_cast this
  have hn1 : X / 2 ≤ (n : ℝ) := by
    have := (abs_le.1 hnx).1; linarith
  have hn2 : (n : ℝ) ≤ 4 * X := by
    have := (abs_le.1 hnx).2; linarith
  constructor
  · apply hr0 n
    have := hνr ν hνr'
    have : r0 ≤ |r0| := le_abs_self _
    linarith
  · have hn0 : 0 ≤ n := by
      have : (0 : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hn4 : n ≤ 4 * (b : ℤ) ^ ν := by
      have : (n : ℝ) ≤ 4 * ((b : ℤ) ^ ν : ℤ) := by push_cast; rw [← hX]; exact hn2
      exact_mod_cast this
    have := hCP ν n hn0 hn4
    exact lt_of_le_of_lt (le_abs_self _) this


set_option maxHeartbeats 2000000 in
theorem hFinishU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) : HFinishU b d γ := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := hRangeU_holds b hb d hd m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 hη1a hη1b => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 hη1a hη1b
  refine ⟨χ0, hχ0, fun χ hχa hχb => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands Nmax
  obtain ⟨ν0, h0⟩ := G χ hχa hχb P hPd hlead CP hCP ν1 bands hbands Nmax
  dsimp (config := { zeta := false }) only [withCP] at h0 ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  refine ⟨ν0, fun ν hν => ?_⟩
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  intro Rp N hN s _ hsINT
  apply le_of_eq
  have hbct : 2 ≤ ct.b := hb
  unfold claim_high_bands_deleted_Phi Ctx.term
  rw [show (2 * (ct.Xn : ℤ)) = ((2 * ct.Xn : ℕ) : ℤ) by push_cast; ring,
    claim_high_bands_deleted_Ico_cast]
  apply Finset.sum_congr rfl; intro x hx'
  have hx : (x : ℤ) ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn) := by
    rw [Finset.mem_Ico] at hx' ⊢
    exact ⟨by exact_mod_cast hx'.1, by push_cast at hx'; exact_mod_cast hx'.2⟩
  apply Finset.sum_congr rfl; intro M hM
  apply Finset.sum_congr rfl; intro u hu
  apply Finset.sum_congr rfl; intro t ht
  apply Finset.sum_congr rfl; intro t' ht'
  have hlaw : claim_high_bands_deleted_lawK ct s N x M u t t' = ct.lawW s x M u t t' := by
    unfold claim_high_bands_deleted_lawK Ctx.lawW
    exact congrArg (HMul.hMul _) (Finset.prod_congr rfl fun i _ => if_pos i.2)
  have hT : claim_high_bands_deleted_T ct ct.H u = {u} := by
    rw [claim_high_bands_deleted_T_eq ct ct.H u hu]
    rw [show (fun h : Fin ct.H => if (h : ℕ) < ct.H then ({u h} : Finset ℕ) else Finset.range (ct.R h))
        = fun h => {u h} from funext fun h => if_pos h.2]
    exact Fintype.piFinset_singleton u
  have hPc : claim_high_bands_deleted_Pc ct ct.H = 1 := by
    unfold claim_high_bands_deleted_Pc
    exact Finset.prod_eq_one fun h _ => if_neg (by have := h.2; omega)
  have hω : (Finset.univ.filter fun ω : Fin N → Bool => ∀ i : Fin N, N ≤ (i : ℕ) → ω i = false)
      = Finset.univ := Finset.filter_true_of_mem fun ω _ i hi => absurd i.2 (by omega)
  have hinner : claim_high_bands_deleted_inner ct s N N ct.H γ Rp x M u t t' =
      ((ct.Y : ℂ))⁻¹ * ∑ y ∈ Finset.range ct.Y,
        ∏ ω : Fin N → Bool, cpow ω (ct.Flow γ Rp (ct.zc s x M u t t' ω + (ct.Q : ℤ) * y)) := by
    rw [claim_high_bands_deleted_inner_eq, hT, Finset.sum_singleton, hPc, one_mul]
    unfold claim_high_bands_deleted_S
    rw [hω]
    push_cast
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun y hy => Finset.prod_congr rfl fun ω _ => ?_)
    have hr := h0 ν hν N hN s x hx M hM u hu t ht t' ht' ω y (Finset.mem_range.1 hy)
    rw [claim_high_bands_deleted_Fd_eq_Flow ct hbct s ω γ Rp _ (hsINT.2.2 ω).1 (hsINT.2.2 ω).2
      hr.1 hr.2]
  rw [hlaw, hinner]
  rfl

/-- `claim_high_bands_deleted_ratio`, uniform form. -/
def HRatioU (b d : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ c : ℝ, 0 < c ∧ ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ h < (cts ν).H,
        ((cts ν).G h : ℝ) / (cts ν).R h ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

set_option maxHeartbeats 2000000 in
theorem hRatioU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) : HRatioU b d := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 hη1 _ => ⟨1, one_pos, fun χ hχ _ => ?_⟩⟩⟩
  set Hmax : ℕ := ⌈4 * ((d : ℝ) + 1) / (2 * lam d / (m : ℝ) ^ k)⌉₊ with hHmax
  set χm : ℝ := min 1 χ with hχm
  have hχm0 : 0 < χm := lt_min one_pos hχ
  have hχm1 : χm ≤ 1 := min_le_left _ _
  set ηs : ℝ := χm ^ (2 * Hmax) * η1 with hηs
  have hηs : 0 < ηs := by positivity
  refine ⟨ηs / 2, by positivity, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  dsimp (config := { zeta := false }) only [withCP] at hbands ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hHb : ∀ ν, ν1 ≤ ν → CP ≤ ν → 1 ≤ ν → (bands ν).H ≤ Hmax :=
    hbound_explicitU P hd pr hE.1 ν1 bands hbands
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ ηs) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hηs).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨νa, hνa⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop 2)
  refine ⟨2, by norm_num, max (max ν1 (max CP 1)) νa, fun ν hν h hh => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνa' : νa ≤ ν := le_trans (le_max_right _ _) hν
  have hH := hHb ν hν1 hνCP hνone
  have hhH : h < (bands ν).H := hh
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  set ηh : ℝ := χ ^ (2 * h) * η1 with hηh
  have hηle : ηs ≤ ηh := by
    apply mul_le_mul_of_nonneg_right _ hη1.le
    calc χm ^ (2 * Hmax) ≤ χm ^ (2 * h) := pow_le_of_le_one' hχm0.le hχm1 (by omega)
      _ ≤ χ ^ (2 * h) := pow_le_pow_left₀ hχm0.le (min_le_right _ _) _
  have hηh0 : 0 < ηh := lt_of_lt_of_le hηs hηle
  have h2 : 2 ≤ X ^ ηh := (hνa ν hνa').trans (Real.rpow_le_rpow_of_exponent_le hX1 hηle)
  have eG : ((⟨b, P, pr, ν, bands ν⟩ : Ctx).G h : ℝ) = (⌊X ^ (ηh / 2)⌋₊ : ℝ) := rfl
  have eR : ((⟨b, P, pr, ν, bands ν⟩ : Ctx).R h : ℝ) = (⌊X ^ ηh⌋₊ : ℝ) := rfl
  show ((⟨b, P, pr, ν, bands ν⟩ : Ctx).G h : ℝ) / (⟨b, P, pr, ν, bands ν⟩ : Ctx).R h ≤ 2 * X ^ (-(ηs / 2))
  rw [eG, eR]
  have hGle : (⌊X ^ (ηh / 2)⌋₊ : ℝ) ≤ X ^ (ηh / 2) := Nat.floor_le (by positivity)
  have hRge : X ^ ηh / 2 ≤ (⌊X ^ ηh⌋₊ : ℝ) := by
    have := Nat.sub_one_lt_floor (X ^ ηh); linarith
  have hsq : X ^ ηh = X ^ (ηh / 2) * X ^ (ηh / 2) := by
    rw [← Real.rpow_add hX0]; congr 1; ring
  have hh0 : 0 < X ^ (ηh / 2) := Real.rpow_pos_of_pos hX0 _
  have hRpos : 0 < (⌊X ^ ηh⌋₊ : ℝ) := by linarith
  have hneg : X ^ (-(ηh / 2)) = (X ^ (ηh / 2))⁻¹ := Real.rpow_neg hX0.le _
  have hmono : X ^ (-(ηh / 2)) ≤ X ^ (-(ηs / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  rw [div_le_iff₀ hRpos]
  have h1 : X ^ (ηh / 2) ≤ 2 * X ^ (-(ηh / 2)) * (X ^ ηh / 2) := by
    rw [hneg, hsq]; field_simp; rfl
  calc (⌊X ^ (ηh / 2)⌋₊ : ℝ) ≤ X ^ (ηh / 2) := hGle
    _ ≤ 2 * X ^ (-(ηh / 2)) * (X ^ ηh / 2) := h1
    _ ≤ 2 * X ^ (-(ηs / 2)) * (⌊X ^ ηh⌋₊ : ℝ) := by
        apply mul_le_mul (by linarith) hRge (by positivity) (by positivity)

set_option maxHeartbeats 2000000 in
theorem hCauchyU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) : HCauchyU b d γ := by
  have H := regimeU_and (hBasicsU_holds b hb d hd γ) (hRatioU_holds b hb d hd)
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := H m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H2⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 hη1a hη1b => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H2 η1 hη1a hη1b
  refine ⟨χ0, hχ0, fun χ hχa hχb => ?_⟩
  obtain ⟨hBa, ⟨cr, hcr, hRa⟩⟩ := G χ hχa hχb
  intro Nmax
  refine ⟨cr, hcr, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νB, hBν⟩ := hBa P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cr, hCr, νR, hRν⟩ := hRa P hPd hlead CP hCP ν1 bands hbands
  dsimp (config := { zeta := false }) only [withCP] at hBν hRν ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  refine ⟨2 + 64 * Cr, by linarith, max νB νR, fun ν hν Rp N hN s hsOK hsINT k hk => ?_⟩
  obtain ⟨hZ, hR, hG, hY, hjw, _⟩ := hBν ν (le_trans (le_max_left _ _) hν)
  have hrat := hRν ν (le_trans (le_max_right _ _) hν) (s.band ⟨k, hk⟩) (s.band ⟨k, hk⟩).2
  have hstep := claim_high_bands_deleted_cauchy_ct _ hZ hR hG hY hjw s hsOK hsINT.1 ⟨k, hk⟩ γ Rp
  have hhc : claim_high_bands_deleted_hc (⟨b, P, pr, ν, bands ν⟩ : Ctx) s k
      = (s.band ⟨k, hk⟩ : ℕ) := by
    unfold claim_high_bands_deleted_hc; rw [dif_pos hk]
  simp only [] at hstep hrat ⊢
  rw [hhc]
  have hXc : 0 ≤ ((b : ℝ) ^ ν) ^ (-cr) := Real.rpow_nonneg (by positivity) _
  have hP1 := claim_high_bands_deleted_Phi_nonneg (⟨b, P, pr, ν, bands ν⟩ : Ctx) hZ s (k + 1) k
    (s.band ⟨k, hk⟩) γ Rp
  have hE : 16 * ((⟨b, P, pr, ν, bands ν⟩ : Ctx).G (s.band ⟨k, hk⟩) : ℝ) /
      (⟨b, P, pr, ν, bands ν⟩ : Ctx).R (s.band ⟨k, hk⟩) ≤ 16 * (Cr * ((b : ℝ) ^ ν) ^ (-cr)) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hrat (by norm_num)
  refine hstep.trans ?_
  nlinarith [mul_nonneg hCr hP1, mul_nonneg hCr hXc]

/-- `claim_high_bands_deleted_params`, uniform form. -/
theorem hParamsU (d : ℕ) (hd : 3 ≤ d) :
    RegimeU d (fun pr => 0 < pr.η1 ∧ pr.η1 ≤ Dl d pr / 80 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  have hm : (0 : ℝ) < m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨0, fun k _ _ => ⟨2 * lam d / (m : ℝ) ^ k / 80, by unfold lam; positivity,
    fun η1 h1 h2 => ⟨1, one_pos, fun χ h3 h4 => ⟨h1, ?_, h3, h4.le⟩⟩⟩⟩
  show η1 ≤ 2 * lam d / (m : ℝ) ^ k / 80
  exact h2.le

/-- `claim_high_bands_deleted_mfacts`, uniform form. -/
theorem hMfactsU (d : ℕ) :
    RegimeU d (fun pr => 1 ≤ pr.m ∧ lam d ≤ pr.a0 ∧ pr.a0 ≤ 2 * lam d) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  exact ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 _ _ => ⟨1, one_pos, fun χ _ _ => ⟨hE.1, ha1, ha2⟩⟩⟩⟩

/-- `claim_high_bands_deleted_cancel_point`, uniform form (`c40` before `P`). -/
def HCancelPointU (b d : ℕ) (γ : ℝ) : Prop :=
  RegimeU d (fun pr => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 → c4 < c40 →
    ForPU b d pr (fun P cts => ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], ∀ N ≤ Nmax,
        ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s → claim_high_bands_deleted_INT (cts ν) s →
        ∀ k : Fin N, ∀ (x : ℤ) (M : ℕ), M ∈ (cts ν).Mset → ∀ (u : Fin (cts ν).H → ℕ),
        u ∈ (cts ν).ubox → ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s,
        claim_high_bands_deleted_lawK (cts ν) s ((k : ℕ) + 1) x M u t t' ≠ 0 →
          ‖claim_high_bands_deleted_inner (cts ν) s ((k : ℕ) + 1) k (s.band k) γ Rp x M u t t'‖ ≤
            ‖claim_high_bands_deleted_inner (cts ν) s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band k) γ Rp
                x M u t t'‖ + 2 * claim_high_bands_deleted_mfrac (cts ν) s k c4 x M u t t'))

set_option maxHeartbeats 2000000 in
theorem hCancelPointU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) :
    HCancelPointU b d γ := by
  have H := regimeU_and (cauchyU_holds b hb d hd)
    (regimeU_and (hParamsU d hd) (hBasicsU_holds b hb d hd γ))
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := H m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0', hη0', H2⟩ := hk k hk1 hk2
  refine ⟨η0', hη0', fun η1 hη1a hη1b => ?_⟩
  obtain ⟨χ0', hχ0', G⟩ := H2 η1 hη1a hη1b
  refine ⟨χ0', hχ0', fun χ hχa hχb => ?_⟩
  obtain ⟨⟨c40, hc40, hcs⟩, ⟨hη0, hηΔ, hχ0, hχ1⟩, hBa⟩ := G χ hχa hχb
  refine ⟨c40, hc40, fun c4 hc4 hc4' => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands Nmax
  subst hPd
  obtain ⟨ν2, hcsν⟩ := hcs c4 hc4 hc4' P rfl hlead CP hCP ν1 bands hbands
  obtain ⟨νB, hBν⟩ := hBa P rfl hlead CP hCP ν1 bands hbands
  dsimp (config := { zeta := false }) only [withCP] at hbands hcsν hBν hη0 hηΔ hχ0 hχ1 ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  replace hη0 : 0 < pr.η1 := hη0
  replace hηΔ : pr.η1 ≤ Dl P.natDegree pr / 80 := hηΔ
  replace hχ0 : 0 < pr.χ := hχ0
  replace hχ1 : pr.χ ≤ 1 := hχ1
  set Δ : ℝ := Dl P.natDegree pr with hΔdef
  have hΔ : 0 < Δ := by linarith
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht1 : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ (3 * Δ / 80)) Filter.atTop
      Filter.atTop := (tendsto_rpow_atTop (by positivity)).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨νa, hνa⟩ := Filter.eventually_atTop.1 (ht1.eventually_ge_atTop (1 + (Nmax : ℝ)))
  refine ⟨max ν2 (max νB νa), fun ν hν => ?_⟩
  have hν2 : ν2 ≤ ν := le_trans (le_max_left _ _) hν
  have hνB : νB ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  obtain ⟨hZ, hR, hG, hY, _, _⟩ := hBν ν hνB
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  intro Rp N hN s hsOK hsINT k x M hM u hu t ht t' ht' hL
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hXrn : 0 ≤ ct.Xr := hX0.le
  have hηh : ∀ h : ℕ, ct.η h ≤ pr.η1 := by
    intro h
    show pr.χ ^ (2 * h) * pr.η1 ≤ pr.η1
    have : pr.χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ0.le hχ1
    nlinarith
  have hηh0 : ∀ h : ℕ, 0 ≤ ct.η h := fun h => by
    show 0 ≤ pr.χ ^ (2 * h) * pr.η1
    positivity
  have hRle : ∀ h : ℕ, (ct.R h : ℝ) ≤ X ^ (Δ / 80) := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 ((hηh h).trans hηΔ)
  have hGle : ∀ h : ℕ, (ct.G h : ℝ) ≤ X ^ (Δ / 80) := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [hηh h, hηh0 h])
  have hsmall : ∀ i : Fin ct.H, (ct.R i : ℝ) + N * ct.G i ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20) := by
    intro i
    have hNr : (N : ℝ) ≤ Nmax := by exact_mod_cast hN
    have h1 := hνa ν hνa'
    have hsplit : X ^ (Δ / 20) = X ^ (Δ / 80) * X ^ (3 * Δ / 80) := by
      rw [← Real.rpow_add hX0]; congr 1; ring
    have h80 : 0 ≤ X ^ (Δ / 80) := by positivity
    show (ct.R i : ℝ) + N * ct.G i ≤ X ^ (Δ / 20)
    rw [hsplit]
    calc (ct.R i : ℝ) + N * ct.G i ≤ X ^ (Δ / 80) + Nmax * X ^ (Δ / 80) := by
          have := hGle i
          have := hRle i
          nlinarith [Nat.cast_nonneg (α := ℝ) (ct.G i), Nat.cast_nonneg (α := ℝ) N]
      _ = X ^ (Δ / 80) * (1 + Nmax) := by ring
      _ ≤ X ^ (Δ / 80) * X ^ (3 * Δ / 80) := mul_le_mul_of_nonneg_left h1 h80
  have hb2 : 2 ≤ ct.b := hb
  have hW := claim_high_bands_deleted_word_agree ct hb2 hR hY s hsOK hsINT k c4 x M hM u t t' ht ht'
    hL hsmall (hcsν ν hν2)
  exact claim_high_bands_deleted_inner_diff ct hR hY s hsINT.1 k γ Rp c4 x M u t t' hW

/-- `claim_high_bands_deleted_guard_stage`, uniform form (`c40`, saving before `P`). -/
def HGuardStageU (b d : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 → c4 < c40 → ∀ Nmax : ℕ,
    ∃ c : ℝ, 0 < c ∧ ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
        claim_high_bands_deleted_INT (cts ν) s → ∀ k : Fin N,
          ∑ x ∈ Finset.Ico ((cts ν).Xn : ℤ) (2 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset,
            ∑ u ∈ (cts ν).ubox, ∑ t ∈ (cts ν).tbox s, ∑ t' ∈ (cts ν).tbox s,
              claim_high_bands_deleted_lawK (cts ν) s ((k : ℕ) + 1) x M u t t' *
                claim_high_bands_deleted_mfrac (cts ν) s k c4 x M u t t'
            ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

set_option maxHeartbeats 2000000 in
theorem hGuardStageU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) : HGuardStageU b d := by
  have H := regimeU_and (guardU_holds b hb d hd)
    (regimeU_and (hRatioU_holds b hb d hd)
      (regimeU_and (hParamsU d hd)
        (regimeU_and (hBasicsU_holds b hb d hd 0) (hMfactsU d))))
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := H m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0', hη0', H2⟩ := hk k hk1 hk2
  refine ⟨η0', hη0', fun η1 hη1a hη1b => ?_⟩
  obtain ⟨χ0', hχ0', G⟩ := H2 η1 hη1a hη1b
  refine ⟨χ0', hχ0', fun χ hχa hχb => ?_⟩
  obtain ⟨⟨c40, hc40, hgd⟩, ⟨cr, hcr, hRa⟩, ⟨hη0, hηΔ, hχ0, hχ1⟩, hBa, hm1, _, _⟩ := G χ hχa hχb
  refine ⟨c40, hc40, fun c4 hc4 hc4' Nmax => ?_⟩
  obtain ⟨c, hc, hg0⟩ := hgd c4 hc4 hc4'
  refine ⟨min c cr, lt_min hc hcr, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  obtain ⟨C, hC, ν2, hg⟩ := hg0 P rfl hlead CP hCP ν1 bands hbands
  obtain ⟨Cr, hCr, ν3, hr⟩ := hRa P rfl hlead CP hCP ν1 bands hbands
  obtain ⟨νB, hB⟩ := hBa P rfl hlead CP hCP ν1 bands hbands
  dsimp (config := { zeta := false }) only [withCP] at hbands hg hr hB hη0 hηΔ hχ0 hχ1 hm1 ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  replace hη0 : 0 < pr.η1 := hη0
  replace hηΔ : pr.η1 ≤ Dl P.natDegree pr / 80 := hηΔ
  replace hχ0 : 0 < pr.χ := hχ0
  replace hχ1 : pr.χ ≤ 1 := hχ1
  replace hm1 : 1 ≤ pr.m := hm1
  obtain ⟨Hmax, hHmax⟩ := claim_high_bands_deleted_Hbound P hd pr hm1 ν1 bands hbands
  refine ⟨2 ^ Nmax * (C + 8 * Nmax * (Hmax * Cr)), by positivity,
    max (max ν1 (max pr.CP 200)) (max ν2 (max ν3 νB)), fun ν hν => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : pr.CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hν200 : 200 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hν2 : ν2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν3 : ν3 ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνB : νB ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  obtain ⟨hZ, hR, hG, hY, hjw, _⟩ := hB ν hνB
  have hH := hHmax ν hν1 hνCP (by omega)
  have hBOK := hbands ν hν1
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  intro N hN s hOK hINT k
  have hback := claim_high_bands_deleted_guard_backward ct hZ hR hG hY hjw s hOK hINT k c4
  -- the guard at `lo_k`
  have hlo1 : (1.79 : ℝ) * ν ≤ s.lo k := by
    have h1 := (hOK k).1
    have h2 := claim_high_bands_deleted_bot_ge P pr ν (bands ν) hBOK (s.band k) (s.band k).2
    have h3 : (0.9 : ℝ) * ν - 1 ≤ (Aex ν : ℝ) := by
      unfold Aex; have := Nat.sub_one_lt_floor ((0.9 : ℝ) * ν); linarith
    have h4 : ((2 * Aex ν : ℕ) : ℝ) ≤ s.lo k := by exact_mod_cast h2.trans h1
    push_cast at h4
    have h5 : (200 : ℝ) ≤ ν := by exact_mod_cast hν200
    linarith
  have hlo2 : (s.lo k : ℝ) + ct.wd (ct.H - 1) ≤ P.natDegree * ν + pr.CP := by
    have h1 := (hOK k).2.2.2.1
    have h2 := (hOK k).2.2.1
    have h3 := claim_high_bands_deleted_top_le P pr ν (bands ν) hBOK (s.band k) (s.band k).2
    have hwd : ct.wd (ct.H - 1) ≤ ct.wd (s.band k) := by
      show pr.χ * (pr.χ ^ (2 * (ct.H - 1)) * pr.η1) * ν ≤ pr.χ * (pr.χ ^ (2 * (s.band k : ℕ)) * pr.η1) * ν
      have hk' : (s.band k : ℕ) ≤ ct.H - 1 := Nat.le_sub_one_of_lt (s.band k).2
      have : pr.χ ^ (2 * (ct.H - 1)) ≤ pr.χ ^ (2 * (s.band k : ℕ)) :=
        pow_le_of_le_one' hχ0.le hχ1 (Nat.mul_le_mul_left 2 hk')
      have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
      have : pr.χ * (pr.χ ^ (2 * (ct.H - 1)) * pr.η1) ≤ pr.χ * (pr.χ ^ (2 * (s.band k : ℕ)) * pr.η1) := by
        apply mul_le_mul_of_nonneg_left _ hχ0.le
        exact mul_le_mul_of_nonneg_right this hη0.le
      exact mul_le_mul_of_nonneg_right this hν0
    have h4 : (s.hi k : ℝ) ≤ P.natDegree * ν + pr.CP := by exact_mod_cast h2.trans h3
    linarith
  have hgk := hg ν hν2 (s.lo k) hlo1 hlo2
  -- the ratios
  have hrat : ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h ≤ Hmax * (Cr * ((b : ℝ) ^ ν) ^ (-cr)) := by
    calc _ ≤ ∑ h : Fin ct.H, Cr * ((b : ℝ) ^ ν) ^ (-cr) :=
          Finset.sum_le_sum fun h _ => hr ν hν3 h h.2
      _ = ct.H * (Cr * ((b : ℝ) ^ ν) ^ (-cr)) := by simp
      _ ≤ Hmax * (Cr * ((b : ℝ) ^ ν) ^ (-cr)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hH
  have hb1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hXc : ((b : ℝ) ^ ν) ^ (-c) ≤ ((b : ℝ) ^ ν) ^ (-min c cr) :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by simp only [neg_le_neg_iff]; exact min_le_left _ _)
  have hXcr : ((b : ℝ) ^ ν) ^ (-cr) ≤ ((b : ℝ) ^ ν) ^ (-min c cr) :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by simp only [neg_le_neg_iff]; exact min_le_right _ _)
  have hX0 : 0 ≤ ((b : ℝ) ^ ν) ^ (-min c cr) := Real.rpow_nonneg (by positivity) _
  have hNr : (N : ℝ) ≤ Nmax := by exact_mod_cast hN
  have h2N : (2 : ℝ) ^ N ≤ 2 ^ Nmax := pow_le_pow_right₀ (by norm_num) hN
  refine hback.trans ?_
  have hin : (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M *
          (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            dist1 (((ct.P.eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ (s.lo k))
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y)
        + 8 * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h) ≤
      (C + 8 * Nmax * (Hmax * Cr)) * ((b : ℝ) ^ ν) ^ (-min c cr) := by
    have e1 := mul_le_mul_of_nonneg_left hXc hC
    have e2 : 8 * (N : ℝ) * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h ≤
        8 * Nmax * (Hmax * Cr) * ((b : ℝ) ^ ν) ^ (-min c cr) := by
      have hs0 : 0 ≤ ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h := by positivity
      calc 8 * (N : ℝ) * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h
          ≤ 8 * Nmax * (Hmax * (Cr * ((b : ℝ) ^ ν) ^ (-cr))) :=
            mul_le_mul (by linarith) hrat hs0 (by positivity)
        _ ≤ 8 * Nmax * (Hmax * (Cr * ((b : ℝ) ^ ν) ^ (-min c cr))) := by
            gcongr
        _ = _ := by ring
    have : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M *
          (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            dist1 (((ct.P.eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ (s.lo k))
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y) ≤ C * ((b : ℝ) ^ ν) ^ (-c) := hgk
    nlinarith
  have hin0 : 0 ≤ (C + 8 * Nmax * (Hmax * Cr)) * ((b : ℝ) ^ ν) ^ (-min c cr) := by positivity
  calc _ ≤ (2 : ℝ) ^ N * ((C + 8 * Nmax * (Hmax * Cr)) * ((b : ℝ) ^ ν) ^ (-min c cr)) :=
        mul_le_mul_of_nonneg_left hin (by positivity)
    _ ≤ (2 : ℝ) ^ Nmax * ((C + 8 * Nmax * (Hmax * Cr)) * ((b : ℝ) ^ ν) ^ (-min c cr)) :=
        mul_le_mul_of_nonneg_right h2N hin0
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
theorem hCancelU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) : HCancelU b d γ := by
  have H := regimeU_and (hCancelPointU_holds b hb d hd γ)
    (regimeU_and (hGuardStageU_holds b hb d hd) (hBasicsU_holds b hb d hd γ))
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := H m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0', hη0', H2⟩ := hk k hk1 hk2
  refine ⟨η0', hη0', fun η1 hη1a hη1b => ?_⟩
  obtain ⟨χ0', hχ0', G⟩ := H2 η1 hη1a hη1b
  refine ⟨χ0', hχ0', fun χ hχa hχb => ?_⟩
  obtain ⟨⟨c40, hc40, hcp⟩, ⟨c40', hc40', hgs⟩, hBa⟩ := G χ hχa hχb
  intro Nmax
  set c4 : ℝ := min c40 c40' / 2 with hc4
  have hc4p : 0 < c4 := by positivity
  have hc4a : c4 < c40 := by
    have := min_le_left c40 c40'; rw [hc4]; linarith
  have hc4b : c4 < c40' := by
    have := min_le_right c40 c40'; rw [hc4]; linarith
  obtain ⟨c, hc, hg0⟩ := hgs c4 hc4p hc4b Nmax
  refine ⟨c, hc, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν2, hp⟩ := hcp c4 hc4p hc4a P hPd hlead CP hCP ν1 bands hbands Nmax
  obtain ⟨C, hC, ν3, hg⟩ := hg0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νB, hBν⟩ := hBa P hPd hlead CP hCP ν1 bands hbands
  dsimp (config := { zeta := false }) only [withCP] at hp hg hBν ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  refine ⟨2 * C, by positivity, max ν2 (max ν3 νB),
    fun ν hν => ?_⟩
  have hν2 : ν2 ≤ ν := le_trans (le_max_left _ _) hν
  have hν3 : ν3 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνB : νB ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  obtain ⟨hZ, _, _, _, _, _⟩ := hBν ν hνB
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  intro Rp N hN s hsOK hsINT k hk
  have hpt := hp ν hν2 Rp N hN s hsOK hsINT ⟨k, hk⟩
  have hgm := hg ν hν3 N hN s hsOK hsINT ⟨k, hk⟩
  have hhc : claim_high_bands_deleted_hc ct s k
      = (s.band ⟨k, hk⟩ : ℕ) := by
    unfold claim_high_bands_deleted_hc; rw [dif_pos hk]
  simp only [] at hpt hgm hZ ⊢
  rw [hhc]
  set kk : Fin N := ⟨k, hk⟩ with hkk
  unfold claim_high_bands_deleted_Phi
  have hstep : ∀ x M u t t', M ∈ ct.Mset → u ∈ ct.ubox → t ∈ ct.tbox s → t' ∈ ct.tbox s →
      claim_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
        ‖claim_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band kk) γ Rp x M u t t'‖ ≤
      claim_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
        ‖claim_high_bands_deleted_inner ct s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band kk) γ Rp x M u t t'‖ +
      2 * (claim_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
        claim_high_bands_deleted_mfrac ct s kk c4 x M u t t') := by
    intro x M u t t' hM hu ht ht'
    have hL0 := claim_high_bands_deleted_lawK_nonneg ct hZ s ((k : ℕ) + 1) x M u t t'
    by_cases hL : claim_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' = 0
    · rw [hL]; simp
    · have := mul_le_mul_of_nonneg_left (hpt x M hM u hu t ht t' ht' hL) hL0
      linarith
  have h1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn)) =>
    Finset.sum_le_sum fun M (hM : M ∈ ct.Mset) => Finset.sum_le_sum fun u (hu : u ∈ ct.ubox) =>
      Finset.sum_le_sum fun t (ht : t ∈ ct.tbox s) => Finset.sum_le_sum fun t' (ht' : t' ∈ ct.tbox s) =>
        hstep x M u t t' hM hu ht ht'
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have := mul_le_mul_of_nonneg_left hgm (by norm_num : (0 : ℝ) ≤ 2)
  linarith

/-! ### §6 end: only the low digits remain -/

/-- **PROVED**: `HighU` (all five §6 nodes are proved above). -/
theorem highU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (D : ℕ) : HighU b d γ D :=
  highU_of_parts b hb d γ D (hSchedU_holds b hb d hd) (hBasicsU_holds b hb d hd γ)
    (hCauchyU_holds b hb d hd γ) (hCancelU_holds b hb d hd γ) (hFinishU_holds b hb d hd γ)

/-- **G2, current state**: the INT bound (1) with the saving chosen before `P`, from the two
remaining open uniform nodes `Eq9U` (failing samples, §7) and `BlockDelU` (§8 block deletion). -/
theorem integers_uniform_of_eq9_blockDel (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (h9U : Eq9U b d) (hbdU : BlockDelU b hb d γ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) :=
  integers_uniform_of_open b hb d hd γ hγ D (highU_holds b hb d hd γ D) h9U hbdU

/-! ### `claim_block_deletion` (INT §8), uniform form: first sub-claims -/

/-- `claim_block_deletion_Kbound`, uniform form: the endpoint bound `E0` before `P`. -/
def BKboundU (b d : ℕ) : Prop :=
  RegimeU d (fun pr => ∀ ℓ : ℝ, 0 < ℓ → ∃ E0 : ℕ, ForPU b d pr (fun _ cts => ∃ ν0 : ℕ,
      ∀ ν, ν0 ≤ ν → ((cts ν).endpts ℓ).card ≤ E0))

theorem bKboundU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) : BKboundU b d := by
  refine regimeU_mono (lGrowthU_holds b hb d hd) ?_
  intro pr h ℓ hℓ
  obtain ⟨θ, hθ, H0⟩ := h ℓ hℓ
  refine ⟨⌈1 / θ⌉₊ + 2, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν0, H⟩ := H0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨max ν0 1, fun ν hν => ?_⟩
  have hν0 : ν0 ≤ ν := le_trans (le_max_left _ _) hν
  have hν1 : 1 ≤ ν := le_trans (le_max_right _ _) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hL := H ν hν0
  beta_reduce at hL ⊢
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  -- `ℓ'' ≥ θ ν`
  have hlex : θ * ν ≤ ct.lexp ℓ := by
    have : ((b : ℝ) ^ ν) ^ θ ≤ (b : ℝ) ^ ((ct.lexp ℓ : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; simpa [Ctx.L] using hL
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)] at this
    have := (Real.rpow_le_rpow_left_iff hb1).1 this
    linarith
  have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
  have hlex1 : 1 ≤ ct.lexp ℓ := by
    have : (0 : ℝ) < ct.lexp ℓ := lt_of_lt_of_le (by positivity) hlex
    exact_mod_cast this
  have hAν : ct.A ≤ ν := by
    unfold Ctx.A Aex
    apply Nat.floor_le_of_le
    nlinarith
  have hAq : ct.A / ct.lexp ℓ ≤ ⌈1 / θ⌉₊ := by
    apply Nat.div_le_of_le_mul
    have h1 : (ct.A : ℝ) ≤ ct.lexp ℓ * ⌈1 / θ⌉₊ := by
      have hA' : (ct.A : ℝ) ≤ ν := by exact_mod_cast hAν
      have hc : 1 / θ ≤ (⌈1 / θ⌉₊ : ℝ) := Nat.le_ceil _
      have : (ν : ℝ) ≤ ct.lexp ℓ * (1 / θ) := by
        rw [mul_one_div, le_div_iff₀ hθ]; linarith
      calc (ct.A : ℝ) ≤ ν := hA'
        _ ≤ ct.lexp ℓ * (1 / θ) := this
        _ ≤ ct.lexp ℓ * ⌈1 / θ⌉₊ := by gcongr
    exact_mod_cast h1
  unfold Ctx.endpts
  refine (Finset.card_insert_le _ _).trans ?_
  have hcard : ((Finset.range (ct.A + 1)).filter fun v =>
      ct.v0 ℓ ≤ v ∧ (ct.lexp ℓ ∣ v - ct.v0 ℓ)).card ≤ (Finset.range (ct.A / ct.lexp ℓ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun v => (v - ct.v0 ℓ) / ct.lexp ℓ) ?_ ?_
    · intro v hv
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hv
      simp only [Finset.coe_range, Set.mem_Iio]
      have : (v - ct.v0 ℓ) / ct.lexp ℓ ≤ ct.A / ct.lexp ℓ := Nat.div_le_div_right (by omega)
      omega
    · intro v hv w hw hvw
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hv hw
      have e1 := Nat.div_mul_cancel hv.2.2
      have e2 := Nat.div_mul_cancel hw.2.2
      simp only at hvw
      rw [hvw] at e1
      omega
  rw [Finset.card_range] at hcard
  omega

/-- `claim_block_deletion_JY`, uniform form: the saving `θ/2` before `P`. -/
def BJYU (b d : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ c : ℝ, 0 < c ∧ ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        1 ≤ (cts ν).J ∧ ((cts ν).J : ℝ) / (cts ν).Y ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

theorem bJYU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) : BJYU b d := by
  refine regimeU_mono (lGrowthU_holds b hb d hd) ?_
  intro pr h
  obtain ⟨θ, hθ, H0⟩ := h 1 one_pos
  refine ⟨θ / 2, by positivity, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν0, H⟩ := H0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨1, zero_le_one, max ν0 1, fun ν hν => ?_⟩
  have hν0 : ν0 ≤ ν := le_trans (le_max_left _ _) hν
  have hν1 : 1 ≤ ν := le_trans (le_max_right _ _) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 < X := one_lt_pow₀ hb1 (by omega)
  have hXθ : 1 < X ^ θ := Real.one_lt_rpow hX1 hθ
  have hL := H ν hν0
  beta_reduce at hL ⊢
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hY1 : 1 ≤ ct.Y := by
    by_contra hY
    have hY0 : ct.Y = 0 := by omega
    have : (ct.L 1 : ℝ) = 1 := by
      simp [Ctx.L, Ctx.lexp, hY0]
    rw [this] at hL
    linarith
  have hYr : (1 : ℝ) ≤ ct.Y := by exact_mod_cast hY1
  have hLY : (ct.L 1 : ℝ) ≤ ct.Y := by
    have hlog : 0 ≤ Real.logb b ct.Y := Real.logb_nonneg hb1 hYr
    unfold Ctx.L Ctx.lexp
    push_cast
    rw [← Real.rpow_natCast]
    calc (b : ℝ) ^ ((⌊1 * Real.logb (ct.b : ℝ) ct.Y⌋₊ : ℕ) : ℝ)
        ≤ (b : ℝ) ^ (Real.logb b ct.Y) := by
          refine Real.rpow_le_rpow_of_exponent_le hb1.le ?_
          rw [one_mul]; exact Nat.floor_le hlog
      _ = ct.Y := Real.rpow_logb (by linarith) hb1.ne' (by linarith)
  have hYX : X ^ θ ≤ ct.Y := hL.trans hLY
  refine ⟨Nat.sqrt_pos.2 (by omega), ?_⟩
  have hsq : ((ct.J : ℕ) : ℝ) ≤ Real.sqrt ct.Y := Real.nat_sqrt_le_real_sqrt
  have hsY : 0 < Real.sqrt ct.Y := Real.sqrt_pos.2 (by linarith)
  have hXs : X ^ (θ / 2) ≤ Real.sqrt ct.Y := by
    rw [show θ / 2 = θ * (1 / 2) by ring, Real.rpow_mul (by linarith), ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hYX
  have hXs0 : 0 < X ^ (θ / 2) := by positivity
  calc ((ct.J : ℕ) : ℝ) / ct.Y ≤ Real.sqrt ct.Y / ct.Y := by gcongr
    _ = (Real.sqrt ct.Y)⁻¹ := by
        rw [div_eq_iff (by linarith)]
        field_simp
        rw [Real.sq_sqrt (by linarith)]
    _ ≤ (X ^ (θ / 2))⁻¹ := inv_anti₀ hXs0 hXs
    _ = 1 * X ^ (-(θ / 2)) := by rw [Real.rpow_neg (by linarith), one_mul]

/-- `claim_block_deletion_delete`, uniform form (open). -/
def BDeleteU (b d : ℕ) (γ : ℝ) (D : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ∃ c : ℝ, 0 < c ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
    ∀ τ ∈ Fintype.piFinset (claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D),
    ∀ τ' ∈ Fintype.piFinset (claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D),
      ‖avg (cts ν).Y (claim_block_deletion_cube _ (τ - τ')
          (claim_block_deletion_F0 (cts ν) s x M u t t' γ))‖
        ≤ ‖avg (cts ν).Y (claim_block_deletion_cube _ (τ - τ')
            (claim_block_deletion_g (cts ν) s x M u t t' γ ℓ))‖ + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `claim_block_deletion_uniform`, uniform form (open). -/
def BUniformU (b d : ℕ) (γ : ℝ) (D : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ∃ c : ℝ, 0 < c ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
    ∀ τ ∈ Fintype.piFinset (claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D),
    ∀ τ' ∈ Fintype.piFinset (claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D),
      ‖avg (cts ν).Y (claim_block_deletion_cube _ (τ - τ')
          (claim_block_deletion_g (cts ν) s x M u t t' γ ℓ))‖
        ≤ ‖claim_block_deletion_Phi b γ ((cts ν).lexp ℓ) _
            (claim_block_deletion_alpha (cts ν) s x M u t t' (τ - τ'))‖
          + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `claim_block_deletion_density`, uniform form (open; no saving, `ℓ0` before `P`). -/
def BDensityU (b d : ℕ) (D : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
    ∀ n : Fin (claim_block_deletion_K (cts ν) (N := N) ℓ D) → ZMod (b ^ (cts ν).lexp ℓ),
      claim_block_deletion_E (claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D)
          (claim_block_deletion_π (cts ν) s x M u t t' ℓ ρ D)
          (fun h => if claim_block_deletion_nvec b ((cts ν).lexp ℓ) _
              (claim_block_deletion_alpha (cts ν) s x M u t t' h) = n then 1 else 0)
        ≤ C * ((cts ν).L ℓ : ℝ) ^ ((claim_block_deletion_K (cts ν) (N := N) ℓ D : ℝ) * ρ) *
            ((b ^ (cts ν).lexp ℓ : ℕ) : ℝ)⁻¹ ^ (claim_block_deletion_K (cts ν) (N := N) ℓ D)))

/-- `claim_block_deletion_core`, uniform form. -/
def BCoreU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (D : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∃ Kmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ∃ c : ℝ, 0 < c ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
        (cts ν).SchedOK s →
        ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
        ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
          ∃ K', 1 ≤ K' ∧ K' ≤ Kmax ∧
            (claim_block_deletion_tAff (cts ν) s γ Rp x M u t t') ^ (2 ^ K')
              ≤ C * ((cts ν).L ℓ : ℝ) ^ ((K' : ℝ) * ρ) *
                  ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
                    cubeCarry b hb γ ((cts ν).lexp ℓ) K' (fun ω => (κ ω : ℕ))
                + C * ((b : ℝ) ^ ν) ^ (-c)))

set_option maxHeartbeats 2000000 in
/-- **PROVED** (conditional on `BDeleteU`, `BUniformU`, `BDensityU`): the proof of
`claim_block_deletion_core` with `ℓ0`, `Kmax = 2^Nmax E0 + D + 2` and the saving before `P`. -/
theorem bCoreU_of (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (D : ℕ)
    (hDelU : BDeleteU b d γ D) (hUniU : BUniformU b d γ D) (hDenU : BDensityU b d D) :
    BCoreU b hb d γ D := by
  refine regimeU_mono (regimeU_and hDelU (regimeU_and hUniU (regimeU_and hDenU
    (regimeU_and (bJYU_holds b hb d hd) (bKboundU_holds b hb d hd))))) ?_
  rintro pr ⟨⟨ℓa, hℓa, HA⟩, ⟨ℓu, hℓu, HU⟩, ⟨ℓd, hℓd, HD⟩, ⟨cJ, hcJ, HJ0⟩, HK⟩
  refine ⟨min (min ℓa ℓu) ℓd, lt_min (lt_min hℓa hℓu) hℓd, fun ℓ hℓ hℓ' Nmax => ?_⟩
  have hℓa' : ℓ < ℓa := lt_of_lt_of_le hℓ' (le_trans (min_le_left _ _) (min_le_left _ _))
  have hℓu' : ℓ < ℓu := lt_of_lt_of_le hℓ' (le_trans (min_le_left _ _) (min_le_right _ _))
  have hℓd' : ℓ < ℓd := lt_of_lt_of_le hℓ' (min_le_right _ _)
  obtain ⟨E0, HK0⟩ := HK ℓ hℓ
  refine ⟨2 ^ Nmax * E0 + D + 2, fun ρ hρ hρ' => ?_⟩
  obtain ⟨ca, hca, HA0⟩ := HA ℓ hℓ hℓa' Nmax ρ hρ hρ'
  obtain ⟨cu, hcu, HU0⟩ := HU ℓ hℓ hℓu' Nmax ρ hρ hρ'
  have HD0 := HD ℓ hℓ hℓd' Nmax ρ hρ hρ'
  set Kmax := 2 ^ Nmax * E0 + D + 2 with hKmax
  set c := min cJ (min ca cu) with hc
  have hc0 : 0 < c := lt_min hcJ (lt_min hca hcu)
  refine ⟨c, hc0, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨CJ, hCJ, νJ, HJ⟩ := HJ0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νK, HK'⟩ := HK0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Ca, hCa, νa, HA'⟩ := HA0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cu, hCu, νu, HU'⟩ := HU0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cd, hCd, νd, HD'⟩ := HD0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨Cd + (Ca + Cu + 2 ^ Kmax * (10 * CJ)), by positivity,
    max (max νJ νK) (max νa (max νu νd)), ?_⟩
  intro ν hν
  have hνJ : νJ ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνK : νK ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνa : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνu : νu ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνd : νd ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  intro Rp hRp N hN s hs x hx M hM u hu t ht t' ht' hp
  obtain ⟨hJ1, hJY'⟩ := HJ ν hνJ
  have hE0 := HK' ν hνK
  set K' := claim_block_deletion_K ct (N := N) ℓ D with hK'
  have hK1 : D + 2 ≤ K' := claim_block_deletion_K_ge ct N ℓ D
  have hKle : K' ≤ Kmax := by
    have h1 := claim_block_deletion_K_le ct N ℓ D
    have h2 : 2 ^ N * (ct.endpts ℓ).card ≤ 2 ^ Nmax * E0 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
    omega
  refine ⟨K', by omega, hKle, ?_⟩
  rw [claim_block_deletion_tAff_eq]
  set T := claim_block_deletion_T ct s x M u t t' ℓ ρ D with hT
  set π := claim_block_deletion_π ct s x M u t t' ℓ ρ D with hπ
  have hπ0 : ∀ i τ, 0 ≤ π i τ := claim_block_deletion_π_nonneg ct s x M u t t' ℓ ρ D
  have hπ1 : ∀ i, ∑ τ ∈ T i, π i τ = 1 := claim_block_deletion_π_sum ct s x M u t t' ℓ ρ D hJ1
  have hTb : ∀ i, ∀ τ ∈ T i, |τ| ≤ ct.J := fun i =>
    claim_block_deletion_Tstep_bound ct s x M u t t' ℓ ρ _
  have hJleY : ct.J ≤ ct.Y := Nat.sqrt_le_self _
  have hY1 : 1 ≤ ct.Y := le_trans hJ1 hJleY
  set F := claim_block_deletion_F ct s x M u t t' γ Rp with hF
  set F0 := claim_block_deletion_F0 ct s x M u t t' γ with hF0
  set g := claim_block_deletion_g ct s x M u t t' γ ℓ with hg
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  -- (vdC)
  have hvdc := claim_block_deletion_vdc ct.Y hY1 ct.J K' T π hπ0 hπ1 hTb F
    (claim_block_deletion_F_norm ct s x M u t t' γ Rp)
  -- (b) polynomial phase
  have hdeg : (claim_block_deletion_Spoly ct s x M u t t' Rp).degree < K' := by
    refine Polynomial.degree_le_natDegree.trans_lt ?_
    have := (claim_block_deletion_Spoly_deg ct s x M u t t' Rp).trans hRp
    exact_mod_cast (show (claim_block_deletion_Spoly ct s x M u t t' Rp).natDegree < K' by omega)
  have hFe : F = fun y : ℤ => Spec.e ((claim_block_deletion_Spoly ct s x M u t t' Rp).eval (y : ℝ)) * F0 y :=
    funext fun y => claim_block_deletion_F_eq ct s x M u t t' γ Rp y
  have hpoly : ∀ h, claim_block_deletion_cube K' h F = claim_block_deletion_cube K' h F0 := by
    intro h; rw [hFe]; exact claim_block_deletion_poly K' h _ hdeg F0
  have h1 : claim_block_deletion_E T π (fun h => ‖avg ct.Y (claim_block_deletion_cube K' h F)‖)
      = claim_block_deletion_E T π (fun h => ‖avg ct.Y (claim_block_deletion_cube K' h F0)‖) := by
    simp only [hpoly]
  -- (a)
  have h2 : claim_block_deletion_E T π (fun h => ‖avg ct.Y (claim_block_deletion_cube K' h F0)‖)
      ≤ claim_block_deletion_E T π (fun h => ‖avg ct.Y (claim_block_deletion_cube K' h g)‖)
        + Ca * X ^ (-ca) := by
    rw [← claim_block_deletion_E_const T π hπ1]
    exact claim_block_deletion_E_mono T π hπ0 _ _ fun τ hτ τ' hτ' =>
      HA' ν hνa N hN s hs x hx M hM u hu t ht t' ht' hp τ hτ τ' hτ'
  -- (c)
  have h3 : claim_block_deletion_E T π (fun h => ‖avg ct.Y (claim_block_deletion_cube K' h g)‖)
      ≤ claim_block_deletion_E T π (fun h => ‖claim_block_deletion_Phi b γ (ct.lexp ℓ) K'
          (claim_block_deletion_alpha ct s x M u t t' h)‖) + Cu * X ^ (-cu) := by
    rw [← claim_block_deletion_E_const T π hπ1]
    exact claim_block_deletion_E_mono T π hπ0 _ _ fun τ hτ τ' hτ' =>
      HU' ν hνu N hN s hs x hx M hM u hu t ht t' ht' hp τ hτ τ' hτ'
  -- (d)
  have : NeZero (b ^ ct.lexp ℓ) := ⟨pow_ne_zero _ (by omega)⟩
  have h4 := claim_block_deletion_d b hb γ (ct.lexp ℓ) K' T π hπ0
    (claim_block_deletion_alpha ct s x M u t t') (Cd * (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ))
    (HD' ν hνd N hN s hs x hx M hM u hu t ht t' ht' hp)
  -- errors
  have hr0 : (0 : ℝ) ≤ (ct.J : ℝ) / ct.Y := by positivity
  have hr1 : (ct.J : ℝ) / ct.Y ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hY1)]; exact_mod_cast hJleY
  have herr : 2 ^ K' * (6 * (ct.J : ℝ) / ct.Y + 4 * ((ct.J : ℝ) / ct.Y) ^ 2)
      ≤ 2 ^ Kmax * (10 * CJ) * X ^ (-cJ) := by
    have e1 : 6 * (ct.J : ℝ) / ct.Y + 4 * ((ct.J : ℝ) / ct.Y) ^ 2 ≤ 10 * ((ct.J : ℝ) / ct.Y) := by
      rw [mul_div_assoc]; nlinarith
    have e2 : (2 : ℝ) ^ K' ≤ 2 ^ Kmax := pow_le_pow_right₀ (by norm_num) hKle
    calc _ ≤ (2 : ℝ) ^ Kmax * (10 * ((ct.J : ℝ) / ct.Y)) :=
          mul_le_mul e2 e1 (by positivity) (by positivity)
      _ ≤ 2 ^ Kmax * (10 * (CJ * X ^ (-cJ))) := by gcongr
      _ = _ := by ring
  have hXc : ∀ c' : ℝ, c ≤ c' → X ^ (-c') ≤ X ^ (-c) := fun c' h =>
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXa := hXc ca (le_trans (min_le_right _ _) (min_le_left _ _))
  have hXu := hXc cu (le_trans (min_le_right _ _) (min_le_right _ _))
  have hXJ := hXc cJ (min_le_left _ _)
  have hSig : 0 ≤ (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
      cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun κ _ =>
      claim_block_deletion_cubeCarry_nonneg b hb γ _ _ _)
  have hXp : 0 ≤ X ^ (-c) := by positivity
  have hCa0 : 0 ≤ Ca * X ^ (-ca) := by positivity
  have hCu0 : 0 ≤ Cu * X ^ (-cu) := by positivity
  have k1 : Ca * X ^ (-ca) ≤ Ca * X ^ (-c) := mul_le_mul_of_nonneg_left hXa hCa
  have k2 : Cu * X ^ (-cu) ≤ Cu * X ^ (-c) := mul_le_mul_of_nonneg_left hXu hCu
  have k3 : 2 ^ Kmax * (10 * CJ) * X ^ (-cJ) ≤ 2 ^ Kmax * (10 * CJ) * X ^ (-c) :=
    mul_le_mul_of_nonneg_left hXJ (by positivity)
  have k4 : Cd * ((ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
      cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ))) ≤
      (Cd + (Ca + Cu + 2 ^ Kmax * (10 * CJ))) * ((ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) *
        ∑ κ : (Fin K' → Bool) → Fin (K' + 1), cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ))) :=
    mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ Ca + Cu + 2 ^ Kmax * (10 * CJ) by positivity]) hSig
  have k5 : (Ca + Cu + 2 ^ Kmax * (10 * CJ)) * X ^ (-c) ≤
      (Cd + (Ca + Cu + 2 ^ Kmax * (10 * CJ))) * X ^ (-c) :=
    mul_le_mul_of_nonneg_right (by linarith) hXp
  rw [h1] at hvdc
  calc ‖avg ct.Y F‖ ^ (2 ^ K')
      ≤ Cd * (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
          cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ))
        + Ca * X ^ (-ca) + Cu * X ^ (-cu) + 2 ^ Kmax * (10 * CJ) * X ^ (-cJ) := by linarith
    _ ≤ _ := by nlinarith

/-- **PROVED** (from `BCoreU`): `BlockDelU` (the proof of `claim_block_deletion`). -/
theorem blockDelU_of_core (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (D : ℕ)
    (hC : BCoreU b hb d γ D) : BlockDelU b hb d γ D := by
  refine regimeU_mono hC ?_
  intro pr h
  obtain ⟨ℓ0, hℓ0, H⟩ := h
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨Kmax, H2⟩ := H ℓ hℓ hℓ' Nmax
  refine ⟨Kmax, fun ρ hρ hρ' => ?_⟩
  obtain ⟨c, hc, H3⟩ := H2 ρ hρ hρ'
  refine ⟨c, hc, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, H4⟩ := H3 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨C, hC, ν0, fun ν hν Rp hRp N hN s hs x hx M hM u hu t ht t' ht' hp => ?_⟩
  rw [claim_block_deletion_tmean _ hb]
  exact H4 ν hν Rp hRp N hN s hs x hx M hM u hu t ht t' ht' hp

/-- `claim_block_deletion_LY`, uniform form: `θ` before `P`. -/
def BLYU (b d : ℕ) : Prop :=
  RegimeU d (fun pr => ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → ∃ θ : ℝ, 0 < θ ∧ ForPU b d pr (fun _ cts =>
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ((b : ℝ) ^ ν) ^ θ ≤ ((cts ν).L ℓ : ℝ) ∧
        ((b : ℝ) ^ ν) ^ θ ≤ ((cts ν).Y : ℝ) ∧ ((cts ν).L ℓ : ℝ) ≤ (cts ν).Y ∧ 1 ≤ (cts ν).lexp ℓ))

theorem bLYU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) : BLYU b d := by
  refine regimeU_mono (lGrowthU_holds b hb d hd) ?_
  intro pr h ℓ hℓ hℓ1
  obtain ⟨θ1, hθ1, G1⟩ := h ℓ hℓ
  obtain ⟨θ2, hθ2, G2⟩ := h 1 one_pos
  refine ⟨min θ1 θ2, lt_min hθ1 hθ2, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν2, H1⟩ := G1 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν3, H2⟩ := G2 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨max (max ν2 ν3) 1, fun ν hν => ?_⟩
  have hν2 : ν2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν3 : ν3 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν1 : 1 ≤ ν := le_trans (le_max_right _ _) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 < X := one_lt_pow₀ hb1 (by omega)
  have hL1 := H1 ν hν2
  have hL2 := H2 ν hν3
  beta_reduce at hL1 hL2 ⊢
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hXθ1 : 1 < X ^ θ2 := Real.one_lt_rpow hX1 hθ2
  have hY1 : 1 ≤ ct.Y := by
    by_contra hY
    have hY0 : ct.Y = 0 := by omega
    have : (ct.L 1 : ℝ) = 1 := by simp [Ctx.L, Ctx.lexp, hY0]
    rw [this] at hL2; linarith
  have hYr : (1 : ℝ) ≤ ct.Y := by exact_mod_cast hY1
  have hlog : 0 ≤ Real.logb b ct.Y := Real.logb_nonneg hb1 hYr
  have hLle : ∀ ℓ' : ℝ, 0 ≤ ℓ' → ℓ' ≤ 1 → (ct.L ℓ' : ℝ) ≤ ct.Y := by
    intro ℓ' h0 h1
    unfold Ctx.L Ctx.lexp
    push_cast
    rw [← Real.rpow_natCast]
    calc (b : ℝ) ^ ((⌊ℓ' * Real.logb (ct.b : ℝ) ct.Y⌋₊ : ℕ) : ℝ)
        ≤ (b : ℝ) ^ (Real.logb b ct.Y) := by
          refine Real.rpow_le_rpow_of_exponent_le hb1.le ?_
          refine (Nat.floor_le (by positivity)).trans ?_
          show ℓ' * Real.logb b ct.Y ≤ Real.logb b ct.Y
          nlinarith
      _ = ct.Y := Real.rpow_logb (by linarith) hb1.ne' (by linarith)
  have hθX : ∀ θ, min θ1 θ2 ≤ θ → X ^ min θ1 θ2 ≤ X ^ θ := fun θ h =>
    Real.rpow_le_rpow_of_exponent_le hX1.le h
  refine ⟨(hθX θ1 (min_le_left _ _)).trans hL1, (hθX θ2 (min_le_right _ _)).trans
    (hL2.trans (hLle 1 zero_le_one le_rfl)), hLle ℓ hℓ.le hℓ1, ?_⟩
  by_contra h0
  have h00 : ct.lexp ℓ = 0 := by omega
  have : (ct.L ℓ : ℝ) = 1 := by simp [Ctx.L, h00]
  rw [this] at hL1
  have := Real.one_lt_rpow hX1 hθ1
  linarith

/-- `claim_block_deletion_scales`, uniform form (no constants). -/
def BScalesU (b d : ℕ) : Prop :=
  RegimeU d (fun pr => ForPU b d pr (fun _ cts => ∀ ℓ : ℝ, 0 < ℓ → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ((⌈(0.01 : ℝ) * Real.logb (cts ν).b (cts ν).Y⌉₊ : ℕ) : ℝ) < 0.01 * ν + 1 ∧
      ((cts ν).lexp ℓ : ℝ) ≤ ℓ * ν ∧ (0.05 : ℝ) * ν - 1 < (cts ν).B ∧ (cts ν).B ≤ (cts ν).A))

theorem bScalesU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) : BScalesU b d := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 hη1 hη1' => ⟨1, one_pos, fun χ hχ hχ' => ?_⟩⟩⟩
  intro P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  dsimp (config := { zeta := false }) only [withCP] at hbands ⊢
  refine ⟨1, fun ν hν => ?_⟩
  beta_reduce
  set ct : Ctx := ⟨b, P, ⟨m, E, a0, k, CP, η1, χ⟩, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hηH : ct.η ct.H ≤ 1 := by
    show χ ^ (2 * ct.H) * η1 ≤ 1
    have : χ ^ (2 * ct.H) ≤ 1 := pow_le_one₀ hχ.le hχ'.le
    nlinarith
  have hYX : (ct.Y : ℝ) ≤ X := by
    show ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X
    have h0 : 0 ≤ ct.η ct.H := by show 0 ≤ χ ^ (2 * ct.H) * η1; positivity
    calc ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η ct.H := Nat.floor_le (by positivity)
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hηH
      _ = X := Real.rpow_one X
  have hlog : Real.logb b ct.Y ≤ ν := by
    rcases Nat.eq_zero_or_pos ct.Y with h0 | h0
    · rw [h0]; simp
    · have hYp : (0 : ℝ) < ct.Y := by exact_mod_cast h0
      calc Real.logb b ct.Y ≤ Real.logb b X := Real.logb_le_logb_of_le hb1 hYp hYX
        _ = ν := by rw [hX, Real.logb_pow, Real.logb_self_eq_one hb1, mul_one]
  have hlog0 : 0 ≤ Real.logb b ct.Y := by
    rcases Nat.eq_zero_or_pos ct.Y with h0 | h0
    · rw [h0]; simp
    · exact Real.logb_nonneg hb1 (by exact_mod_cast h0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 0.01 * Real.logb ct.b ct.Y by
      show (0 : ℝ) ≤ 0.01 * Real.logb b ct.Y; positivity)
    have h2 : (0.01 : ℝ) * Real.logb ct.b ct.Y ≤ 0.01 * ν := by
      show (0.01 : ℝ) * Real.logb b ct.Y ≤ 0.01 * ν; linarith
    linarith
  · show ((⌊ℓ * Real.logb b ct.Y⌋₊ : ℕ) : ℝ) ≤ ℓ * ν
    exact (Nat.floor_le (by positivity)).trans (by nlinarith)
  · have h1 : (0.05 : ℝ) * ν - 1 < ⌊(0.05 : ℝ) * ν⌋₊ := Nat.sub_one_lt_floor _
    have hB5 : ⌊(0.05 : ℝ) * ν⌋₊ ≤ ct.B := by
      show ⌊(0.05 : ℝ) * ν⌋₊ ≤ Bex ct.d ν
      unfold Bex; split_ifs
      · exact le_rfl
      · exact Nat.floor_le_floor (by nlinarith)
    have : ((⌊(0.05 : ℝ) * ν⌋₊ : ℕ) : ℝ) ≤ ct.B := by exact_mod_cast hB5
    linarith
  · show Bex ct.d ν ≤ Aex ν
    unfold Bex Aex; split_ifs
    · exact Nat.floor_le_floor (by nlinarith)
    · exact Nat.floor_le_floor (by nlinarith)

/-- `claim_block_deletion_Bmem`, uniform form (no constants). -/
def BBmemU (b d : ℕ) : Prop :=
  RegimeU d (fun pr => ForPU b d pr (fun _ cts => ∀ ℓ : ℝ, 0 < ℓ → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      (cts ν).v0 ℓ ≤ (cts ν).A ∧ (cts ν).B ∈ (cts ν).endpts ℓ))

theorem bBmemU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) : BBmemU b d := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 hη1 hη1' => ⟨1, one_pos, fun χ hχ hχ' => ?_⟩⟩⟩
  intro P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  dsimp (config := { zeta := false }) only [withCP] at hbands ⊢
  refine ⟨50, fun ν hν => ?_⟩
  beta_reduce
  set ct : Ctx := ⟨b, P, ⟨m, E, a0, k, CP, η1, χ⟩, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hνr : (50 : ℝ) ≤ ν := by exact_mod_cast hν
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  -- `Y ≤ X`
  have hηH : ct.η ct.H ≤ 1 := by
    show χ ^ (2 * ct.H) * η1 ≤ 1
    have : χ ^ (2 * ct.H) ≤ 1 := pow_le_one₀ hχ.le hχ'.le
    nlinarith
  have hYX : (ct.Y : ℝ) ≤ X := by
    show ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X
    have h0 : 0 ≤ ct.η ct.H := by show 0 ≤ χ ^ (2 * ct.H) * η1; positivity
    calc ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η ct.H := Nat.floor_le (by positivity)
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hηH
      _ = X := Real.rpow_one X
  have hlog : Real.logb b ct.Y ≤ ν := by
    rcases Nat.eq_zero_or_pos ct.Y with h0 | h0
    · rw [h0]; simp
    · have hYp : (0 : ℝ) < ct.Y := by exact_mod_cast h0
      calc Real.logb b ct.Y ≤ Real.logb b X := Real.logb_le_logb_of_le hb1 hYp hYX
        _ = ν := by rw [hX, Real.logb_pow, Real.logb_self_eq_one hb1, mul_one]
  set c : ℕ := ⌈(0.01 : ℝ) * Real.logb ct.b ct.Y⌉₊ with hc
  have hlog0 : 0 ≤ (0.01 : ℝ) * Real.logb ct.b ct.Y := by
    rcases Nat.eq_zero_or_pos ct.Y with h0 | h0
    · show 0 ≤ (0.01 : ℝ) * Real.logb b ct.Y; rw [h0]; simp
    · have : (1 : ℝ) ≤ ct.Y := by exact_mod_cast h0
      exact mul_nonneg (by norm_num) (Real.logb_nonneg hb1 this)
  have hcr : (c : ℝ) < 0.01 * ν + 1 := by
    have := Nat.ceil_lt_add_one hlog0
    have h2 : (0.01 : ℝ) * Real.logb ct.b ct.Y ≤ 0.01 * ν := by
      show (0.01 : ℝ) * Real.logb b ct.Y ≤ 0.01 * ν; linarith
    rw [hc]; linarith
  -- `c ≤ B ≤ A`
  have hB5 : ⌊(0.05 : ℝ) * ν⌋₊ ≤ ct.B := by
    show ⌊(0.05 : ℝ) * ν⌋₊ ≤ Bex ct.d ν
    unfold Bex; split_ifs
    · exact le_rfl
    · exact Nat.floor_le_floor (by nlinarith)
  have hcB : c ≤ ct.B := by
    have h1 : (0.05 : ℝ) * ν - 1 < ⌊(0.05 : ℝ) * ν⌋₊ := Nat.sub_one_lt_floor _
    have h2 : (c : ℝ) < ⌊(0.05 : ℝ) * ν⌋₊ := by linarith
    have h3 : c < ⌊(0.05 : ℝ) * ν⌋₊ := by exact_mod_cast h2
    omega
  have hBA : ct.B ≤ ct.A := by
    show Bex ct.d ν ≤ Aex ν
    unfold Bex Aex; split_ifs
    · exact Nat.floor_le_floor (by nlinarith)
    · exact Nat.floor_le_floor (by nlinarith)
  -- the residue
  set L' : ℕ := ct.lexp ℓ with hL'
  set r : ℤ := ((ct.B : ℤ) - c) % (L' : ℤ) with hr
  set q : ℤ := ((ct.B : ℤ) - c) / (L' : ℤ) with hq
  have hrq : r + L' * q = (ct.B : ℤ) - c := Int.emod_add_mul_ediv _ _
  have hBc : (0 : ℤ) ≤ (ct.B : ℤ) - c := by omega
  have hq0 : 0 ≤ q := Int.ediv_nonneg hBc (by positivity)
  have hr0 : 0 ≤ r := by
    rcases Nat.eq_zero_or_pos L' with h0 | h0
    · rw [hr, h0]; simp; omega
    · exact Int.emod_nonneg _ (by exact_mod_cast h0.ne')
  have hLq : (0 : ℤ) ≤ L' * q := by positivity
  have hv0 : ct.v0 ℓ = c + r.toNat := rfl
  have hrn : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
  have hv0B : ct.v0 ℓ ≤ ct.B := by rw [hv0]; omega
  have hdvd : L' ∣ ct.B - ct.v0 ℓ := by
    have : ((ct.B - ct.v0 ℓ : ℕ) : ℤ) = (L' : ℤ) * q := by
      rw [Nat.cast_sub hv0B, hv0]; push_cast; rw [hrn]; linarith
    have h2 : (L' : ℤ) ∣ ((ct.B - ct.v0 ℓ : ℕ) : ℤ) := ⟨q, this⟩
    exact_mod_cast h2
  refine ⟨le_trans hv0B hBA, ?_⟩
  unfold Ctx.endpts
  refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hv0B, hdvd⟩)

set_option maxHeartbeats 2000000 in
/-- `claim_block_deletion_uniform`, uniform form: **PROVED** (`ℓ0 = 1/100`, saving `θ/4` from `LY`). -/
theorem bUniformU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) : BUniformU b d γ D := by
  refine regimeU_mono (regimeU_and (bLYU_holds b hb d hd)
    (regimeU_and (bScalesU_holds b hb d hd) (bKboundU_holds b hb d hd))) ?_
  rintro pr ⟨hLY, hSc, hK⟩
  refine ⟨1 / 100, by norm_num, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨θ, hθ, HL0⟩ := hLY ℓ hℓ (by linarith)
  obtain ⟨E0, HK0⟩ := hK ℓ hℓ
  set Kmax := 2 ^ Nmax * E0 + D + 2 with hKmax
  refine ⟨θ / 4, by positivity, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νS, HS⟩ := hSc P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  obtain ⟨νK, HK⟩ := HK0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨2 ^ (Kmax + 1) * 14, by positivity, max (max νL νS) (max νK 200), ?_⟩
  intro ν hν N hN s hs x hx M hM u hu t ht t' ht' hp τ hτ τ' hτ'
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνS : νS ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνK : νK ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν200 : 200 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  obtain ⟨hLX, hYX, -, hl1⟩ := HL ν hνL
  obtain ⟨hc, hlν, hB5, hBA⟩ := HS ν hνS
  have hE0 := HK ν hνK
  have hνr : (200 : ℝ) ≤ ν := by exact_mod_cast hν200
  have hcB : ⌈(0.01 : ℝ) * Real.logb (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y⌉₊ + (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ < (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).B := by
    have h1 : ((⌈(0.01 : ℝ) * Real.logb (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y⌉₊ + (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ) < (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).B := by
      push_cast
      have : ℓ * ν ≤ ν / 100 := by nlinarith
      linarith
    exact_mod_cast h1
  obtain ⟨hlB, hprevB, hBE, -, -⟩ := claim_block_deletion_prev_B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) ℓ hl1 hcB hBA
  have hu := claim_block_deletion_uniform_ct (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) hb s x M u t t' γ ℓ θ hθ hℓ (by linarith) hLX hYX
    hlB hBA hprevB hBE hp _ (τ - τ')
  refine hu.trans (add_le_add le_rfl ?_)
  have hKle : claim_block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D ≤ Kmax := by
    have := claim_block_deletion_K_le (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) N ℓ D
    have h4 : 2 ^ N * ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).endpts ℓ).card ≤ 2 ^ Nmax * E0 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
    omega
  have h2 : (2 : ℝ) ^ (claim_block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D + 1) ≤ 2 ^ (Kmax + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (0 : ℝ) ≤ ((b : ℝ) ^ ν) ^ (-(θ / 4)) := by positivity
  calc (2 : ℝ) ^ (claim_block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D + 1) * 14 * (((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).ν) ^ (-(θ / 4))
      ≤ 2 ^ (Kmax + 1) * 14 * ((b : ℝ) ^ ν) ^ (-(θ / 4)) := by
        apply mul_le_mul_of_nonneg_right _ h3
        linarith

/-- `claim_block_deletion_guard_arc`, uniform form. -/
def BGuardArcU (b d : ℕ) (D : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ∃ c : ℝ, 0 < c ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
    ∀ p ∈ claim_block_deletion_del (cts ν) (N := N) ℓ, p.2 ≠ (cts ν).v0 ℓ → ∀ σ : ℤ,
      ((((Finset.range (cts ν).Y).filter (fun y : ℕ =>
          dist1 (((claim_block_deletion_m (cts ν) s x M u t t' p.1
              + claim_block_deletion_a (cts ν) s x M u t t' p.1 * ((y : ℤ) + σ) : ℤ) : ℝ)
            / ((cts ν).b : ℝ) ^ claim_block_deletion_prev (cts ν) ℓ p.2)
          ≤ ((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 5 * ((cts ν).b : ℝ) ^ p.2
            / ((cts ν).b : ℝ) ^ claim_block_deletion_prev (cts ν) ℓ p.2)).card : ℕ) : ℝ)
        ≤ C * ((b : ℝ) ^ ν) ^ (-c) * (cts ν).Y))

set_option maxHeartbeats 2000000 in
theorem bGuardArcU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (D : ℕ) : BGuardArcU b d D := by
  refine regimeU_mono (regimeU_and (bLYU_holds b hb d hd) (bBmemU_holds b hb d hd)) ?_
  rintro pr ⟨hLY, hBm⟩
  refine ⟨1, one_pos, fun ℓ hℓ hℓ1 Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨θ, hθ, HL0⟩ := hLY ℓ hℓ hℓ1.le
  refine ⟨min (θ * ρ) (θ / 2), lt_min (by positivity) (by positivity), ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νB, HB⟩ := hBm P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  refine ⟨410, by norm_num, max νL νB, ?_⟩
  intro ν hν N hN s hs x hx M hM u hu t ht t' ht' hp p hpdel hpv0 σ
  obtain ⟨hLX, hYX, hLY', hl1⟩ := HL ν (le_trans (le_max_left _ _) hν)
  have hv0A := (HB ν (le_trans (le_max_right _ _) hν)).1
  exact claim_block_deletion_guard_arc_ct (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) hb s x M u t t' ℓ ρ θ hρ hθ
    hLX hYX hLY' hl1 hv0A hp p hpdel hpv0 σ

/-- `claim_block_deletion_guard`, uniform form. -/
def BGuardU (b d : ℕ) (γ : ℝ) (D : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ∃ c : ℝ, 0 < c ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
    ∀ τ ∈ Fintype.piFinset (claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D),
    ∀ τ' ∈ Fintype.piFinset (claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D),
      ((((Finset.range (cts ν).Y).filter (fun y : ℕ =>
          ∃ p ∈ claim_block_deletion_del (cts ν) (N := N) ℓ,
          ∃ j, (claim_block_deletion_steps (cts ν) (N := N) ℓ D).get j = some p ∧
          ∃ S : Fin (claim_block_deletion_K (cts ν) (N := N) ℓ D) → Bool, S j = false ∧
            claim_block_deletion_phi (cts ν) s x M u t t' γ ℓ p
                ((y : ℤ) + (∑ i, if S i then (τ - τ') i else 0) + (τ - τ') j) ≠
              claim_block_deletion_phi (cts ν) s x M u t t' γ ℓ p
                ((y : ℤ) + ∑ i, if S i then (τ - τ') i else 0))).card : ℕ) : ℝ)
        ≤ C * ((b : ℝ) ^ ν) ^ (-c) * (cts ν).Y))

set_option maxHeartbeats 2000000 in
theorem bGuardU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (D : ℕ) :
    BGuardU b d γ D := by
  refine regimeU_mono (regimeU_and (bGuardArcU_holds b hb d hd D) (bKboundU_holds b hb d hd)) ?_
  rintro pr ⟨⟨ℓ0, hℓ0, HA⟩, hK⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨c, hc, HA0⟩ := HA ℓ hℓ hℓ' Nmax ρ hρ hρ'
  obtain ⟨E0, HK0⟩ := hK ℓ hℓ
  set Kmax := 2 ^ Nmax * E0 + D + 2 with hKmax
  refine ⟨c, hc, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, HA'⟩ := HA0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νK, HK'⟩ := HK0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨((2 ^ Nmax * E0 * 2 ^ Kmax : ℕ) : ℝ) * C, by positivity, max ν0 νK, ?_⟩
  intro ν hν N hN s hs x hx M hM u hu t ht t' ht' hp τ hτ τ' hτ'
  have harc := HA' ν (le_trans (le_max_left _ _) hν) N hN s hs x hx M hM u hu t ht t' ht' hp
  have hE0 := HK' ν (le_trans (le_max_right _ _) hν)
  have hbct : 2 ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b := hb
  set η : ℝ := ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) ^ (-1 - ρ) / 5 with hη
  set I := ((claim_block_deletion_del (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ).filter (fun p => p.2 ≠ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).v0 ℓ)) ×ˢ
    (Finset.univ : Finset (Fin (claim_block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) → Bool)) with hI
  set Arc : ((Fin N → Bool) × ℕ) × (Fin (claim_block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) → Bool) → Finset ℕ := fun q =>
    (Finset.range (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y).filter (fun y : ℕ =>
      dist1 (((claim_block_deletion_m (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' q.1.1
          + claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' q.1.1
            * ((y : ℤ) + ∑ i, if q.2 i then (τ - τ') i else 0) : ℤ) : ℝ)
        / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ claim_block_deletion_prev (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) ℓ q.1.2)
      ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) ^ (-1 - ρ) / 5 * ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ q.1.2
        / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ claim_block_deletion_prev (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) ℓ q.1.2) with hArc
  have hArcC : ∀ q ∈ I, ((Arc q).card : ℝ) ≤ C * ((b : ℝ) ^ ν) ^ (-c) * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := by
    intro q hq
    obtain ⟨hq1, -⟩ := Finset.mem_product.1 hq
    obtain ⟨hpdel, hpv0⟩ := Finset.mem_filter.1 hq1
    exact harc q.1 hpdel hpv0 _
  have hcardI : (I.card : ℝ) ≤ ((2 ^ Nmax * E0 * 2 ^ Kmax : ℕ) : ℝ) := by
    have h1 : I.card ≤ (claim_block_deletion_del (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ).card * 2 ^ (claim_block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) := by
      rw [hI, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    have h2 : (claim_block_deletion_del (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ).card ≤ 2 ^ Nmax * E0 := by
      unfold claim_block_deletion_del
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
    have h3 : (claim_block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) ≤ Kmax := by
      have := claim_block_deletion_K_le (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) N ℓ D
      have h4 : 2 ^ N * ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).endpts ℓ).card ≤ 2 ^ Nmax * E0 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
      omega
    have h5 : 2 ^ (claim_block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) ≤ 2 ^ Kmax := Nat.pow_le_pow_right (by norm_num) h3
    exact_mod_cast h1.trans (Nat.mul_le_mul h2 h5)
  have hsub : ((Finset.range (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y).filter (fun y : ℕ =>
      ∃ p ∈ claim_block_deletion_del (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ,
      ∃ j, (claim_block_deletion_steps (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D).get j = some p ∧
      ∃ S : Fin (claim_block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) → Bool, S j = false ∧
        claim_block_deletion_phi (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' γ ℓ p
            ((y : ℤ) + (∑ i, if S i then (τ - τ') i else 0) + (τ - τ') j) ≠
          claim_block_deletion_phi (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' γ ℓ p
            ((y : ℤ) + ∑ i, if S i then (τ - τ') i else 0))) ⊆ I.biUnion Arc := by
    intro y hy
    obtain ⟨hyY, p, hpdel, j, hj, S, hSj, hne⟩ := Finset.mem_filter.1 hy
    have hpE : p.2 ∈ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).endpts ℓ := (Finset.mem_product.1 (Finset.mem_filter.1 hpdel).1).2
    have hpv : p.2 ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).A := claim_block_deletion_endpts_le (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) ℓ _ hpE
    have hτj : τ j ∈ claim_block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D j := Fintype.mem_piFinset.1 hτ j
    have hτ'j : τ' j ∈ claim_block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D j := Fintype.mem_piFinset.1 hτ' j
    have hTj : claim_block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D j =
        claim_block_deletion_Tstep (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ (some p) := by
      unfold claim_block_deletion_T; rw [hj]
    rw [hTj] at hτj hτ'j
    simp only [claim_block_deletion_Tstep] at hτj hτ'j
    by_cases h0 : p.2 = (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).v0 ℓ
    · exfalso
      rw [if_pos h0] at hτj hτ'j
      obtain ⟨n, hn, hnτ⟩ := Finset.mem_image.1 hτj
      obtain ⟨n', hn', hnτ'⟩ := Finset.mem_image.1 hτ'j
      have hd1 := (Finset.mem_filter.1 hn).2
      have hd2 := (Finset.mem_filter.1 hn').2
      apply hne
      refine claim_block_deletion_phi_shift0 (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) hbct s x M u t t' γ ℓ p hpv _ _ ?_
      change _ ∣ τ j - τ' j
      rw [← hnτ, ← hnτ', h0]
      exact dvd_sub (by exact_mod_cast hd1) (by exact_mod_cast hd2)
    · rw [if_neg h0] at hτj hτ'j
      obtain ⟨n, hn, hnτ⟩ := Finset.mem_image.1 hτj
      obtain ⟨n', hn', hnτ'⟩ := Finset.mem_image.1 hτ'j
      have hd1 := (Finset.mem_filter.1 hn).2
      have hd2 := (Finset.mem_filter.1 hn').2
      refine Finset.mem_biUnion.2 ⟨(p, S), Finset.mem_product.2
        ⟨Finset.mem_filter.2 ⟨hpdel, h0⟩, Finset.mem_univ _⟩, ?_⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Finset.mem_range.1 hyY), ?_⟩
      by_contra hfar
      push_neg at hfar
      apply hne
      refine claim_block_deletion_phi_shift (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) hbct s x M u t t' γ ℓ p hpv _ _ η ?_ hfar
      change dist1 (_ * (((τ j - τ' j : ℤ)) : ℝ) / _) ≤ _
      have e : (claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' p.1 : ℝ) * (((τ j - τ' j : ℤ)) : ℝ)
          / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ p.2 = (claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' p.1 : ℝ) * (n : ℝ)
            / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ p.2 - (claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' p.1 : ℝ) * (n' : ℝ)
            / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ p.2 := by
        rw [← hnτ, ← hnτ']; push_cast; ring
      rw [e]
      refine (claim_block_deletion_dist1_sub _ _).trans ?_
      rw [hη]; linarith
  have hfin := Finset.card_le_card hsub
  have hbu := Finset.card_biUnion_le (s := I) (t := Arc)
  have hsum : (∑ q ∈ I, ((Arc q).card : ℝ)) ≤ I.card * (C * ((b : ℝ) ^ ν) ^ (-c) * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hArcC
  have hX0 : 0 ≤ C * ((b : ℝ) ^ ν) ^ (-c) * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := by positivity
  calc _ ≤ ((I.biUnion Arc).card : ℝ) := by exact_mod_cast hfin
    _ ≤ ∑ q ∈ I, ((Arc q).card : ℝ) := by exact_mod_cast hbu
    _ ≤ I.card * (C * ((b : ℝ) ^ ν) ^ (-c) * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y) := hsum
    _ ≤ ((2 ^ Nmax * E0 * 2 ^ Kmax : ℕ) : ℝ) * (C * ((b : ℝ) ^ ν) ^ (-c) * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y) :=
        mul_le_mul_of_nonneg_right hcardI hX0
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
theorem bDeleteU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (D : ℕ) :
    BDeleteU b d γ D := by
  refine regimeU_mono (regimeU_and (bGuardU_holds b hb d hd γ D) (bBmemU_holds b hb d hd)) ?_
  rintro pr ⟨⟨ℓ0, hℓ0, HG⟩, hBm⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨c, hc, HG0⟩ := HG ℓ hℓ hℓ' Nmax ρ hρ hρ'
  refine ⟨c, hc, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, HG'⟩ := HG0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νB, HB'⟩ := hBm P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  refine ⟨2 * C, by positivity, max ν0 νB, ?_⟩
  intro ν hν N hN s hs x hx M hM u hu t ht t' ht' hp τ hτ τ' hτ'
  have hbad := HG' ν (le_trans (le_max_left _ _) hν) N hN s hs x hx M hM u hu t ht t' ht' hp
    τ hτ τ' hτ'
  have hBmem := (HB' ν (le_trans (le_max_right _ _) hν)).2
  have hbct : 2 ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b := hb
  have hφn : ∀ p z, ‖claim_block_deletion_phi (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' γ ℓ p z‖ = 1 :=
    fun p z => by simp only [claim_block_deletion_phi, GCSAux.norm_cpow, H4.norm_e]
  have hsplit := claim_block_deletion_F0_eq (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) hbct s x M u t t' γ ℓ
  have hF0n : ∀ z, ‖claim_block_deletion_F0 (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' γ z‖ ≤ 1 :=
    fun z => by rw [hsplit, norm_prod]; exact le_of_eq (Finset.prod_eq_one fun p _ => hφn p z)
  have hgn : ∀ z, ‖claim_block_deletion_g (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' γ ℓ z‖ ≤ 1 :=
    fun z => le_of_eq (hφn _ z)
  have key := claim_block_deletion_avg_close _ _ _
    (claim_block_deletion_cube_norm _ (τ - τ') _ hF0n) (claim_block_deletion_cube_norm _ (τ - τ') _ hgn)
    _ ?_ _ hbad (by positivity)
  · linarith
  intro y hyY hy
  have hfilt : ((Finset.univ : Finset (Fin N → Bool)) ×ˢ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).endpts ℓ).filter
      (fun p => p.1 = (fun _ => false) ∧ p.2 = (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).B)
        = {((fun _ => false), (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).B)} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, h1, h2⟩; exact Prod.ext h1 h2
    · rintro rfl; exact ⟨hBmem, rfl, rfl⟩
  rw [show claim_block_deletion_F0 (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' γ = fun z => _ from
    funext hsplit, claim_block_deletion_cube_prod, ← Finset.prod_filter_mul_prod_filter_not _
    (fun p => p.1 = (fun _ => false) ∧ p.2 = (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).B), hfilt,
    Finset.prod_singleton]
  have hone : ∀ p ∈ ((Finset.univ : Finset (Fin N → Bool)) ×ˢ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).endpts ℓ).filter
      (fun p => ¬ (p.1 = (fun _ => false) ∧ p.2 = (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).B)),
      claim_block_deletion_cube _ (τ - τ')
        (claim_block_deletion_phi (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' γ ℓ p) y = 1 := by
    intro p hpdel
    have hpdel' : p ∈ claim_block_deletion_del (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ := by
      unfold claim_block_deletion_del; convert hpdel
    have hmem : some p ∈ claim_block_deletion_steps (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D := by
      unfold claim_block_deletion_steps
      exact List.mem_append_left _ (List.mem_map.2 ⟨p, Finset.mem_toList.2 hpdel', rfl⟩)
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 hmem
    refine claim_block_deletion_cube_cancel _ (τ - τ') _ (hφn p) j y fun S hS => ?_
    by_contra hne
    exact hy (Finset.mem_filter.2 ⟨Finset.mem_range.2 hyY, p, hpdel', j, hj, S, hS, hne⟩)
  rw [Finset.prod_eq_one hone, mul_one]
  rfl

def BStructU (b d : ℕ) : Prop :=
  RegimeU d (fun pr => ForPU b d pr (fun _ cts => ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 / 100 → ∃ ν0 : ℕ,
      ∀ ν, ν0 ≤ ν → 1 ≤ (cts ν).lexp ℓ ∧ (cts ν).v0 ℓ ≤ (cts ν).B ∧
        (cts ν).lexp ℓ ∣ (cts ν).B - (cts ν).v0 ℓ ∧ (cts ν).B + (cts ν).lexp ℓ ≤ (cts ν).A))

set_option maxHeartbeats 2000000 in
theorem bStructU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) : BStructU b d := by
  refine regimeU_mono (regimeU_and (bLYU_holds b hb d hd) (bScalesU_holds b hb d hd)) ?_
  rintro pr ⟨hLY, hSc⟩
  intro P hPd hlead CP hCP ν1 bands hbands ℓ hℓ hℓs
  obtain ⟨θ, hθ, HL0⟩ := hLY ℓ hℓ (by linarith)
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νS, HS⟩ := hSc P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  refine ⟨max (max νL νS) 200, fun ν hν => ?_⟩
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνS : νS ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν200 : 200 ≤ ν := le_trans (le_max_right _ _) hν
  obtain ⟨-, -, -, hl1⟩ := HL ν hνL
  obtain ⟨hc, hlν, hB5, hBA⟩ := HS ν hνS
  have hνr : (200 : ℝ) ≤ ν := by exact_mod_cast hν200
  have hcB : ⌈(0.01 : ℝ) * Real.logb (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y⌉₊ + (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ < (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).B := by
    have h1 : ((⌈(0.01 : ℝ) * Real.logb (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y⌉₊ + (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ) < (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).B := by
      push_cast
      have : ℓ * ν ≤ ν / 100 := by nlinarith
      linarith
    exact_mod_cast h1
  obtain ⟨-, -, -, hv0B, hdvd⟩ := claim_block_deletion_prev_B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) ℓ hl1 hcB hBA
  refine ⟨hl1, hv0B, hdvd, ?_⟩
  -- `B ≤ ν/2`, `A > .9ν - 1`
  have hBh : ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).B : ℝ) ≤ 0.5 * ν := by
    show ((Bex P.natDegree ν : ℕ) : ℝ) ≤ 0.5 * ν
    unfold Bex; split_ifs
    · exact (Nat.floor_le (by positivity)).trans (by nlinarith)
    · exact Nat.floor_le (by positivity)
  have hAl : 0.9 * (ν : ℝ) - 1 < (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).A := by
    show 0.9 * (ν : ℝ) - 1 < ((Aex ν : ℕ) : ℝ)
    unfold Aex; exact Nat.sub_one_lt_floor _
  have : (((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).B + (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ) ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).A := by
    push_cast
    have : ℓ * ν ≤ ν / 100 := by nlinarith
    linarith
  exact_mod_cast this

def BBasicU (b d : ℕ) : Prop :=
  RegimeU d (fun pr => ForPU b d pr (fun _ cts => ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → ∃ ν0 : ℕ,
      ∀ ν, ν0 ≤ ν → 3 ≤ (cts ν).L ℓ ∧ 1 ≤ (cts ν).Y))

set_option maxHeartbeats 2000000 in
theorem bBasicU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) : BBasicU b d := by
  refine regimeU_mono (bLYU_holds b hb d hd) ?_
  rintro pr hLY
  intro P hPd hlead CP hCP ν1 bands hbands ℓ hℓ hℓ1
  obtain ⟨θ, hθ, HL0⟩ := hLY ℓ hℓ hℓ1
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ θ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hθ).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨ν4, H4⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop 3)
  refine ⟨max νL ν4, fun ν hν => ?_⟩
  obtain ⟨hLX, hYX, -, -⟩ := HL ν (le_trans (le_max_left _ _) hν)
  have h3 := H4 ν (le_trans (le_max_right _ _) hν)
  have hL : (3 : ℝ) ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) := le_trans h3 hLX
  have hY : (1 : ℝ) ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) := by linarith [le_trans h3 hYX]
  exact ⟨by exact_mod_cast hL, by exact_mod_cast hY⟩

def BErrU (b d : ℕ) : Prop :=
  RegimeU d (fun pr => ForPU b d pr (fun _ cts => ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 / 100 → ∃ ν0 : ℕ,
      ∀ ν, ν0 ≤ ν → ∀ ρ : ℝ, 8 / ((cts ν).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((cts ν).L ℓ : ℝ) ^ ρ * (((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν).J) / ((cts ν).L ℓ : ℝ)))

set_option maxHeartbeats 2000000 in
theorem bErrU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) : BErrU b d := by
  refine regimeU_mono (bLYU_holds b hb d hd) ?_
  rintro pr hLY
  intro P hPd hlead CP hCP ν1 bands hbands ℓ hℓ hℓs
  obtain ⟨θ, hθ, HL0⟩ := hLY ℓ hℓ (by linarith)
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ θ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hθ).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨ν4, H4⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop ((2 : ℝ) ^ 64))
  refine ⟨max νL ν4, fun ν hν ρ => ?_⟩
  obtain ⟨hLX, hYX, -, -⟩ := HL ν (le_trans (le_max_left _ _) hν)
  have hY : (2 : ℝ) ^ 64 ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) := le_trans (H4 ν (le_trans (le_max_right _ _) hν)) hYX
  have hY1 : (1 : ℝ) ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := le_trans (by norm_num) hY
  have hY0 : (0 : ℝ) < (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := by linarith
  have hL1 : (1 : ℝ) ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (show 0 < b by omega)
  have hb1' : (1 : ℝ) < ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) := hb1
  have hLYl : ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ (1 / 100 : ℝ) := by
    have hlog : 0 ≤ Real.logb (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := Real.logb_nonneg hb1' hY1
    have h1 : ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ ℓ := by
      unfold Ctx.L Ctx.lexp; push_cast
      rw [← Real.rpow_natCast]
      calc ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ ((⌊ℓ * Real.logb ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y⌋₊ : ℕ) : ℝ)
          ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (ℓ * Real.logb (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y) :=
            Real.rpow_le_rpow_of_exponent_le hb1'.le (Nat.floor_le (by positivity))
        _ = ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ ℓ := by
            rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1'.ne' hY0]
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hY1 hℓs)
  exact claim_block_deletion_err_ct (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) ρ ℓ hY hL1 hLYl

def BCardU (b d : ℕ) (D : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ForPU b d pr (fun _ cts =>
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
    ∀ i : Fin (claim_block_deletion_K (cts ν) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (claim_block_deletion_steps (cts ν) (N := N) ℓ D).get i = some p → p.2 ≠ (cts ν).v0 ℓ →
      ((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν).J ≤ (claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D i).card))

set_option maxHeartbeats 2000000 in
theorem bCardU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (D : ℕ) : BCardU b d D := by
  refine regimeU_mono (bLYU_holds b hb d hd) ?_
  rintro pr hLY
  refine ⟨1 / 100, by norm_num, fun ℓ hℓ hℓs Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨θ, hθ, HL0⟩ := hLY ℓ hℓ (by linarith)
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ θ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hθ).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨ν4, H4⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop ((2 : ℝ) ^ 160))
  refine ⟨max νL ν4, fun ν hν N hN s hs x hx M hM u hu t ht' t' ht'' hp i p hcase hv0 => ?_⟩
  obtain ⟨hLX, hYX, -, -⟩ := HL ν (le_trans (le_max_left _ _) hν)
  have h4 := H4 ν (le_trans (le_max_right _ _) hν)
  have hY : (2 : ℝ) ^ 160 ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) := le_trans h4 hYX
  have hL3 : (3 : ℝ) ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) := le_trans (le_trans (by norm_num) h4) hLX
  have hY1 : (1 : ℝ) ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := le_trans (by norm_num) hY
  have hY0 : (0 : ℝ) < (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := by linarith
  have hb1' : (1 : ℝ) < ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) := hb1
  have hLYl : ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ (1 / 100 : ℝ) := by
    have hlog : 0 ≤ Real.logb (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := Real.logb_nonneg hb1' hY1
    have h1 : ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ ℓ := by
      unfold Ctx.L Ctx.lexp; push_cast
      rw [← Real.rpow_natCast]
      calc ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ ((⌊ℓ * Real.logb ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y⌋₊ : ℕ) : ℝ)
          ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (ℓ * Real.logb (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y) :=
            Real.rpow_le_rpow_of_exponent_le hb1'.le (Nat.floor_le (by positivity))
        _ = ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ ℓ := by
            rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1'.ne' hY0]
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hY1 hℓs.le)
  -- `v` is an endpoint
  have hmem : some p ∈ claim_block_deletion_steps (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D := List.mem_iff_get.2 ⟨i, hcase⟩
  have hpdel : p ∈ claim_block_deletion_del (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ := by
    unfold claim_block_deletion_steps at hmem
    rcases List.mem_append.1 hmem with h | h
    · obtain ⟨q, hq, hqp⟩ := List.mem_map.1 h
      rw [Option.some_inj] at hqp; rw [← hqp]; exact Finset.mem_toList.1 hq
    · exact absurd (List.eq_of_mem_replicate h) (by simp)
  have hvE : p.2 ∈ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).endpts ℓ := (Finset.mem_product.1 (Finset.mem_filter.1 hpdel).1).2
  have hLc1 : (1 : ℤ) ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℤ) ^ 100 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (show 0 < b by omega))
  refine claim_block_deletion_card_ct (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D hρ hρ' hY hL3 hLYl i p hcase hv0 ?_
  intro h h1 h2
  have h9 := (hp 1 (h : ℤ) (by norm_num) (by simpa using hLc1) (by simp; omega)
    (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h2) p.2 hvE p.1).1
  rw [Int.cast_natCast] at h9
  rw [← mul_div_assoc]; exact h9

def BLowerU (b d : ℕ) (D : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ForPU b d pr (fun _ cts =>
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
    ∀ i : Fin (claim_block_deletion_K (cts ν) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (claim_block_deletion_steps (cts ν) (N := N) ℓ D).get i = some p → p.2 ≠ (cts ν).v0 ℓ →
      ((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν).J ≤ (claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D i).card ∧
      8 / ((cts ν).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((cts ν).L ℓ : ℝ) ^ ρ * (((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν).J) / ((cts ν).L ℓ : ℝ)))

set_option maxHeartbeats 2000000 in
theorem bLowerU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (D : ℕ) : BLowerU b d D := by
  refine regimeU_mono (regimeU_and (bCardU_holds b hb d hd D)
    (bErrU_holds b hb d hd)) ?_
  rintro pr ⟨⟨ℓ0, hℓ0, HS⟩, hE⟩
  refine ⟨min ℓ0 (1 / 100), lt_min hℓ0 (by norm_num), fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν0, HS'⟩ := HS ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax ρ hρ hρ' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν2, HE⟩ := hE P hPd hlead CP hCP ν1 bands hbands ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)).le
  refine ⟨max ν0 ν2, fun ν hν N hN s hs x hx M hM u hu t ht t' ht' hp i p hcase hv0 => ?_⟩
  exact ⟨HS' ν (le_trans (le_max_left _ _) hν) N hN s hs x hx M hM u hu t ht t' ht' hp i p hcase hv0,
    HE ν (le_trans (le_max_right _ _) hν) ρ⟩

def BSizesU (b d : ℕ) (D : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ForPU b d pr (fun _ cts =>
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
    ∀ i : Fin (claim_block_deletion_K (cts ν) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (claim_block_deletion_steps (cts ν) (N := N) ℓ D).get i = some p → p.2 ≠ (cts ν).v0 ℓ →
      3 ≤ (cts ν).L ℓ ∧ 1 ≤ (cts ν).Y ∧
      ((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν).J ≤ (claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D i).card ∧
      8 / ((cts ν).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((cts ν).L ℓ : ℝ) ^ ρ * (((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν).J) / ((cts ν).L ℓ : ℝ)))

set_option maxHeartbeats 2000000 in
theorem bSizesU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (D : ℕ) : BSizesU b d D := by
  refine regimeU_mono (regimeU_and (bLowerU_holds b hb d hd D)
    (bBasicU_holds b hb d hd)) ?_
  rintro pr ⟨⟨ℓ0, hℓ0, HS⟩, hB⟩
  refine ⟨min ℓ0 1, lt_min hℓ0 one_pos, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν0, HS'⟩ := HS ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax ρ hρ hρ' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν2, HB⟩ := hB P hPd hlead CP hCP ν1 bands hbands ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)).le
  refine ⟨max ν0 ν2, fun ν hν N hN s hs x hx M hM u hu t ht t' ht' hp i p hcase hv0 => ?_⟩
  obtain ⟨h1, h2⟩ := HS' ν (le_trans (le_max_left _ _) hν) N hN s hs x hx M hM u hu t ht t' ht'
    hp i p hcase hv0
  obtain ⟨h3, h4⟩ := HB ν (le_trans (le_max_right _ _) hν)
  exact ⟨h3, h4, h1, h2⟩

def BInputsU (b d : ℕ) (D : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ForPU b d pr (fun _ cts =>
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
    ∀ i : Fin (claim_block_deletion_K (cts ν) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (claim_block_deletion_steps (cts ν) (N := N) ℓ D).get i = some p → p.2 ≠ (cts ν).v0 ℓ →
      3 ≤ (cts ν).L ℓ ∧ 1 ≤ (cts ν).Y ∧
      ((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν).J ≤ (claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D i).card ∧
      8 / ((cts ν).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((cts ν).L ℓ : ℝ) ^ ρ * (((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν).J) / ((cts ν).L ℓ : ℝ) ∧
      ∃ Ex : Finset (ℤ × ℤ), (1 + Ex.card : ℝ) ≤ 7 * ((cts ν).L ℓ : ℝ) ^ ρ ∧
        ∀ h₁ h₂ : ℤ, |h₁| ≤ (⌊1 / (6 * (((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10))⌋₊ : ℤ) →
          |h₂| ≤ (⌊1 / (3 * (1 / ((cts ν).L ℓ : ℝ)))⌋₊ : ℤ) → (h₁, h₂) ≠ (0, 0) → (h₁, h₂) ∉ Ex →
          ((cts ν).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
            dist1 (h₁ * ((claim_block_deletion_a (cts ν) s x M u t t' p.1 : ℝ) / ((cts ν).b : ℝ) ^ p.2)
              + h₂ * ((claim_block_deletion_a (cts ν) s x M u t t' (fun _ => false) : ℝ)
                / ((cts ν).b : ℝ) ^ (cts ν).B))))

set_option maxHeartbeats 2000000 in
theorem bInputsU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (D : ℕ) : BInputsU b d D := by
  refine regimeU_mono (regimeU_and (bSizesU_holds b hb d hd D)
    (bStructU_holds b hb d hd)) ?_
  rintro pr ⟨⟨ℓ0, hℓ0, HS⟩, hT⟩
  refine ⟨min ℓ0 (1 / 100), lt_min hℓ0 (by norm_num), fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν0, HS'⟩ := HS ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax ρ hρ hρ' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν2, HT⟩ := hT P hPd hlead CP hCP ν1 bands hbands ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)).le
  refine ⟨max ν0 ν2, fun ν hν N hN s hs x hx M hM u hu t ht t' ht' hp i p hcase hv0 => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := HS' ν (le_trans (le_max_left _ _) hν) N hN s hs x hx M hM u hu t ht t' ht'
    hp i p hcase hv0
  obtain ⟨h5, h6, h7, h8⟩ := HT ν (le_trans (le_max_right _ _) hν)
  exact ⟨h1, h2, h3, h4, claim_block_deletion_restricted_tests_ct _ hb s x M u t t' ℓ ρ D hρ hρ' h5 h6 h7 h8
    hp i p hcase hv0⟩

def BCountU (b d : ℕ) (D : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ForPU b d pr (fun _ cts =>
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
    ∀ i : Fin (claim_block_deletion_K (cts ν) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (claim_block_deletion_steps (cts ν) (N := N) ℓ D).get i = some p → p.2 ≠ (cts ν).v0 ℓ →
      ∀ c : ℝ,
      ((((claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D i).filter (fun a : ℤ =>
          Int.fract ((claim_block_deletion_a (cts ν) s x M u t t' (fun _ => false) : ℝ) * (a : ℝ)
            / ((cts ν).b : ℝ) ^ (cts ν).B - c) < 1 / ((b ^ (cts ν).lexp ℓ : ℕ) : ℝ))).card : ℕ) : ℝ)
        ≤ C * ((cts ν).L ℓ : ℝ) ^ ρ / ((cts ν).L ℓ : ℝ) *
            (claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D i).card))

set_option maxHeartbeats 2000000 in
theorem bCountU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (D : ℕ) : BCountU b d D := by
  refine regimeU_mono (bInputsU_holds b hb d hd D) ?_
  rintro pr ⟨ℓ0, hℓ0, HI⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν0, HI'⟩ := HI ℓ hℓ hℓ' Nmax ρ hρ hρ' P hPd hlead CP hCP ν1 bands hbands
  refine ⟨2017, by norm_num, ν0, fun ν hν N hN s hs x hx M hM u hu t ht t' ht' hp i p hcase hv0 c => ?_⟩
  obtain ⟨hL3, hY1, hTlow, hasy, Ex, hEx, htest⟩ := HI' ν hν N hN s hs x hx M hM u hu t ht t' ht' hp i p hcase hv0
  set Lr : ℝ := ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) with hLr
  have hL3r : (3 : ℝ) ≤ Lr := by rw [hLr]; exact_mod_cast hL3
  have hL0 : (0 : ℝ) < Lr := by linarith
  set ε : ℝ := Lr ^ (-1 - ρ) / 10 with hε
  have hε0 : 0 < ε := by positivity
  have hLm : Lr ^ (-1 - ρ) ≤ 1 / 3 := by
    have h1 : Lr ^ (-1 - ρ) ≤ Lr ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_neg_one] at h1
    have : Lr⁻¹ ≤ 1 / 3 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hL3r
    linarith
  have hε6 : ε ≤ 1 / 6 := by rw [hε]; linarith
  have hw0 : 0 < 1 / Lr := by positivity
  have hw3 : 1 / Lr ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hL3r
  have hδ : (0 : ℝ) < ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have : (0 : ℝ) < ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) := by exact_mod_cast hY1
    positivity
  have hf := claim_block_deletion_fejer2 (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J
    ((claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' p.1 : ℝ) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ p.2)
    ((claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).B)
    c ε (1 / Lr) _ hε0 hε6 hw0 hw3 hδ Ex htest
  -- the draw set
  have hTi : claim_block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i =
      ((Finset.range (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J).filter (fun τ : ℕ =>
        dist1 ((claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' p.1 : ℝ) * τ / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ p.2)
          ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) ^ (-1 - ρ) / 10)).image (fun τ : ℕ => (τ : ℤ)) := by
    unfold claim_block_deletion_T; rw [hcase]
    simp only [claim_block_deletion_Tstep, if_neg hv0]
  have hinj : Function.Injective (fun τ : ℕ => (τ : ℤ)) := Nat.cast_injective
  have hcount : (((claim_block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i).filter (fun a : ℤ =>
        Int.fract ((claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ) * (a : ℝ)
          / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).B - c) < 1 / ((b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ))).card : ℝ)
      ≤ (((Finset.range (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J).filter (fun a : ℕ =>
        dist1 ((a : ℝ) * ((claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' p.1 : ℝ) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ p.2)) ≤ ε ∧
        Int.fract ((a : ℝ) * ((claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ)
          / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).B) - c) < 1 / Lr)).card : ℝ) := by
    rw [hTi, Finset.filter_image, Finset.card_image_of_injective _ hinj]
    have : ∀ a ∈ Finset.range (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J, True := fun _ _ => trivial
    exact_mod_cast Finset.card_le_card (fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := ha
      refine ⟨h1, (le_of_eq (by congr 1; push_cast; ring)).trans h2,
        lt_of_eq_of_lt (by congr 1; push_cast; ring) h3⟩)
  refine hcount.trans (hf.trans ?_)
  -- arithmetic
  have hH1 : 1 / (6 * ε) ≤ (⌊1 / (6 * ε)⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hH2 : Lr / 3 ≤ (⌊1 / (3 * (1 / Lr))⌋₊ : ℝ) + 1 := by
    have h1 := (Nat.lt_floor_add_one (1 / (3 * (1 / Lr)))).le
    have e : 1 / (3 * (1 / Lr)) = Lr / 3 := by field_simp
    calc Lr / 3 = 1 / (3 * (1 / Lr)) := e.symm
      _ ≤ _ := h1
  have hprod : 1 / (6 * ε) * (Lr / 3) ≤ ((⌊1 / (6 * ε)⌋₊ : ℝ) + 1) * ((⌊1 / (3 * (1 / Lr))⌋₊ : ℝ) + 1) :=
    mul_le_mul hH1 hH2 (by positivity) (by positivity)
  have hJ0 : (0 : ℝ) ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J := by positivity
  have hEx0 : (0 : ℝ) ≤ 1 + Ex.card := by positivity
  have hmain : 16 * ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J : ℝ) * (1 + Ex.card) /
      (((⌊1 / (6 * ε)⌋₊ : ℝ) + 1) * ((⌊1 / (3 * (1 / Lr))⌋₊ : ℝ) + 1))
      ≤ 2016 * Lr ^ ρ * (ε * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J) / Lr := by
    calc _ ≤ 16 * ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J : ℝ) * (1 + Ex.card) / (1 / (6 * ε) * (Lr / 3)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
      _ = 288 * (ε * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J) * (1 + Ex.card) / Lr := by field_simp; ring
      _ ≤ 288 * (ε * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J) * (7 * Lr ^ ρ) / Lr := by
          apply div_le_div_of_nonneg_right _ hL0.le
          exact mul_le_mul_of_nonneg_left hEx (by positivity)
      _ = 2016 * Lr ^ ρ * (ε * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J) / Lr := by ring
  have hT : ε * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J ≤ ((claim_block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i).card : ℝ) := hTlow
  have hfac : 0 ≤ Lr ^ ρ / Lr := by positivity
  calc _ ≤ 2016 * Lr ^ ρ * (ε * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J) / Lr + Lr ^ ρ * (ε * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J) / Lr := add_le_add hmain hasy
    _ = 2017 * (Lr ^ ρ / Lr) * (ε * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J) := by ring
    _ ≤ 2017 * (Lr ^ ρ / Lr) * ((claim_block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i).card : ℝ) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
    _ = _ := by ring

def BStepDrawnU (b d : ℕ) (D : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ForPU b d pr (fun _ cts =>
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
    ∀ i : Fin (claim_block_deletion_K (cts ν) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (claim_block_deletion_steps (cts ν) (N := N) ℓ D).get i = some p → p.2 ≠ (cts ν).v0 ℓ →
      ∀ k : ZMod (b ^ (cts ν).lexp ℓ),
      ∑ a ∈ claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D i,
        ∑ a' ∈ claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D i,
          claim_block_deletion_π (cts ν) s x M u t t' ℓ ρ D i a *
            claim_block_deletion_π (cts ν) s x M u t t' ℓ ρ D i a' *
            (if (((⌊(b : ℝ) ^ (cts ν).lexp ℓ * ((claim_block_deletion_a (cts ν) s x M u t t'
                (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((cts ν).b : ℝ) ^ (cts ν).B)⌋ : ℤ) :
                  ZMod (b ^ (cts ν).lexp ℓ)) = k) then 1 else 0)
        ≤ C * ((cts ν).L ℓ : ℝ) ^ ρ / ((cts ν).L ℓ : ℝ)))

set_option maxHeartbeats 2000000 in
theorem bStepDrawnU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (D : ℕ) : BStepDrawnU b d D := by
  refine regimeU_mono (bCountU_holds b hb d hd D) ?_
  rintro pr ⟨ℓ0, hℓ0, HR⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, HR'⟩ := HR ℓ hℓ hℓ' Nmax ρ hρ hρ' P hPd hlead CP hCP ν1 bands hbands
  refine ⟨C, hC, ν0, fun ν hν N hN s hs x hx M hM u hu t ht t' ht' hp i p hcase hv0 k => ?_⟩
  have hcnt := HR' ν hν N hN s hs x hx M hM u hu t ht t' ht' hp i p hcase hv0
  have hL1 : 1 ≤ b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ := Nat.one_le_pow _ _ (by omega)
  have hLr : (0 : ℝ) < ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) := by exact_mod_cast (show 0 < (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ from hL1)
  refine claim_block_deletion_avg_count _ _ (fun a ha => by
    unfold claim_block_deletion_π; rw [if_pos ha]) _ (fun a a' => by split_ifs <;> norm_num)
    _ (by positivity) ?_
  intro a' _
  rw [Finset.sum_boole]
  refine le_trans (le_of_eq ?_) (hcnt ((claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ)
    * (a' : ℝ) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).B + ((k.val : ℕ) : ℝ) / ((b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ)))
  congr 2
  apply Finset.filter_congr
  intro a _
  have hres := claim_block_deletion_res_iff (b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ) hL1
    ((claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).B) k
  have hbL : (b : ℝ) ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ = ((b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ) := by push_cast; ring
  rw [hbL, hres]
  have e : (claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).B
      - ((k.val : ℕ) : ℝ) / ((b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ)
      = (claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ) * (a : ℝ) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).B
        - ((claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ) * (a' : ℝ) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).B
          + ((k.val : ℕ) : ℝ) / ((b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ)) := by push_cast; ring
  rw [e]

def BStepDensityU (b d : ℕ) (D : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ForPU b d pr (fun _ cts =>
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
    ∀ i : Fin (claim_block_deletion_K (cts ν) (N := N) ℓ D), ∀ k : ZMod (b ^ (cts ν).lexp ℓ),
      ∑ a ∈ claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D i,
        ∑ a' ∈ claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D i,
          claim_block_deletion_π (cts ν) s x M u t t' ℓ ρ D i a *
            claim_block_deletion_π (cts ν) s x M u t t' ℓ ρ D i a' *
            (if (((⌊(b : ℝ) ^ (cts ν).lexp ℓ * ((claim_block_deletion_a (cts ν) s x M u t t'
                (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((cts ν).b : ℝ) ^ (cts ν).B)⌋ : ℤ) :
                  ZMod (b ^ (cts ν).lexp ℓ)) = k) then 1 else 0)
        ≤ C * ((cts ν).L ℓ : ℝ) ^ ρ / ((cts ν).L ℓ : ℝ)))

set_option maxHeartbeats 2000000 in
theorem bStepDensityU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (D : ℕ) :
    BStepDensityU b d D := by
  refine regimeU_mono (regimeU_and (bStepDrawnU_holds b hb d hd D)
    (regimeU_and (bLYU_holds b hb d hd) (bBmemU_holds b hb d hd))) ?_
  rintro pr ⟨⟨ℓ1, hℓ1, HS⟩, hLY, hBm⟩
  refine ⟨min ℓ1 (1 / 100), lt_min hℓ1 (by norm_num), fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  have hℓ1' : ℓ < ℓ1 := lt_of_lt_of_le hℓ' (min_le_left _ _)
  have hℓs : ℓ ≤ 1 / 100 := (lt_of_lt_of_le hℓ' (min_le_right _ _)).le
  obtain ⟨θ, hθ, HL0⟩ := hLY ℓ hℓ (by linarith)
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C1, hC1, ν2, HS'⟩ := HS ℓ hℓ hℓ1' Nmax ρ hρ hρ' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νB, HB⟩ := hBm P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ θ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hθ).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨ν4, H4⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop ((2 : ℝ) ^ 16))
  refine ⟨max C1 (27 + 34 * (b : ℝ)), by positivity, max (max ν2 νL) (max νB ν4), ?_⟩
  intro ν hν N hN s hs x hx M hM u hu t ht' t' ht'' hp i k
  have hν2 : ν2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνB : νB ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν4 : ν4 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hL1 : (1 : ℝ) ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (show 0 < b by omega)
  have hL0 : (0 : ℝ) < ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) := by linarith
  have hρL : (1 : ℝ) ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) ^ ρ := Real.one_le_rpow hL1 hρ.le
  rcases hcase : (claim_block_deletion_steps (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D).get i with _ | p
  · -- the unrestricted step
    obtain ⟨hLX, hYX, hLYr, hl1⟩ := HL ν hνL
    have hBE := (HB ν hνB).2
    have hY16 : (16 : ℝ) ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := le_trans (by norm_num) (le_trans (H4 ν hν4) hYX)
    have hY0 : (0 : ℝ) < (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := by linarith
    have hY1 : (1 : ℝ) ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := by linarith
    have hJ1 : 1 ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J := by
      have : 1 ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := by exact_mod_cast hY1
      exact Nat.sqrt_pos.2 (by omega)
    have hTi : claim_block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i =
        (Finset.range (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ)) := by
      unfold claim_block_deletion_T; rw [hcase]; rfl
    set β : ℝ := (claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).B with hβ
    set δ : ℝ := ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ (-(1 / 4 : ℝ)) with hδ
    have hδ0 : 0 < δ := by positivity
    have htest : ∀ h : ℕ, 1 ≤ h → h ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ ^ 100 → δ ≤ dist1 ((h : ℝ) * β) := by
      intro h h1 h2
      have hLc : (1 : ℤ) ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℤ) ^ 100 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ from
        Nat.one_le_pow _ _ (show 0 < b by omega)))
      have h9 := hp 1 (h : ℤ) (by norm_num) (by simpa using hLc) (by simp; omega)
        (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h2) (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).B hBE (fun _ => false)
      have := h9.1
      rw [Int.cast_natCast] at this
      rw [hβ, ← mul_div_assoc]
      exact this
    have hfree := claim_block_deletion_step_free (b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ) (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ ^ 100)
      (Nat.one_le_pow _ _ (show 0 < b by omega)) hJ1 β δ hδ0 htest k
    have hsum_eq : ∑ a ∈ claim_block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i,
        ∑ a' ∈ claim_block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i,
          claim_block_deletion_π (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i a *
            claim_block_deletion_π (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i a' *
            (if (((⌊(b : ℝ) ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ * ((claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t'
                (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).B)⌋ : ℤ) :
                  ZMod (b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ)) = k) then 1 else 0)
        = ∑ a ∈ (Finset.range (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ)),
            ∑ a' ∈ (Finset.range (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ)),
            (((Finset.range (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ *
              (((Finset.range (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ *
              (if (((⌊((b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ) * (β * ((a - a' : ℤ) : ℝ))⌋ : ℤ) :
                ZMod (b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ)) = k) then 1 else 0) := by
      rw [hTi]
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun a' ha' => ?_
      have hπa : claim_block_deletion_π (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i a =
          (((Finset.range (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ := by
        unfold claim_block_deletion_π; rw [hTi, if_pos ha]
      have hπa' : claim_block_deletion_π (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i a' =
          (((Finset.range (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ := by
        unfold claim_block_deletion_π; rw [hTi, if_pos ha']
      rw [hπa, hπa']
      congr 4
      rw [hβ]; push_cast; ring
    rw [hsum_eq]
    refine hfree.trans ?_
    -- asymptotics
    set Lr : ℝ := ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) with hLr
    have hLrb : ((b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ) = Lr := rfl
    rw [hLrb]
    have hb1' : (1 : ℝ) < ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) := hb1
    have hLYl : Lr ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ ℓ := by
      have hlog : 0 ≤ Real.logb (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := Real.logb_nonneg hb1' hY1
      rw [hLr]; unfold Ctx.L Ctx.lexp; push_cast
      rw [← Real.rpow_natCast]
      calc ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ ((⌊ℓ * Real.logb ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y⌋₊ : ℕ) : ℝ)
          ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (ℓ * Real.logb (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y) :=
            Real.rpow_le_rpow_of_exponent_le hb1'.le (Nat.floor_le (by positivity))
        _ = ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ ℓ := by
            rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1'.ne' hY0]
    set q : ℝ := ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ (1 / 8 : ℝ) with hq
    have hq1 : 1 ≤ q := Real.one_le_rpow hY1 (by norm_num)
    have hq0 : 0 < q := by linarith
    have hYq : ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) = q ^ 8 := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
    have hδq : δ = (q ^ 2)⁻¹ := by
      rw [hδ, hYq, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
      have e8 : ((8 : ℕ) : ℝ) * -(1 / 4 : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
      rw [e8, Real.rpow_neg hq0.le, Real.rpow_natCast]
    have hJq : q ^ 4 / 2 ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J : ℝ) := by
      have hs : Real.sqrt ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) = q ^ 4 := by
        rw [hYq, show q ^ 8 = (q ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      have h1 : q ^ 4 < ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J : ℝ) + 1 := by
        have := Real.real_sqrt_lt_nat_sqrt_succ (a := (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y)
        rw [hs] at this
        exact_mod_cast this
      have : (2 : ℝ) ≤ q ^ 4 := by
        have h16 : (16 : ℝ) ≤ q ^ 8 := by rw [← hYq]; exact hY16
        by_contra hlt
        push_neg at hlt
        have hq4 : 0 ≤ q ^ 4 := by positivity
        have : q ^ 8 < 16 := by
          calc q ^ 8 = q ^ 4 * q ^ 4 := by ring
            _ < 2 * 2 := mul_lt_mul'' hlt hlt hq4 hq4
            _ < 16 := by norm_num
        linarith
      linarith
    have hlogH : 1 + Real.log (((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ) ≤ 9 * q := by
      push_cast
      rw [Real.log_pow]
      have h1 : Real.log Lr ≤ ℓ * Real.log (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := by
        have := Real.log_le_log hL0 hLYl
        rwa [Real.log_rpow hY0] at this
      have h2 : Real.log (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y ≤ 8 * q := by
        have := Real.log_le_rpow_div hY0.le (show (0 : ℝ) < 1 / 8 by norm_num)
        rw [hq]; linarith [show ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ (1 / 8 : ℝ) / (1 / 8) = 8 * ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ (1 / 8 : ℝ) by ring]
      have h3 : 0 ≤ Real.log (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := Real.log_nonneg hY1
      have h4 : ℓ * Real.log (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y ≤ (1 / 100) * Real.log (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := mul_le_mul_of_nonneg_right hℓs h3
      push_cast
      linarith
    have hLq : Lr ≤ q := by
      calc Lr ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ ℓ := hLYl
        _ ≤ q := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
    have hlogpos : 0 ≤ Real.log (((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have t2 : 8 / ((((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ) + 1) ≤ 8 / Lr := by
      apply div_le_div_of_nonneg_left (by norm_num) hL0
      have : Lr ≤ Lr ^ 100 := le_self_pow₀ hL1 (by norm_num)
      push_cast; rw [← hLr]; linarith
    have t3 : (1 + Real.log (((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ)) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J * δ) ≤ 18 / Lr := by
      rw [hδq, div_le_div_iff₀ (by positivity) hL0]
      have hJ0 : (0 : ℝ) < (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J := by exact_mod_cast hJ1
      have e : ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J : ℝ) * (q ^ 2)⁻¹ ≥ q ^ 2 / 2 := by
        rw [ge_iff_le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        nlinarith
      have : (1 + Real.log (((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ)) * Lr ≤ 9 * q * q := by
        exact mul_le_mul hlogH hLq hL0.le (by positivity)
      nlinarith
    calc 1 / Lr + 8 / ((((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ) + 1) + (1 + Real.log (((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ)) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J * δ)
        ≤ 1 / Lr + 8 / Lr + 18 / Lr := by linarith
      _ = 27 / Lr := by ring
      _ ≤ max C1 (27 + 34 * (b : ℝ)) * Lr ^ ρ / Lr := by
          rw [mul_div_assoc, div_eq_mul_one_div 27 Lr]
          have hb0 : (0 : ℝ) ≤ b := by positivity
          apply mul_le_mul (le_trans (by linarith) (le_max_right _ _)) _ (by positivity) (by positivity)
          rw [div_eq_mul_one_div (Lr ^ ρ) Lr]
          exact le_mul_of_one_le_left (by positivity) hρL
  · by_cases h0 : p.2 = (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).v0 ℓ
    · -- the bottom step
      obtain ⟨hLX, hYX, hLYr, hl1⟩ := HL ν hνL
      have hBE := (HB ν hνB).2
      have hY16 : (2 : ℝ) ^ 16 ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := le_trans (H4 ν hν4) hYX
      refine (claim_block_deletion_step_bottom_ct (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) hb s x M u t t' ℓ ρ D hℓ hℓs hρ hY16 hl1 hBE hp
        i p hcase h0 k).trans ?_
      rw [mul_div_assoc, mul_div_assoc]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) (by positivity)
      show (9 + 34 * (b : ℝ)) ≤ 27 + 34 * (b : ℝ)
      linarith
    · -- restricted steps
      refine (HS' ν hν2 N hN s hs x hx M hM u hu t ht' t' ht'' hp i p hcase h0 k).trans ?_
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

set_option maxHeartbeats 2000000 in
/-- `claim_block_deletion_density`, uniform form: **PROVED**. -/
theorem bDensityU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (D : ℕ) : BDensityU b d D := by
  refine regimeU_mono (regimeU_and (bStepDensityU_holds b hb d hd D) (bKboundU_holds b hb d hd)) ?_
  rintro pr ⟨⟨ℓ0, hℓ0, HS⟩, hK⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨E0, HK0⟩ := hK ℓ hℓ
  set Kmax := 2 ^ Nmax * E0 + D + 2 with hKmax
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C0, hC0, ν0, HS'⟩ := HS ℓ hℓ hℓ' Nmax ρ hρ hρ' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νK, HK'⟩ := HK0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨(max C0 1) ^ Kmax, by positivity, max ν0 νK, ?_⟩
  intro ν hν N hN s hs x hx M hM u hu t ht t' ht' hp n
  have hstep := HS' ν (le_trans (le_max_left _ _) hν) N hN s hs x hx M hM u hu t ht t' ht' hp
  have hE0 := HK' ν (le_trans (le_max_right _ _) hν)
  have hKle : claim_block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D ≤ Kmax := by
    have h4 : 2 ^ N * ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).endpts ℓ).card ≤ 2 ^ Nmax * E0 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
    calc claim_block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D
        ≤ 2 ^ N * ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).endpts ℓ).card + D + 2 :=
          claim_block_deletion_K_le (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) N ℓ D
      _ ≤ 2 ^ Nmax * E0 + D + 2 := by omega
      _ = Kmax := hKmax.symm
  -- the indicator of the direction vector is a product of one-coordinate indicators
  obtain ⟨F, hF⟩ : ∃ F : Fin (claim_block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) → ℤ → ℝ, F = fun i (c : ℤ) =>
      if (((⌊(b : ℝ) ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ * ((claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ)
        * ((c : ℤ) : ℝ) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).B)⌋ : ℤ) : ZMod (b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ)) = n i) then (1 : ℝ) else 0 :=
    ⟨_, rfl⟩
  have hind : (fun h : Fin (claim_block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) → ℤ =>
      if claim_block_deletion_nvec b ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ) _
          (claim_block_deletion_alpha (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' h) = n then (1 : ℝ) else 0)
      = fun h => ∏ i, F i (h i) := by
    funext h
    rw [hF]
    by_cases heq : claim_block_deletion_nvec b ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ) _
        (claim_block_deletion_alpha (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' h) = n
    · rw [if_pos heq]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      have := congrFun heq i
      simp only [claim_block_deletion_nvec, claim_block_deletion_alpha] at this
      simp only
      rw [if_pos this]
    · rw [if_neg heq]
      symm
      obtain ⟨i, hi⟩ : ∃ i, claim_block_deletion_nvec b ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ) _
          (claim_block_deletion_alpha (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' h) i ≠ n i := by
        by_contra hall; push_neg at hall; exact heq (funext hall)
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [claim_block_deletion_nvec, claim_block_deletion_alpha] at hi
      simp only
      rw [if_neg hi]
  rw [hind, claim_block_deletion_E_prod]
  set Lr : ℝ := ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) with hLr
  have hL1 : (1 : ℝ) ≤ Lr := by
    rw [hLr]; exact_mod_cast Nat.one_le_pow _ _ (show 0 < b by omega)
  have hL0 : (0 : ℝ) < Lr := by linarith
  have hC1 : (1 : ℝ) ≤ max C0 1 := le_max_right _ _
  have hfac : ∀ i : Fin (claim_block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D), ∑ a ∈ claim_block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i,
      ∑ a' ∈ claim_block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i,
        claim_block_deletion_π (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i a *
          claim_block_deletion_π (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i a' * F i (a - a')
        ≤ max C0 1 * (Lr ^ ρ / Lr) := by
    intro i
    rw [hF]
    refine (hstep i (n i)).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hnn : ∀ i : Fin (claim_block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D), 0 ≤ ∑ a ∈ claim_block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i,
      ∑ a' ∈ claim_block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i,
        claim_block_deletion_π (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i a *
          claim_block_deletion_π (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i a' * F i (a - a') := by
    intro i
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun a' _ => ?_
    refine mul_nonneg (mul_nonneg (claim_block_deletion_π_nonneg _ _ _ _ _ _ _ _ _ _ _ _)
      (claim_block_deletion_π_nonneg _ _ _ _ _ _ _ _ _ _ _ _)) ?_
    rw [hF]; simp only; split_ifs <;> norm_num
  have hpowL : (Lr ^ ρ) ^ (claim_block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) = Lr ^ (((claim_block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) : ℝ) * ρ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, mul_comm]
  calc _ ≤ ∏ _i : Fin (claim_block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D), max C0 1 * (Lr ^ ρ / Lr) :=
        Finset.prod_le_prod₀ (fun i _ => hnn i) (fun i _ => hfac i)
    _ = (max C0 1) ^ (claim_block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) * (Lr ^ (((claim_block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) : ℝ) * ρ) * (Lr⁻¹) ^ (claim_block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, div_eq_mul_inv, mul_pow,
          hpowL]
    _ ≤ (max C0 1) ^ Kmax * (Lr ^ (((claim_block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) : ℝ) * ρ) * (Lr⁻¹) ^ (claim_block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 hKle) (by positivity)
    _ = _ := by
        rw [hLr]; unfold Ctx.L; push_cast; ring

/-- **PROVED**: `BlockDelU` (the whole §8 block-deletion chain in the uniform form). -/
theorem blockDelU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) : BlockDelU b hb d γ D :=
  blockDelU_of_core b hb d γ D (bCoreU_of b hb d hd γ D (bDeleteU_holds b hb d hd γ D)
    (bUniformU_holds b hb d hd γ hγ D) (bDensityU_holds b hb d hd D))

/-- **G2, current state**: the INT bound (1) for `d ≥ 3` with the saving chosen before `P`, from
the single remaining open node `Eq9U` (failing samples, §7). -/
theorem integers_uniform_of_eq9 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (h9U : Eq9U b d) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) :=
  integers_uniform_of_eq9_blockDel b hb d hd γ hγ D h9U (blockDelU_holds b hb d hd γ hγ D)

/-! ### `claim_eq9` (INT §7), uniform form: the assembly -/

/-- `claim_eq9_Bnd`, uniform form: `θ` and `ℓ1` before `P`. -/
def Eq9BndU (b d : ℕ)
    (F : (ct : Ctx) → ℝ → (N : ℕ) → Sched ct.H N → ℤ → ℤ → ℕ → (Fin N → Bool) → ℝ) : Prop :=
  RegimeU d (fun pr => ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 →
    ∀ Nmax : ℕ, ForPU b d pr (fun _ cts =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
      (cts ν).SchedOK s → ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
        |n| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → ∀ v ∈ (cts ν).endpts ℓ, ∀ ω : Fin N → Bool,
          F (cts ν) ℓ N s l n v ω ≤ C * (cts ν).Xr ^ (-θ)))

/-- `claim_eq9_bnd_max`, uniform form. -/
theorem eq9_bnd_maxU (b : ℕ) (hb : 2 ≤ b) (d : ℕ)
    (F G : (ct : Ctx) → ℝ → (N : ℕ) → Sched ct.H N → ℤ → ℤ → ℕ → (Fin N → Bool) → ℝ)
    (hF : Eq9BndU b d F) (hG : Eq9BndU b d G) :
    Eq9BndU b d (fun ct ℓ N s l n v ω => max (F ct ℓ N s l n v ω) (G ct ℓ N s l n v ω)) := by
  refine regimeU_mono (regimeU_and hF hG) ?_
  rintro pr ⟨⟨θ1, hθ1, ℓ1, hℓ1, H1⟩, ⟨θ2, hθ2, ℓ2, hℓ2, H2⟩⟩
  refine ⟨min θ1 θ2, lt_min hθ1 hθ2, min ℓ1 ℓ2, lt_min hℓ1 hℓ2, fun ℓ hℓ hℓ' Nmax => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C1, hC1, ν1', K1⟩ :=
    H1 ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, ν2, K2⟩ :=
    H2 ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)) Nmax P hPd hlead CP hCP ν1 bands hbands
  refine ⟨max C1 C2, le_trans hC1 (le_max_left _ _), max ν1' ν2,
    fun ν hν N hN s hs l n h1 h2 h3 h4 v hv ω => ?_⟩
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hX : 1 ≤ ct.Xr := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hX0 : 0 ≤ ct.Xr := by linarith
  have mono : ∀ θ, min θ1 θ2 ≤ θ → ∀ C0, C0 ≤ max C1 C2 → 0 ≤ C0 →
      C0 * ct.Xr ^ (-θ) ≤ max C1 C2 * ct.Xr ^ (-min θ1 θ2) := by
    intro θ hθ C0 hC0 hC00
    exact mul_le_mul hC0 (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
      (Real.rpow_nonneg hX0 _) (le_trans hC00 hC0)
  exact max_le
    ((K1 ν (le_of_max_le_left hν) N hN s hs l n h1 h2 h3 h4 v hv ω).trans
      (mono θ1 (min_le_left _ _) C1 (le_max_left _ _) hC1))
    ((K2 ν (le_of_max_le_right hν) N hN s hs l n h1 h2 h3 h4 v hv ω).trans
      (mono θ2 (min_le_right _ _) C2 (le_max_right _ _) hC2))

set_option maxHeartbeats 2000000 in
/-- **PROVED** (conditional on the four per-test bounds in the uniform form): `Eq9U`, by the proof
of `claim_eq9` with `ℓ0 = min ℓ1 (θ/(800η₁))` and the saving `θ/2` before `P`. -/
theorem eq9U_of_bnds (b : ℕ) (hb : 2 ≤ b) (d : ℕ)
    (h1 : Eq9BndU b d claim_eq9_F1) (h2 : Eq9BndU b d claim_eq9_F2)
    (h3 : Eq9BndU b d claim_eq9_F3) (h4 : Eq9BndU b d claim_eq9_F4) : Eq9U b d := by
  have hbas : RegimeU d (fun pr => 0 < pr.η1 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
    intro m E hE a0 c0 l' ha1 ha2 hc0 hs
    exact ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 h1 _ => ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h3, h4.le⟩⟩⟩⟩
  refine regimeU_mono (regimeU_and hbas (eq9_bnd_maxU b hb d _ _
    (eq9_bnd_maxU b hb d _ _ (eq9_bnd_maxU b hb d _ _ h1 h2) h3) h4)) ?_
  rintro pr ⟨⟨hη, hχ, hχ1⟩, ⟨θ, hθ, ℓ1, hℓ1, H⟩⟩
  refine ⟨min ℓ1 (θ / (800 * pr.η1)), lt_min hℓ1 (by positivity), fun ℓ hℓ hℓ0 Nmax => ?_⟩
  have hℓθ : 100 * (ℓ * pr.η1) ≤ θ / 8 := by
    have h := lt_of_lt_of_le hℓ0 (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith
  refine ⟨θ / 2, by positivity, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, HC⟩ :=
    H ℓ hℓ (lt_of_lt_of_le hℓ0 (min_le_left _ _)) Nmax P hPd hlead CP hCP ν1 bands hbands
  set cts : ℕ → Ctx := fun ν => ⟨b, P, withCP pr CP, ν, bands ν⟩ with hcts
  refine ⟨36 * (2 + 1 / (θ / 4 * Real.log 2)) * 2 ^ Nmax * C, ?_, ν0,
    fun ν hν N hN s hs => ?_⟩
  · have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  exact claim_eq9_step (cts ν) hb hη hχ hχ1 θ ℓ hθ hℓ hℓθ C hC Nmax hN s
    (fun l n a1 a2 a3 a4 v hv ω => HC ν hν N hN s hs l n a1 a2 a3 a4 v hv ω)

/-- `claim_eq9_bnd_mono`, uniform form. -/
theorem eq9_bnd_monoU (b d : ℕ)
    (F G : (ct : Ctx) → ℝ → (N : ℕ) → Sched ct.H N → ℤ → ℤ → ℕ → (Fin N → Bool) → ℝ)
    (hFG : ∀ ct ℓ N s l n v ω, F ct ℓ N s l n v ω ≤ G ct ℓ N s l n v ω)
    (hG : Eq9BndU b d G) : Eq9BndU b d F := by
  refine regimeU_mono hG ?_
  rintro pr ⟨θ, hθ, ℓ1, hℓ1, H⟩
  refine ⟨θ, hθ, ℓ1, hℓ1, fun ℓ hℓ hℓ' Nmax => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, K⟩ := H ℓ hℓ hℓ' Nmax P hPd hlead CP hCP ν1 bands hbands
  exact ⟨C, hC, ν0, fun ν hν N hN s hs l n h1 h2 h3 h4 v hv ω =>
    (hFG _ _ _ _ _ _ _ _).trans (K ν hν N hN s hs l n h1 h2 h3 h4 v hv ω)⟩

/-- `claim_eq9_base`, uniform form: `θ` before `P` (open; from `claim_eq9_transfer` and the leaf
`claim_eq9_count`, whose `θ` must also be stated before `P`). -/
def Eq9BaseU (b d : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ θ : ℝ, 0 < θ ∧ ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ (k : ℤ) (w : ℕ), k ≠ 0 → w ≤ (cts ν).A →
        (|k| : ℝ) * ((cts ν).Y : ℝ) ^ (0.008 : ℝ) ≤ ((cts ν).b : ℝ) ^ w →
        claim_eq9_bmass (cts ν) k w ≤ C * (cts ν).Xr ^ (-θ)))

set_option maxHeartbeats 2000000 in
/-- `claim_eq9_easy`, uniform form, **PROVED** from `Eq9BaseU`. -/
theorem eq9EasyU_of_base (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (hB : Eq9BaseU b d) :
    Eq9BndU b d (fun ct ℓ N s l n v ω => max (max (claim_eq9_F1z ct ℓ N s l n v ω)
        (claim_eq9_F2 ct ℓ N s l n v ω)) (claim_eq9_F3 ct ℓ N s l n v ω)) := by
  have hb2 : RegimeU d (fun pr => 0 < pr.η1 ∧ pr.η1 ≤ 1 / 1000 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
    intro m E hE a0 c0 l' ha1 ha2 hc0 hs
    exact ⟨0, fun k _ _ => ⟨1 / 1000, by norm_num, fun η1 h1 h2 =>
      ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le⟩⟩⟩⟩
  refine regimeU_mono (regimeU_and hb2 (regimeU_and hB (lGrowthU_holds b hb d hd))) ?_
  rintro pr ⟨⟨hη, hη', hχ, hχ1⟩, ⟨θ, hθ, hbase⟩, hLg⟩
  refine ⟨θ, hθ, 1 / 100000, by norm_num, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨θ', hθ', HL0⟩ := hLg ℓ hℓ
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, νb, HB⟩ := hbase P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨C, hC, max (max νb νL) 100, fun ν hν => ?_⟩
  have hνb : νb ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν100 : 100 ≤ ν := le_trans (le_max_right _ _) hν
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  intro N hN s hs l n hl1 hl2 hn1 hn2 v hv ω
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlexp : 1 ≤ ct.lexp ℓ := by
    by_contra h0
    have h0' : ct.lexp ℓ = 0 := by omega
    have hL := HL ν hνL
    have hL1 : (ct.L ℓ : ℝ) = 1 := by
      show ((b ^ ct.lexp ℓ : ℕ) : ℝ) = 1
      rw [h0']; simp
    have hX : (1 : ℝ) < (b : ℝ) ^ ν := one_lt_pow₀ hb1 (by omega)
    have := Real.one_lt_rpow hX hθ'
    rw [hL1] at hL
    linarith
  have hE0 : 0 ≤ C * ct.Xr ^ (-θ) := by
    have : (0 : ℝ) ≤ ct.Xr := by show (0 : ℝ) ≤ (b : ℝ) ^ ν; positivity
    positivity
  obtain ⟨e1, e2, e3⟩ := claim_eq9_easy_ct ct hb hη' hη hχ hχ1 ℓ hℓ hℓ'.le hlexp hν100 s hs
    l n hl1 hl2 hn1 hn2 v hv ω _ hE0 (fun k w hk hw hkw => HB ν hνb k w hk hw hkw)
  exact max_le (max_le e1 e2) e3


/-- `claim_eq9_single_path` (corners `ω ≠ 0` of the first test), uniform form (open). -/
def Eq9SinglePathU (b d : ℕ) : Prop := Eq9BndU b d claim_eq9_F1p

/-- `claim_eq9_mixed_path` (the fourth test), uniform form (open). -/
def Eq9MixedPathU (b d : ℕ) : Prop := Eq9BndU b d claim_eq9_F4

/-- **PROVED** (conditional on the three remaining §7 nodes): `Eq9U`, through the uniform forms of
`claim_eq9_single`, `claim_eq9_dist`, `claim_eq9_mixed_same` and the assembly. -/
theorem eq9U_of_parts (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d)
    (hB : Eq9BaseU b d) (hSP : Eq9SinglePathU b d) (hMP : Eq9MixedPathU b d) : Eq9U b d := by
  have hE := eq9EasyU_of_base b hb d hd hB
  have hz := eq9_bnd_monoU b d claim_eq9_F1z _
    (fun ct ℓ N s l n v ω => (le_max_left _ _).trans (le_max_left _ _)) hE
  have h1 : Eq9BndU b d claim_eq9_F1 := by
    refine eq9_bnd_monoU b d claim_eq9_F1 _ ?_ (eq9_bnd_maxU b hb d _ _ hz hSP)
    intro ct ℓ N s l n v ω
    by_cases hω : ω = fun _ => false
    · refine le_trans (le_of_eq ?_) (le_max_left _ _)
      unfold claim_eq9_F1 claim_eq9_F1z claim_eq9_smass
      simp [hω]
    · refine le_trans (le_of_eq ?_) (le_max_right _ _)
      unfold claim_eq9_F1 claim_eq9_F1p claim_eq9_smass
      simp [hω]
  have h2 : Eq9BndU b d claim_eq9_F2 := eq9_bnd_monoU b d claim_eq9_F2 _
    (fun _ _ _ _ _ _ _ _ => (le_max_right _ _).trans (le_max_left _ _)) hE
  have h3 : Eq9BndU b d claim_eq9_F3 := eq9_bnd_monoU b d claim_eq9_F3 _
    (fun _ _ _ _ _ _ _ _ => le_max_right _ _) hE
  exact eq9U_of_bnds b hb d h1 h2 h3 hMP

/-- **G2, current state**: the INT bound (1) for `d ≥ 3` with the saving chosen before `P`, from the
three remaining open §7 nodes `Eq9BaseU`, `Eq9SinglePathU`, `Eq9MixedPathU`. -/
theorem integers_uniform_of_eq9_parts (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (hB : Eq9BaseU b d) (hSP : Eq9SinglePathU b d) (hMP : Eq9MixedPathU b d) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) :=
  integers_uniform_of_eq9 b hb d hd γ hγ D (eq9U_of_parts b hb d hd hB hSP hMP)

end H4.IntU

#print axioms H4.IntU.integers_uniform_of_claims
#print axioms H4.IntU.lGrowthU_holds
#print axioms H4.IntU.eq6U_holds
#print axioms H4.IntU.eq4_countU
#print axioms H4.IntU.eq4_modeU
#print axioms H4.IntU.eq4_varianceU
#print axioms H4.IntU.eq4U_holds
#print axioms H4.IntU.massU_holds
#print axioms H4.IntU.stabilityU_holds
#print axioms H4.IntU.eq5_modeU
#print axioms H4.IntU.eq5_scaleU
#print axioms H4.IntU.eq5U_holds
#print axioms H4.IntU.guard_countU
#print axioms H4.IntU.guardU_holds
#print axioms H4.IntU.cauchyU_holds
#print axioms H4.IntU.samplingU_holds
#print axioms H4.IntU.lawMassU_holds
#print axioms H4.IntU.lowU_of_eq9_blockDel
#print axioms H4.IntU.integers_uniform_of_open
#print axioms H4.IntU.highU_of_parts
#print axioms H4.IntU.hBasicsU_holds
#print axioms H4.IntU.hSchedU_holds
#print axioms H4.IntU.hRangeU_holds
#print axioms H4.IntU.hFinishU_holds
#print axioms H4.IntU.hRatioU_holds
#print axioms H4.IntU.hCauchyU_holds
#print axioms H4.IntU.hCancelPointU_holds
#print axioms H4.IntU.hGuardStageU_holds
#print axioms H4.IntU.hCancelU_holds
#print axioms H4.IntU.highU_holds
#print axioms H4.IntU.integers_uniform_of_eq9_blockDel
#print axioms H4.IntU.bKboundU_holds
#print axioms H4.IntU.bJYU_holds
#print axioms H4.IntU.bCoreU_of
#print axioms H4.IntU.blockDelU_of_core
#print axioms H4.IntU.bLYU_holds
#print axioms H4.IntU.bScalesU_holds
#print axioms H4.IntU.bBmemU_holds
#print axioms H4.IntU.bUniformU_holds
#print axioms H4.IntU.bGuardArcU_holds
#print axioms H4.IntU.bGuardU_holds
#print axioms H4.IntU.bDeleteU_holds
#print axioms H4.IntU.bStructU_holds
#print axioms H4.IntU.bBasicU_holds
#print axioms H4.IntU.bErrU_holds
#print axioms H4.IntU.bCardU_holds
#print axioms H4.IntU.bLowerU_holds
#print axioms H4.IntU.bSizesU_holds
#print axioms H4.IntU.bInputsU_holds
#print axioms H4.IntU.bCountU_holds
#print axioms H4.IntU.bStepDrawnU_holds
#print axioms H4.IntU.bStepDensityU_holds
#print axioms H4.IntU.bDensityU_holds
#print axioms H4.IntU.blockDelU_holds
#print axioms H4.IntU.integers_uniform_of_eq9
#print axioms H4.IntU.eq9_bnd_maxU
#print axioms H4.IntU.eq9U_of_bnds
#print axioms H4.IntU.eq9EasyU_of_base
#print axioms H4.IntU.eq9U_of_parts
#print axioms H4.IntU.integers_uniform_of_eq9_parts
