import Mathlib
import DigitSums.H4.PairLinear

/-!
# NR1Sched (thread nr1): `PLUniformSched` with the top coordinates free

Copy of `H4/PLUniformSched.lean` (names suffixed `F`) where the coordinates with index
`≥ i₀ = 2·4q₂(q₁+1)+3` (at least `D+1` of them) are the free uniform draw `TfreeJ = [0, J)`
for every shift `t`, and every statement exposes this (`∀ t i, i₀ ≤ i → T t i = TfreeJ b η`).
In the public schedule those indices repeat the restricted draws of the top endpoint `e`
(`apV` clamps to `e`), so only one coordinate there is free.

# PLUniformSched: the schedule chain of `PairLinear` with the savings chosen before `P`

Uniform-savings ports (thread plin, 20 Dec 2026) of `PL.schedule_explicit`, `PL.schedule_counts`,
`PL.retained_split`, `PL.retained_uniform`, `PL.retained_core`, `PL.cube_core_low`, `PL.cube_core`.
Each proof is the public proof with `∀ P (natDegree = 1, leadingCoeff > 0)` moved below the
saving `c` and the structural parameters (`q₂₁`, `K''`, `ns`); the constants (`Emax`, `C`) and the
thresholds `η₀` stay after `P`. Witnesses (traced): `q₂₁ = 10⁶` (then `max · 2000`), `K'' = 8q₂(q₁+1)+D+3`,
`c₁ = 1/q₂`, `ns = ⌈4(K''+2)/c₅⌉+1` with `c₅` from `Int.claim_terminal_cube` (P-free),
`c = min c₁ (3c₅/(4q₂))`, then `min · (1/(q₂ ns))`, then `min · (1/1000)`. `a = P.coeff 1` and
`P.coeff 0` enter only `η₀` (`100000(q₂+a+1)`, `|P.coeff 0|`) and constants (`Q₀`).
-/

open Finset Classical

namespace H4

namespace PL

/-- the free coordinate: uniform on `[0, J)`. -/
def TfreeJ (b η : ℕ) : Finset ℤ := (range (Jη b η)).image (fun m' : ℕ => ((1 * m' : ℕ) : ℤ))

theorem schedule_explicitUF (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₁ : ℕ, ∀ q₂, q₂₁ ≤ q₂ → ∃ K'' : ℕ, D < K'' + 1 ∧ ∃ i₀ : ℕ, i₀ + D + 1 ≤ K'' + 1 ∧ ∀ ns : ℕ, 1 ≤ ns → ∀ P : Polynomial ℤ, P.natDegree = 1 → 0 < P.leadingCoeff → ∃ Emax : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ η₀ : ℕ,
      ∀ η, η₀ ≤ η → ∀ X K : ℕ, Hr b η ^ 2 ≤ K → K ≤ X → K ≤ b ^ (q₁ * (η + 1)) →
        ∀ k₁ ∈ Ico K (2 * K), ∀ k₂ ∈ Ico K (2 * K),
        Good b (P.coeff 1).toNat η (η / q₂) K k₁ k₂ → ∀ x₀ : ℕ, X ≤ x₀ →
        ∃ E : Finset ℕ, ∃ w ∈ E, v0L η ∈ E ∧ (∀ v ∈ E, v0L η ≤ v ∧ v ≤ eH b K η) ∧
          E.sup id = eH b K η ∧ E.card ≤ Emax ∧ η / q₂ ≤ w - prevE E w ∧
          w - prevE E w ≤ 2 * (η / q₂) ∧ UR b η (η / q₂) w ∧ 3 ≤ b ^ (w - prevE E w) ∧
        ∃ σ : Bool × ℕ → Fin (K'' + 1),
        ∃ T : ℕ → Fin (K'' + 1) → Finset ℤ, ∃ π : ℕ → Fin (K'' + 1) → ℤ → ℝ,
          (∀ t i τ, 0 ≤ π t i τ) ∧ (∀ t i, ∑ τ ∈ T t i, π t i τ = 1) ∧
          (∀ t i, ∀ τ ∈ T t i, |τ| ≤ ((Jη b η : ℕ) : ℤ)) ∧
          (∀ t (i : Fin (K'' + 1)), i₀ ≤ (i : ℕ) → T t i = TfreeJ b η ∧ π t i = fun _ => ((Jη b η : ℕ) : ℝ)⁻¹) ∧
          (∀ t, ∀ τ ∈ T t 0, 0 ≤ τ ∧ τ < (ΔH b (P.coeff 1).toNat K η : ℤ)) ∧
          (∀ t, ∀ p ∈ delSet E w, p.2 = v0L η → ∀ τ ∈ T t (σ p), ((b ^ v0L η : ℕ) : ℤ) ∣ τ) ∧
          (∀ t, ∀ p ∈ delSet E w, p.2 ≠ v0L η → ∀ τ ∈ T t (σ p), ∃ D : ℤ,
              |D| < ((b ^ (prevE E p.2 - (η / q₂) / ns) : ℕ) : ℤ) ∧
              ((b ^ p.2 : ℕ) : ℤ) ∣ (((P.coeff 1).toNat * (if p.1 then k₁ else k₂) : ℕ) : ℤ) * τ - D) ∧
          (∀ t i, (T t i).Nonempty ∧ (∀ τ ∈ T t i, π t i τ = ((T t i).card : ℝ)⁻¹) ∧
            ((∀ c : ℝ, (((T t i).filter (fun τ : ℤ => Int.fract ((τ : ℝ) *
                ((((P.coeff 1).toNat * k₁ : ℕ) : ℝ) / (b : ℝ) ^ w) - c)
                  < 1 / ((b ^ (w - prevE E w) : ℕ) : ℝ))).card : ℝ)
              ≤ C * (b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) / ns) * ((T t i).card : ℝ)
                / ((b ^ (w - prevE E w) : ℕ) : ℝ)) ∨
            ∃ lab : Bool, ∃ v : ℕ, ∃ ε : ℝ,
              T t i = ((range (Jη b η)).filter (fun τ : ℕ => dist1 ((τ : ℝ) *
                ((((P.coeff 1).toNat * (if lab then k₁ else k₂) : ℕ) : ℝ) / (b : ℝ) ^ v)) ≤ ε)).image
                  (fun τ : ℕ => (τ : ℤ)) ∧
              VR b η K v ∧ 0 < ε ∧ ε ≤ 1 / 6 ∧
              1 / (6 * ε) ≤ ((((b ^ (η / q₂)) ^ 100 : ℕ)) : ℝ) ∧
              (lab = true → v ≠ w ∧ (w < v ∨ (b : ℝ) ^ (w - prevE E w) * (b : ℝ) ^ v ≤ (b : ℝ) ^ w)) ∧
              (lab = true → w < v →
                2 * (1 / (6 * ε)) * (b : ℝ) ^ w / (b : ℝ) ^ v ≤ (b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) / ns)) ∧
              8 * (Jη b η : ℝ) / ((((b ^ (η / q₂)) ^ 100 : ℕ) : ℝ) + 1)
                + (1 + Real.log ((((b ^ (η / q₂)) ^ 100 : ℕ)) : ℝ)) / Hr b η ^ (-(15 : ℝ) / 100)
                  ≤ ε * Jη b η ∧
              8 / Hr b η ^ (-(15 : ℝ) / 100) ≤ ε * Jη b η / ((b ^ (w - prevE E w) : ℕ) : ℝ))) := by
  refine ⟨1000000, fun q₂ hq₂ => ?_⟩
  refine ⟨2 * (4 * q₂ * (q₁ + 1)) + D + 3, by omega, 2 * (4 * q₂ * (q₁ + 1)) + 3, by omega,
    fun ns hns P hd hlead => ?_⟩
  have ha : 1 ≤ (P.coeff 1).toNat := by
    have hc : P.coeff 1 = P.leadingCoeff := by rw [Polynomial.leadingCoeff, hd]
    rw [hc]; omega
  set a := (P.coeff 1).toNat with ha_def
  refine ⟨4 * q₂ * (q₁ + 1) + 1, 3, by norm_num, 100000 * (q₂ + a + 1), ?_⟩
  intro η hη X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  set Em := 4 * q₂ * (q₁ + 1) with hEm
  set K'' := 2 * Em + D + 3 with hK''
  set lv := η / q₂ with hlv
  set v₀ := v0L η with hv₀
  set e := eH b K η with he
  set s := lv / ns with hs
  have hv₀d : v₀ = η / 100 + 1 := rfl
  have hq₂0 : 0 < q₂ := by omega
  have hη1 : 100000 * q₂ + 100000 * a + 100000 ≤ η := by
    have : 100000 * (q₂ + a + 1) = 100000 * q₂ + 100000 * a + 100000 := by ring
    omega
  have hqlv : q₂ * lv ≤ η := Nat.mul_div_le η q₂
  have hdm : q₂ * lv + η % q₂ = η := Nat.div_add_mod η q₂
  have hmod := Nat.mod_lt η hq₂0
  have hlv6 : 1000000 * lv ≤ η := by
    have : 1000000 * lv ≤ q₂ * lv := Nat.mul_le_mul_right _ hq₂
    omega
  have hlv5 : 5 ≤ lv := by
    rw [hlv, Nat.le_div_iff_mul_le hq₂0]; omega
  have hlv0 : 0 < lv := by omega
  -- the size of `K`
  have hK2 : b ^ (2 * η) ≤ K := by
    have h1 : ((b ^ (2 * η) : ℕ) : ℝ) ≤ (K : ℝ) := by
      refine le_trans (le_of_eq ?_) hK
      unfold Hr; push_cast; rw [← pow_mul, Nat.mul_comm]
    exact_mod_cast h1
  have hlogK : 2 * η ≤ Nat.log b K := Nat.le_log_of_pow_le (by omega) hK2
  have hlogK' : Nat.log b K ≤ q₁ * (η + 1) := by
    have := Nat.log_mono_right (b := b) hKq; rwa [Nat.log_pow (by omega)] at this
  have hK0 : 1 ≤ K := le_trans (Nat.one_le_pow _ _ (by omega)) hK2
  have hed : e = Nat.log b K + η / 100 := rfl
  have hle : v₀ + lv ≤ e := by rw [hed, hv₀d]; omega
  set m := (e - v₀) / lv with hm
  have hmEm : m ≤ Em := by
    rw [hm]; apply Nat.div_le_of_le_mul
    have h1 : η ≤ 2 * (q₂ * lv) := by
      have : q₂ ≤ q₂ * lv := Nat.le_mul_of_pos_right _ hlv0
      omega
    have h2 : e ≤ (q₁ + 1) * (2 * η) := by
      have : q₁ ≤ q₁ * η := Nat.le_mul_of_pos_right _ (by omega)
      have e2 : (q₁ + 1) * (2 * η) = 2 * (q₁ * η) + 2 * η := by ring
      have e3 : q₁ * (η + 1) = q₁ * η + q₁ := by ring
      omega
    calc e - v₀ ≤ e := Nat.sub_le _ _
      _ ≤ (q₁ + 1) * (2 * η) := h2
      _ ≤ (q₁ + 1) * (2 * (2 * (q₂ * lv))) := Nat.mul_le_mul_left _ (by omega)
      _ = lv * Em := by rw [hEm]; ring
  set E := apE v₀ e lv with hE
  -- the retained endpoint `w`: the least `v₀ + j ℓ` with `100 w ≥ 5 η`
  obtain ⟨A, hA⟩ : ∃ A, A = 5 * η - 100 * v₀ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 100 * lv := ⟨_, rfl⟩
  obtain ⟨jw, hjw⟩ : ∃ jw, jw = (A + B - 1) / B := ⟨_, rfl⟩
  obtain ⟨rr, hrr⟩ : ∃ rr, rr = (A + B - 1) % B := ⟨_, rfl⟩
  have hB0 : 0 < B := by omega
  have hjwd : B * jw + rr = A + B - 1 := by rw [hjw, hrr]; exact Nat.div_add_mod _ _
  have hjwr : rr < B := by rw [hrr]; exact Nat.mod_lt _ hB0
  have hA0 : 0 < A := by omega
  have hBj1 : A ≤ B * jw := by omega
  have hBj2 : B * jw < A + B := by omega
  have hBj : B * jw = 100 * (jw * lv) := by rw [hB]; ring
  have hjw1 : 1 ≤ jw := by
    rcases Nat.eq_zero_or_pos jw with h | h
    · rw [h, Nat.mul_zero] at hBj1; omega
    · exact h
  have hjwm : jw < m := by
    have : jw + 1 ≤ m := by
      rw [hm, Nat.le_div_iff_mul_le hlv0]
      have : (jw + 1) * lv = jw * lv + lv := by ring
      omega
    omega
  set w := apV v₀ e lv jw with hw
  have hwd : w = v₀ + jw * lv := apV_lt_m v₀ e lv jw hjwm
  have hwE : w ∈ E := (mem_apE v₀ e lv w).mpr ⟨jw, hjwm.le, rfl⟩
  have hpw : prevE E w = v₀ + (jw - 1) * lv := by
    rw [hw, hE, apE_prev v₀ e lv hlv0 jw hjw1 hjwm.le, apV_lt_m v₀ e lv _ (by omega)]
  have hgw : w - prevE E w = lv := by
    rw [hpw, hwd]
    have : (jw - 1) * lv + lv = jw * lv := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hjw1]
    omega
  have hw100 : 5 * η ≤ 100 * w ∧ 100 * w < 100 * lv + 5 * η := by
    rw [hwd]; omega
  have hUR : UR b η lv w := by
    constructor
    · refine se_Hr_le b η hb _ w ?_
      have : ((5 * η : ℕ) : ℝ) ≤ ((100 * w : ℕ) : ℝ) := by exact_mod_cast hw100.1
      push_cast at this; linarith
    · refine se_lt_Hr_mul b η hb _ w lv ?_
      have : ((100 * w : ℕ) : ℝ) < ((100 * lv + 5 * η : ℕ) : ℝ) := by exact_mod_cast hw100.2
      push_cast at this; linarith
  have hle_prev : ∀ u v, u ∈ E → u < v → u ≤ prevE E v := fun u v hu huv => by
    unfold prevE; exact le_sup (f := id) (mem_filter.mpr ⟨hu, huv⟩)
  -- numerics
  have hm5 : (η : ℝ) * ((5 : ℝ) / 1000) ≤ ((5 * η / 1000 + 1 : ℕ) : ℝ) := by
    have h1 : 5 * η < 1000 * (5 * η / 1000 + 1) := by omega
    have h2 : ((5 * η : ℕ) : ℝ) < ((1000 * (5 * η / 1000 + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2 ⊢; linarith
  have hm15 : (η : ℝ) * ((15 : ℝ) / 100) ≤ ((15 * η / 100 + 1 : ℕ) : ℝ) := by
    have h1 : 15 * η < 100 * (15 * η / 100 + 1) := by omega
    have h2 : ((15 * η : ℕ) : ℝ) < ((100 * (15 * η / 100 + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2 ⊢; linarith
  have hN : (b ^ lv) ^ 100 = b ^ (lv * 100) := by rw [← pow_mul]
  have h8L := se_8L b lv hb (by omega)
  have hJd : Jη b η = b ^ (18 * η / 100) := rfl
  have hNbz : Nb b lv = (((b ^ lv) ^ 100 : ℕ) : ℤ) := rfl
  have hρ1 : (1 : ℝ) ≤ (b : ℝ) ^ (((lv : ℕ) : ℝ) / ns) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ b)) (by positivity)
  have hL0 : 0 < b ^ lv := by positivity
  obtain ⟨_hT1a, _hT1b, hT2, _hT3, _hT4, hT5⟩ := hgood
  set ξ : ℝ := ((a * k₁ : ℕ) : ℝ) / (b : ℝ) ^ w with hξ
  have hT5' : ∀ m' : ℕ, 1 ≤ m' → m' ≤ (b ^ lv) ^ 100 →
      Hr b η ^ (-(5 : ℝ) / 1000) ≤ dist1 ((m' : ℝ) * (((1 : ℕ) : ℝ) * ξ)) := by
    intro m' h1 h2
    have := hT5 w hUR (m' : ℤ) (by exact_mod_cast (show m' ≠ 0 by omega))
      (by rw [hNbz, abs_of_nonneg (by positivity)]; exact_mod_cast h2)
    convert this using 2
    rw [hξ]; push_cast; ring
  -- the generic free count
  have hcount : ∀ (sc n : ℕ), 0 < sc → ∀ (δ : ℝ), 0 < δ →
      (∀ m' : ℕ, 1 ≤ m' → m' ≤ (b ^ lv) ^ 100 → δ ≤ dist1 ((m' : ℝ) * ((sc : ℝ) * ξ))) →
      ((((b ^ lv) ^ 100 : ℕ) : ℝ) / δ ≤ n / ((b ^ lv : ℕ) : ℝ)) →
      ∀ c : ℝ, ((((range n).image (fun m' : ℕ => ((sc * m' : ℕ) : ℤ))).filter
        (fun τ : ℤ => Int.fract ((τ : ℝ) * ξ - c) < 1 / ((b ^ lv : ℕ) : ℝ))).card : ℝ)
        ≤ 3 * (b : ℝ) ^ (((lv : ℕ) : ℝ) / ns)
          * (((range n).image (fun m' : ℕ => ((sc * m' : ℕ) : ℤ))).card : ℝ) / ((b ^ lv : ℕ) : ℝ) := by
    intro sc n hsc δ hδ htest hn c
    refine (se_free sc n ((b ^ lv) ^ 100) (b ^ lv) hL0 hsc ξ δ c hδ htest h8L hn).trans ?_
    have h0 : (0 : ℝ) ≤ 3 * (((range n).image (fun m' : ℕ => ((sc * m' : ℕ) : ℤ))).card : ℝ)
        / ((b ^ lv : ℕ) : ℝ) := by positivity
    calc 3 * (((range n).image (fun m' : ℕ => ((sc * m' : ℕ) : ℤ))).card : ℝ) / ((b ^ lv : ℕ) : ℝ)
        = 1 * (3 * (((range n).image (fun m' : ℕ => ((sc * m' : ℕ) : ℤ))).card : ℝ)
          / ((b ^ lv : ℕ) : ℝ)) := by ring
      _ ≤ (b : ℝ) ^ (((lv : ℕ) : ℝ) / ns) * (3 * (((range n).image
          (fun m' : ℕ => ((sc * m' : ℕ) : ℤ))).card : ℝ) / ((b ^ lv : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hρ1 h0
      _ = _ := by ring
  have hδ5 : (0 : ℝ) < Hr b η ^ (-(5 : ℝ) / 1000) := by have := Hr_pos b η hb; positivity
  have hδ15 : (0 : ℝ) < Hr b η ^ (-(15 : ℝ) / 100) := by have := Hr_pos b η hb; positivity
  have hneg5 : (-(5 : ℝ) / 1000) = -((5 : ℝ) / 1000) := by ring
  have hneg15 : (-(15 : ℝ) / 100) = -((15 : ℝ) / 100) := by ring
  -- the three free kinds of coordinates
  set Tint : Finset ℤ := (range (b ^ (η / 150))).image (fun m' : ℕ => ((1 * m' : ℕ) : ℤ)) with hTint
  set Tfree : Finset ℤ := (range (Jη b η)).image (fun m' : ℕ => ((1 * m' : ℕ) : ℤ)) with hTfree
  set Tbot : Finset ℤ := (range (b ^ (18 * η / 100 - v₀))).image
    (fun m' : ℕ => ((b ^ v₀ * m' : ℕ) : ℤ)) with hTbot
  have hcInt := hcount 1 (b ^ (η / 150)) one_pos _ hδ5 hT5' (by
    rw [hneg5, hN]
    exact se_hn b η hb _ _ hm5 (lv * 100) lv (η / 150) (by omega))
  have hcFree := hcount 1 (Jη b η) one_pos _ hδ5 hT5' (by
    rw [hneg5, hN, hJd]
    exact se_hn b η hb _ _ hm5 (lv * 100) lv (18 * η / 100) (by omega))
  have hV0R : V0R b η lv v₀ := by
    constructor
    · refine se_Hr_le b η hb _ v₀ ?_
      have : ((η : ℕ) : ℝ) ≤ ((100 * v₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : η ≤ 100 * v₀)
      push_cast at this; linarith
    · refine se_lt_Hr_mul b η hb _ v₀ lv ?_
      have : ((100 * v₀ : ℕ) : ℝ) < ((100 * lv + η : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 100 * v₀ < 100 * lv + η)
      push_cast at this; linarith
  have hcBot := hcount (b ^ v₀) (b ^ (18 * η / 100 - v₀)) (by positivity) _ hδ15 (by
    intro m' h1 h2
    have := hT2 w v₀ hUR hV0R (m' : ℤ) (by exact_mod_cast (show m' ≠ 0 by omega))
      (by rw [hNbz, abs_of_nonneg (by positivity)]; exact_mod_cast h2)
    convert this using 2
    rw [hξ]; push_cast; ring) (by
    rw [hneg15, hN]
    exact se_hn b η hb _ _ hm15 (lv * 100) lv (18 * η / 100 - v₀) (by omega))
  -- the interval coordinate fits in `[0, Δ)`
  have hΔ : b ^ (η / 150) ≤ ΔH b a K η := by
    unfold ΔH WH gH
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have h1 : 2 * a < b ^ (2 * a) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hb _)
    have h2 : K < b ^ (Nat.log b K + 1) := Nat.lt_pow_succ_log_self (by omega) K
    calc b ^ (η / 150) * (2 * a * K)
        ≤ b ^ (η / 150) * (b ^ (2 * a) * b ^ (Nat.log b K + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h1.le h2.le)
      _ = b ^ (η / 150 + 2 * a + (Nat.log b K + 1)) := by rw [pow_add, pow_add]; ring
      _ ≤ b ^ (eH b K η - η / 1000) := Nat.pow_le_pow_right (by omega) (by unfold eH; omega)
  have hΔJ : b ^ (η / 150) ≤ Jη b η := by rw [hJd]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hbotJ : ∀ m' : ℕ, m' < b ^ (18 * η / 100 - v₀) → b ^ v₀ * m' < Jη b η := by
    intro m' hm'
    rw [hJd, show 18 * η / 100 = v₀ + (18 * η / 100 - v₀) by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_left hm' (by positivity)
  -- the restricted coordinates
  set εf : ℕ → ℝ := fun v => ((b ^ (prevE E v - s) : ℕ) : ℝ) / (2 * ((b ^ v : ℕ) : ℝ)) with hεf
  set Tres : Bool → ℕ → Finset ℤ := fun lab v => ((range (Jη b η)).filter (fun τ : ℕ => dist1 ((τ : ℝ) *
      (((a * (if lab then k₁ else k₂) : ℕ) : ℝ) / (b : ℝ) ^ v)) ≤ εf v)).image
        (fun τ : ℕ => (τ : ℤ)) with hTres
  -- facts on a deleted endpoint `v ≠ v₀`
  have hres : ∀ v ∈ E, v ≠ v₀ → s ≤ prevE E v ∧ prevE E v + lv ≤ v ∧ v < prevE E v + 2 * lv ∧
      v₀ < v := by
    intro v hv hv0
    obtain ⟨j, hj, rfl⟩ := (mem_apE v₀ e lv v).mp hv
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · rw [h, apV_zero v₀ e lv hlv0 hle] at hv0; exact absurd rfl hv0
      · exact h
    rw [hE, apE_prev v₀ e lv hlv0 j hj1 hj]
    have hg := apV_gap v₀ e lv hlv0 j hj1 hj
    have hb1 := apV_bounds v₀ e lv hlv0 hle (j - 1) (by omega)
    have hsl : s ≤ lv := Nat.div_le_self _ _
    refine ⟨by omega, by omega, by omega, by omega⟩
  have hEb : ∀ v ∈ E, v₀ ≤ v ∧ v ≤ e := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := (mem_apE v₀ e lv v).mp hv
    exact apV_bounds v₀ e lv hlv0 hle j hj
  -- the coordinate assignment and the draw sets
  have hσlt : ∀ p : Bool × ℕ, min (1 + 2 * ((p.2 - v₀) / lv) + (if p.1 then 1 else 0)) K'' < K'' + 1 :=
    fun p => Nat.lt_succ_of_le (min_le_right _ _)
  set σ : Bool × ℕ → Fin (K'' + 1) := fun p =>
    ⟨min (1 + 2 * ((p.2 - v₀) / lv) + (if p.1 then 1 else 0)) K'', hσlt p⟩ with hσ
  set Tsel : Fin (K'' + 1) → Finset ℤ := fun i =>
    if (i : ℕ) = 0 then Tint else
      if ((i : ℕ) - 1) / 2 ≤ m ∧
          (decide (((i : ℕ) - 1) % 2 = 1), apV v₀ e lv (((i : ℕ) - 1) / 2)) ∈ delSet E w then
        (if apV v₀ e lv (((i : ℕ) - 1) / 2) = v₀ then Tbot
          else Tres (decide (((i : ℕ) - 1) % 2 = 1)) (apV v₀ e lv (((i : ℕ) - 1) / 2)))
      else Tfree with hTsel
  have hdec : ∀ p ∈ delSet E w, Tsel (σ p) = if p.2 = v₀ then Tbot else Tres p.1 p.2 := by
    intro p hp
    obtain ⟨lab, v⟩ := p
    have hvE : v ∈ E := ((mem_delSet E w _).mp hp).1
    obtain ⟨j, hj, hjv⟩ := (mem_apE v₀ e lv v).mp hvE
    have hidx : (v - v₀) / lv = j := by rw [← hjv]; exact apV_idx v₀ e lv hlv0 j hj
    have hσv : ((σ (lab, v) : Fin (K'' + 1)) : ℕ) = 1 + 2 * j + (if lab then 1 else 0) := by
      show min _ _ = _
      simp only [hidx]
      cases lab <;> simp <;> omega
    have h1 : (1 + 2 * j + (if lab then 1 else 0)) ≠ 0 := by cases lab <;> simp
    have h2 : decide ((1 + 2 * j + (if lab then 1 else 0) - 1) % 2 = 1) = lab := by
      cases lab <;> simp <;> omega
    have h3 : (1 + 2 * j + (if lab then 1 else 0) - 1) / 2 = j := by cases lab <;> simp <;> omega
    simp only [hTsel, hσv]
    rw [if_neg h1, h2, h3, hjv, if_pos ⟨hj, hp⟩]
  have hT0 : Tsel 0 = Tint := by simp [hTsel]
  have hcases : ∀ i, Tsel i = Tint ∨ Tsel i = Tfree ∨ Tsel i = Tbot ∨
      ∃ lab v, (lab, v) ∈ delSet E w ∧ v ≠ v₀ ∧ Tsel i = Tres lab v := by
    intro i
    simp only [hTsel]
    split_ifs with h0 hd hv
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr ⟨_, _, hd.2, hv, rfl⟩))
    · exact Or.inr (Or.inl rfl)
  have hfreeTop : ∀ i : Fin (K'' + 1), 2 * Em + 3 ≤ (i : ℕ) → Tsel i = Tfree := by
    intro i hi
    have hi0 : (i : ℕ) ≠ 0 := by omega
    have him : ¬ (((i : ℕ) - 1) / 2 ≤ m) := by omega
    simp only [hTsel, if_neg hi0, him, false_and, if_false]
  have hcardFree : Tfree.card = Jη b η := by
    rw [hTfree, Finset.card_image_of_injective _ (fun x y hxy => by simpa using hxy), card_range]
  have hVR : ∀ v ∈ E, VR b η K v := by
    intro v hv
    obtain ⟨h1, h2⟩ := hEb v hv
    constructor
    · refine se_Hr_le b η hb _ v ?_
      have : ((η : ℕ) : ℝ) ≤ ((100 * v : ℕ) : ℝ) := by exact_mod_cast (by omega : η ≤ 100 * v)
      push_cast at this; linarith
    · have hb0 : (0 : ℝ) ≤ b := by positivity
      have e1 : (b : ℝ) ^ v ≤ (b : ℝ) ^ (Nat.log b K) * (b : ℝ) ^ (η / 100) := by
        rw [← pow_add]; exact se_pow_le b hb (by omega)
      have e2 : (b : ℝ) ^ (Nat.log b K) ≤ K := by
        exact_mod_cast Nat.pow_log_le_self b (by omega : K ≠ 0)
      have e3 : (b : ℝ) ^ (η / 100) ≤ Hr b η ^ ((1 : ℝ) / 100) := by
        refine se_le_Hr b η hb _ _ ?_
        have := (Nat.cast_div_le (m := η) (n := 100) (α := ℝ))
        push_cast at this ⊢; linarith
      refine e1.trans ?_
      exact mul_le_mul e2 e3 (by positivity) (by positivity)
  have hJ0 : 0 < Jη b η := by rw [hJd]; positivity
  have hεf0 : ∀ v, 0 < εf v := fun v => by simp only [hεf]; positivity
  have hne : ∀ i, (Tsel i).Nonempty := by
    intro i
    rcases hcases i with h | h | h | ⟨lab, v, _, _, h⟩ <;> rw [h]
    · exact (nonempty_range_iff.mpr (by positivity)).image _
    · exact (nonempty_range_iff.mpr (by omega)).image _
    · exact (nonempty_range_iff.mpr (by positivity)).image _
    · refine ⟨0, mem_image.mpr ⟨0, mem_filter.mpr ⟨mem_range.mpr hJ0, ?_⟩, rfl⟩⟩
      simp only [Nat.cast_zero, zero_mul]
      unfold dist1; simp only [round_zero, Int.cast_zero, sub_zero, abs_zero]
      exact (hεf0 v).le
  have hbd : ∀ i, ∀ τ ∈ Tsel i, |τ| ≤ ((Jη b η : ℕ) : ℤ) := by
    intro i τ hτ
    rcases hcases i with h | h | h | ⟨lab, v, _, _, h⟩ <;> rw [h] at hτ <;>
      obtain ⟨m', hm', rfl⟩ := mem_image.mp hτ
    · rw [mem_range] at hm'
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : 1 * m' ≤ Jη b η)
    · rw [mem_range] at hm'
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : 1 * m' ≤ Jη b η)
    · rw [mem_range] at hm'
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast (hbotJ m' hm').le
    · rw [mem_filter, mem_range] at hm'
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast hm'.1.le
  have hpow : ∀ x : ℕ, (((b ^ x : ℕ) : ℝ)) = (b : ℝ) ^ x := fun x => by push_cast; rfl
  refine ⟨E, w, hwE, (mem_apE v₀ e lv v₀).mpr ⟨0, Nat.zero_le _, apV_zero v₀ e lv hlv0 hle⟩, hEb,
    apE_sup v₀ e lv hlv0 hle, (apE_card v₀ e lv).trans (by omega), by rw [hgw], by rw [hgw]; omega,
    hUR, ?_, σ, fun _ => Tsel, fun _ i _ => ((Tsel i).card : ℝ)⁻¹, fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgw]
    calc 3 ≤ 2 ^ 5 := by norm_num
      _ ≤ b ^ 5 := Nat.pow_le_pow_left hb 5
      _ ≤ b ^ lv := Nat.pow_le_pow_right (by omega) hlv5
  · intro t i
    have hc : (Tsel i).card ≠ 0 := (Finset.card_pos.mpr (hne i)).ne'
    simp only [sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hc)
  · intro t i τ hτ; exact hbd i τ hτ
  · intro t i hi
    refine ⟨hfreeTop i hi, ?_⟩
    funext τ
    show ((Tsel i).card : ℝ)⁻¹ = _
    rw [hfreeTop i hi, hcardFree]
  · intro t τ hτ
    simp only [hT0] at hτ
    obtain ⟨m', hm', rfl⟩ := mem_image.mp hτ
    rw [mem_range] at hm'
    refine ⟨by positivity, ?_⟩
    exact_mod_cast (by omega : 1 * m' < ΔH b a K η)
  · intro t p hp hpv τ hτ
    simp only [hdec p hp, if_pos hpv] at hτ
    obtain ⟨m', _, rfl⟩ := mem_image.mp hτ
    exact ⟨(m' : ℤ), by push_cast; ring⟩
  · intro t p hp hpv τ hτ
    simp only [hdec p hp, if_neg hpv] at hτ
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hτ
    rw [mem_filter] at hn
    have hpE : p.2 ∈ E := ((mem_delSet E w p).mp hp).1
    obtain ⟨hsP, hg1, hg2, _⟩ := hres p.2 hpE hpv
    have hnum := se_restr_num b hb η lv (prevE E p.2) p.2 s (Nat.div_le_self _ _) hg1 hg2
      (by omega) (by omega)
    refine dist1_restr (a * (if p.1 then k₁ else k₂)) (b ^ p.2) (by positivity) (n : ℤ) (εf p.2)
      (b ^ (prevE E p.2 - s)) ?_ hnum.2.2.2.1
    have := hn.2
    convert this using 2
    push_cast; ring
  · intro t i
    refine ⟨hne i, fun τ _ => rfl, ?_⟩
    simp only [hgw]
    rcases hcases i with h | h | h | ⟨lab, v, hd, hv, h⟩ <;> simp only [h]
    · exact Or.inl hcInt
    · exact Or.inl hcFree
    · exact Or.inl hcBot
    · right
      have hvE : v ∈ E := ((mem_delSet E w _).mp hd).1
      obtain ⟨hsP, hg1, hg2, _⟩ := hres v hvE hv
      have hnum := se_restr_num b hb η lv (prevE E v) v s (Nat.div_le_self _ _) hg1 hg2
        (by omega) (by omega)
      refine ⟨lab, v, εf v, rfl, hVR v hvE, hnum.1, hnum.2.1, hnum.2.2.1, ?_, ?_,
        hnum.2.2.2.2.1, hnum.2.2.2.2.2⟩
      · intro hl
        have hne' : (lab, v) ≠ (true, w) := ((mem_delSet E w _).mp hd).2
        have hvw : v ≠ w := by intro h'; apply hne'; rw [hl, h']
        refine ⟨hvw, ?_⟩
        rcases Nat.lt_or_ge w v with h' | h'
        · exact Or.inl h'
        · right
          have hvw' : v < w := lt_of_le_of_ne h' hvw
          have := hle_prev v w hvE hvw'
          rw [← pow_add]; exact se_pow_le b hb (by omega)
      · intro _ hwv
        exact se_restr_lab b hb (prevE E v) v s w lv ns hsP (hle_prev w v hwE hwv) rfl

theorem schedule_countsUF (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₁ : ℕ, ∀ q₂, q₂₁ ≤ q₂ → ∃ K'' : ℕ, D < K'' + 1 ∧ ∃ i₀ : ℕ, i₀ + D + 1 ≤ K'' + 1 ∧ ∀ ns : ℕ, 1 ≤ ns → ∀ P : Polynomial ℤ, P.natDegree = 1 → 0 < P.leadingCoeff → ∃ Emax : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ η₀ : ℕ,
      ∀ η, η₀ ≤ η → ∀ X K : ℕ, Hr b η ^ 2 ≤ K → K ≤ X → K ≤ b ^ (q₁ * (η + 1)) →
        ∀ k₁ ∈ Ico K (2 * K), ∀ k₂ ∈ Ico K (2 * K),
        Good b (P.coeff 1).toNat η (η / q₂) K k₁ k₂ → ∀ x₀ : ℕ, X ≤ x₀ →
        ∃ E : Finset ℕ, ∃ w ∈ E, v0L η ∈ E ∧ (∀ v ∈ E, v0L η ≤ v ∧ v ≤ eH b K η) ∧
          E.sup id = eH b K η ∧ E.card ≤ Emax ∧ η / q₂ ≤ w - prevE E w ∧
          w - prevE E w ≤ 2 * (η / q₂) ∧ UR b η (η / q₂) w ∧
        ∃ σ : Bool × ℕ → Fin (K'' + 1),
        ∃ T : ℕ → Fin (K'' + 1) → Finset ℤ, ∃ π : ℕ → Fin (K'' + 1) → ℤ → ℝ,
          (∀ t i τ, 0 ≤ π t i τ) ∧ (∀ t i, ∑ τ ∈ T t i, π t i τ = 1) ∧
          (∀ t i, ∀ τ ∈ T t i, |τ| ≤ ((Jη b η : ℕ) : ℤ)) ∧
          (∀ t (i : Fin (K'' + 1)), i₀ ≤ (i : ℕ) → T t i = TfreeJ b η ∧ π t i = fun _ => ((Jη b η : ℕ) : ℝ)⁻¹) ∧
          (∀ t, ∀ τ ∈ T t 0, 0 ≤ τ ∧ τ < (ΔH b (P.coeff 1).toNat K η : ℤ)) ∧
          (∀ t, ∀ p ∈ delSet E w, p.2 = v0L η → ∀ τ ∈ T t (σ p), ((b ^ v0L η : ℕ) : ℤ) ∣ τ) ∧
          (∀ t, ∀ p ∈ delSet E w, p.2 ≠ v0L η → ∀ τ ∈ T t (σ p), ∃ D : ℤ,
              |D| < ((b ^ (prevE E p.2 - (η / q₂) / ns) : ℕ) : ℤ) ∧
              ((b ^ p.2 : ℕ) : ℤ) ∣ (((P.coeff 1).toNat * (if p.1 then k₁ else k₂) : ℕ) : ℤ) * τ - D) ∧
          (∀ t i, (T t i).Nonempty ∧ (∀ τ ∈ T t i, π t i τ = ((T t i).card : ℝ)⁻¹) ∧
            ∀ c : ℝ, (((T t i).filter (fun τ : ℤ => Int.fract ((τ : ℝ) *
                ((((P.coeff 1).toNat * k₁ : ℕ) : ℝ) / (b : ℝ) ^ w) - c)
                  < 1 / ((b ^ (w - prevE E w) : ℕ) : ℝ))).card : ℝ)
              ≤ C * (b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) / ns) * ((T t i).card : ℝ)
                / ((b ^ (w - prevE E w) : ℕ) : ℝ)) := by
  obtain ⟨q₂₁, hX⟩ := schedule_explicitUF b hb γ hγ D q₁ hq₁
  refine ⟨q₂₁, fun q₂ hq₂ => ?_⟩
  obtain ⟨K'', hK'', i₀, hi₀, hXn⟩ := hX q₂ hq₂
  refine ⟨K'', hK'', i₀, hi₀, fun ns hns P hd hlead => ?_⟩
  obtain ⟨Emax, C, hC, η₀, hXη⟩ := hXn ns hns P hd hlead
  refine ⟨Emax, max C 866, le_trans hC (le_max_left _ _), η₀, ?_⟩
  intro η hη X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  obtain ⟨E, w, hw, hv0E, hEv, hEsup, hEcard, hLx, hLx2, hUR, hL3, σ, T, π, h0, h1, hT, hfreeT, hT0, hbot,
    hres, hcert⟩ := hXη η hη X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  refine ⟨E, w, hw, hv0E, hEv, hEsup, hEcard, hLx, hLx2, hUR, σ, T, π, h0, h1, hT, hfreeT, hT0, hbot,
    hres, ?_⟩
  intro t i
  obtain ⟨hne, hπ, hcase⟩ := hcert t i
  refine ⟨hne, hπ, fun c => ?_⟩
  set Lx := w - prevE E w with hLxdef
  set L' : ℝ := ((b ^ Lx : ℕ) : ℝ) with hL'
  have hL'0 : 0 < L' := by rw [hL']; exact_mod_cast (show 0 < b ^ Lx by positivity)
  set ρ : ℝ := (b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) / ns) with hρ
  have hρ1 : 1 ≤ ρ := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ b)) (by positivity)
  have hn0 : (0 : ℝ) ≤ ((T t i).card : ℝ) := by positivity
  rcases hcase with hfree | ⟨lab, v, ε, hTeq, hVR, hε0, hε6, hεN, hlab, hlabX, hnum, hasy⟩
  · refine (hfree c).trans ?_
    have : C ≤ max C 866 := le_max_left _ _
    have h2 : 0 ≤ ρ * ((T t i).card : ℝ) / L' := by positivity
    calc C * ρ * ((T t i).card : ℝ) / L' = C * (ρ * ((T t i).card : ℝ) / L') := by ring
      _ ≤ max C 866 * (ρ * ((T t i).card : ℝ) / L') := mul_le_mul_of_nonneg_right this h2
      _ = _ := by ring
  · set lv := η / q₂ with hlv
    set Nb' : ℕ := (b ^ lv) ^ 100 with hNb'
    set δ : ℝ := Hr b η ^ (-(15 : ℝ) / 100) with hδ
    have hδ0 : 0 < δ := by have := Hr_pos b η hb; rw [hδ]; positivity
    set kl : ℕ := if lab then k₁ else k₂ with hkl
    set ξ₁ : ℝ := (((P.coeff 1).toNat * kl : ℕ) : ℝ) / (b : ℝ) ^ v with hξ₁
    set ξ₂ : ℝ := (((P.coeff 1).toNat * k₁ : ℕ) : ℝ) / (b : ℝ) ^ w with hξ₂
    have hLN : (b : ℝ) ^ Lx ≤ 3 * (Nb' : ℝ) := by
      have n1 : b ^ Lx ≤ Nb' := by
        rw [hNb', ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have : (b : ℝ) ^ Lx ≤ (Nb' : ℝ) := by exact_mod_cast n1
      have : (0 : ℝ) ≤ Nb' := by positivity
      linarith
    obtain ⟨Ex, hExc, htestE⟩ := restricted_tests b (P.coeff 1).toNat η lv K k₁ k₂ w v Lx hb hgood
      hUR hVR hLN lab ε hε0 hεN hlab
    have htest1 : ∀ h : ℕ, 1 ≤ h → h ≤ Nb' → δ ≤ dist1 ((h : ℝ) * ξ₁) := by
      intro h hh1 hhN
      have hT1 : T1 b (P.coeff 1).toNat η lv K kl := by
        obtain ⟨t1, t2, _⟩ := hgood
        rw [hkl]; split_ifs
        · exact t1
        · exact t2
      have := hT1 v hVR (h : ℤ) (by exact_mod_cast (show h ≠ 0 by omega))
        (by rw [Nb]; push_cast; rw [abs_of_nonneg (by positivity)]; exact_mod_cast hhN)
      rw [hδ]; convert this using 2
      rw [hξ₁]; push_cast; ring
    have hlow := restricted_lower (Jη b η) Nb' ξ₁ ε δ hε0.le (by linarith) hδ0 htest1 hnum
    have hL3' : 3 ≤ b ^ Lx := hL3
    have hasy' : 8 / δ ≤ 1 * (ε * (Jη b η : ℝ)) / ((b ^ Lx : ℕ) : ℝ) := by
      rw [one_mul]; exact hasy
    have htestE' : ∀ h₁ h₂ : ℤ, |h₁| ≤ (⌊1 / (6 * ε)⌋₊ : ℤ) →
        |h₂| ≤ (⌊1 / (3 * (1 / ((b ^ Lx : ℕ) : ℝ)))⌋₊ : ℤ) → (h₁, h₂) ≠ (0, 0) → (h₁, h₂) ∉ Ex →
        δ ≤ dist1 (h₁ * ξ₁ + h₂ * ξ₂) := by
      intro h₁ h₂ a1 a2 a3 a4
      have := htestE h₁ h₂ a1 a2 a3 a4
      rw [hδ, hξ₁, hξ₂, hkl]; exact this
    have hrc := restricted_arc_count (Jη b η) (b ^ Lx) ξ₁ ξ₂ c ε δ 1 hε0 hε6 hL3' hδ0 Ex htestE'
      hlow hasy' (by norm_num)
    have hinj : Function.Injective (fun τ : ℕ => (τ : ℤ)) := Nat.cast_injective
    have hcardT : ((T t i).card : ℝ)
        = (((range (Jη b η)).filter (fun τ : ℕ => dist1 ((τ : ℝ) * ξ₁) ≤ ε)).card : ℝ) := by
      rw [hTeq, Finset.card_image_of_injective _ hinj]
    have hcntT : (((T t i).filter (fun τ : ℤ => Int.fract ((τ : ℝ) * ξ₂ - c) < 1 / L')).card : ℝ)
        = (((range (Jη b η)).filter (fun τ : ℕ => dist1 ((τ : ℝ) * ξ₁) ≤ ε ∧
            Int.fract ((τ : ℝ) * ξ₂ - c) < 1 / L')).card : ℝ) := by
      rw [hTeq, Finset.filter_image, Finset.card_image_of_injective _ hinj, Finset.filter_filter]
      simp only [Int.cast_natCast]
    rw [hcntT]
    refine hrc.trans ?_
    rw [← hcardT]
    have hEx : (Ex.card : ℝ) ≤ ρ + 1 := by
      refine hExc.trans ?_
      split_ifs with hc
      · have := hlabX hc.1 hc.2; linarith
      · linarith
    have hX : 288 * (1 + (Ex.card : ℝ)) + 1 ≤ max C 866 * ρ := by
      have : (866 : ℝ) ≤ max C 866 := le_max_right _ _
      nlinarith
    have h2 : 0 ≤ ((T t i).card : ℝ) / L' := by positivity
    calc (288 * (1 + (Ex.card : ℝ)) + 1) / ((b ^ Lx : ℕ) : ℝ) * ((T t i).card : ℝ)
        = (288 * (1 + (Ex.card : ℝ)) + 1) * (((T t i).card : ℝ) / L') := by ring
      _ ≤ (max C 866 * ρ) * (((T t i).card : ℝ) / L') := mul_le_mul_of_nonneg_right hX h2
      _ = _ := by ring

theorem retained_splitUF (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₁ : ℕ, ∀ q₂, q₂₁ ≤ q₂ → ∃ K'' : ℕ, D < K'' + 1 ∧ ∃ i₀ : ℕ, i₀ + D + 1 ≤ K'' + 1 ∧ ∀ ns : ℕ, 1 ≤ ns → ∀ P : Polynomial ℤ, P.natDegree = 1 → 0 < P.leadingCoeff → ∃ Emax : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ η₀ : ℕ,
      ∀ η, η₀ ≤ η → ∀ X K : ℕ, Hr b η ^ 2 ≤ K → K ≤ X → K ≤ b ^ (q₁ * (η + 1)) →
        ∀ k₁ ∈ Ico K (2 * K), ∀ k₂ ∈ Ico K (2 * K),
        Good b (P.coeff 1).toNat η (η / q₂) K k₁ k₂ → ∀ x₀ : ℕ, X ≤ x₀ →
        ∃ E : Finset ℕ, ∃ w ∈ E, v0L η ∈ E ∧ (∀ v ∈ E, v0L η ≤ v ∧ v ≤ eH b K η) ∧
          E.sup id = eH b K η ∧ E.card ≤ Emax ∧ η / q₂ ≤ w - prevE E w ∧
          w - prevE E w ≤ 2 * (η / q₂) ∧ UR b η (η / q₂) w ∧
        ∃ σ : Bool × ℕ → Fin (K'' + 1),
        ∃ T : ℕ → Fin (K'' + 1) → Finset ℤ, ∃ π : ℕ → Fin (K'' + 1) → ℤ → ℝ,
          (∀ t i τ, 0 ≤ π t i τ) ∧ (∀ t i, ∑ τ ∈ T t i, π t i τ = 1) ∧
          (∀ t i, ∀ τ ∈ T t i, |τ| ≤ ((Jη b η : ℕ) : ℤ)) ∧
          (∀ t (i : Fin (K'' + 1)), i₀ ≤ (i : ℕ) → T t i = TfreeJ b η ∧ π t i = fun _ => ((Jη b η : ℕ) : ℝ)⁻¹) ∧
          (∀ t, ∀ τ ∈ T t 0, 0 ≤ τ ∧ τ < (ΔH b (P.coeff 1).toNat K η : ℤ)) ∧
          (∀ t, ∀ p ∈ delSet E w, p.2 = v0L η → ∀ τ ∈ T t (σ p), ((b ^ v0L η : ℕ) : ℤ) ∣ τ) ∧
          (∀ t, ∀ p ∈ delSet E w, p.2 ≠ v0L η → ∀ τ ∈ T t (σ p), ∃ D : ℤ,
              |D| < ((b ^ (prevE E p.2 - (η / q₂) / ns) : ℕ) : ℤ) ∧
              ((b ^ p.2 : ℕ) : ℤ) ∣ (((P.coeff 1).toNat * (if p.1 then k₁ else k₂) : ℕ) : ℤ) * τ - D) ∧
          (∀ t i (m : ZMod (b ^ (w - prevE E w))), ∑ τ ∈ T t i, ∑ τ' ∈ T t i,
            π t i τ * π t i τ' *
              (if ((⌊(b : ℝ) ^ (w - prevE E w) * ((((P.coeff 1).toNat * k₁ : ℕ) : ℝ)
                * (((τ - τ' : ℤ)) : ℝ) / (b : ℝ) ^ w)⌋ : ℤ) : ZMod (b ^ (w - prevE E w))) = m
                then (1 : ℝ) else 0)
              ≤ C * (b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) / ns) * ((b ^ (w - prevE E w) : ℕ) : ℝ)⁻¹) := by
  obtain ⟨q₂₁, hS⟩ := schedule_countsUF b hb γ hγ D q₁ hq₁
  refine ⟨q₂₁, fun q₂ hq₂ => ?_⟩
  obtain ⟨K'', hK'', i₀, hi₀, hSn⟩ := hS q₂ hq₂
  refine ⟨K'', hK'', i₀, hi₀, fun ns hns P hd hlead => ?_⟩
  obtain ⟨Emax, C, hC, η₀, hSη⟩ := hSn ns hns P hd hlead
  refine ⟨Emax, C, hC, η₀, ?_⟩
  intro η hη X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  obtain ⟨E, w, hw, hv0E, hEv, hEsup, hEcard, hLx, hLx2, hUR, σ, T, π, h0, h1, hT, hfreeT, hT0, hbot,
    hres, hcnt⟩ := hSη η hη X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  refine ⟨E, w, hw, hv0E, hEv, hEsup, hEcard, hLx, hLx2, hUR, σ, T, π, h0, h1, hT, hfreeT, hT0, hbot,
    hres, ?_⟩
  intro t i m
  obtain ⟨hne, hπ, hc⟩ := hcnt t i
  have hL : 0 < b ^ (w - prevE E w) := by positivity
  have hconv : ∀ τ τ' : ℤ, (b : ℝ) ^ (w - prevE E w) * ((((P.coeff 1).toNat * k₁ : ℕ) : ℝ)
      * (((τ - τ' : ℤ)) : ℝ) / (b : ℝ) ^ w) = ((b ^ (w - prevE E w) : ℕ) : ℝ) *
        ((((τ - τ' : ℤ)) : ℝ) * ((((P.coeff 1).toNat * k₁ : ℕ) : ℝ) / (b : ℝ) ^ w)) := by
    intro τ τ'; push_cast; ring
  simp only [hconv]
  have hpd := pair_density (b ^ (w - prevE E w)) hL (T t i) hne (π t i) hπ
    ((((P.coeff 1).toNat * k₁ : ℕ) : ℝ) / (b : ℝ) ^ w) _ hc m
  refine hpd.trans (le_of_eq ?_)
  have hn : (0 : ℝ) < (T t i).card := by exact_mod_cast hne.card_pos
  field_simp

set_option maxHeartbeats 4000000 in
theorem retained_uniformUF (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₁ : ℕ, ∀ q₂, q₂₁ ≤ q₂ → ∃ K'' : ℕ, D < K'' + 1 ∧ ∃ i₀ : ℕ, i₀ + D + 1 ≤ K'' + 1 ∧ ∀ ns : ℕ, 1 ≤ ns → ∃ c : ℝ, 0 < c ∧
      ∀ P : Polynomial ℤ, P.natDegree = 1 → 0 < P.leadingCoeff → ∃ Emax : ℕ, ∃ C : ℝ, ∃ η₀ : ℕ,
      ∀ η, η₀ ≤ η → ∀ X K : ℕ, Hr b η ^ 2 ≤ K → K ≤ X → K ≤ b ^ (q₁ * (η + 1)) →
        ∀ k₁ ∈ Ico K (2 * K), ∀ k₂ ∈ Ico K (2 * K),
        Good b (P.coeff 1).toNat η (η / q₂) K k₁ k₂ → ∀ x₀ : ℕ, X ≤ x₀ →
        ∃ E : Finset ℕ, ∃ w ∈ E, v0L η ∈ E ∧ (∀ v ∈ E, v0L η ≤ v ∧ v ≤ eH b K η) ∧
          E.sup id = eH b K η ∧ E.card ≤ Emax ∧ η / q₂ ≤ w - prevE E w ∧
        ∃ σ : Bool × ℕ → Fin (K'' + 1),
        ∃ T : ℕ → Fin (K'' + 1) → Finset ℤ, ∃ π : ℕ → Fin (K'' + 1) → ℤ → ℝ,
          (∀ t i τ, 0 ≤ π t i τ) ∧ (∀ t i, ∑ τ ∈ T t i, π t i τ = 1) ∧
          (∀ t i, ∀ τ ∈ T t i, |τ| ≤ ((Jη b η : ℕ) : ℤ)) ∧
          (∀ t (i : Fin (K'' + 1)), i₀ ≤ (i : ℕ) → T t i = TfreeJ b η ∧ π t i = fun _ => ((Jη b η : ℕ) : ℝ)⁻¹) ∧
          (∀ t, ∀ τ ∈ T t 0, 0 ≤ τ ∧ τ < (ΔH b (P.coeff 1).toNat K η : ℤ)) ∧
          (∀ t, ∀ p ∈ delSet E w, p.2 = v0L η → ∀ τ ∈ T t (σ p), ((b ^ v0L η : ℕ) : ℤ) ∣ τ) ∧
          (∀ t, ∀ p ∈ delSet E w, p.2 ≠ v0L η → ∀ τ ∈ T t (σ p), ∃ D : ℤ,
              |D| < ((b ^ (prevE E p.2 - (η / q₂) / ns) : ℕ) : ℤ) ∧
              ((b ^ p.2 : ℕ) : ℤ) ∣ (((P.coeff 1).toNat * (if p.1 then k₁ else k₂) : ℕ) : ℤ) * τ - D) ∧
          ∑ t ∈ range (Jη b η), Int.claim_block_deletion_E (T t) (π t)
              (fun h => ‖avg (b ^ η - t) (Int.claim_block_deletion_cube (K'' + 1) h
                (phiB b P γ x₀ t E true k₁ w))‖)
            ≤ C * (Jη b η : ℝ) * ((b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) * ((K'' : ℝ) + 2) / ns)
                * ∑ κ : (Fin (K'' + 2) → Bool) → Fin (K'' + 2 + 1),
                    Int.cubeCarry b hb γ (w - prevE E w) (K'' + 2) (fun ω => (κ ω : ℕ))
                + ((b ^ η : ℕ) : ℝ) ^ (-c)) := by
  obtain ⟨q₂₁, hS⟩ := retained_splitUF b hb γ hγ D q₁ hq₁
  refine ⟨max q₂₁ 2000, fun q₂ hq₂ => ?_⟩
  have hq₂2000 : 2000 ≤ q₂ := le_trans (le_max_right _ _) hq₂
  obtain ⟨K'', hK'', i₀, hi₀, hSn⟩ := hS q₂ (le_trans (le_max_left _ _) hq₂)
  obtain ⟨C₀, hC₀0, hAP⟩ := ap_uniform b hb γ (K'' + 2)
  refine ⟨K'', hK'', i₀, hi₀, fun ns hns => ?_⟩
  set c₁ : ℝ := 1 / ((q₂ : ℝ) * ((1 : ℕ) : ℝ)) with hc₁
  have hq₂r : (0 : ℝ) < q₂ := by exact_mod_cast (by omega : 0 < q₂)
  have hc₁0 : 0 < c₁ := by rw [hc₁]; push_cast; positivity
  refine ⟨c₁, hc₁0, fun P hd hlead => ?_⟩
  obtain ⟨Emax, Cr, hCr, η₀, hSη⟩ := hSn ns hns P hd hlead
  set Cm : ℝ := max Cr 10 with hCm
  set C : ℝ := Cm ^ (K'' + 2) with hCdef
  set C₁ : ℝ := (8 * ((K'' : ℝ) + 1) + 4 * C₀) * b with hC₁
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  refine ⟨Emax, |C| + C₁, max (max η₀ 100) (1 + (P.coeff 0).natAbs), ?_⟩
  intro η hη X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  obtain ⟨E, w, hw, hv0E, hEv, hEsup, hEcard, hLx, hLx2, hUR, σ, T, π, h0, h1, hT, hfreeT, hT0, hbot,
    hres, hDi⟩ := hSη η (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hη) X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  have hη100 : 100 ≤ η := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hη
  refine ⟨E, w, hw, hv0E, hEv, hEsup, hEcard, hLx, σ, T, π, h0, h1, hT, hfreeT, hT0, hbot, hres, ?_⟩
  haveI : NeZero (b ^ (w - prevE E w)) := ⟨pow_ne_zero _ (by omega)⟩
  set a := (P.coeff 1).toNat with ha_def
  have hlc : P.leadingCoeff = P.coeff 1 := by rw [Polynomial.leadingCoeff, hd]
  set H := b ^ η with hH
  set J := Jη b η with hJ
  have hb1 : 1 < b := by omega
  have h2JH : 2 * J ≤ H := by
    have hm : 18 * η / 100 + 1 ≤ η := by
      have : 1 + (P.coeff 0).natAbs ≤ η := le_trans (le_max_right _ _) hη
      omega
    calc 2 * J ≤ b * J := Nat.mul_le_mul_right _ hb
      _ = b ^ (18 * η / 100 + 1) := by rw [hJ, Jη, pow_succ, mul_comm]
      _ ≤ H := Nat.pow_le_pow_right (by omega) hm
  have hH1 : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  have hKH : H ≤ K := by
    have h1' := Hr_one_le b η hb
    have : Hr b η ≤ K := by nlinarith
    have : ((b ^ η : ℕ) : ℝ) ≤ K := by rw [Hr] at this; push_cast; exact this
    exact_mod_cast this
  have hc0 : (P.coeff 0).natAbs < H := by
    have := Nat.lt_pow_self (n := η) hb1
    have : 1 + (P.coeff 0).natAbs ≤ η := le_trans (le_max_right _ _) hη
    omega
  have hpos₁ : ∀ y, 0 ≤ P.eval ((k₁ * (x₀ + y) : ℕ) : ℤ) := by
    intro y
    rw [lin_eval P hd]
    have hc1 : 1 ≤ P.coeff 1 := by have := hlead; rw [hlc] at this; omega
    have hk1 : 1 ≤ k₁ := by rw [mem_Ico] at hk₁; have : 1 ≤ K := le_trans hH1 hKH; omega
    have hn : x₀ ≤ k₁ * (x₀ + y) := by nlinarith
    have : ((x₀ : ℕ) : ℤ) ≤ ((k₁ * (x₀ + y) : ℕ) : ℤ) := by exact_mod_cast hn
    have hx : (H : ℤ) ≤ x₀ := by exact_mod_cast (le_trans hKH (le_trans hKX hx₀))
    have : -((P.coeff 0).natAbs : ℤ) ≤ P.coeff 0 := by omega
    have : ((P.coeff 0).natAbs : ℤ) < H := by exact_mod_cast hc0
    nlinarith
  have hpw : prevE E w ≤ w := by
    unfold prevE
    exact Finset.sup_le (fun v hv => (mem_filter.mp hv).2.le)
  -- the test `T5` at `U = b^w`
  have htest : ∀ m : ℕ, 1 ≤ m → m ≤ (b ^ (η / q₂)) ^ 100 →
      Hr b η ^ (-(5 : ℝ) / 1000) ≤ dist1 ((m : ℝ) * (((a * k₁ : ℕ) : ℝ) / (b : ℝ) ^ w)) := by
    intro m hm1 hmN
    have hT5 := hgood.2.2.2.2.2
    have := hT5 w hUR (m : ℤ) (by exact_mod_cast (show m ≠ 0 by omega))
      (by rw [Nb]; push_cast; rw [abs_of_nonneg (by positivity)]; exact_mod_cast hmN)
    convert this using 2
    push_cast; ring
  have hζb := zeta_bound b η q₂ 1 hb (by omega) le_rfl
  rw [Nat.mul_one] at hζb
  set Hh : ℝ := ((b ^ η : ℕ) : ℝ) with hHh
  -- per shift and draw pair
  have hU1 : ∀ t ∈ range J, ∀ τ ∈ Fintype.piFinset (T t), ∀ τ' ∈ Fintype.piFinset (T t),
      ‖avg (H - t) (Int.claim_block_deletion_cube (K'' + 1) (τ - τ')
          (phiB b P γ x₀ t E true k₁ w))‖
        ≤ ‖Int.claim_block_deletion_Phi b γ (w - prevE E w) (K'' + 2)
            (alphaR b (P.coeff 1).toNat k₁ w t K'' (τ - τ'))‖ + C₁ * Hh ^ (-c₁) := by
    intro t ht τ hτ τ' hτ'
    rw [mem_range] at ht
    obtain ⟨hY, hYH⟩ := shift_len H J t h2JH ht
    have hY1 : ((b ^ η : ℕ) : ℝ) ≤ 2 * ((H - t : ℕ) : ℝ) := by
      have h' : ((H : ℕ) : ℝ) ≤ ((2 * (H - t) : ℕ) : ℝ) := Nat.cast_le.mpr hYH
      rw [Nat.cast_mul, Nat.cast_ofNat] at h'
      exact h'
    rw [Fintype.mem_piFinset] at hτ hτ'
    have hh : ∀ i, |(τ - τ') i| ≤ 2 * (J : ℤ) := by
      intro i
      rw [Pi.sub_apply]
      have a1 := hT t i (τ i) (hτ i)
      have a2 := hT t i (τ' i) (hτ' i)
      have := abs_sub (τ i) (τ' i)
      linarith
    have hM : ∀ S : Fin (K'' + 1) → Bool,
        |∑ i, (if S i then (τ - τ') i else 0)| ≤ ((2 * (K'' + 1) * J : ℕ) : ℤ) := by
      intro S
      have := abs_vertex_le (K'' + 1) (τ - τ') J hh S
      push_cast at this ⊢; linarith
    have hub := u1_bound b hb P hd hlead γ x₀ t E k₁ w K'' hpw hpos₁ (τ - τ') (H - t)
      (2 * (K'' + 1) * J) hY hM C₀ hAP ((b ^ (η / q₂)) ^ 100) (Hr b η ^ (-(5 : ℝ) / 1000))
      (by have := Hr_pos b η hb; positivity) htest
    have herr := u1_err b η q₂ K'' J (w - prevE E w) hb hq₂2000 hJ hLx hLx2 (H - t) hY1 C₀ hC₀0
    refine hub.trans (add_le_add le_rfl (herr.trans ?_))
    rw [hC₁, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : ((b : ℝ) ^ (η / q₂))⁻¹ ≤ b * Hh ^ (-(1 / ((q₂ : ℝ) * ((1 : ℕ) : ℝ)))) := hζb
    rw [hc₁]; exact this
  set ρf : ℝ := (b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) * ((K'' : ℝ) + 2) / ns) with hρf
  have hρf0 : 0 ≤ ρf := by positivity
  set Sc := ∑ κ : (Fin (K'' + 2) → Bool) → Fin (K'' + 2 + 1),
    Int.cubeCarry b hb γ (w - prevE E w) (K'' + 2) (fun ω => (κ ω : ℕ)) with hSc
  have hSc0 : 0 ≤ Sc := by
    rw [hSc]; refine sum_nonneg (fun κ _ => ?_)
    unfold Int.cubeCarry; positivity
  have hstep : ∀ t ∈ range J, Int.claim_block_deletion_E (T t) (π t)
        (fun h => ‖avg (b ^ η - t) (Int.claim_block_deletion_cube (K'' + 1) h
          (phiB b P γ x₀ t E true k₁ w))‖)
      ≤ Int.claim_block_deletion_E (T t) (π t)
        (fun h => ‖Int.claim_block_deletion_Phi b γ (w - prevE E w) (K'' + 2)
          (alphaR b (P.coeff 1).toNat k₁ w t K'' h)‖) + C₁ * Hh ^ (-c₁) := by
    intro t ht
    rw [← Int.claim_block_deletion_E_const (T t) (π t) (h1 t)]
    exact Int.claim_block_deletion_E_mono (T t) (π t) (h0 t) _ _
      (fun τ hτ τ' hτ' => hU1 t ht τ hτ τ' hτ')
  have hsum1 := sum_le_sum hstep
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hsum1
  have hρ₁ : (1 : ℝ) ≤ (b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) / ns) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ b)) (by positivity)
  have hρpow : ((b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) / ns)) ^ (K'' + 2) = ρf := by
    rw [hρf, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    congr 1; push_cast; ring
  have hCm0 : 0 ≤ Cm := le_trans (by norm_num) (le_max_right Cr 10)
  have hDt : ∀ m : ZMod (b ^ (w - prevE E w)), ∑ t ∈ range J,
      (if ((⌊(b : ℝ) ^ (w - prevE E w) * ((((P.coeff 1).toNat * k₁ : ℕ) : ℝ) * t
          / (b : ℝ) ^ w)⌋ : ℤ) : ZMod (b ^ (w - prevE E w))) = m then (1 : ℝ) else 0)
        ≤ Cm * J * ((b ^ (w - prevE E w) : ℕ) : ℝ)⁻¹ := by
    intro m
    have hconv : ∀ t : ℕ, (b : ℝ) ^ (w - prevE E w) * ((((P.coeff 1).toNat * k₁ : ℕ) : ℝ) * t
        / (b : ℝ) ^ w) = ((b ^ (w - prevE E w) : ℕ) : ℝ) * (t * ((((P.coeff 1).toNat * k₁ : ℕ) : ℝ)
          / (b : ℝ) ^ w)) := by
      intro t; push_cast; ring
    simp only [hconv]
    have hsd := shift_density (b ^ (w - prevE E w)) J ((b ^ (η / q₂)) ^ 100) (by positivity)
      ((((P.coeff 1).toNat * k₁ : ℕ) : ℝ) / (b : ℝ) ^ w) (Hr b η ^ (-(5 : ℝ) / 1000))
      (by have := Hr_pos b η hb; positivity) htest m
    refine hsd.trans ((dt_num b η q₂ (w - prevE E w) hb hq₂2000 hη100 hLx2).trans ?_)
    have : (10 : ℝ) ≤ Cm := le_max_right Cr 10
    have h0' : (0 : ℝ) ≤ (J : ℝ) * ((b ^ (w - prevE E w) : ℕ) : ℝ)⁻¹ := by positivity
    rw [hJ]
    nlinarith
  have hDi' : ∀ t i (m : ZMod (b ^ (w - prevE E w))), ∑ τ ∈ T t i, ∑ τ' ∈ T t i,
      π t i τ * π t i τ' *
        (if ((⌊(b : ℝ) ^ (w - prevE E w) * ((((P.coeff 1).toNat * k₁ : ℕ) : ℝ)
          * (((τ - τ' : ℤ)) : ℝ) / (b : ℝ) ^ w)⌋ : ℤ) : ZMod (b ^ (w - prevE E w))) = m
          then (1 : ℝ) else 0)
        ≤ Cm * (b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) / ns) * ((b ^ (w - prevE E w) : ℕ) : ℝ)⁻¹ := by
    intro t i m
    refine (hDi t i m).trans ?_
    have h1 : Cr ≤ Cm := le_max_left Cr 10
    have h2 : (0 : ℝ) ≤ (b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) / ns) * ((b ^ (w - prevE E w) : ℕ) : ℝ)⁻¹ := by
      positivity
    nlinarith
  have hDn0 := dens_from_coords b K'' (w - prevE E w) w (P.coeff 1).toNat k₁ J T π h0 Cm
    ((b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) / ns)) hCm0 hρ₁ hDt hDi'
  have hDn : ∀ n : Fin (K'' + 2) → ZMod (b ^ (w - prevE E w)), ∑ t ∈ range J,
      Int.claim_block_deletion_E (T t) (π t)
        (fun h => if Int.claim_block_deletion_nvec b (w - prevE E w) (K'' + 2)
          ((fun t h => alphaR b (P.coeff 1).toNat k₁ w t K'' h) t h) = n then 1 else 0)
      ≤ C * (J : ℝ) * ρf * ((b ^ (w - prevE E w) : ℕ) : ℝ)⁻¹ ^ (K'' + 2) := by
    intro n
    refine (hDn0 n).trans (le_of_eq ?_)
    rw [hρpow, hCdef]
  have hcd := carry_density b hb γ (w - prevE E w) (K'' + 2) (K'' + 1) J T π h0
    (fun t h => alphaR b (P.coeff 1).toNat k₁ w t K'' h) (C * (J : ℝ) * ρf) hDn
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) := by positivity
  have hHc : 0 ≤ Hh ^ (-c₁) := by positivity
  have hfin : C * (J : ℝ) * ρf * Sc + (J : ℝ) * (C₁ * Hh ^ (-c₁))
      ≤ (|C| + C₁) * (J : ℝ) * (ρf * Sc + Hh ^ (-c₁)) := by
    have hC := le_abs_self C
    have a1 : 0 ≤ (J : ℝ) * (ρf * Sc) := by positivity
    have a2 : 0 ≤ (J : ℝ) * Hh ^ (-c₁) := by positivity
    have a3 : 0 ≤ |C| := abs_nonneg C
    nlinarith
  calc _ ≤ _ := hsum1
    _ ≤ C * (J : ℝ) * ρf * Sc + (J : ℝ) * (C₁ * Hh ^ (-c₁)) := by
        have := hcd; linarith
    _ ≤ (|C| + C₁) * (J : ℝ) * (ρf * Sc + Hh ^ (-c₁)) := hfin

theorem retained_coreUF (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₁ : ℕ, ∀ q₂, q₂₁ ≤ q₂ → ∃ K'' : ℕ, D < K'' + 1 ∧ ∃ i₀ : ℕ, i₀ + D + 1 ≤ K'' + 1 ∧ ∃ ns : ℕ, 1 ≤ ns ∧
      ∃ c : ℝ, 0 < c ∧ ∀ P : Polynomial ℤ, P.natDegree = 1 → 0 < P.leadingCoeff → ∃ Emax : ℕ, ∃ C : ℝ, ∃ η₀ : ℕ,
      ∀ η, η₀ ≤ η → ∀ X K : ℕ, Hr b η ^ 2 ≤ K → K ≤ X → K ≤ b ^ (q₁ * (η + 1)) →
        ∀ k₁ ∈ Ico K (2 * K), ∀ k₂ ∈ Ico K (2 * K),
        Good b (P.coeff 1).toNat η (η / q₂) K k₁ k₂ → ∀ x₀ : ℕ, X ≤ x₀ →
        ∃ E : Finset ℕ, ∃ w ∈ E, v0L η ∈ E ∧ (∀ v ∈ E, v0L η ≤ v ∧ v ≤ eH b K η) ∧
          E.sup id = eH b K η ∧ E.card ≤ Emax ∧
        ∃ σ : Bool × ℕ → Fin (K'' + 1),
        ∃ T : ℕ → Fin (K'' + 1) → Finset ℤ, ∃ π : ℕ → Fin (K'' + 1) → ℤ → ℝ,
          (∀ t i τ, 0 ≤ π t i τ) ∧ (∀ t i, ∑ τ ∈ T t i, π t i τ = 1) ∧
          (∀ t i, ∀ τ ∈ T t i, |τ| ≤ ((Jη b η : ℕ) : ℤ)) ∧
          (∀ t (i : Fin (K'' + 1)), i₀ ≤ (i : ℕ) → T t i = TfreeJ b η ∧ π t i = fun _ => ((Jη b η : ℕ) : ℝ)⁻¹) ∧
          (∀ t, ∀ τ ∈ T t 0, 0 ≤ τ ∧ τ < (ΔH b (P.coeff 1).toNat K η : ℤ)) ∧
          (∀ t, ∀ p ∈ delSet E w, p.2 = v0L η → ∀ τ ∈ T t (σ p), ((b ^ v0L η : ℕ) : ℤ) ∣ τ) ∧
          (∀ t, ∀ p ∈ delSet E w, p.2 ≠ v0L η → ∀ τ ∈ T t (σ p), ∃ D : ℤ,
              |D| < ((b ^ (prevE E p.2 - (η / q₂) / ns) : ℕ) : ℤ) ∧
              ((b ^ p.2 : ℕ) : ℤ) ∣ (((P.coeff 1).toNat * (if p.1 then k₁ else k₂) : ℕ) : ℤ) * τ - D) ∧
          ∑ t ∈ range (Jη b η), Int.claim_block_deletion_E (T t) (π t)
              (fun h => ‖avg (b ^ η - t) (Int.claim_block_deletion_cube (K'' + 1) h
                (phiB b P γ x₀ t E true k₁ w))‖)
            ≤ C * (Jη b η : ℝ) * ((b ^ η : ℕ) : ℝ) ^ (-c) := by
  obtain ⟨q₂₁, hU⟩ := retained_uniformUF b hb γ hγ D q₁ hq₁
  refine ⟨max q₂₁ 1, fun q₂ hq₂ => ?_⟩
  have hq₂1 : 1 ≤ q₂ := le_trans (le_max_right _ _) hq₂
  obtain ⟨K'', hK'', i₀, hi₀, hUn⟩ := hU q₂ (le_trans (le_max_left _ _) hq₂)
  obtain ⟨c5, hc5, C5, hC5⟩ := Int.claim_terminal_cube b hb γ hγ (K'' + 2) (by omega)
  set ns : ℕ := ⌈4 * ((K'' : ℝ) + 2) / c5⌉₊ + 1 with hns
  have hns1 : 1 ≤ ns := by omega
  have hnsr : (0 : ℝ) < ns := by exact_mod_cast hns1
  have hnsb : ((K'' : ℝ) + 2) / ns ≤ c5 / 4 := by
    have h1 : 4 * ((K'' : ℝ) + 2) / c5 ≤ ns := by
      have := Nat.le_ceil (4 * ((K'' : ℝ) + 2) / c5)
      rw [hns]; push_cast; linarith
    rw [div_le_iff₀ hnsr]
    rw [div_le_iff₀ hc5] at h1
    nlinarith
  obtain ⟨c, hc, hUc⟩ := hUn ns hns1
  set Nκ : ℝ := (Fintype.card ((Fin (K'' + 2) → Bool) → Fin (K'' + 2 + 1)) : ℝ) with hNκ
  set A : ℝ := Nκ * max C5 0 * (b : ℝ) ^ c5 with hA
  have hA0 : 0 ≤ A := by rw [hA, hNκ]; positivity
  set c₃ : ℝ := 3 / 4 * c5 / q₂ with hc₃
  have hqr : (0 : ℝ) < q₂ := by exact_mod_cast hq₂1
  have hc₃0 : 0 < c₃ := by rw [hc₃]; positivity
  refine ⟨K'', hK'', i₀, hi₀, ns, hns1, min c c₃, lt_min hc hc₃0, fun P hd hlead => ?_⟩
  obtain ⟨Emax, C, η₀, hUη⟩ := hUc P hd hlead
  refine ⟨Emax, |C| * (A + 1), η₀, ?_⟩
  intro η hη X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  obtain ⟨E, w, hw, hv0E, hEv, hEsup, hEcard, hLx, σ, T, π, h0, h1, hT, hfreeT, hT0, hbot, hres, hsum⟩ :=
    hUη η hη X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  refine ⟨E, w, hw, hv0E, hEv, hEsup, hEcard, σ, T, π, h0, h1, hT, hfreeT, hT0, hbot, hres, ?_⟩
  have hcs := carry_sum b hb γ (K'' + 2) (w - prevE E w) (η / q₂) c5 C5 hc5 hC5 hLx
  have hden := dens_absorb b hb η q₂ ns K'' c5 hc5 hq₂1 hnsr hnsb
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  set ρf : ℝ := (b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) * ((K'' : ℝ) + 2) / ns) with hρf
  have hρf0 : 0 ≤ ρf := by positivity
  set Sc := ∑ κ : (Fin (K'' + 2) → Bool) → Fin (K'' + 2 + 1),
    Int.cubeCarry b hb γ (w - prevE E w) (K'' + 2) (fun ω => (κ ω : ℕ)) with hSc
  have hSc0 : 0 ≤ Sc := by
    rw [hSc]; refine sum_nonneg (fun κ _ => ?_)
    unfold Int.cubeCarry; positivity
  have hR : ρf * Sc ≤ A * ((b ^ η : ℕ) : ℝ) ^ (-c₃) := by
    have h1' : ρf * Sc ≤ ρf * (Nκ * max C5 0 * (b : ℝ) ^ (-(c5 * ((η / q₂ : ℕ) : ℝ)))) :=
      mul_le_mul_of_nonneg_left hcs hρf0
    have hN0 : 0 ≤ Nκ * max C5 0 := by rw [hNκ]; positivity
    calc ρf * Sc ≤ ρf * (Nκ * max C5 0 * (b : ℝ) ^ (-(c5 * ((η / q₂ : ℕ) : ℝ)))) := h1'
      _ = (Nκ * max C5 0) * (ρf * (b : ℝ) ^ (-(c5 * ((η / q₂ : ℕ) : ℝ)))) := by ring
      _ ≤ (Nκ * max C5 0) * ((b : ℝ) ^ c5 * ((b ^ η : ℕ) : ℝ) ^ (-(3 / 4 * c5 / q₂))) :=
          mul_le_mul_of_nonneg_left hden hN0
      _ = A * ((b ^ η : ℕ) : ℝ) ^ (-c₃) := by rw [hA, hc₃]; ring
  have hH1 : (1 : ℝ) ≤ ((b ^ η : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  exact ret_combine _ C (Jη b η : ℝ) ((b ^ η : ℕ) : ℝ) (ρf * Sc) c c₃ A hsum hR
    (mul_nonneg hρf0 hSc0) hA0 (by positivity) hH1

set_option maxHeartbeats 4000000 in
theorem cube_core_lowUF (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₁ : ℕ, ∀ q₂, q₂₁ ≤ q₂ → ∃ K'' : ℕ, D < K'' + 1 ∧ ∃ i₀ : ℕ, i₀ + D + 1 ≤ K'' + 1 ∧ ∃ c : ℝ, 0 < c ∧
      ∀ P : Polynomial ℤ, P.natDegree = 1 → 0 < P.leadingCoeff → ∃ C : ℝ, ∃ η₀ : ℕ,
      ∀ η, η₀ ≤ η → ∀ X K : ℕ, Hr b η ^ 2 ≤ K → K ≤ X → K ≤ b ^ (q₁ * (η + 1)) →
        ∀ k₁ ∈ Ico K (2 * K), ∀ k₂ ∈ Ico K (2 * K),
        Good b (P.coeff 1).toNat η (η / q₂) K k₁ k₂ → ∀ x₀ : ℕ, X ≤ x₀ →
        ∃ T : ℕ → Fin (K'' + 1) → Finset ℤ, ∃ π : ℕ → Fin (K'' + 1) → ℤ → ℝ,
          (∀ t i τ, 0 ≤ π t i τ) ∧ (∀ t i, ∑ τ ∈ T t i, π t i τ = 1) ∧
          (∀ t i, ∀ τ ∈ T t i, |τ| ≤ ((Jη b η : ℕ) : ℤ)) ∧
          (∀ t (i : Fin (K'' + 1)), i₀ ≤ (i : ℕ) → T t i = TfreeJ b η ∧ π t i = fun _ => ((Jη b η : ℕ) : ℝ)⁻¹) ∧
          (∀ t, ∀ τ ∈ T t 0, 0 ≤ τ ∧ τ < (ΔH b (P.coeff 1).toNat K η : ℤ)) ∧
          ∑ t ∈ range (Jη b η), Int.claim_block_deletion_E (T t) (π t)
              (fun h => ‖avg (b ^ η - t) (Int.claim_block_deletion_cube (K'' + 1) h
                (fun u : ℤ => Spec.e (PsiLow b P γ K η k₁ k₂ x₀ t u.toNat)))‖)
            ≤ C * (Jη b η : ℝ) * ((b ^ η : ℕ) : ℝ) ^ (-c) := by
  obtain ⟨q₂₁, hR⟩ := retained_coreUF b hb γ hγ D q₁ hq₁
  refine ⟨max q₂₁ 2000, fun q₂ hq₂ => ?_⟩
  have hq₂2000 : 2000 ≤ q₂ := le_trans (le_max_right _ _) hq₂
  obtain ⟨K'', hK'', i₀, hi₀, ns, hns, c, hc, hRc⟩ := hR q₂ (le_trans (le_max_left _ _) hq₂)
  set c₂ : ℝ := 1 / ((q₂ : ℝ) * ns) with hc₂
  have hq₂r : (0 : ℝ) < q₂ := by exact_mod_cast (by omega : 0 < q₂)
  have hnsr : (0 : ℝ) < ns := by exact_mod_cast hns
  have hc₂0 : 0 < c₂ := by rw [hc₂]; positivity
  set c' : ℝ := min c c₂ with hc'
  refine ⟨K'', hK'', i₀, hi₀, c', lt_min hc hc₂0, fun P hd hlead => ?_⟩
  obtain ⟨Emax, C, η₀, hRet⟩ := hRc P hd hlead
  set a := (P.coeff 1).toNat with ha_def
  have hlc : P.leadingCoeff = P.coeff 1 := by rw [Polynomial.leadingCoeff, hd]
  have ha : 1 ≤ a := by have := hlead; rw [hlc] at this; rw [ha_def]; omega
  set Cε : ℝ := 4 * (2 * ((K'' : ℝ) + 2) + 2 ^ (K'' + 3) * Emax * (12 * (2 * (K'' : ℝ) + 5) + 1))
    with hCε
  have hCε0 : 0 ≤ Cε := by rw [hCε]; positivity
  refine ⟨|C| + Cε * b, max η₀ (1000 + 2 * (q₂ * ns) + (P.coeff 0).natAbs), ?_⟩
  intro η hη X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  obtain ⟨E, w, hw, hv0E, hEv, hEsup, hEcard, σ, T, π, h0, h1, hT, hfreeT, hT0, hbot, hres, hsum⟩ :=
    hRet η (le_trans (le_max_left _ _) hη) X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  refine ⟨T, π, h0, h1, hT, hfreeT, hT0, ?_⟩
  have hη2 : 1000 + 2 * (q₂ * ns) + (P.coeff 0).natAbs ≤ η := le_trans (le_max_right _ _) hη
  set H := b ^ η with hH
  set J := Jη b η with hJ
  set lv := η / q₂ with hlv
  set s := lv / ns with hs
  set v₀ := v0L η with hv₀
  have hb1 : 1 < b := by omega
  have hJ1 : 1 ≤ J := Nat.one_le_pow _ _ (by omega)
  have h2JH : 2 * J ≤ H := by
    have hm : 18 * η / 100 + 1 ≤ η := by omega
    calc 2 * J ≤ b * J := Nat.mul_le_mul_right _ hb
      _ = b ^ (18 * η / 100 + 1) := by rw [hJ, Jη, pow_succ, mul_comm]
      _ ≤ H := Nat.pow_le_pow_right (by omega) hm
  have hH1 : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  have hKH : H ≤ K := by
    have h1 := Hr_one_le b η hb
    have : Hr b η ≤ K := by nlinarith
    have : ((b ^ η : ℕ) : ℝ) ≤ K := by rw [Hr] at this; push_cast; exact this
    exact_mod_cast this
  have hK1 : 1 ≤ K := le_trans hH1 hKH
  have hc0 : (P.coeff 0).natAbs < H := by
    have := Nat.lt_pow_self (n := η) hb1
    omega
  have hpos : ∀ k, 1 ≤ k → ∀ y, 0 ≤ P.eval ((k * (x₀ + y) : ℕ) : ℤ) := by
    intro k hk y
    rw [lin_eval P hd]
    have hc1 : 1 ≤ P.coeff 1 := by have := hlead; rw [hlc] at this; omega
    have hn : x₀ ≤ k * (x₀ + y) := by nlinarith
    have : ((x₀ : ℕ) : ℤ) ≤ ((k * (x₀ + y) : ℕ) : ℤ) := by exact_mod_cast hn
    have hx : (H : ℤ) ≤ x₀ := by exact_mod_cast (le_trans hKH (le_trans hKX hx₀))
    have : -((P.coeff 0).natAbs : ℤ) ≤ P.coeff 0 := by omega
    have : ((P.coeff 0).natAbs : ℤ) < H := by exact_mod_cast hc0
    nlinarith
  rw [mem_Ico] at hk₁ hk₂
  have hk₁1 : 1 ≤ k₁ := by omega
  have hk₂1 : 1 ≤ k₂ := by omega
  -- the guard exponent
  have hs_eq : s = η / (q₂ * ns) := Nat.div_div_eq_div_mul η q₂ ns
  have hs2 : 2 ≤ s := by
    rw [hs_eq, Nat.le_div_iff_mul_le (by positivity)]; linarith [Nat.zero_le (P.coeff 0).natAbs]
  have hslv : s ≤ lv := Nat.div_le_self _ _
  have hlv20 : 2000 * lv ≤ η := by
    rw [hlv]
    calc 2000 * (η / q₂) ≤ q₂ * (η / q₂) := Nat.mul_le_mul_right _ hq₂2000
      _ ≤ η := Nat.mul_div_le η q₂
  have hsv : s ≤ v₀ := by rw [hv₀, v0L]; omega
  have hbs : 4 ≤ b ^ s := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ b ^ 2 := Nat.pow_le_pow_left hb 2
      _ ≤ b ^ s := Nat.pow_le_pow_right (by omega) hs2
  set Hn : ℕ := (b ^ lv) ^ 100 with hHn
  set δ : ℝ := Hr b η ^ (-(15 : ℝ) / 100) with hδ
  have hHr0 : 0 < Hr b η := Hr_pos b η hb
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hb0r : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hb1r : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hHr_eq : ∀ x : ℝ, Hr b η ^ x = (b : ℝ) ^ ((η : ℝ) * x) := by
    intro x; rw [Hr, ← Real.rpow_natCast, ← Real.rpow_mul hb0r.le]
  -- the Diophantine test (T1 at the lower edge of every restricted block)
  have htest : ∀ p ∈ delSet E w, p.2 ≠ v₀ → ∀ n : ℕ, 1 ≤ n → n ≤ Hn →
      δ ≤ dist1 ((n : ℝ) * (((P.coeff 1).toNat * (if p.1 then k₁ else k₂) : ℕ) : ℝ)
        / ((b ^ prevE E p.2 : ℕ) : ℝ)) := by
    intro p hp hpv n hn1 hnH
    have hpE : p.2 ∈ E := ((mem_delSet E w p).mp hp).1
    obtain ⟨hprE, hv0pr, _⟩ :=
      prevE_mem E v₀ p.2 hv0E (lt_of_le_of_ne (hEv p.2 hpE).1 (Ne.symm hpv))
    have hpre : prevE E p.2 ≤ eH b K η := (hEv _ hprE).2
    have hVR : VR b η K (prevE E p.2) := by
      constructor
      · rw [hHr_eq, ← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le hb1r ?_
        have : (η : ℝ) / 100 ≤ ((η / 100 + 1 : ℕ) : ℝ) := by
          have h := Nat.div_add_mod η 100
          have hm := Nat.mod_lt η (by norm_num : 0 < 100)
          have : η < 100 * (η / 100 + 1) := by omega
          have : (η : ℝ) < 100 * ((η / 100 + 1 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have h2 : ((η / 100 + 1 : ℕ) : ℝ) ≤ (prevE E p.2 : ℝ) := by
          exact_mod_cast (show η / 100 + 1 ≤ prevE E p.2 by rw [hv₀, v0L] at hv0pr; exact hv0pr)
        have : (η : ℝ) * (1 / 100) = (η : ℝ) / 100 := by ring
        linarith
      · have n6 : b ^ prevE E p.2 ≤ K * b ^ (η / 100) := by
          calc b ^ prevE E p.2 ≤ b ^ eH b K η := Nat.pow_le_pow_right (by omega) hpre
            _ ≤ K * b ^ (η / 100) := by
              rw [eH, pow_add]
              exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self b (by omega))
        have h1 : (b : ℝ) ^ prevE E p.2 ≤ K * (b : ℝ) ^ (η / 100) := by exact_mod_cast n6
        refine h1.trans ?_
        have hK0 : (0 : ℝ) ≤ K := by positivity
        refine mul_le_mul_of_nonneg_left ?_ hK0
        rw [hHr_eq, ← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le hb1r ?_
        have : ((η / 100 : ℕ) : ℝ) ≤ (η : ℝ) / 100 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100)]
          exact_mod_cast Nat.div_mul_le_self η 100
        linarith
    have hT1 : T1 b a η lv K (if p.1 then k₁ else k₂) := by
      obtain ⟨t1, t2, _⟩ := hgood
      split_ifs
      · exact t1
      · exact t2
    have := hT1 (prevE E p.2) hVR (n : ℤ) (by exact_mod_cast (show n ≠ 0 by omega))
      (by rw [Nb]; push_cast; rw [abs_of_nonneg (by positivity)]; exact_mod_cast hnH)
    convert this using 2
    push_cast; ring
  -- the per-shift deletion
  set ζ : ℝ := ((b : ℝ) ^ s)⁻¹ with hζ
  have hbsr : (0 : ℝ) < (b : ℝ) ^ s := by positivity
  have hζ0 : 0 ≤ ζ := by positivity
  have hζ1 : ζ ≤ 1 := by
    rw [hζ]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hb1r)
  set Hh : ℝ := ((b ^ η : ℕ) : ℝ) with hHh
  have hHh0 : 0 < Hh := by rw [hHh]; exact_mod_cast (show 0 < b ^ η by positivity)
  have hHhHr : Hh = Hr b η := by rw [hHh, Hr]; push_cast; ring
  have hJζ : (J : ℝ) ≤ Hh * ζ := by
    have n1 : J * b ^ s ≤ b ^ η := by
      rw [hJ, Jη, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have : (J : ℝ) * (b : ℝ) ^ s ≤ Hh := by rw [hHh]; exact_mod_cast n1
    rw [hζ, ← div_eq_mul_inv, le_div_iff₀ hbsr]; exact this
  have hHn1 : 1 / ((Hn : ℝ) + 1) ≤ ζ := by
    have n2 : b ^ s ≤ Hn := by
      rw [hHn, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have : (b : ℝ) ^ s ≤ (Hn : ℝ) + 1 := by
      have : ((b ^ s : ℕ) : ℝ) ≤ (Hn : ℝ) := by exact_mod_cast n2
      push_cast at this; linarith
    rw [hζ, one_div]
    exact inv_anti₀ hbsr this
  have hHn2 : (Hn : ℝ) / δ ≤ Hh * ζ := by
    have n3 : 100 * lv + s ≤ η := by omega
    have e1 : (Hn : ℝ) * (b : ℝ) ^ s = (b : ℝ) ^ (100 * lv + s) := by
      rw [hHn]; push_cast; rw [← pow_mul, ← pow_add]; ring_nf
    have e2 : (b : ℝ) ^ (100 * lv + s) ≤ Hr b η ^ ((85 : ℝ) / 100) := by
      rw [hHr_eq, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hb1r ?_
      have : ((100 * lv + s : ℕ) : ℝ) ≤ (η : ℝ) * (85 / 100) := by
        have : 100 * (100 * lv + s) ≤ 85 * η := by omega
        have : (100 : ℝ) * ((100 * lv + s : ℕ) : ℝ) ≤ 85 * (η : ℝ) := by exact_mod_cast this
        linarith
      exact this
    have e3 : Hr b η ^ ((85 : ℝ) / 100) * Hr b η ^ ((15 : ℝ) / 100) = Hr b η := by
      rw [← Real.rpow_add hHr0]; norm_num
    have e4 : (Hn : ℝ) / δ = (Hn : ℝ) * Hr b η ^ ((15 : ℝ) / 100) := by
      rw [hδ, div_eq_mul_inv, ← Real.rpow_neg hHr0.le]; congr 2; ring
    rw [e4, hζ, hHhHr, ← div_eq_mul_inv, le_div_iff₀ hbsr]
    have h15 : 0 ≤ Hr b η ^ ((15 : ℝ) / 100) := by positivity
    calc (Hn : ℝ) * Hr b η ^ ((15 : ℝ) / 100) * (b : ℝ) ^ s
        = ((Hn : ℝ) * (b : ℝ) ^ s) * Hr b η ^ ((15 : ℝ) / 100) := by ring
      _ ≤ Hr b η ^ ((85 : ℝ) / 100) * Hr b η ^ ((15 : ℝ) / 100) := by
          rw [e1]; exact mul_le_mul_of_nonneg_right e2 h15
      _ = Hr b η := e3
  have hper : ∀ t ∈ range J, Int.claim_block_deletion_E (T t) (π t)
        (fun h => ‖avg (H - t) (Int.claim_block_deletion_cube (K'' + 1) h
          (fun u : ℤ => Spec.e (PsiLow b P γ K η k₁ k₂ x₀ t u.toNat)))‖)
      ≤ Int.claim_block_deletion_E (T t) (π t)
        (fun h => ‖avg (H - t) (Int.claim_block_deletion_cube (K'' + 1) h
          (phiB b P γ x₀ t E true k₁ w))‖) + Cε * ζ := by
    intro t ht
    rw [mem_range] at ht
    obtain ⟨hY, hYH⟩ := shift_len H J t h2JH ht
    have hY1 : Hh ≤ 2 * ((H - t : ℕ) : ℝ) := by
      have : ((H : ℕ) : ℝ) ≤ ((2 * (H - t) : ℕ) : ℝ) := Nat.cast_le.mpr hYH
      push_cast at this ⊢; exact this
    have hY2 : ((H - t : ℕ) : ℝ) ≤ Hh := Nat.cast_le.mpr (Nat.sub_le H t)
    rw [← Int.claim_block_deletion_E_const (T t) (π t) (h1 t)]
    refine Int.claim_block_deletion_E_mono (T t) (π t) (h0 t) _ _ (fun τ hτ τ' hτ' => ?_)
    rw [Fintype.mem_piFinset] at hτ hτ'
    exact low_step b hb P hd hlead γ K η k₁ k₂ x₀ t K'' J (H - t) hY hk₁1 hk₂1 hpos E w hw hEsup
      v₀ hv0E (fun v hv => (hEv v hv).1) s σ τ τ' (fun i => hT t i _ (hτ i))
      (fun i => hT t i _ (hτ' i)) (fun p hp hpv => hbot t p hp hpv _ (hτ _))
      (fun p hp hpv => hbot t p hp hpv _ (hτ' _)) (fun p hp hpv => hres t p hp hpv _ (hτ _))
      (fun p hp hpv => hres t p hp hpv _ (hτ' _)) hsv hbs Hn δ hδ0 htest Emax hEcard Hh ζ hHh0
      hY1 hY2 hJζ hHn1 hHn2 hζ hζ0 hζ1
  -- sum over the shifts
  have hsum2 := sum_le_sum hper
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hsum2
  have hζb : ζ ≤ b * Hh ^ (-c₂) := by
    have := zeta_bound b η q₂ ns hb (le_trans (by norm_num) hq₂2000) hns
    rw [← hs_eq] at this
    exact this
  have hHh1 : (1 : ℝ) ≤ Hh := by rw [hHh]; exact_mod_cast hH1
  exact final_combine C Cε c c₂ b J Hh ζ _ _ hsum2 hsum hζb hHh1 (by positivity) hCε0
    (by positivity) hζ0

theorem cube_coreUF (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₁ : ℕ, ∀ q₂, q₂₁ ≤ q₂ → ∃ K' : ℕ, D < K' ∧ ∃ i₀ : ℕ, i₀ + D + 1 ≤ K' ∧ ∃ c : ℝ, 0 < c ∧
      ∀ P : Polynomial ℤ, P.natDegree = 1 → 0 < P.leadingCoeff → ∃ C : ℝ, ∃ η₀ : ℕ,
      ∀ η, η₀ ≤ η → ∀ X K : ℕ, Hr b η ^ 2 ≤ K → K ≤ X → K ≤ b ^ (q₁ * (η + 1)) →
        ∀ k₁ ∈ Ico K (2 * K), ∀ k₂ ∈ Ico K (2 * K),
        Good b (P.coeff 1).toNat η (η / q₂) K k₁ k₂ → ∀ x₀ : ℕ, X ≤ x₀ →
        ∃ T : ℕ → Fin K' → Finset ℤ, ∃ π : ℕ → Fin K' → ℤ → ℝ,
          (∀ t i τ, 0 ≤ π t i τ) ∧ (∀ t i, ∑ τ ∈ T t i, π t i τ = 1) ∧
          (∀ t i, ∀ τ ∈ T t i, |τ| ≤ ((Jη b η : ℕ) : ℤ)) ∧
          (∀ t (i : Fin K'), i₀ ≤ (i : ℕ) → T t i = TfreeJ b η ∧ π t i = fun _ => ((Jη b η : ℕ) : ℝ)⁻¹) ∧
          ∑ t ∈ range (Jη b η), Int.claim_block_deletion_E (T t) (π t)
              (fun h => ‖avg (b ^ η - t) (Int.claim_block_deletion_cube K' h
                (fun u : ℤ => Spec.e (Psi0 b P γ K η k₁ k₂ x₀ t u.toNat)))‖)
            ≤ C * (Jη b η : ℝ) * ((b ^ η : ℕ) : ℝ) ^ (-c) := by
  obtain ⟨q₂₁, hlow⟩ := cube_core_lowUF b hb γ hγ D q₁ hq₁
  refine ⟨q₂₁, fun q₂ hq₂ => ?_⟩
  obtain ⟨K'', hK'', i₀, hi₀, c, hc, hLc⟩ := hlow q₂ hq₂
  set c' : ℝ := min c (1 / 1000) with hc'
  have hc'0 : 0 < c' := lt_min hc (by norm_num)
  refine ⟨K'' + 1, hK'', i₀, hi₀, c', hc'0, fun P hd hlead => ?_⟩
  obtain ⟨C, η₀, hL⟩ := hLc P hd hlead
  set a := (P.coeff 1).toNat with ha_def
  have hlc : P.leadingCoeff = P.coeff 1 := by rw [Polynomial.leadingCoeff, hd]
  have ha : 1 ≤ a := by have := hlead; rw [hlc] at this; rw [ha_def]; omega
  set Q₀ : ℝ := 4 * ((K'' : ℝ) + 2) + 4 * ((4 + 2 * a * b) * (2 * (K'' : ℝ) + 5) + 6) with hQ₀
  set Cε : ℝ := 2 ^ (K'' + 3) * Q₀ with hCε
  have hCε0 : 0 ≤ Cε := by rw [hCε, hQ₀]; positivity
  refine ⟨|C| + Cε * b, max η₀ (1000 + (P.coeff 0).natAbs), ?_⟩
  intro η hη X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  obtain ⟨T, π, h0, h1, hT, hfreeT, hT0, hsum⟩ := hL η (le_trans (le_max_left _ _) hη) X K hK hKX hKq
    k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  refine ⟨T, π, h0, h1, hT, hfreeT, ?_⟩
  have hη2 : 1000 + (P.coeff 0).natAbs ≤ η := le_trans (le_max_right _ _) hη
  have hη1000 : 1000 ≤ η := by omega
  set H := b ^ η with hH
  set J := Jη b η with hJ
  have hb1 : 1 < b := by omega
  have hJ1 : 1 ≤ J := Nat.one_le_pow _ _ (by omega)
  have h2JH : 2 * J ≤ H := by
    have hm : 18 * η / 100 + 1 ≤ η := by omega
    calc 2 * J ≤ b * J := Nat.mul_le_mul_right _ hb
      _ = b ^ (18 * η / 100 + 1) := by rw [hJ, Jη, pow_succ, mul_comm]
      _ ≤ H := Nat.pow_le_pow_right (by omega) hm
  have hH1 : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  have hKH : H ≤ K := by
    have h1 := Hr_one_le b η hb
    have : Hr b η ≤ K := by nlinarith
    have : ((b ^ η : ℕ) : ℝ) ≤ K := by rw [Hr] at this; push_cast; exact this
    exact_mod_cast this
  have hK1 : 1 ≤ K := le_trans hH1 hKH
  have hc0 : (P.coeff 0).natAbs < H := by
    have := Nat.lt_pow_self (n := η) hb1
    omega
  have hpos : ∀ k, 1 ≤ k → ∀ y, 0 ≤ P.eval ((k * (x₀ + y) : ℕ) : ℤ) := by
    intro k hk y
    rw [lin_eval P hd]
    have hc1 : 1 ≤ P.coeff 1 := by have := hlead; rw [hlc] at this; omega
    have hn : x₀ ≤ k * (x₀ + y) := by nlinarith
    have : ((x₀ : ℕ) : ℤ) ≤ ((k * (x₀ + y) : ℕ) : ℤ) := by exact_mod_cast hn
    have hx : (H : ℤ) ≤ x₀ := by exact_mod_cast (le_trans hKH (le_trans hKX hx₀))
    have : -((P.coeff 0).natAbs : ℤ) ≤ P.coeff 0 := by omega
    have : ((P.coeff 0).natAbs : ℤ) < H := by exact_mod_cast hc0
    nlinarith
  have hW2 : 2 * WH b K η ≤ b ^ eH b K η := by
    have n4 : WH b K η * b ^ gH η = b ^ eH b K η := by
      rw [WH, ← pow_add]; congr 1
      rw [eH, gH]; omega
    have hg : 2 ≤ b ^ gH η := by
      have : 1 ≤ gH η := by rw [gH]; omega
      calc 2 ≤ b := hb
        _ = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ gH η := Nat.pow_le_pow_right (by omega) this
    rw [← n4, mul_comm 2]; exact Nat.mul_le_mul_left _ hg
  rw [mem_Ico] at hk₁ hk₂
  -- per shift: delete the high digits
  have hper : ∀ t ∈ range J, Int.claim_block_deletion_E (T t) (π t)
        (fun h => ‖avg (H - t) (Int.claim_block_deletion_cube (K'' + 1) h
          (fun u : ℤ => Spec.e (Psi0 b P γ K η k₁ k₂ x₀ t u.toNat)))‖)
      ≤ Int.claim_block_deletion_E (T t) (π t)
        (fun h => ‖avg (H - t) (Int.claim_block_deletion_cube (K'' + 1) h
          (fun u : ℤ => Spec.e (PsiLow b P γ K η k₁ k₂ x₀ t u.toNat)))‖)
        + Cε * ((b : ℝ) ^ gH η)⁻¹ := by
    intro t ht
    rw [mem_range] at ht
    have hY : 1 ≤ H - t := by omega
    have hY1 : ((b ^ η : ℕ) : ℝ) ≤ 2 * ((H - t : ℕ) : ℝ) := by
      have : H ≤ 2 * (H - t) := by omega
      exact_mod_cast this
    have hY2 : ((H - t : ℕ) : ℝ) ≤ ((b ^ η : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le H t
    rw [← Int.claim_block_deletion_E_const (T t) (π t) (h1 t)]
    refine Int.claim_block_deletion_E_mono (T t) (π t) (h0 t) _ _ (fun τ hτ τ' hτ' => ?_)
    rw [Fintype.mem_piFinset] at hτ hτ'
    have hh : ∀ i, |(τ - τ') i| ≤ 2 * (J : ℤ) := by
      intro i
      rw [Pi.sub_apply]
      have a1 := hT t i (τ i) (hτ i)
      have a2 := hT t i (τ' i) (hτ' i)
      have := abs_sub (τ i) (τ' i)
      linarith
    have hh0 : |(τ - τ') 0| < (ΔH b (P.coeff 1).toNat K η : ℤ) := by
      rw [Pi.sub_apply]
      have a1 := hT0 t (τ 0) (hτ 0)
      have a2 := hT0 t (τ' 0) (hτ' 0)
      rw [abs_lt]; constructor <;> linarith
    have hdel := high_delete b hb P hd hlead γ K η k₁ k₂ x₀ t K'' J (H - t) hY hk₁.1 hk₁.2
      hk₂.1 hk₂.2 hpos hW2 (τ - τ') hh hh0
    refine hdel.trans (add_le_add le_rfl ?_)
    exact eps_bound b a K η K'' (H - t) hb ha hK1 hη1000 hY1 hY2
  have hsum2 := sum_le_sum hper
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hsum2
  set Hh : ℝ := ((b ^ η : ℕ) : ℝ) with hHh
  have hHh1 : (1 : ℝ) ≤ Hh := by rw [hHh]; exact_mod_cast hH1
  have hinv := inv_pow_gH_le b η hb
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) := by positivity
  have e1 : Hh ^ (-c) ≤ Hh ^ (-c') :=
    Real.rpow_le_rpow_of_exponent_le hHh1 (by have := min_le_left c (1 / 1000); linarith)
  have e2 : Hh ^ (-(1 / 1000 : ℝ)) ≤ Hh ^ (-c') :=
    Real.rpow_le_rpow_of_exponent_le hHh1 (by have := min_le_right c (1 / 1000); linarith)
  have e0 : 0 ≤ Hh ^ (-c) := by positivity
  have e0' : 0 ≤ Hh ^ (-c') := by positivity
  have t1 : C * (J : ℝ) * Hh ^ (-c) ≤ |C| * (J : ℝ) * Hh ^ (-c') := by
    have := le_abs_self C
    have h3 : C * (J : ℝ) * Hh ^ (-c) ≤ |C| * (J : ℝ) * Hh ^ (-c) := by
      have : (0 : ℝ) ≤ (J : ℝ) * Hh ^ (-c) := by positivity
      nlinarith
    have h4 : |C| * (J : ℝ) * Hh ^ (-c) ≤ |C| * (J : ℝ) * Hh ^ (-c') := by
      have : (0 : ℝ) ≤ |C| * (J : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_left e1 this
    linarith
  have t2 : (J : ℝ) * (Cε * ((b : ℝ) ^ gH η)⁻¹) ≤ Cε * b * (J : ℝ) * Hh ^ (-c') := by
    have h5 : ((b : ℝ) ^ gH η)⁻¹ ≤ b * Hh ^ (-c') := by
      refine hinv.trans ?_
      have : (0 : ℝ) ≤ b := by positivity
      exact mul_le_mul_of_nonneg_left e2 this
    have h6 : (0 : ℝ) ≤ (J : ℝ) * Cε := by positivity
    calc (J : ℝ) * (Cε * ((b : ℝ) ^ gH η)⁻¹) = ((J : ℝ) * Cε) * ((b : ℝ) ^ gH η)⁻¹ := by ring
      _ ≤ ((J : ℝ) * Cε) * (b * Hh ^ (-c')) := mul_le_mul_of_nonneg_left h5 h6
      _ = Cε * b * (J : ℝ) * Hh ^ (-c') := by ring
  calc _ ≤ _ := hsum2
    _ ≤ C * (J : ℝ) * Hh ^ (-c) + (J : ℝ) * (Cε * ((b : ℝ) ^ gH η)⁻¹) := by linarith [hsum]
    _ ≤ |C| * (J : ℝ) * Hh ^ (-c') + Cε * b * (J : ℝ) * Hh ^ (-c') := add_le_add t1 t2
    _ = (|C| + Cε * b) * (J : ℝ) * Hh ^ (-c') := by ring
end PL

end H4

#print axioms H4.PL.schedule_explicitUF
#print axioms H4.PL.schedule_countsUF
#print axioms H4.PL.retained_splitUF
#print axioms H4.PL.retained_uniformUF
#print axioms H4.PL.retained_coreUF
#print axioms H4.PL.cube_core_lowUF
#print axioms H4.PL.cube_coreUF
