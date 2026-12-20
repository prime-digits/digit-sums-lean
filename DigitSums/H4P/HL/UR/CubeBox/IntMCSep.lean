import DigitSums.H4P.HL.UR.CubeBox.IntMCHigh

/-!
# G4 step 2 (App. G plan): the enlarged separation `SepOK⁺` exists

Written check: `notes/duet/lean-E-1219/G3-CORNERS.md` §2 (last ¶) and §4.

The slot set `S⁺` (`(r, j, j', D)`, `j ≤ j'`, `r + j' ≤ d`) needs every normalized slot value
`2λl − r a₀ − .9 j − λ m^{−k} σ` at distance `≥ c₀` from `0` and from `d − r − j' + rμ` for
**every** `j'` with `j ≤ j' ≤ d − r` (INT: `j' = j` only). The two-stage choice of INT (§2 last ¶)
is unchanged; the index set gains the coordinate `j' ∈ [0, d]`, so the excluded `a₀`-length grows by
the factor `d + 1`, absorbed by the same `l'` choice with `N₀` multiplied by `d + 1`.

PROVED: `claim_separation_plus_exists` (port of `H4.Int.claim_separation_exists_proof` with the
extra targets), `sepOK_of_plus` (`SepOK⁺ → SepOK`), `regimeU_pick_plus`: a `RegimeU` statement can be
picked at an offset that also satisfies `SepOK⁺` (with `l' ≤ k`), so the `S⁺` nodes may assume
`SepPlusAt d pr` (`∃ c₀ > 0, ∃ l' ≤ pr.k, SepOK⁺ d pr.m pr.E pr.a0 c₀ l'`) as a guard, and
`mcIntU_of_claimsP` (the assembly with that guard on all three family claims).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4 H4.Int H4.IntU
open scoped Classical

/-- **`SepOK⁺`** (G3-CORNERS §2): the INT separation with the targets `d − r − j' + rμ` for every
`j ≤ j'`, `r + j' ≤ d`. -/
def SepOKPlus (d m : ℕ) (E : Finset ℕ) (a0 c0 : ℝ) (l' : ℕ) : Prop :=
  ∀ k, l' ≤ k → ∀ r j j' : ℕ, 2 ≤ r → j ≤ j' → r + j' ≤ d → ∀ l : ℤ, 0 ≤ l → l ≤ lmax d →
    ∀ σ ∈ nfold (digitSet m E k) r,
      c0 ≤ |2 * lam d * l - r * a0 - 0.9 * j - lam d * σ / (m : ℝ) ^ k| ∧
      c0 ≤ |2 * lam d * l - r * a0 - 0.9 * j - lam d * σ / (m : ℝ) ^ k
              - ((d : ℝ) - r - j' + r * mu d)|

theorem sepOK_of_plus {d m : ℕ} {E : Finset ℕ} {a0 c0 : ℝ} {l' : ℕ}
    (h : SepOKPlus d m E a0 c0 l') : SepOK d m E a0 c0 l' := by
  intro k hk r j hr hrj l hl0 hl σ hσ
  exact h k hk r j j hr le_rfl hrj l hl0 hl σ hσ

set_option maxHeartbeats 1000000 in
/-- **PROVED**: `SepOK⁺` exists (two-stage choice with the extra targets). -/
theorem claim_separation_plus_exists (d : ℕ) (hd : 3 ≤ d) (m : ℕ) (E : Finset ℕ)
    (hE : HaightOK d m E) :
    ∃ a0 : ℝ, lam d ≤ a0 ∧ a0 ≤ 2 * lam d ∧ ∃ c0 : ℝ, 0 < c0 ∧ ∃ l' : ℕ,
      SepOKPlus d m E a0 c0 l' := by
  obtain ⟨hm1, hlt, h0, hcov, hcard⟩ := hE
  set C : ℕ := ((nfold E d).image (· % m)).card with hC
  have hC1 : 1 ≤ C := by
    apply Finset.card_pos.2
    refine ⟨0, Finset.mem_image.2 ⟨0, ?_, by simp⟩⟩
    exact nfold_mono_le E h0 (Nat.zero_le d) (by simp [nfold])
  have hm2 : 2 ≤ m := by nlinarith
  have hlampos : 0 < lam d := by
    unfold lam; positivity
  -- the index set
  -- choose l'
  set N0 : ℕ := d * (d + 1) * (d + 1) * (lmax d + 1).toNat * 2 with hN0
  set K : ℕ := 2 * d * N0 with hK
  set l' : ℕ := K + 1 with hl'
  set Tn : Finset ℕ := nfold (digitSet m E l') d with hTn
  have hTcard : Tn.card ≤ (d * C) ^ l' :=
    nfold_digitSet_card_le m d d l' hm1 (by omega) E hlt h0 le_rfl
  set s : Finset (ℕ × ℕ × ℕ × ℤ × ℕ × Bool) :=
    Finset.Icc 2 d ×ˢ Finset.range (d + 1) ×ˢ Finset.range (d + 1) ×ˢ Finset.Icc 0 (lmax d) ×ˢ Tn ×ˢ
      (Finset.univ : Finset Bool) with hs
  have hscard : s.card ≤ N0 * Tn.card := by
    rw [hs]
    simp only [Finset.card_product, Nat.card_Icc, Int.card_Icc, Finset.card_range,
      Finset.card_univ, Fintype.card_bool]
    have h1 : d + 1 - 2 ≤ d := by omega
    have h2 : (lmax d + 1 - 0).toNat = (lmax d + 1).toNat := by simp
    rw [h2, hN0]
    calc (d + 1 - 2) * ((d + 1) * ((d + 1) * ((lmax d + 1).toNat * (Tn.card * 2))))
        ≤ d * ((d + 1) * ((d + 1) * ((lmax d + 1).toNat * (Tn.card * 2)))) :=
          Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have hkey : 2 * d * s.card < m ^ l' := by
    have h1 : 2 * d * s.card ≤ K * Tn.card := by
      calc 2 * d * s.card ≤ 2 * d * (N0 * Tn.card) := Nat.mul_le_mul_left _ hscard
        _ = K * Tn.card := by rw [hK]; ring
    have h2 : K * Tn.card ≤ 10 ^ l' * (d * C) ^ l' := by
      apply Nat.mul_le_mul _ hTcard
      have : K < 10 ^ K := Nat.lt_pow_self (by norm_num)
      exact le_trans this.le (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h3 : 10 ^ l' * (d * C) ^ l' = (10 * d * C) ^ l' := by
      rw [← mul_pow]; ring_nf
    have h4 : (10 * d * C) ^ l' < m ^ l' := Nat.pow_lt_pow_left hcard (by omega)
    omega
  set ρ : ℝ := lam d * d / (m : ℝ) ^ l' with hρ
  have hmpos : (0 : ℝ) < (m : ℝ) ^ l' := by positivity
  have hρpos : 0 < ρ := by
    rw [hρ]; have : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  have hsum : ∑ i ∈ s, 2 * (ρ + ρ) / ((i.1 : ℕ) : ℝ) < lam d := by
    have hle : ∀ i ∈ s, 2 * (ρ + ρ) / ((i.1 : ℕ) : ℝ) ≤ 2 * ρ := by
      intro i hi
      have hr : (2 : ℝ) ≤ ((i.1 : ℕ) : ℝ) := by
        have := (Finset.mem_Icc.1 (Finset.mem_product.1 hi).1).1
        exact_mod_cast this
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    calc ∑ i ∈ s, 2 * (ρ + ρ) / ((i.1 : ℕ) : ℝ) ≤ ∑ i ∈ s, 2 * ρ := Finset.sum_le_sum hle
      _ = (s.card : ℝ) * (2 * ρ) := by simp
      _ < lam d := by
        rw [hρ]
        have hk : ((2 * d * s.card : ℕ) : ℝ) < ((m ^ l' : ℕ) : ℝ) := by exact_mod_cast hkey
        push_cast at hk
        have : (s.card : ℝ) * (2 * (lam d * d / (m : ℝ) ^ l')) =
            lam d * (2 * d * s.card) / (m : ℝ) ^ l' := by
          field_simp
        rw [this, div_lt_iff₀ hmpos]
        nlinarith
  obtain ⟨a0, ha0, hav⟩ := two_stage_choice s
    (fun i => 2 * lam d * (i.2.2.2.1 : ℝ) - 0.9 * (i.2.1 : ℝ)
      - lam d * (i.2.2.2.2.1 : ℝ) / (m : ℝ) ^ l'
      - (if i.2.2.2.2.2 then ((d : ℝ) - (i.1 : ℝ) - (i.2.2.1 : ℝ) + (i.1 : ℝ) * mu d) else 0))
    (fun i => ((i.1 : ℕ) : ℝ))
    (fun i hi => by
      have := (Finset.mem_Icc.1 (Finset.mem_product.1 hi).1).1
      have : (2 : ℝ) ≤ ((i.1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith)
    ρ ρ (lam d) hρpos hρpos.le hlampos hsum
  refine ⟨a0, ha0.1, ha0.2, ρ, hρpos, l', ?_⟩
  clear_value s Tn l' K N0
  intro k hk r j j' hr hjj' hrj l hl0 hl σ hσ
  obtain ⟨q, rfl⟩ : ∃ q, k = q + l' := ⟨k - l', by omega⟩
  obtain ⟨σ', hσ', hlo, hhi⟩ := claim_separation_exists_top m hm2 E hlt r l' q σ hσ
  have hσT : σ' ∈ Tn := by rw [hTn]; exact nfold_mono_le (digitSet m E l') (claim_separation_exists_zero_mem m E h0 l') (by omega : r ≤ d) hσ'
  have hr2 : r ∈ Finset.Icc 2 d := Finset.mem_Icc.2 ⟨hr, by omega⟩
  have hj : j ∈ Finset.range (d + 1) := Finset.mem_range.2 (by omega)
  have hj' : j' ∈ Finset.range (d + 1) := Finset.mem_range.2 (by omega)
  have hlmem : l ∈ Finset.Icc 0 (lmax d) := Finset.mem_Icc.2 ⟨hl0, hl⟩
  -- the distance bound
  have hdist : |lam d * (σ' : ℝ) / (m : ℝ) ^ l' - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l')| ≤ ρ := by
    have hM : (0 : ℝ) < (m : ℝ) ^ q := by positivity
    have hlo' : (σ' : ℝ) * (m : ℝ) ^ q ≤ σ := by exact_mod_cast hlo
    have hhi' : (σ : ℝ) ≤ σ' * (m : ℝ) ^ q + r * (m : ℝ) ^ q := by exact_mod_cast hhi
    have hrd : (r : ℝ) ≤ d := by exact_mod_cast (by omega : r ≤ d)
    have e : lam d * (σ' : ℝ) / (m : ℝ) ^ l' - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l')
        = - (lam d * ((σ : ℝ) - σ' * (m : ℝ) ^ q) / ((m : ℝ) ^ q * (m : ℝ) ^ l')) := by
      rw [pow_add]; field_simp; ring
    rw [e, abs_neg, abs_of_nonneg (by
      apply div_nonneg _ (by positivity)
      exact mul_nonneg hlampos.le (by linarith))]
    rw [hρ, div_le_div_iff₀ (by positivity) hmpos]
    have : lam d * ((σ : ℝ) - σ' * (m : ℝ) ^ q) ≤ lam d * (r * (m : ℝ) ^ q) :=
      mul_le_mul_of_nonneg_left (by linarith) hlampos.le
    have h5 : lam d * (r * (m : ℝ) ^ q) ≤ lam d * (d * (m : ℝ) ^ q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrd hM.le) hlampos.le
    have hmm : 0 ≤ (m : ℝ) ^ l' := hmpos.le
    calc lam d * ((σ : ℝ) - σ' * (m : ℝ) ^ q) * (m : ℝ) ^ l'
        ≤ lam d * (d * (m : ℝ) ^ q) * (m : ℝ) ^ l' :=
          mul_le_mul_of_nonneg_right (this.trans h5) hmm
      _ = lam d * d * ((m : ℝ) ^ q * (m : ℝ) ^ l') := by ring
  constructor
  · have hmem : ((r, j, j', l, σ', false) : ℕ × ℕ × ℕ × ℤ × ℕ × Bool) ∈ s := by
      rw [hs]; simp only [Finset.mem_product]
      exact ⟨hr2, hj, hj', hlmem, hσT, Finset.mem_univ _⟩
    have := hav _ hmem (2 * lam d * (l : ℝ) - 0.9 * (j : ℝ) - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l') - 0)
      (by
        simp only [Bool.false_eq_true, ↓reduceIte]
        have e : 2 * lam d * (l : ℝ) - 0.9 * (j : ℝ) - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l') - 0
            - (2 * lam d * (l : ℝ) - 0.9 * (j : ℝ) - lam d * (σ' : ℝ) / (m : ℝ) ^ l' - 0)
            = lam d * (σ' : ℝ) / (m : ℝ) ^ l' - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l') := by ring
        rw [e]; exact hdist)
    simp only [Bool.false_eq_true, ↓reduceIte] at this
    have e : 2 * lam d * (l : ℝ) - 0.9 * (j : ℝ) - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l') - 0 -
        (r : ℝ) * a0 = 2 * lam d * (l : ℝ) - (r : ℝ) * a0 - 0.9 * (j : ℝ)
          - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l') := by ring
    rw [e] at this
    exact this
  · have hmem : ((r, j, j', l, σ', true) : ℕ × ℕ × ℕ × ℤ × ℕ × Bool) ∈ s := by
      rw [hs]; simp only [Finset.mem_product]
      exact ⟨hr2, hj, hj', hlmem, hσT, Finset.mem_univ _⟩
    have := hav _ hmem (2 * lam d * (l : ℝ) - 0.9 * (j : ℝ) - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l')
        - ((d : ℝ) - (r : ℝ) - (j' : ℝ) + (r : ℝ) * mu d))
      (by
        simp only [↓reduceIte]
        have e : 2 * lam d * (l : ℝ) - 0.9 * (j : ℝ) - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l')
            - ((d : ℝ) - (r : ℝ) - (j' : ℝ) + (r : ℝ) * mu d)
            - (2 * lam d * (l : ℝ) - 0.9 * (j : ℝ) - lam d * (σ' : ℝ) / (m : ℝ) ^ l'
              - ((d : ℝ) - (r : ℝ) - (j' : ℝ) + (r : ℝ) * mu d))
            = lam d * (σ' : ℝ) / (m : ℝ) ^ l' - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l') := by ring
        rw [e]; exact hdist)
    simp only [↓reduceIte] at this
    have e : 2 * lam d * (l : ℝ) - 0.9 * (j : ℝ) - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l')
        - ((d : ℝ) - (r : ℝ) - (j' : ℝ) + (r : ℝ) * mu d) - (r : ℝ) * a0 =
        2 * lam d * (l : ℝ) - (r : ℝ) * a0 - 0.9 * (j : ℝ) - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l')
          - ((d : ℝ) - (r : ℝ) - (j' : ℝ) + (r : ℝ) * mu d) := by ring
    rw [e] at this
    exact this


/-- the `SepOK⁺` guard at a choice `pr` (with `l' ≤ k`). -/
def SepPlusAt (d : ℕ) (pr : Prm) : Prop :=
  ∃ c0 : ℝ, 0 < c0 ∧ ∃ l' : ℕ, l' ≤ pr.k ∧ SepOKPlus d pr.m pr.E pr.a0 c0 l'

/-- **PROVED**: pick a `RegimeU` statement at an offset satisfying `SepOK⁺`; the choice
satisfies the guard `SepPlusAt`. -/
theorem regimeU_pick_plus {d : ℕ} (hd : 3 ≤ d) {Φ : Prm → Prop} (h : RegimeU d Φ) :
    ∃ m E, HaightOK d m E ∧ ∃ pr : Prm, Φ pr ∧ SepPlusAt d pr ∧ pr.m = m ∧ pr.E = E ∧
      lam d ≤ pr.a0 ∧ pr.a0 ≤ 2 * lam d ∧ 1 ≤ pr.k := by
  obtain ⟨m, E, hE⟩ := claim_haight_exists d (by omega)
  obtain ⟨a0, ha1, ha2, c0, hc0, l', hs⟩ := claim_separation_plus_exists d hd m E hE
  obtain ⟨k0, hk⟩ := h m E hE a0 c0 l' ha1 ha2 hc0 (sepOK_of_plus hs)
  obtain ⟨η0, hη0, H⟩ := hk (max k0 (max l' 1)) (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨χ0, hχ0, G⟩ := H (η0 / 2) (half_pos hη0) (by linarith)
  exact ⟨m, E, hE, _, G (χ0 / 2) (half_pos hχ0) (by linarith),
    ⟨c0, hc0, l', le_trans (le_max_left _ _) (le_max_right _ _), hs⟩, rfl, rfl, ha1, ha2,
    le_trans (le_max_right _ _) (le_max_right _ _)⟩

/-- `withCP` keeps the guard. -/
theorem sepPlusAt_withCP {d : ℕ} {pr : Prm} (h : SepPlusAt d pr) (CP : ℕ) :
    SepPlusAt d (withCP pr CP) := h

/-- **Middle-layer assembly with the `SepOK⁺` guard and `C_P⁺`** (PROVED): the three family claims
may assume `SepPlusAt d pr`. -/
theorem mcIntU_of_claimsP (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (D q : ℕ)
    (hS : RegimeU d (fun pr => SepPlusAt d pr → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ForPU b d pr (fun P cts =>
        ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
        ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
        ∀ ε : (Fin q → Bool) → ℕ,
          ‖∑ x ∈ Ico a a', famF b P γ m ρ ε Rp x‖
            ≤ 4 * (b : ℝ) ^ ν * MC.modelMC (cts ν) m ρ ε γ Rp a a'
              + C * ((b : ℝ) ^ ν) ^ (1 - c))))
    (hH : RegimeU d (fun pr => SepPlusAt d pr → ∃ p : ℕ, 1 ≤ p ∧ ∃ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧
      ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun P cts => CPOKM b P (cts 0).pr.CP → ∃ C : ℝ, 0 ≤ C ∧
        ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
        ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
        ∀ ε : (Fin q → Bool) → ℕ, ∃ N ≤ Nmax, ∃ ms : MSched (cts ν).H N q,
          (cts ν).SchedOK ms.s ∧ (MC.modelMC (cts ν) m ρ ε γ Rp a a') ^ p
            ≤ C * MC.termP (cts ν) m ρ ms ε γ Rp + C * ((b : ℝ) ^ ν) ^ (-c))))
    (hL : RegimeU d (fun pr => SepPlusAt d pr → ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
        ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q,
          (cts ν).SchedOK ms.s → MC.termP (cts ν) m ρ ms ε γ Rp ≤ C * ((b : ℝ) ^ ν) ^ (-c)))) :
    MCIntU b d γ D q := by
  obtain ⟨m, E, hE, pr, ⟨hS1, hH1, hL1⟩, hsp, hm, hEE, ha1, ha2, hk⟩ :=
    regimeU_pick_plus hd (regimeU_and hS (regimeU_and hH hL))
  obtain ⟨c1, hc1, ηS, hηS, FS⟩ := hS1 hsp
  obtain ⟨p, hp, Nmax, c2, hc2, ηH, hηH, FH⟩ := hH1 hsp
  obtain ⟨c3, hc3, ηL, hηL, FL'⟩ := hL1 hsp Nmax
  have hc' : 0 < min c2 c3 := lt_min hc2 hc3
  set η := min ηS (min ηH ηL) with hηdef
  have hη : 0 < η := lt_min hηS (lt_min hηH hηL)
  refine ⟨min c1 (min c2 c3 / p), lt_min hc1 (div_pos hc' (by exact_mod_cast hp)), η, hη, ?_⟩
  intro P hPd hlead
  obtain ⟨CP0, hCP0⟩ := claim_CP_exists b hb P
  set CP := CP0 + P.natDegree with hCPdef
  have hCP : CPOK b P CP := cpok_add b (by omega) P CP0 _ hCP0
  have hCPM : CPOKM b P CP := cpokM_of_cpok b P CP0 hCP0
  have hd' : 3 ≤ P.natDegree := hPd ▸ hd
  have hE' : HaightOK P.natDegree (withCP pr CP).m (withCP pr CP).E := by
    show HaightOK P.natDegree pr.m pr.E
    rw [hm, hEE, hPd]; exact hE
  have ha1' : lam P.natDegree ≤ (withCP pr CP).a0 := by
    show lam P.natDegree ≤ pr.a0
    rw [hPd]; exact ha1
  have ha2' : (withCP pr CP).a0 ≤ 2 * lam P.natDegree := by
    show pr.a0 ≤ 2 * lam P.natDegree
    rw [hPd]; exact ha2
  obtain ⟨ν1, bands, hbands⟩ := claim_bands_exist b hb P hd' (withCP pr CP) hE' ha1' ha2' hk
  obtain ⟨C1, hC1, ν01, hS'⟩ := FS P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, ν02, hH'⟩ := FH P hPd hlead CP hCP ν1 bands hbands hCPM
  obtain ⟨C3, hC3, ν03, hL'⟩ := FL' P hPd hlead CP hCP ν1 bands hbands
  refine ⟨4 * (C2 * C3 + C2) ^ ((p : ℝ)⁻¹) + C1, max ν01 (max ν02 ν03), ?_⟩
  intro ν hν a a' ha ha' R hR mm hm1 hm2 ρ hρ hρb ε
  have hν1 : ν01 ≤ ν := by omega
  have hν2 : ν02 ≤ ν := by omega
  have hν3 : ν03 ≤ ν := by omega
  have hX : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hF : FamOK b ν η mm ρ := ⟨hm1, hm2, hρ, hρb⟩
  have eS : η ≤ ηS := by rw [hηdef]; exact min_le_left _ _
  have eH : η ≤ ηH := by rw [hηdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have eL : η ≤ ηL := by rw [hηdef]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hFS : FamOK b ν ηS mm ρ := famOK_mono (by omega) eS hF
  have hFH : FamOK b ν ηH mm ρ := famOK_mono (by omega) eH hF
  have hFL : FamOK b ν ηL mm ρ := famOK_mono (by omega) eL hF
  have h1 := hS' ν hν1 a a' ha ha' R hR mm ρ hFS ε
  obtain ⟨N, hN, ms, hms, h2⟩ := hH' ν hν2 a a' ha ha' R hR mm ρ hFH ε
  have h3 := hL' ν hν3 R hR mm ρ hFL ε N hN ms hms
  have h2' : (MC.modelMC (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) mm ρ ε γ R a a') ^ p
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

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.sepOK_of_plus
#print axioms H4P.HL.UR.DC.IntMC.claim_separation_plus_exists
#print axioms H4P.HL.UR.DC.IntMC.regimeU_pick_plus
#print axioms H4P.HL.UR.DC.IntMC.sepPlusAt_withCP
#print axioms H4P.HL.UR.DC.IntMC.mcIntU_of_claimsP
