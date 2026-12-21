import DigitSums.H1.D1220.B3PCFCore

/-!
# D1220 / (b3): PCF-7b, `pcf_core` (assembly of `pcf_approx`, `cell_part`, `jump_part`)
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

theorem E2_bound {β : Type*} (fs : List β) (nonex : β → Prop) (near : β → ℕ → Prop)
    (term : β → ℕ → ℝ) (ε K c : ℝ) (hε : 0 ≤ ε) (hK : (fs.length : ℝ) ≤ K) (hc : c = 2 + ε * K)
    (cell : ℕ → Prop) (hp : β → ℕ → ℝ) (hhp : ∀ p m', hp p m' = if cell m' ∧ near p m' then 1 else 0)
    (Em : ℕ → ℂ) (m : ℕ)
    (hEm : ‖Em m‖ ≤ if cell m then (fs.map fun p => term p m).sum else 0)
    (hterm : ∀ p ∈ fs, term p m ≤ if nonex p then (if near p m then 2 else ε) else 0)
    (hex : ∃ p0 ∈ fs, nonex p0 ∧ near p0 m) (hE0 : ¬ cell m → Em m = 0) :
    ‖Em m‖ ≤ (fs.map fun p => (if nonex p then c else 0) * hp p m).sum := by
  simp only [hhp]
  have hnn : ∀ q ∈ fs, 0 ≤ (if nonex q then c else 0) * (if cell m ∧ near q m then (1 : ℝ) else 0) := by
    intro q _
    have hc0 : 0 ≤ c := by
      rw [hc]
      have : (0 : ℝ) ≤ K := (Nat.cast_nonneg _).trans hK
      positivity
    refine mul_nonneg ?_ ?_ <;> split_ifs <;> simp [hc0]
  by_cases hcell : cell m
  · rw [if_pos hcell] at hEm
    obtain ⟨p0, hp0, hn0, hnr0⟩ := hex
    refine hEm.trans ?_
    have h1 := sum_term_le fs (fun p => term p m) nonex (fun p => near p m) ε hε hterm K hK p0 hp0 hn0 hnr0
    refine h1.trans (le_of_eq ?_)
    rw [hc, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    by_cases h1 : nonex p <;> by_cases h2 : near p m <;> simp [h1, h2, hcell]
  · rw [hE0 hcell, norm_zero]
    exact List.sum_nonneg fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact hnn q hq

theorem pcf_core (b r n l N Dth : ℕ) (hb : 2 ≤ b) (f : TwCyl) (hr : 1 ≤ f.r0)
    (hrz : f.rz < b ^ l) (hlt : f.top < b ^ l)
    (hN : 1 ≤ N) (h2N : 2 * N ≤ b ^ l) (hDN : Dth ≤ N) (δ : ℝ) (hδ : 0 < δ)
    (hpres : ∀ i ∈ f.pres, l ≤ i ∧ i < n - l)
    (hruns : ∀ x ∈ f.runs, l ≤ x.1 ∧ x.1 < x.2.1 ∧ x.2.1 ≤ n - l)
    (Lo Ro U0 Q0 : ℕ) (αL : ℕ → ℂ) (w : ℕ → ℝ) (hw : ∀ u, ‖αL u‖ ≤ w u)
    (CT : ℝ)
    (hCT : ∀ (μ : ℕ → ℕ → ℝ) (Eb : ℕ → ℂ), CellBad b n l μ Eb →
      typeISum (radNat (b * r)) Eb (Finset.Ico Lo Ro) U0 Q0 αL ≤
        CT * ∑ τ ∈ Finset.range (b ^ l), ∑ ρ ∈ Finset.range (b ^ l),
          μ τ ρ * (((b ^ (n - 2 * l) : ℕ) : ℝ) + (U0 : ℝ) * Q0))
    (BJ : ℝ) (hBJ : 0 ≤ BJ)
    (hJ : ∀ j, l ≤ j → j ≤ n - l → Dth < f.r0 * b ^ (j - l) →
      typeIAbs (radNat (b * r))
        (fun m => if (m / b ^ (n - l) = f.top ∧ m % b ^ l = f.rz) ∧ ¬ FarJ b f.r0 j δ m then 1 else 0)
        (Finset.Ico Lo Ro) U0 Q0 w ≤ BJ) :
    ∃ (L : List (ℕ × List (ℂ × ℝ))) (fs : List (Prof2 × ℕ)),
      L.length ≤ f.pres.card + 3 * f.runs.length ∧
      fs.length ≤ f.pres.card + 2 * f.runs.length ∧
      (∀ p ∈ fs, l ≤ p.2 ∧ p.2 ≤ n - l) ∧
      (∀ q ∈ L, l ≤ q.1 ∧ q.1 ≤ n - l) ∧
      (∀ q ∈ L, ∀ p ∈ q.2, ∃ c : ℤ, |(c : ℝ)| ≤ f.r0 * N ∧
        p.2 = (c : ℝ) / ((f.r0 : ℝ) * (b : ℝ) ^ q.1)) ∧
      massT (prodList (L.map Prod.snd)) ≤
        ((f.r0 : ℝ) * (3 + 2 * Real.log N)) ^ (f.pres.card + 2 * f.runs.length) ∧
      typeISum (radNat (b * r))
        (fun m => f.eval b n l m -
          (((prodList (L.map Prod.snd)).map fun p => p.1 * expCell b n l f p.2 m).sum))
        (Finset.Ico Lo Ro) U0 Q0 αL ≤
      CT * (((f.pres.card + 2 * f.runs.length : ℕ) : ℝ) * (2 * Real.pi * δ + 2 / (N * δ))) *
          (((b ^ (n - 2 * l) : ℕ) : ℝ) + (U0 : ℝ) * Q0) +
        (2 + (2 * Real.pi * δ + 2 / (N * δ)) * ((f.pres.card + 2 * f.runs.length : ℕ) : ℝ)) *
          (((f.pres.card + 2 * f.runs.length : ℕ) : ℝ) * BJ) := by
  obtain ⟨L, fs, hLlen, hfslen, hfsc, hLsc, hLfreq, hmass, hpt⟩ :=
    pcf_approx b n l N Dth hb f hr hrz hN h2N hDN δ hδ hpres hruns
  refine ⟨L, fs, hLlen, hfslen, hfsc, hLsc, hLfreq, hmass, ?_⟩
  generalize prodList (L.map Prod.snd) = Θ at hpt ⊢
  set ε : ℝ := 2 * Real.pi * δ + 2 / (N * δ) with hε
  set K : ℝ := ((f.pres.card + 2 * f.runs.length : ℕ) : ℝ) with hK
  have hε0 : 0 ≤ ε := by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have := Real.pi_pos
    rw [hε]; positivity
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hfsK : (fs.length : ℝ) ≤ K := by rw [hK]; exact_mod_cast hfslen
  have hE0 : ∀ m, ¬ (m / b ^ (n - l) = f.top ∧ m % b ^ l = f.rz) →
      f.eval b n l m - ((Θ.map fun p => p.1 * expCell b n l f p.2 m).sum) = 0 := by
    intro m hm
    have := hpt m
    rw [if_neg hm] at this
    exact norm_le_zero_iff.mp this
  refine (typeISum_split_pred (radNat (b * r))
    (fun m => f.eval b n l m - ((Θ.map fun p => p.1 * expCell b n l f p.2 m).sum))
    (fun m => ∀ p ∈ fs, ¬ (f.r0 * b ^ (p.2 - l) ≤ Dth) → FarJ b f.r0 p.2 δ m)
    (Finset.Ico Lo Ro) U0 Q0 αL).trans (add_le_add ?_ ?_)
  · refine cell_part b r n l hb f.top f.rz hlt hrz (K * ε) (mul_nonneg hK0 hε0) _ ?_ Lo Ro U0 Q0 αL CT hCT
    intro m
    beta_reduce
    by_cases hc : m / b ^ (n - l) = f.top ∧ m % b ^ l = f.rz
    · rw [if_pos hc]
      by_cases hA : ∀ p ∈ fs, ¬ (f.r0 * b ^ (p.2 - l) ≤ Dth) → FarJ b f.r0 p.2 δ m
      · rw [if_pos hA]
        refine (hpt m).trans ?_
        rw [if_pos hc]
        refine (list_sum_le_len_mul fs _ ε fun p hp => ?_).trans ?_
        · split_ifs with h1 h2
          · exact hε0
          · exact le_rfl
          · exfalso; exact h2 (hA p hp h1)
        · exact mul_le_mul_of_nonneg_right hfsK hε0
      · rw [if_neg hA, norm_zero]; exact mul_nonneg hK0 hε0
    · rw [if_neg hc]
      split_ifs <;> simp [hE0 m hc]
  · have hc0 : 0 ≤ 2 + ε * K := by positivity
    refine jump_part (radNat (b * r)) fs (fun p => ¬ (f.r0 * b ^ (p.2 - l) ≤ Dth))
      (fun p m => if (m / b ^ (n - l) = f.top ∧ m % b ^ l = f.rz) ∧ ¬ FarJ b f.r0 p.2 δ m then 1 else 0)
      (2 + ε * K) BJ K hc0 hfsK hBJ (Finset.Ico Lo Ro) U0 Q0 w ?_ _ αL hw ?_
    · intro p hp hn
      have := hfsc p hp
      exact hJ p.2 this.1 this.2 (by omega)
    · intro m _
      by_cases hA : ∀ p ∈ fs, ¬ (f.r0 * b ^ (p.2 - l) ≤ Dth) → FarJ b f.r0 p.2 δ m
      · rw [if_pos hA, norm_zero]
        refine List.sum_nonneg fun x hx => ?_
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
        refine mul_nonneg ?_ ?_ <;> split_ifs <;> simp [hc0]
      · rw [if_neg hA]
        push_neg at hA
        obtain ⟨p0, hp0, hn0, hf0⟩ := hA
        exact E2_bound fs (fun p => ¬ (f.r0 * b ^ (p.2 - l) ≤ Dth))
          (fun p m => ¬ FarJ b f.r0 p.2 δ m)
          (fun p m => if f.r0 * b ^ (p.2 - l) ≤ Dth then 0 else (if FarJ b f.r0 p.2 δ m then ε else 2))
          ε K (2 + ε * K) hε0 hfsK rfl (fun m => m / b ^ (n - l) = f.top ∧ m % b ^ l = f.rz)
          (fun p m => if (m / b ^ (n - l) = f.top ∧ m % b ^ l = f.rz) ∧ ¬ FarJ b f.r0 p.2 δ m then 1 else 0)
          (fun p m' => by split_ifs <;> simp_all)
          (fun m => f.eval b n l m - ((Θ.map fun p => p.1 * expCell b n l f p.2 m).sum)) m (by convert hpt m)
          (fun p _ => by split_ifs <;> simp_all) ⟨p0, hp0, not_le.mpr hn0, hf0⟩ (hE0 m)

end D1220.B3
