import DigitSums.H4P.SpecD5.WinAC_Mult

/-!
# H4P.SpecD5.WinAC_Transfer — `lem:appJ-transfer` (Paper 4 v8, App. L, l.1522–1530)

Abstract form, as `appJ_top`: `p = b^{μ-L}`, `n = b^L`, `p = n²m` (i.e. `μ ≥ 3L`), so
`b^μ = pn`, `b^ν = pn²`; `c(u) = ⌊(Q(u) mod pn²)/(pn)⌋`, `κ(u) = Q'(u) mod n`;
`g₁ = gcd(2A, n)`, hypothesis `gcd(2A, n²) ∣ n`;
`K = {κ ∈ [0,n) : g₁ ∣ κ - B}` (`= {B + g₁j mod n : 0 ≤ j < n/g₁}`, `|K| = n/g₁`).
Sum form of the paper's inequality (multiply both sides of the paper by `pn`):
`∑_{0≤u<pn} Ψ(c(u), κ(u)) ≤ (1 + 4τ(n)) · m g₁ n · ∑_{κ∈K} ∑_{0≤c<n} Ψ(c, κ)`,
which is `E_u Ψ ≤ (1+4τ(n)) E_{κ∈K} E_c Ψ` since `pn = n³m` and `|K|·n = n²/g₁`.
No `sorry`.
-/

open Finset

namespace H4P.SpecD5.WinAC

open H4P.SpecD5 H4P.SpecD5.WindowNodes

/-- `∑_{0≤u<pn} Φ(u) = ∑_{0≤a<p} ∑_{0≤v<n} Φ(a + pv)`. -/
lemma sum_Ico_mul {M : Type*} [AddCommMonoid M] (p n : ℕ) (hp : 0 < p) (Φ : ℤ → M) :
    ∑ u ∈ Ico (0 : ℤ) ((p : ℤ) * n), Φ u = ∑ a ∈ Ico (0 : ℤ) p, ∑ v ∈ Ico (0 : ℤ) n, Φ (a + p * v) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun x => x.1 + p * x.2) (fun u => (u % p, u / p)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_Ico] at hx ⊢
    constructor
    · nlinarith
    · nlinarith
  · intro u hu
    simp only [Finset.mem_product, Finset.mem_Ico] at hu ⊢
    refine ⟨⟨Int.emod_nonneg _ hpz.ne', Int.emod_lt_of_pos _ hpz⟩,
      Int.ediv_nonneg hu.1 hpz.le, ?_⟩
    rw [Int.ediv_lt_iff_lt_mul hpz]; linarith [mul_comm (p : ℤ) n]
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_Ico] at hx
    ext
    · simp only
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hx.1.1 hx.1.2]
    · simp only
      rw [Int.add_mul_ediv_left _ _ hpz.ne', Int.ediv_eq_zero_of_lt hx.1.1 hx.1.2, zero_add]
  · intro u _
    simp only
    linarith [Int.mul_ediv_add_emod u p]
  · intro x _; rfl

/-- Fiberwise counting: `∑_{v∈s} G(f v) ≤ (max fiber) · ∑_{c∈t} G c` for `G ≥ 0`. -/
lemma sum_comp_le_fiber (s t : Finset ℤ) (f : ℤ → ℤ) (hf : ∀ v ∈ s, f v ∈ t) (G : ℤ → ℝ)
    (hG : ∀ c, 0 ≤ G c) (K : ℕ) (hK : ∀ c ∈ t, (s.filter (fun v => f v = c)).card ≤ K) :
    ∑ v ∈ s, G (f v) ≤ K * ∑ c ∈ t, G c := by
  rw [← Finset.sum_fiberwise_of_maps_to hf, Finset.mul_sum]
  apply Finset.sum_le_sum; intro c hc
  have : ∑ v ∈ s with f v = c, G (f v) = (s.filter (fun v => f v = c)).card * G c := by
    rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.1 hv).2]), Finset.sum_const,
      nsmul_eq_mul]
  rw [this]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK c hc) (hG c)

/-- `c(u) = ⌊(Q(u) mod pn²)/(pn)⌋`. -/
def cTop (p n A B C u : ℤ) : ℤ := quadZ A B C u % (p * (n * n)) / (p * n)

/-- `K = {κ ∈ [0,n) : g₁ ∣ κ - B}`. -/
def Kset (n g₁ B : ℤ) : Finset ℤ := (Ico 0 n).filter (fun κ => g₁ ∣ κ - B)

/-- **`lem:appJ-transfer`** (sum form; see the module docstring). -/
theorem appJ_transfer (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (A B C : ℤ)
    (hg : (Int.gcd (2 * A) ((n : ℤ) * n) : ℤ) ∣ n)
    (Ψ : ℤ → ℤ → ℝ) (hΨ : ∀ c κ, 0 ≤ Ψ c κ) :
    ∑ u ∈ Ico (0 : ℤ) ((n * n * m : ℕ) * n),
        Ψ (cTop ((n * n * m : ℕ) : ℤ) n A B C u) ((2 * A * u + B) % n) ≤
      (1 + 4 * (n.divisors.card : ℝ)) * (m * Int.gcd (2 * A) n * n) *
        ∑ κ ∈ Kset n (Int.gcd (2 * A) n) B, ∑ c ∈ Ico (0 : ℤ) n, Ψ c κ := by
  set p : ℕ := n * n * m with hpdef
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn
  have hpos : 0 < p := by positivity
  have hpz : (0 : ℤ) < p := by exact_mod_cast hpos
  have hnn : ((n : ℤ) * n) ∣ (p : ℤ) := ⟨m, by simp [hpdef]⟩
  set S : ℤ → ℝ := fun κ => ∑ c ∈ Ico (0 : ℤ) n, Ψ c κ with hS
  have hS0 : ∀ κ, 0 ≤ S κ := fun κ => Finset.sum_nonneg (fun c _ => hΨ c κ)
  set Nf : ℤ → ℝ := fun kb => ((multSet n kb).card : ℝ) with hNf
  -- Step 1: split `u = ū + pv`, and bound each fiber
  rw [sum_Ico_mul p n hpos]
  have step1 : ∀ ub : ℤ, ∑ v ∈ Ico (0 : ℤ) n,
      Ψ (cTop p n A B C (ub + p * v)) ((2 * A * (ub + p * v) + B) % n) ≤
      Nf ((2 * A * ub + B) % (n * n)) * S ((2 * A * ub + B) % n) := by
    intro ub
    have htop := fun v => appJ_top (p : ℤ) n hpz hnz hnn A B C ub v
    have hrw : ∀ v ∈ Ico (0 : ℤ) n,
        Ψ (cTop p n A B C (ub + p * v)) ((2 * A * (ub + p * v) + B) % n) =
        (fun c => Ψ c ((2 * A * ub + B) % n))
          ((fun v => (quadZ A B C ub / p % (n * n) + (2 * A * ub + B) % (n * n) * v) % (n * n) / n) v) := by
      intro v _
      simp only [cTop]
      rw [(htop v).1, (htop v).2]
    rw [Finset.sum_congr rfl hrw]
    have hnn0 : (0 : ℤ) < n * n := mul_pos hnz hnz
    have := sum_comp_le_fiber (Ico (0 : ℤ) n) (Ico (0 : ℤ) n)
      (fun v => (quadZ A B C ub / p % (n * n) + (2 * A * ub + B) % (n * n) * v) % (n * n) / n)
      (by
        intro v _
        simp only [Finset.mem_Ico]
        have h0 := Int.emod_nonneg (quadZ A B C ub / p % (n * n) + (2 * A * ub + B) % (n * n) * v)
          hnn0.ne'
        have h1 := Int.emod_lt_of_pos (quadZ A B C ub / p % (n * n) + (2 * A * ub + B) % (n * n) * v)
          hnn0
        exact ⟨Int.ediv_nonneg h0 hnz.le, by rw [Int.ediv_lt_iff_lt_mul hnz]; exact h1⟩)
      (fun c => Ψ c ((2 * A * ub + B) % n)) (fun c => hΨ _ _)
      (multSet n ((2 * A * ub + B) % (n * n))).card
      (fun c _ => appJ_mult_a n _ _ c hnz)
    simpa [hNf, hS] using this
  -- Step 2: sum over `ū`, periodic mod `n²`
  set H : ℤ → ℝ := fun r => Nf r * S (r % n) with hH
  have hH0 : ∀ r, 0 ≤ H r := fun r => mul_nonneg (by positivity) (hS0 _)
  have hκ : ∀ ub : ℤ, (2 * A * ub + B) % n = ((2 * A * ub + B) % (n * n)) % n := by
    intro ub; rw [Int.emod_emod_of_dvd _ ⟨n, rfl⟩]
  have step2 : ∑ ub ∈ Ico (0 : ℤ) p, ∑ v ∈ Ico (0 : ℤ) n,
      Ψ (cTop p n A B C (ub + p * v)) ((2 * A * ub + p * (2 * A * v) + B) % n) ≤
      ∑ ub ∈ Ico (0 : ℤ) p, H ((2 * A * ub + B) % (n * n)) := by
    apply Finset.sum_le_sum; intro ub _
    have := step1 ub
    simp only [hH]; rw [← hκ ub]
    convert this using 3 with v _; ring_nf
  have hcongr : ∀ ub ∈ Ico (0 : ℤ) p, ∑ v ∈ Ico (0 : ℤ) n,
      Ψ (cTop p n A B C (ub + p * v)) ((2 * A * (ub + p * v) + B) % n) =
      ∑ v ∈ Ico (0 : ℤ) n,
      Ψ (cTop p n A B C (ub + p * v)) ((2 * A * ub + p * (2 * A * v) + B) % n) := by
    intro ub _; apply Finset.sum_congr rfl; intro v _; ring_nf
  rw [Finset.sum_congr rfl hcongr]
  refine le_trans step2 ?_
  have hp' : (p : ℤ) = ((n * n : ℕ) : ℤ) * m := by simp [hpdef]
  have step3 : ∑ ub ∈ Ico (0 : ℤ) p, H ((2 * A * ub + B) % (n * n)) =
      m * ∑ w ∈ Ico (0 : ℤ) (n * n), H ((2 * A * w + B) % (n * n)) := by
    rw [hp', sum_Ico_mul (n * n) m (by positivity)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w _
    have : ∀ j ∈ Ico (0 : ℤ) m, H ((2 * A * (w + ((n * n : ℕ) : ℤ) * j) + B) % (n * n)) =
        H ((2 * A * w + B) % (n * n)) := by
      intro j _
      congr 1
      have e : 2 * A * (w + ((n * n : ℕ) : ℤ) * j) + B = 2 * A * w + B + (n * n) * (2 * A * j) := by
        push_cast; ring
      rw [e, Int.add_mul_emod_self_left]
    rw [Finset.sum_congr rfl this, Finset.sum_const]
    simp
  have hcast : ((n * n : ℕ) : ℤ) = (n : ℤ) * n := by push_cast; ring
  rw [step3]
  -- Step 3: distribution of `(2Aw + B) mod n²`
  set g₂ : ℕ := Int.gcd (2 * A) ((n : ℤ) * n) with hg₂
  set g₁ : ℕ := Int.gcd (2 * A) n with hg₁
  have hg12 : g₂ = g₁ := by
    apply Nat.dvd_antisymm
    · have h1 : (g₂ : ℤ) ∣ 2 * A := Int.gcd_dvd_left _ _
      have := Int.dvd_gcd h1 hg
      exact_mod_cast this
    · have h1 : (g₁ : ℤ) ∣ 2 * A := Int.gcd_dvd_left _ _
      have h2 : (g₁ : ℤ) ∣ (n : ℤ) * n := Dvd.dvd.mul_right (Int.gcd_dvd_right _ _) _
      have := Int.dvd_gcd h1 h2
      exact_mod_cast this
  have step4 : ∑ w ∈ Ico (0 : ℤ) (n * n), H ((2 * A * w + B) % (n * n)) ≤
      g₂ * ∑ r ∈ (Ico (0 : ℤ) (n * n)).filter (fun r => (g₂ : ℤ) ∣ r - B), H r := by
    have hnn0 : (0 : ℤ) < n * n := mul_pos hnz hnz
    apply sum_comp_le_fiber (Ico (0 : ℤ) (n * n)) _ (fun w => (2 * A * w + B) % (n * n))
    · intro w _
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨Int.emod_nonneg _ hnn0.ne', Int.emod_lt_of_pos _ hnn0⟩, ?_⟩
      have h1 : (g₂ : ℤ) ∣ 2 * A := Int.gcd_dvd_left _ _
      have h2 : (g₂ : ℤ) ∣ (n : ℤ) * n := Int.gcd_dvd_right _ _
      have e := Int.mul_ediv_add_emod (2 * A * w + B) (n * n)
      have : (2 * A * w + B) % (n * n) - B = 2 * A * w - (n * n) * ((2 * A * w + B) / (n * n)) := by
        linarith
      rw [this]
      exact dvd_sub (Dvd.dvd.mul_right h1 _) (Dvd.dvd.mul_right h2 _)
    · exact hH0
    · intro r _
      have hcount := count_lin (n * n) (by positivity) (2 * A) (r - B)
      have hsub : (Ico (0 : ℤ) (n * n)).filter (fun w => (2 * A * w + B) % (n * n) = r) ⊆
          (Ico (0 : ℤ) ((n * n : ℕ) : ℤ)).filter
            (fun h => ((n * n : ℕ) : ℤ) ∣ h * (2 * A) - (r - B)) := by
        intro w hw
        have hw' := Finset.mem_filter.1 hw
        rw [hcast]
        refine Finset.mem_filter.2 ⟨hw'.1, ?_⟩
        have e := Int.mul_ediv_add_emod (2 * A * w + B) (n * n)
        rw [hw'.2] at e
        exact ⟨(2 * A * w + B) / (n * n), by linear_combination -e⟩
      refine le_trans (Finset.card_le_card hsub) ?_
      rw [hcast] at hcount ⊢
      simpa [hg₂, mul_comm] using hcount
  -- Step 4: split `r = κ + nh`
  have step5 : ∑ r ∈ (Ico (0 : ℤ) (n * n)).filter (fun r => (g₂ : ℤ) ∣ r - B), H r ≤
      (n * (1 + 4 * (n.divisors.card : ℝ))) * ∑ κ ∈ Kset n g₁ B, S κ := by
    rw [Finset.sum_filter, sum_Ico_mul n n hn, Kset, Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_le_sum; intro κ hκm
    have hκr := Finset.mem_Ico.1 hκm
    have hrw : ∀ h ∈ Ico (0 : ℤ) n,
        (if (g₂ : ℤ) ∣ κ + n * h - B then H (κ + n * h) else 0) =
        if (g₁ : ℤ) ∣ κ - B then Nf (κ + n * h) * S κ else 0 := by
      intro h _
      have hmod : (κ + n * h) % n = κ := by
        rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hκr.1 hκr.2]
      have hiff : (g₂ : ℤ) ∣ κ + n * h - B ↔ (g₁ : ℤ) ∣ κ - B := by
        rw [hg12]
        have hg1n : (g₁ : ℤ) ∣ n := Int.gcd_dvd_right _ _
        have e : κ + n * h - B = (κ - B) + n * h := by ring
        rw [e]
        exact (dvd_add_left (Dvd.dvd.mul_right hg1n h))
      simp only [hH, hmod]
      by_cases hc : (g₁ : ℤ) ∣ κ - B
      · rw [if_pos (hiff.2 hc), if_pos hc]
      · rw [if_neg (fun h' => hc (hiff.1 h')), if_neg hc]
    rw [Finset.sum_congr rfl hrw]
    by_cases hc : (g₁ : ℤ) ∣ κ - B
    · simp only [if_pos hc]
      rw [← Finset.sum_mul]
      have hb := appJ_mult_b n hn κ
      have hb' : ∑ h ∈ Ico (0 : ℤ) n, Nf (κ + n * h) ≤ n * (1 + 4 * (n.divisors.card : ℝ)) := by
        simp only [hNf]
        exact_mod_cast hb
      exact mul_le_mul_of_nonneg_right hb' (hS0 κ)
    · simp [if_neg hc]
  have hsum0 : 0 ≤ ∑ r ∈ (Ico (0 : ℤ) (n * n)).filter (fun r => (g₂ : ℤ) ∣ r - B), H r :=
    Finset.sum_nonneg (fun r _ => hH0 r)
  calc (m : ℝ) * ∑ w ∈ Ico (0 : ℤ) (n * n), H ((2 * A * w + B) % (n * n))
      ≤ m * (g₂ * ∑ r ∈ (Ico (0 : ℤ) (n * n)).filter (fun r => (g₂ : ℤ) ∣ r - B), H r) :=
        mul_le_mul_of_nonneg_left step4 (by positivity)
    _ ≤ m * (g₂ * ((n * (1 + 4 * (n.divisors.card : ℝ))) * ∑ κ ∈ Kset n g₁ B, S κ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left step5 (by positivity)
    _ = (1 + 4 * (n.divisors.card : ℝ)) * (m * g₁ * n) * ∑ κ ∈ Kset n g₁ B, S κ := by
        rw [hg12]; ring

end H4P.SpecD5.WinAC
