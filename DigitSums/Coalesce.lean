import DigitSums.ForcingBlocks

/-!
# Paper IV, Lemma `lem:coalesce`: coalescing blocks

Paper: `papers/paper-IV-progressions/long_progressions.tex`, Section `sec:carrylemma`,
Lemma `lem:coalesce`.

On a block of `r` levels with fixed digits `β_j^{blk} ∈ [0, 2^r)` of the `β_j`, a content
`U ∈ [0, 2^r)^t` is *coalescing* if every `V_j = (W c_j · U + β_j^{blk}) mod 2^r` lies in
`[A_t + 1, 2^r - A_t - 2]` (`IsCoalescing`). Then:
(a) the carry leaving a coalescing block, `⌊(W c_j · U + β_j^{blk} + κ)/2^r⌋`, does not depend on
the entering carry `κ ∈ [-A_t - 1, A_t + 1]` (`coalesce_carry`);
(b) if `2^r ≥ 2m(2 A_t + 2 C₀ + 3)` (which `r = ⌈log₂(2m(2tC₀W + 2C₀ + 3))⌉` gives) and the exact
power of `2` dividing `W` is at most `2` (true for `W = ∏_{p ≤ w} p`), at least half of all
`U ∈ [0, 2^r)^t` are coalescing (`coalesce_half`).

The proof of (b) is the paper's in a slightly different arrangement: instead of the uniform
distribution of `W c_j · U mod 2^r` on the multiples of `g_j`, one coordinate `e₀` with
`c_{j, e₀} ≠ 0` is varied with the others fixed; `x ↦ (K + a x) mod 2^r`, `a = W c_{j, e₀}`, takes
each value of one residue class modulo `2^v`, `2^v ∥ a`, exactly `2^v` times when `v ≤ r` (when
`v > r` there are at most `2^r ≤ 2^v` values of `x` at all), so at most
`2 A_t + 1 + 2^v ≤ 2 A_t + 1 + 2 C₀` values of `x` are bad for the form `j` (`card_bad_le`). The
proportion of non-coalescing `U` for one form is therefore at most `(2 A_t + 1 + 2 C₀)/2^r`,
slightly better than the paper's `(2 A_t + 2 + 2 C₀)/2^{r₁}`.
-/

namespace DigitSums

open Finset

/-! ### (a) -/

/-- **Lemma `lem:coalesce`, first claim**: if `A + 1 ≤ X mod R ≤ R - A - 2` and `|κ| ≤ A + 1`, then
`⌊(X + κ)/R⌋ = ⌊X/R⌋`. -/
theorem coalesce_carry {X κ R A : ℤ} (hR : 0 < R) (h1 : A + 1 ≤ X % R) (h2 : X % R ≤ R - A - 2)
    (hκ : |κ| ≤ A + 1) : (X + κ) / R = X / R := by
  have hκ' := abs_le.1 hκ
  have e : X + κ = (X % R + κ) + R * (X / R) := by have := Int.emod_add_ediv_mul X R; linarith
  rw [e, Int.add_mul_ediv_left _ _ hR.ne', Int.ediv_eq_zero_of_lt (by linarith) (by linarith),
    zero_add]

/-! ### (b): one coordinate -/

/-- At most `⌈ℓ/g⌉` integers `w ∈ [0, ℓ)` lie in one residue class mod `g` (used with
`ℓ = 2A + 2`). -/
theorem card_residue_interval_le {g : ℕ} (hg : 0 < g) (c ℓ : ℕ) :
    ((range ℓ).filter (fun w => w % g = c % g)).card ≤ (ℓ + g - 1) / g := by
  classical
  have hsub : (range ℓ).filter (fun w => w % g = c % g) ⊆
      (range ((ℓ + g - 1) / g)).image (fun k => c % g + g * k) := by
    intro w hw
    simp only [mem_filter, mem_range] at hw
    simp only [mem_image, mem_range]
    refine ⟨w / g, ?_, ?_⟩
    · have hℓ : 1 ≤ ℓ := by omega
      rw [show ℓ + g - 1 = (ℓ - 1) + g * 1 by omega, Nat.add_mul_div_left _ _ hg]
      have := Nat.div_le_div_right (c := g) (show w ≤ ℓ - 1 by omega)
      omega
    · rw [← hw.2]; exact Nat.mod_add_div w g
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))

/-- The bad values: `(K + a x) mod 2^r` outside `[A + 1, 2^r - A - 2]`. -/
def IsBad (r A : ℕ) (K a : ℤ) (x : ℕ) : Prop :=
  ¬ ((A : ℤ) + 1 ≤ (K + a * x) % 2 ^ r ∧ (K + a * x) % 2 ^ r ≤ 2 ^ r - A - 2)

instance (r A : ℕ) (K a : ℤ) (x : ℕ) : Decidable (IsBad r A K a x) := by
  unfold IsBad; infer_instance

/-- **One coordinate**: for `a = 2^v o` with `o` odd, at most `2A + 1 + 2^v` of the `x < 2^r`
are bad. -/
theorem card_bad_le {r A v : ℕ} {K a o : ℤ} (ha : a = 2 ^ v * o) (ho : Odd o)
    (hA : 2 * A + 2 ≤ 2 ^ r) :
    ((range (2 ^ r)).filter (fun x => IsBad r A K a x)).card ≤ 2 * A + 1 + 2 ^ v := by
  classical
  rcases le_or_gt r v with hrv | hvr
  · -- `2^r ∣ a`: at most `2^r ≤ 2^v` values at all
    calc _ ≤ (range (2 ^ r)).card := card_filter_le _ _
      _ = 2 ^ r := card_range _
      _ ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) hrv
      _ ≤ 2 * A + 1 + 2 ^ v := by omega
  set s := r - v
  have hrs : r = v + s := by omega
  have hR : (2 : ℤ) ^ r = 2 ^ v * 2 ^ s := by rw [hrs, pow_add]
  set val : ℕ → ℤ := fun x => (K + a * x) % 2 ^ r
  have hRpos : (0 : ℤ) < 2 ^ r := by positivity
  -- `val` depends only on `x mod 2^s`
  have hval_mod : ∀ x : ℕ, val x = val (x % 2 ^ s) := by
    intro x
    simp only [val]
    have hx : (x : ℤ) = ((x % 2 ^ s : ℕ) : ℤ) + 2 ^ s * ((x / 2 ^ s : ℕ) : ℤ) := by
      have := Nat.mod_add_div x (2 ^ s); exact_mod_cast this.symm
    rw [hx, mul_add, ← add_assoc]
    have : a * (2 ^ s * ((x / 2 ^ s : ℕ) : ℤ)) = 2 ^ r * (o * ((x / 2 ^ s : ℕ) : ℤ)) := by
      rw [ha, hR]; ring
    rw [this, Int.add_mul_emod_self_left]
  -- `val` is injective on `[0, 2^s)`
  have hinj : ∀ z z' : ℕ, z < 2 ^ s → z' < 2 ^ s → val z = val z' → z = z' := by
    intro z z' hz hz' h
    simp only [val] at h
    have h1 : (2 : ℤ) ^ r ∣ a * ((z : ℤ) - z') := by
      have hm : K + a * z ≡ K + a * z' [ZMOD 2 ^ r] := h
      have := (Int.ModEq.dvd hm.symm)
      have e : K + a * z - (K + a * z') = a * ((z : ℤ) - z') := by ring
      rw [e] at this; exact this
    rw [ha, hR, mul_assoc] at h1
    have h3 : (2 : ℤ) ^ s ∣ o * ((z : ℤ) - z') :=
      (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ v ≠ 0)).1 h1
    have hcop : IsCoprime ((2 : ℤ) ^ s) o := by
      apply IsCoprime.pow_left
      obtain ⟨k, hk⟩ := ho
      exact ⟨-k, 1, by rw [hk]; ring⟩
    have h4 := hcop.dvd_of_dvd_mul_left h3
    have hz2 : (z : ℤ) < 2 ^ s := by exact_mod_cast hz
    have hz2' : (z' : ℤ) < 2 ^ s := by exact_mod_cast hz'
    have h5 : |(z : ℤ) - z'| < 2 ^ s := by
      rw [abs_lt]; constructor <;> linarith [(Nat.cast_nonneg z : (0 : ℤ) ≤ z),
        (Nat.cast_nonneg z' : (0 : ℤ) ≤ z')]
    obtain ⟨q, hq⟩ := h4
    have : q = 0 := by
      by_contra hq0
      have : (2 : ℤ) ^ s ≤ |(z : ℤ) - z'| := by
        rw [hq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ s)]
        have : 1 ≤ |q| := Int.one_le_abs hq0
        nlinarith [(by positivity : (0 : ℤ) < 2 ^ s)]
      linarith
    rw [this, mul_zero, sub_eq_zero] at hq
    exact_mod_cast hq
  -- `val ≡ K (mod 2^v)`
  have hvalK : ∀ x : ℕ, val x % 2 ^ v = K % 2 ^ v := by
    intro x
    simp only [val]
    rw [Int.emod_emod_of_dvd _ (by rw [hR]; exact dvd_mul_right _ _), ha, mul_assoc,
      Int.add_mul_emod_self_left]
  have hval0 : ∀ x : ℕ, 0 ≤ val x := fun x => Int.emod_nonneg _ hRpos.ne'
  have hvalR : ∀ x : ℕ, val x < 2 ^ r := fun x => Int.emod_lt_of_pos _ hRpos
  set Z := (range (2 ^ s)).filter (fun z => IsBad r A K a z)
  -- the bad `x` lie over the bad residues mod `2^s`, `2^v` over each
  have hstep1 : ((range (2 ^ r)).filter (fun x => IsBad r A K a x)).card ≤ Z.card * 2 ^ v := by
    rw [card_eq_sum_card_fiberwise (f := fun x => x % 2 ^ s) (t := Z)]
    · calc _ ≤ ∑ _z ∈ Z, 2 ^ v := by
            apply sum_le_sum
            intro z hz
            have hsub : ((range (2 ^ r)).filter (fun x => IsBad r A K a x)).filter
                (fun x => x % 2 ^ s = z) ⊆ (range (2 ^ v)).image (fun k => z + 2 ^ s * k) := by
              intro x hx
              simp only [mem_filter, mem_range] at hx
              simp only [mem_image, mem_range]
              refine ⟨x / 2 ^ s, ?_, ?_⟩
              · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← hrs]
                exact hx.1.1
              · rw [← hx.2]; exact Nat.mod_add_div x _
            exact (card_le_card hsub).trans (card_image_le.trans (by simp))
        _ = Z.card * 2 ^ v := by rw [sum_const, smul_eq_mul]
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx
      simp only [Z, coe_filter, mem_range, Set.mem_ofPred_eq]
      refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
      unfold IsBad at hx ⊢
      have := hval_mod x
      simp only [val] at this
      rw [← this]; exact hx.2
  -- the bad residues inject into one residue class of `[0, 2A + 2)`
  set c := ((K + (A + 1 : ℕ)) % 2 ^ v).toNat
  set w : ℕ → ℕ := fun z => ((val z + (A + 1 : ℕ)) % 2 ^ r).toNat
  have hstep2 : Z.card ≤ ((range (2 * A + 2)).filter (fun y => y % 2 ^ v = c % 2 ^ v)).card := by
    apply card_le_card_of_injOn w
    · intro z hz
      simp only [Z, coe_filter, mem_range, Set.mem_ofPred_eq] at hz
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
      have hb := hz.2
      unfold IsBad at hb
      change ¬ ((A : ℤ) + 1 ≤ val z ∧ val z ≤ 2 ^ r - A - 2) at hb
      have h0 := hval0 z
      have hR' := hvalR z
      have hA' : (2 * A + 2 : ℤ) ≤ 2 ^ r := by exact_mod_cast hA
      have hw0 : 0 ≤ (val z + (A + 1 : ℕ)) % 2 ^ r := Int.emod_nonneg _ hRpos.ne'
      constructor
      · -- `w z < 2A + 2`
        have : (val z + (A + 1 : ℕ)) % 2 ^ r < 2 * A + 2 := by
          push_cast
          by_cases hlo : val z < A + 1
          · rw [Int.emod_eq_of_lt (by linarith) (by linarith)]; linarith
          · have hhi : 2 ^ r - A - 2 < val z := by
              by_contra h; exact hb ⟨by linarith, by linarith⟩
            have e : val z + (A + 1) = (val z + (A + 1) - 2 ^ r) + 2 ^ r * 1 := by ring
            rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) (by linarith)]
            linarith
        simp only [w]
        omega
      · -- the residue class
        show w z % 2 ^ v = c % 2 ^ v
        have h1 : ((val z + (A + 1 : ℕ)) % 2 ^ r) % 2 ^ v = (K + (A + 1 : ℕ)) % 2 ^ v := by
          rw [Int.emod_emod_of_dvd _ (by rw [hR]; exact dvd_mul_right _ _), Int.add_emod,
            hvalK z, ← Int.add_emod]
        have hc0 : 0 ≤ (K + (A + 1 : ℕ)) % 2 ^ v := Int.emod_nonneg _ (by positivity)
        have hW : ((w z : ℕ) : ℤ) = (val z + ((A + 1 : ℕ) : ℤ)) % 2 ^ r := Int.toNat_of_nonneg hw0
        have hC : ((c : ℕ) : ℤ) = (K + ((A + 1 : ℕ) : ℤ)) % 2 ^ v := Int.toNat_of_nonneg hc0
        have key : ((w z % 2 ^ v : ℕ) : ℤ) = ((c % 2 ^ v : ℕ) : ℤ) := by
          rw [Int.natCast_emod, Int.natCast_emod, hW, hC, Nat.cast_pow, Nat.cast_ofNat, h1,
            Int.emod_emod_of_dvd _ (dvd_refl _)]
        exact_mod_cast key
    · intro z hz z' hz' hzz
      simp only [Z, coe_filter, mem_range, Set.mem_ofPred_eq] at hz hz'
      apply hinj z z' hz.1 hz'.1
      simp only [w] at hzz
      have hw0 : 0 ≤ (val z + (A + 1 : ℕ)) % 2 ^ r := Int.emod_nonneg _ hRpos.ne'
      have hw0' : 0 ≤ (val z' + (A + 1 : ℕ)) % 2 ^ r := Int.emod_nonneg _ hRpos.ne'
      have h1 : (val z + (A + 1 : ℕ)) % 2 ^ r = (val z' + (A + 1 : ℕ)) % 2 ^ r := by
        have := congrArg (fun n : ℕ => (n : ℤ)) hzz
        simp only [Int.toNat_of_nonneg hw0, Int.toNat_of_nonneg hw0'] at this
        exact this
      have h2 := Int.ModEq.add_right_cancel' ((A + 1 : ℕ) : ℤ) h1
      unfold Int.ModEq at h2
      rwa [Int.emod_eq_of_lt (hval0 z) (hvalR z), Int.emod_eq_of_lt (hval0 z') (hvalR z')] at h2
  have hstep3 := card_residue_interval_le (g := 2 ^ v) (by positivity) c (2 * A + 2)
  have hdiv : (2 * A + 2 + 2 ^ v - 1) / 2 ^ v * 2 ^ v ≤ 2 * A + 1 + 2 ^ v := by
    have := Nat.div_mul_le_self (2 * A + 2 + 2 ^ v - 1) (2 ^ v)
    have : 1 ≤ 2 ^ v := Nat.one_le_two_pow
    omega
  calc _ ≤ Z.card * 2 ^ v := hstep1
    _ ≤ (2 * A + 2 + 2 ^ v - 1) / 2 ^ v * 2 ^ v :=
        Nat.mul_le_mul_right _ (hstep2.trans hstep3)
    _ ≤ 2 * A + 1 + 2 ^ v := hdiv

/-! ### (b): all coordinates, all forms -/

/-- `U` is coalescing: every `V_j = (W c_j · U + β_j) mod 2^r` lies in `[A + 1, 2^r - A - 2]`
(`IsBad r A K 0 0` says that `K mod 2^r` lies outside). -/
def IsCoalescing {t m : ℕ} (W r A : ℕ) (c : Fin m → Fin t → ℤ) (β : Fin m → ℕ) (U : Fin t → ℕ) :
    Prop :=
  ∀ j, ¬ IsBad r A ((W : ℤ) * dotZ (c j) U + β j) 0 0

instance {t m : ℕ} (W r A : ℕ) (c : Fin m → Fin t → ℤ) (β : Fin m → ℕ) (U : Fin t → ℕ) :
    Decidable (IsCoalescing W r A c β U) := by unfold IsCoalescing; infer_instance

/-- **Lemma `lem:coalesce` (a) for a coalescing content**: on a coalescing block the carry leaving
every form, `⌊(W c_j · U + β_j^{blk} + κ)/2^r⌋`, is the same for every entering carry
`|κ| ≤ A + 1`. -/
theorem coalescing_carry {t m : ℕ} {W r A : ℕ} {c : Fin m → Fin t → ℤ} {β : Fin m → ℕ}
    {U : Fin t → ℕ} (hU : IsCoalescing W r A c β U) (j : Fin m) {κ : ℤ} (hκ : |κ| ≤ A + 1) :
    ((W : ℤ) * dotZ (c j) U + β j + κ) / 2 ^ r = ((W : ℤ) * dotZ (c j) U + β j) / 2 ^ r := by
  have h := hU j
  simp only [IsBad, Nat.cast_zero, zero_mul, add_zero, not_not] at h
  exact coalesce_carry (by positivity) h.1 h.2 hκ

/-- `W c_e = 2^v o` with `o` odd and `2^v ≤ 2 C₀`, when `4 ∤ W`, `c_e ≠ 0`, `|c_e| ≤ C₀`. -/
theorem two_adic_W_mul {W C₀ : ℕ} {ce : ℤ} (hW : ¬ 4 ∣ W) (hW0 : 1 ≤ W) (hce : ce ≠ 0)
    (hC : |ce| ≤ C₀) : ∃ v : ℕ, ∃ o : ℤ, (W : ℤ) * ce = 2 ^ v * o ∧ Odd o ∧ 2 ^ v ≤ 2 * C₀ := by
  obtain ⟨w2, W', hW', hWe⟩ := Nat.exists_eq_two_pow_mul_odd (show W ≠ 0 by omega)
  obtain ⟨vc, c', hc', hce'⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.2 hce)
  have hw2 : w2 ≤ 1 := by
    by_contra h
    apply hW
    rw [hWe]
    exact Dvd.dvd.mul_right (show 4 ∣ 2 ^ w2 by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 (by omega)) _
  have hvc : 2 ^ vc ≤ C₀ := by
    have h1 : 2 ^ vc ≤ ce.natAbs := by rw [hce']; exact Nat.le_mul_of_pos_right _ hc'.pos
    have h2 : ce.natAbs ≤ C₀ := by
      have : (ce.natAbs : ℤ) ≤ C₀ := by rw [Int.natCast_natAbs]; exact hC
      exact_mod_cast this
    omega
  have hpow : 2 ^ (w2 + vc) ≤ 2 * C₀ := by
    rw [pow_add]
    exact Nat.mul_le_mul (by
      calc 2 ^ w2 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hw2
        _ = 2 := by norm_num) hvc
  have hodd : Odd ((W' * c' : ℕ) : ℤ) := by
    have : Odd (W' * c') := hW'.mul hc'
    exact (Int.odd_natCast _).2 this
  rcases Int.natAbs_eq ce with hs | hs
  · refine ⟨w2 + vc, ((W' * c' : ℕ) : ℤ), ?_, hodd, hpow⟩
    rw [hs, hce', hWe]; push_cast; ring
  · refine ⟨w2 + vc, -((W' * c' : ℕ) : ℤ), ?_, hodd.neg, hpow⟩
    rw [hs, hce', hWe]; push_cast; ring

theorem dotZ_update {t : ℕ} (c : Fin t → ℤ) (U : Fin t → ℕ) (e₀ : Fin t) :
    dotZ c U = c e₀ * U e₀ + dotZ c (Function.update U e₀ 0) := by
  unfold dotZ
  rw [← add_sum_erase _ _ (mem_univ e₀),
    ← add_sum_erase _ (fun e => c e * ((Function.update U e₀ 0 e : ℕ) : ℤ)) (mem_univ e₀)]
  simp only [Function.update_self, Nat.cast_zero, mul_zero, zero_add]
  congr 1
  apply sum_congr rfl
  intro e he
  rw [Function.update_of_ne (ne_of_mem_erase he)]

/-- **One form**: at most `2^{r(t-1)} (2A + 1 + 2C₀)` contents `U ∈ [0, 2^r)^t` are bad for it. -/
theorem card_bad_form {t C₀ W r A : ℕ} (c : Fin t → ℤ) (hc : c ≠ 0) (hC : ∀ e, |c e| ≤ C₀)
    (hW : ¬ 4 ∣ W) (hW0 : 1 ≤ W) (b : ℤ) (hA : 2 * A + 2 ≤ 2 ^ r) :
    ((Fintype.piFinset fun _ : Fin t => range (2 ^ r)).filter
        (fun U => IsBad r A ((W : ℤ) * dotZ c U + b) 0 0)).card ≤
      2 ^ (r * (t - 1)) * (2 * A + 1 + 2 * C₀) := by
  classical
  obtain ⟨e₀, he₀⟩ : ∃ e, c e ≠ 0 := by
    by_contra h; push Not at h; exact hc (funext h)
  obtain ⟨v, o, hao, ho, hv⟩ := two_adic_W_mul hW hW0 he₀ (hC e₀)
  set G0 := Fintype.piFinset (fun e : Fin t => if e = e₀ then ({0} : Finset ℕ) else range (2 ^ r))
  have hG0 : G0.card = 2 ^ (r * (t - 1)) := by
    rw [Fintype.card_piFinset]
    simp only [apply_ite Finset.card, card_singleton, card_range]
    rw [prod_ite, prod_const_one, one_mul, prod_const,
      show (univ.filter fun i : Fin t => ¬ i = e₀) = univ.erase e₀ by ext; simp,
      card_erase_of_mem (mem_univ e₀), card_univ, Fintype.card_fin, ← pow_mul]
  rw [card_eq_sum_card_fiberwise (f := fun U => Function.update U e₀ 0) (t := G0)]
  · calc _ ≤ ∑ _B ∈ G0, (2 * A + 1 + 2 * C₀) := by
          apply sum_le_sum
          intro B hB
          set K : ℤ := (W : ℤ) * dotZ c B + b
          have hval : ∀ U : Fin t → ℕ, Function.update U e₀ 0 = B →
              (W : ℤ) * dotZ c U + b + 0 * (0 : ℕ) = K + (W : ℤ) * c e₀ * (U e₀ : ℕ) := by
            intro U hU
            rw [dotZ_update c U e₀, hU]; simp only [K]; push_cast; ring
          calc _ ≤ ((range (2 ^ r)).filter (fun x => IsBad r A K ((W : ℤ) * c e₀) x)).card := by
                apply card_le_card_of_injOn (fun U => U e₀)
                · intro U hU
                  simp only [Finset.mem_coe, mem_filter] at hU
                  simp only [Finset.mem_coe, mem_filter, mem_range]
                  obtain ⟨⟨hUG, hbad⟩, hUB⟩ := hU
                  refine ⟨?_, ?_⟩
                  · have := (Fintype.mem_piFinset.1 hUG) e₀; simpa using this
                  · unfold IsBad at hbad ⊢
                    rw [← hval U hUB]; simpa using hbad
                · intro U hU U' hU' hUU
                  simp only [Finset.mem_coe, mem_filter] at hU hU'
                  funext e
                  by_cases h : e = e₀
                  · subst h; exact hUU
                  · have h1 := congrFun hU.2 e
                    have h2 := congrFun hU'.2 e
                    rw [Function.update_of_ne h] at h1 h2
                    rw [h1, h2]
            _ ≤ 2 * A + 1 + 2 ^ v := card_bad_le hao ho hA
            _ ≤ 2 * A + 1 + 2 * C₀ := by omega
      _ = 2 ^ (r * (t - 1)) * (2 * A + 1 + 2 * C₀) := by rw [sum_const, hG0, smul_eq_mul]
  · intro U hU
    simp only [Finset.mem_coe, mem_filter] at hU
    simp only [G0, Finset.mem_coe, Fintype.mem_piFinset]
    intro e
    by_cases h : e = e₀
    · subst h; simp
    · rw [Function.update_of_ne h, ite_eq_right h]
      exact (Fintype.mem_piFinset.1 hU.1) e

/-- **Lemma `lem:coalesce`, second claim**: if `2^r ≥ 2m(2 A_t + 2 C₀ + 3)` (`A_t = t C₀ W`), the
`c_j` are nonzero with entries of absolute value at most `C₀`, and `4 ∤ W`, then at least half of
all `U ∈ [0, 2^r)^t` are coalescing, whatever the digits `β_j^{blk}`. -/
theorem coalesce_half {t m C₀ W r : ℕ} (ht : 1 ≤ t) (c : Fin m → Fin t → ℤ)
    (hc : ∀ j, c j ≠ 0) (hC : ∀ j e, |c j e| ≤ C₀) (hW : ¬ 4 ∣ W) (hW0 : 1 ≤ W)
    (β : Fin m → ℕ) (hr : 2 * m * (2 * (t * C₀ * W) + 2 * C₀ + 3) ≤ 2 ^ r) :
    2 ^ (r * t) ≤ 2 * ((Fintype.piFinset fun _ : Fin t => range (2 ^ r)).filter
      (fun U => IsCoalescing W r (t * C₀ * W) c β U)).card := by
  classical
  set A := t * C₀ * W
  set G := Fintype.piFinset fun _ : Fin t => range (2 ^ r)
  have hG : G.card = 2 ^ (r * t) := by
    rw [Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_fin, ← pow_mul]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have : G.filter (fun U => IsCoalescing W r A c β U) = G :=
      filter_true_of_mem (fun U _ j => Fin.elim0 j)
    rw [this, hG]; omega
  have hA : 2 * A + 2 ≤ 2 ^ r := by
    have : 2 * A + 2 ≤ 2 * m * (2 * A + 2 * C₀ + 3) := by nlinarith
    omega
  have hbad : (G.filter (fun U => ¬ IsCoalescing W r A c β U)).card ≤
      m * (2 ^ (r * (t - 1)) * (2 * A + 1 + 2 * C₀)) := by
    have hsub : G.filter (fun U => ¬ IsCoalescing W r A c β U) ⊆
        univ.biUnion (fun j : Fin m => G.filter
          (fun U => IsBad r A ((W : ℤ) * dotZ (c j) U + β j) 0 0)) := by
      intro U hU
      simp only [mem_filter] at hU
      obtain ⟨hUG, hnc⟩ := hU
      unfold IsCoalescing at hnc
      push Not at hnc
      obtain ⟨j, hj⟩ := hnc
      exact mem_biUnion.2 ⟨j, mem_univ j, mem_filter.2 ⟨hUG, hj⟩⟩
    calc _ ≤ _ := card_le_card hsub
      _ ≤ ∑ j : Fin m, (G.filter
          (fun U => IsBad r A ((W : ℤ) * dotZ (c j) U + β j) 0 0)).card := card_biUnion_le
      _ ≤ ∑ _j : Fin m, 2 ^ (r * (t - 1)) * (2 * A + 1 + 2 * C₀) :=
          sum_le_sum (fun j _ => card_bad_form (c j) (hc j) (hC j) hW hW0 _ hA)
      _ = m * (2 ^ (r * (t - 1)) * (2 * A + 1 + 2 * C₀)) := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hsplit := card_filter_add_card_filter_not (s := G) (fun U => IsCoalescing W r A c β U)
  have hrt : 2 ^ (r * t) = 2 ^ (r * (t - 1)) * 2 ^ r := by
    rw [← pow_add]; congr 1
    rcases t with _ | t
    · omega
    · rw [Nat.mul_succ]; simp
  have key : 2 * (m * (2 ^ (r * (t - 1)) * (2 * A + 1 + 2 * C₀))) ≤ 2 ^ (r * t) := by
    rw [hrt]
    have h1 : 2 * m * (2 * A + 1 + 2 * C₀) ≤ 2 ^ r := le_trans (by
      apply Nat.mul_le_mul_left; omega) hr
    calc 2 * (m * (2 ^ (r * (t - 1)) * (2 * A + 1 + 2 * C₀)))
        = 2 ^ (r * (t - 1)) * (2 * m * (2 * A + 1 + 2 * C₀)) := by ring
      _ ≤ 2 ^ (r * (t - 1)) * 2 ^ r := Nat.mul_le_mul_left _ h1
  omega

end DigitSums

#print axioms DigitSums.coalesce_half
#print axioms DigitSums.coalesce_carry
#print axioms DigitSums.coalescing_carry
