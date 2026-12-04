import DigitSums.D9Structure

/-!
# D9: completing Section 2 (work package W6d)

Paper: `papers/D9-carries/carries_every_base.tex`.

Imports (not edited): `DigitSums.D9Balance`, `DigitSums.D9Structure` (namespace `DigitSums.D9`).

* `cor:threeshapes`(iii): `threeshapes_iii`.
* `thm:structure`, the Claim in its proof: `locAdm_iff_lowPair`.
* `thm:structure`(iii): `structure_iii` (with `structure_iii_generic`, `structure_iii_cover`,
  `fam9_period`, `fam0_period`, `badFam9_of_one`, `badFam0_of_one`).
* `thm:structure`, "In particular": `structure_in_particular`, `locAdm_periodic`.
-/

namespace DigitSums
namespace D9Complete

open DigitSums.D9

/-! ## Arithmetic helpers -/

theorem coprime_pow_pred {g : ℕ} (hg : 2 ≤ g) (r : ℕ) : Nat.Coprime (g ^ r) (g - 1) := by
  apply Nat.Coprime.pow_left
  rw [Nat.coprime_self_sub_right (by omega)]
  exact Nat.coprime_one_right _

/-- `q = g - 1` divides `x - s(x)` (in `ℤ`). -/
theorem dvd_sub_sg {g : ℕ} (hg : 2 ≤ g) (x : ℕ) : ((g : ℤ) - 1) ∣ (x : ℤ) - sg g x := by
  have h := sg_modEq g hg x
  have : Nat.ModEq (g - 1) (sg g x) x := h.symm
  have h2 := (Nat.modEq_iff_dvd.mp this)
  push_cast [Nat.cast_sub (show 1 ≤ g by omega)] at h2
  exact h2

theorem dvd_pow_sub_one (g r : ℕ) : ((g : ℤ) - 1) ∣ (g : ℤ) ^ r - 1 := by
  simpa using sub_dvd_pow_sub_pow (g : ℤ) 1 r

theorem natModEq_of_intDvd {g : ℕ} (hg : 2 ≤ g) {a b : ℕ} (h : ((g : ℤ) - 1) ∣ (b : ℤ) - a) :
    Nat.ModEq (g - 1) a b := by
  apply Nat.modEq_iff_dvd.mpr
  push_cast [Nat.cast_sub (show 1 ≤ g by omega)]
  exact h

theorem intDvd_of_natModEq {g : ℕ} (hg : 2 ≤ g) {a b : ℕ} (h : Nat.ModEq (g - 1) a b) :
    ((g : ℤ) - 1) ∣ (b : ℤ) - a := by
  have := Nat.modEq_iff_dvd.mp h
  push_cast [Nat.cast_sub (show 1 ≤ g by omega)] at this
  exact this

/-! ## Corollary `cor:threeshapes`(iii) -/

/-- **Corollary `cor:threeshapes`(iii).**

Paper: D9 §2, Corollary \ref{cor:threeshapes}(iii) (label cor:threeshapes).  If `g` is even and
`R = ℤ/(g-1)` (here: every residue lies in `R`), then `n` is locally admissible iff
`n ≡ u + v (mod g^r)` for some `u ∈ X`, `v ∈ Y` (residues, `u, v < g^r`); in particular this
depends on `n mod g^r` only (second conjunct). -/
theorem threeshapes_iii (g : ℕ) (hg : 2 ≤ g) (heven : g % 2 = 0) (A : AdmData)
    (hR : ∀ z : ℤ, z % ((g : ℤ) - 1) ∈ A.R) :
    (∀ n, LocAdm g A n ↔ ∃ u v, u ∈ A.X ∧ v ∈ A.Y ∧ u < g ^ A.r ∧ v < g ^ A.r ∧
        (u + v) % g ^ A.r = n % g ^ A.r) ∧
    (∀ n n', n % g ^ A.r = n' % g ^ A.r → (LocAdm g A n ↔ LocAdm g A n')) := by
  have hG : 0 < g ^ A.r := pow_pos (by omega) _
  have hco := coprime_pow_pred hg A.r
  have key : ∀ n, LocAdm g A n ↔ ∃ u v, u ∈ A.X ∧ v ∈ A.Y ∧ u < g ^ A.r ∧ v < g ^ A.r ∧
      (u + v) % g ^ A.r = n % g ^ A.r := by
    intro n
    constructor
    · rintro ⟨a, b, hab, hX, hY, -, -⟩
      refine ⟨a % g ^ A.r, b % g ^ A.r, hX, hY, Nat.mod_lt _ hG, Nat.mod_lt _ hG, ?_⟩
      rw [← Nat.add_mod]
      exact (Nat.ModEq.of_mul_right (g - 1) hab)
    · rintro ⟨u, v, hX, hY, hu, hv, huv⟩
      set S := n * (g / 2)
      obtain ⟨a, ha1, ha2⟩ := Nat.chineseRemainder hco u S
      obtain ⟨b, hb1, hb2⟩ := Nat.chineseRemainder hco v S
      refine ⟨a, b, ?_, ?_, ?_, ?_, hR _⟩
      · apply (Nat.modEq_and_modEq_iff_modEq_mul hco).mp
        constructor
        · show (a + b) % g ^ A.r = n % g ^ A.r
          rw [Nat.add_mod, ha1, hb1, ← Nat.add_mod]; exact huv
        · have h1 : Nat.ModEq (g - 1) (a + b) (S + S) := Nat.ModEq.add ha2 hb2
          have h2 : S + S = n * g := by
            simp only [S]; rw [← mul_add]; congr 1; omega
          have h3 : Nat.ModEq (g - 1) g 1 := Nat.modEq_sub (by omega)
          have h4 : Nat.ModEq (g - 1) (n * g) n := by simpa using h3.mul_left n
          rw [h2] at h1
          exact h1.trans h4
      · show a % g ^ A.r ∈ A.X; rw [ha1, Nat.mod_eq_of_lt hu]; exact hX
      · show b % g ^ A.r ∈ A.Y; rw [hb1, Nat.mod_eq_of_lt hv]; exact hY
      · exact ha2.trans hb2.symm
  refine ⟨key, fun n n' hnn => ?_⟩
  rw [key n, key n', hnn]


/-! ## The Claim in the proof of `thm:structure` -/

/-- Backward half of the Claim (valid for every `h`): a low pair with `Π ≠ ∅` makes `n` locally
admissible. -/
theorem locAdm_of_lowPair {g : ℕ} (hg : 2 ≤ g) (A : AdmData) {n u v e π : ℕ}
    (hl : LowPair g A n u v e) (_hπ : π ≤ 1) (hP : PiCond g A n u v e π) : LocAdm g A n := by
  obtain ⟨hX, hY, hu, hv, he, heh, huv⟩ := hl
  obtain ⟨hT, hR⟩ := hP
  set G := g ^ A.r with hGdef
  have hG : 0 < G := pow_pos (by omega) _
  have hco := coprime_pow_pred hg A.r
  set q : ℤ := (g : ℤ) - 1 with hq
  have hq0 : 0 < q := by omega
  set M := n / G - e with hM
  set T : ℤ := (sg g M : ℤ) + q * π - ((sg g u : ℤ) - sg g v) with hTdef
  set S : ℤ := (sg g u : ℤ) + T / 2 with hS
  set t : ℕ := (S % q).toNat with ht
  have htS : (t : ℤ) = S % q := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  obtain ⟨a, ha1, ha2⟩ := Nat.chineseRemainder hco u t
  obtain ⟨b, hb1, hb2⟩ := Nat.chineseRemainder hco v t
  have htq : q ∣ S - (t : ℤ) := by
    rw [htS, Int.emod_def]; exact ⟨S / q, by ring⟩
  have haS : q ∣ (a : ℤ) - S := by
    have h1 := intDvd_of_natModEq hg ha2.symm
    have := dvd_sub h1 htq
    rwa [show (a : ℤ) - t - (S - t) = (a : ℤ) - S by ring] at this
  have hbS : q ∣ (b : ℤ) - S := by
    have h1 := intDvd_of_natModEq hg hb2.symm
    have := dvd_sub h1 htq
    rwa [show (b : ℤ) - t - (S - t) = (b : ℤ) - S by ring] at this
  refine ⟨a, b, ?_, ?_, ?_, ha2.trans hb2.symm, ?_⟩
  · apply (Nat.modEq_and_modEq_iff_modEq_mul hco).mp
    constructor
    · show (a + b) % G = n % G
      rw [Nat.add_mod, ha1, hb1, ← Nat.add_mod, huv, Nat.add_mul_mod_self_right, Nat.mod_mod]
    · apply natModEq_of_intDvd hg
      -- `n - (a + b) ≡ 0 (mod g-1)`
      obtain ⟨k1, hk1⟩ := haS
      obtain ⟨k2, hk2⟩ := hbS
      obtain ⟨k3, hk3⟩ := dvd_sub_sg hg u
      obtain ⟨k4, hk4⟩ := dvd_sub_sg hg v
      obtain ⟨k5, hk5⟩ := dvd_sub_sg hg M
      obtain ⟨k6, hk6⟩ := dvd_pow_sub_one g A.r
      obtain ⟨k7, hk7⟩ : 2 ∣ T := Int.dvd_of_emod_eq_zero hT
      have hT2 : T / 2 = k7 := by rw [hk7]; simp
      have hn : (n : ℤ) = u + v + (G : ℤ) * M := by
        have h1 := Nat.mod_add_div n G
        have h2 : ((n / G - e : ℕ) : ℤ) = (n / G : ℕ) - e := Nat.cast_sub heh
        have h3 : (u : ℤ) + v = (n % G : ℕ) + e * G := by exact_mod_cast huv
        have h4 : (n : ℤ) = (n % G : ℕ) + G * (n / G : ℕ) := by exact_mod_cast h1.symm
        rw [hM, h2]; linear_combination h4 - h3
      have hGc : ((G : ℕ) : ℤ) = (g : ℤ) ^ A.r := by simp [hGdef]
      rw [hGc] at hn
      refine ⟨k3 + k4 + k5 + k6 * M - π - k1 - k2, ?_⟩
      rw [hS, hT2] at hk1 hk2
      have hTe : T = (sg g M : ℤ) + q * π - ((sg g u : ℤ) - sg g v) := rfl
      push_cast
      linear_combination hn - hk1 - hk2 + hk7 - hTe + hk3 + hk4 + hk5 + (M : ℤ) * hk6
  · show a % G ∈ A.X; rw [ha1, Nat.mod_eq_of_lt hu]; exact hX
  · show b % G ∈ A.Y; rw [hb1, Nat.mod_eq_of_lt hv]; exact hY
  · have : (a : ℤ) % q = S % q := by
      have := Int.emod_emod_of_dvd (a : ℤ) (dvd_refl q)
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd haS)
    rw [this]; exact hR

/-- Forward half of the Claim: for `h = ⌊n/g^r⌋ ≥ 1`, a locally admissible `n` has a low pair
with `Π ≠ ∅`. -/
theorem lowPair_of_locAdm {g : ℕ} (hg : 2 ≤ g) (A : AdmData) {n : ℕ} (hh : 1 ≤ n / g ^ A.r)
    (hla : LocAdm g A n) : ∃ u v e π, LowPair g A n u v e ∧ π ≤ 1 ∧ PiCond g A n u v e π := by
  obtain ⟨a, b, hab, hX, hY, hmod, hR⟩ := hla
  set G := g ^ A.r with hGdef
  have hG : 0 < G := pow_pos (by omega) _
  set q : ℤ := (g : ℤ) - 1 with hq
  have hq0 : 0 < q := by omega
  set u := a % G
  set v := b % G
  have hu : u < G := Nat.mod_lt _ hG
  have hv : v < G := Nat.mod_lt _ hG
  have huvG : (u + v) % G = n % G := by
    rw [← Nat.add_mod]; exact Nat.ModEq.of_mul_right (g - 1) hab
  set e := (u + v) / G
  have he : e ≤ 1 := by
    apply Nat.le_of_lt_succ; rw [Nat.div_lt_iff_lt_mul hG]; omega
  have huv : u + v = n % G + e * G := by
    have := Nat.mod_add_div (u + v) G; rw [huvG] at this; rw [mul_comm]; exact this.symm
  set M := n / G - e with hM
  set Z : ℤ := 2 * a - sg g u - sg g v - sg g M with hZ
  have hZq : q ∣ Z := by
    obtain ⟨k1, hk1⟩ := intDvd_of_natModEq hg hmod
    obtain ⟨k2, hk2⟩ := intDvd_of_natModEq hg (Nat.ModEq.of_mul_left (g ^ A.r) hab)
    obtain ⟨k3, hk3⟩ := dvd_sub_sg hg u
    obtain ⟨k4, hk4⟩ := dvd_sub_sg hg v
    obtain ⟨k5, hk5⟩ := dvd_sub_sg hg M
    obtain ⟨k6, hk6⟩ := dvd_pow_sub_one g A.r
    have hn : (n : ℤ) = u + v + (g : ℤ) ^ A.r * M := by
      have h1 := Nat.mod_add_div n G
      have h2 : ((n / G - e : ℕ) : ℤ) = (n / G : ℕ) - e := Nat.cast_sub (by omega)
      have h3 : (u : ℤ) + v = (n % G : ℕ) + e * G := by exact_mod_cast huv
      have h4 : (n : ℤ) = (n % G : ℕ) + G * (n / G : ℕ) := by exact_mod_cast h1.symm
      have hGc : ((G : ℕ) : ℤ) = (g : ℤ) ^ A.r := by simp [hGdef]
      rw [hM, h2, ← hGc]; linear_combination h4 - h3
    -- careful: `hk1 : b%(g-1) - a%(g-1)`-type statements are about `a % (g-1)` residues
    have hk1' : q ∣ (b : ℤ) - a := by
      have := intDvd_of_natModEq hg (show Nat.ModEq (g - 1) a b from hmod)
      exact this
    obtain ⟨k1', hk1''⟩ := hk1'
    have hk2' : q ∣ (n : ℤ) - (a + b) := by
      have := intDvd_of_natModEq hg (Nat.ModEq.of_mul_left (g ^ A.r) hab)
      push_cast at this; exact this
    obtain ⟨k2', hk2''⟩ := hk2'
    refine ⟨-k1' - k2' + k3 + k4 + k5 + k6 * M, ?_⟩
    rw [hZ]
    linear_combination -hk1'' - hk2'' + hn + hk3 + hk4 + hk5 + (M : ℤ) * hk6
  obtain ⟨m, hm⟩ := hZq
  set π : ℕ := (m % 2).toNat
  have hπ : (π : ℤ) = m % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have hπ1 : π ≤ 1 := by
    have : m % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
    omega
  refine ⟨u, v, e, π, ⟨hX, hY, hu, hv, he, le_trans he hh, huv⟩, hπ1, ?_, ?_⟩
  · -- `T = 2a - 2 s(u) - q (m - π)`, and `m - π = 2 (m / 2)`
    have hm2 : m - m % 2 = 2 * (m / 2) := by rw [Int.emod_def]; ring
    show ((sg g M : ℤ) + q * π - ((sg g u : ℤ) - sg g v)) % 2 = 0
    have : (sg g M : ℤ) + q * π - ((sg g u : ℤ) - sg g v)
        = 2 * ((a : ℤ) - sg g u - q * (m / 2)) := by
      rw [hπ]; linear_combination -hm - q * hm2 + hZ
    rw [this]; simp
  · have hm2 : m - m % 2 = 2 * (m / 2) := by rw [Int.emod_def]; ring
    show ((sg g u : ℤ) + ((sg g M : ℤ) + q * π - ((sg g u : ℤ) - sg g v)) / 2) % q ∈ A.R
    have : (sg g M : ℤ) + q * π - ((sg g u : ℤ) - sg g v)
        = 2 * ((a : ℤ) - sg g u - q * (m / 2)) := by
      rw [hπ]; linear_combination -hm - q * hm2 + hZ
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num),
      show (sg g u : ℤ) + ((a : ℤ) - sg g u - q * (m / 2)) = (a : ℤ) + q * (-(m / 2)) by ring,
      Int.add_mul_emod_self_left]
    exact hR

/-- **The Claim in the proof of `thm:structure`.**

Paper: D9 §2, proof of Theorem \ref{thm:structure} (label thm:structure), "Claim: for `h ≥ 1`,
`n` is locally admissible if and only if some low pair has `Π ≠ ∅`." -/
theorem locAdm_iff_lowPair {g : ℕ} (hg : 2 ≤ g) (A : AdmData) {n : ℕ} (hh : 1 ≤ n / g ^ A.r) :
    LocAdm g A n ↔ ∃ u v e π, LowPair g A n u v e ∧ π ≤ 1 ∧ PiCond g A n u v e π :=
  ⟨lowPair_of_locAdm hg A hh, fun ⟨_, _, _, _, hl, hπ, hP⟩ => locAdm_of_lowPair hg A hl hπ hP⟩

/-! ## Theorem `thm:structure`(iii) -/

/-- `Π(u,v,e)` depends on `s(h-e)` only modulo `2(g-1)`. -/
theorem piCond_congr {g : ℕ} (A : AdmData) {n n' u v e π : ℕ} (j : ℤ)
    (h : (sg g (n' / g ^ A.r - e) : ℤ) = sg g (n / g ^ A.r - e) + 2 * ((g : ℤ) - 1) * j) :
    PiCond g A n' u v e π ↔ PiCond g A n u v e π := by
  unfold PiCond
  rw [h]
  set X : ℤ := (sg g (n / g ^ A.r - e) : ℤ) + ((g : ℤ) - 1) * π - ((sg g u : ℤ) - sg g v)
  have e1 : (sg g (n / g ^ A.r - e) : ℤ) + 2 * ((g : ℤ) - 1) * j + ((g : ℤ) - 1) * π
      - ((sg g u : ℤ) - sg g v) = X + 2 * (((g : ℤ) - 1) * j) := by simp only [X]; ring
  rw [e1, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ two_ne_zero,
    ← add_assoc, Int.add_mul_emod_self_left]

theorem lowPair_congr {g : ℕ} (A : AdmData) {n n' u v e : ℕ} (hl : n % g ^ A.r = n' % g ^ A.r)
    (hh : 1 ≤ n / g ^ A.r) (hh' : 1 ≤ n' / g ^ A.r) :
    LowPair g A n u v e ↔ LowPair g A n' u v e := by
  unfold LowPair
  rw [hl]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, -, h7⟩; exact ⟨h1, h2, h3, h4, h5, by omega, h7⟩
  · rintro ⟨h1, h2, h3, h4, h5, -, h7⟩; exact ⟨h1, h2, h3, h4, h5, by omega, h7⟩

/-- Rule-solvability transfers between two `n` with the same last `r` digits, `h, h' ≥ 1`, the
same special status of `h - e` and `s(h-e) ≡ s(h'-e) (mod 2(g-1))` for `e = 0, 1`. -/
theorem rs_transfer {g : ℕ} (A : AdmData) {n n' : ℕ} (hl : n % g ^ A.r = n' % g ^ A.r)
    (hh : 1 ≤ n / g ^ A.r) (hh' : 1 ≤ n' / g ^ A.r)
    (hsp : ∀ e ≤ 1, (Special g (n / g ^ A.r - e) ↔ Special g (n' / g ^ A.r - e)))
    (hs : ∀ e ≤ 1, ∃ j : ℤ,
      (sg g (n' / g ^ A.r - e) : ℤ) = sg g (n / g ^ A.r - e) + 2 * ((g : ℤ) - 1) * j) :
    RuleSolvable g A n → RuleSolvable g A n' := by
  rintro ⟨u, v, e, hlp, ⟨π, hπ, hP⟩, hor⟩
  have he : e ≤ 1 := hlp.2.2.2.2.1
  obtain ⟨j, hj⟩ := hs e he
  refine ⟨u, v, e, (lowPair_congr A hl hh hh').1 hlp, ⟨π, hπ, (piCond_congr A j hj).2 hP⟩, ?_⟩
  rcases hor with h | h
  · exact Or.inl (fun h' => h ((hsp e he).2 h'))
  · exact Or.inr ((piCond_congr A j hj).2 h)

/-- The family `[d (g-1)^k l]`: `n = l + g^r ((d+1) g^k - 1)`. -/
def fam9 (g r d k l : ℕ) : ℕ := l + g ^ r * ((d + 1) * g ^ k - 1)

/-- The family `[d 0^k l]`: `n = l + g^r (d g^k)`. -/
def fam0 (g r d k l : ℕ) : ℕ := l + g ^ r * (d * g ^ k)

theorem div_mod_fam {g r l H : ℕ} (hg : 2 ≤ g) (hl : l < g ^ r) :
    (l + g ^ r * H) / g ^ r = H ∧ (l + g ^ r * H) % g ^ r = l := by
  have hG : 0 < g ^ r := pow_pos (by omega) _
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_div_left _ _ hG, Nat.div_eq_of_lt hl, zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]

theorem special_mod {g : ℕ} (hg : 2 ≤ g) {m : ℕ} (h : IsSpecial g m) : m < g ∨ m % g = g - 1 := by
  obtain ⟨d, K, hd1, hd, rfl⟩ := h
  rcases K with _ | K
  · left; simp; omega
  · right
    rw [special_decomp g d K hg, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem h9_pos {g : ℕ} (hg : 2 ≤ g) {d : ℕ} (_hd1 : 1 ≤ d) (k : ℕ) : d ≤ (d + 1) * g ^ k - 1 := by
  have : d + 1 ≤ (d + 1) * g ^ k := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  omega

/-- Digit sums and special status of `h = [d (g-1)^k]` and `h - 1`, `k ≥ 1`. -/
theorem fam9_facts {g : ℕ} (hg : 2 ≤ g) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ g - 1) (k : ℕ) :
    sg g ((d + 1) * g ^ (k + 1) - 1) = d + (k + 1) * (g - 1) ∧
    sg g ((d + 1) * g ^ (k + 1) - 1 - 1) + 1 = d + (k + 1) * (g - 1) ∧
    Special g ((d + 1) * g ^ (k + 1) - 1) ∧ ¬ Special g ((d + 1) * g ^ (k + 1) - 1 - 1) ∧
    1 ≤ (d + 1) * g ^ (k + 1) - 1 := by
  have hdec := special_decomp g d k hg
  have hM' := h9_pos hg hd1 k
  set M' := (d + 1) * g ^ k - 1
  have h1 : (d + 1) * g ^ (k + 1) - 1 - 1 = (g - 2) + g * M' := by omega
  refine ⟨sg_special hg hd1 hd (k + 1), ?_, Or.inr ⟨d, k + 1, hd1, hd, rfl⟩, ?_, ?_⟩
  · rw [h1, sg_step hg (by omega), ← sg_special hg hd1 hd (k + 1), hdec, sg_step hg (by omega)]
    omega
  · rintro (h0 | hs)
    · have : g ≤ g * M' := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · rcases special_mod hg hs with h | h
      · have : g ≤ g * M' := Nat.le_mul_of_pos_right _ (by omega)
        omega
      · rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at h
        omega
  · have : g ≤ g * M' := Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- Digit sums and special status of `h = [d 0^k]` and `h - 1`, `k ≥ 1`. -/
theorem fam0_facts {g : ℕ} (hg : 2 ≤ g) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ g - 1) (k : ℕ) :
    sg g (d * g ^ (k + 1)) = d ∧
    sg g (d * g ^ (k + 1) - 1) = (k + 1) * (g - 1) + (d - 1) ∧
    ¬ Special g (d * g ^ (k + 1)) ∧ Special g (d * g ^ (k + 1) - 1) ∧
    g ≤ d * g ^ (k + 1) := by
  have hgk : 1 ≤ g ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  have hge : g ≤ d * g ^ (k + 1) := by
    have : g ≤ g ^ (k + 1) := by
      calc g = g ^ 1 := (pow_one g).symm
        _ ≤ g ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans this (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨?_, ?_, ?_, ?_, hge⟩
  · have := sg_split hg (k + 1) 0 d (by omega)
    simp only [zero_add, sg_zero] at this
    rw [mul_comm, this, sg_lt hg (by omega)]
  · have h1 : d * g ^ (k + 1) - 1 = (g ^ (k + 1) - 1) + g ^ (k + 1) * (d - 1) := by
      have : d * g ^ (k + 1) = g ^ (k + 1) * (d - 1) + g ^ (k + 1) := by
        rw [mul_comm]; conv_lhs => rw [show d = (d - 1) + 1 by omega]
        ring
      omega
    rw [h1, sg_split hg (k + 1) _ _ (by omega), sg_pow_sub_one hg, sg_lt hg (by omega)]
  · rintro (h0 | hs)
    · omega
    · rcases special_mod hg hs with h | h
      · omega
      · rw [pow_succ, ← mul_assoc, Nat.mul_mod_left] at h
        omega
  · right
    rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · refine ⟨g - 1, k, by omega, le_rfl, ?_⟩
      rw [show d = 1 by omega, one_mul, show g - 1 + 1 = g by omega, ← pow_succ']
    · exact ⟨d - 1, k + 1, by omega, by omega, by rw [show d - 1 + 1 = d by omega]⟩

theorem e_cases {e : ℕ} (he : e ≤ 1) : e = 0 ∨ e = 1 := by omega

/-- **Periodicity of the family `[d (g-1)^k l]` in `k`** (`thm:structure`(iii): "whether a family
occurs is decided by testing one of its members"). -/
theorem fam9_period (g : ℕ) (hg : 2 ≤ g) (A : AdmData) {d l : ℕ} (hd1 : 1 ≤ d)
    (hd : d ≤ g - 1) (hl : l < g ^ A.r) (k : ℕ) :
    RuleSolvable g A (fam9 g A.r d (k + 1) l) ↔ RuleSolvable g A (fam9 g A.r d (k + 3) l) := by
  obtain ⟨a1, b1⟩ := div_mod_fam (H := (d + 1) * g ^ (k + 1) - 1) hg hl
  obtain ⟨a2, b2⟩ := div_mod_fam (H := (d + 1) * g ^ (k + 2 + 1) - 1) hg hl
  obtain ⟨s0, s1, sp0, sp1, p1⟩ := fam9_facts hg hd1 hd k
  obtain ⟨t0, t1, tp0, tp1, q1⟩ := fam9_facts hg hd1 hd (k + 2)
  unfold fam9
  rw [show k + 3 = k + 2 + 1 by ring]
  have hq : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by push_cast [Nat.cast_sub (show 1 ≤ g by omega)]; ring
  constructor
  · apply rs_transfer A (by rw [b1, b2]) (by rw [a1]; omega) (by rw [a2]; omega)
    · intro e he; rw [a1, a2]
      rcases e_cases he with rfl | rfl
      · simp only [Nat.sub_zero]; exact ⟨fun _ => tp0, fun _ => sp0⟩
      · exact ⟨fun h => absurd h sp1, fun h => absurd h tp1⟩
    · intro e he; refine ⟨1, ?_⟩; rw [a1, a2]
      rcases e_cases he with rfl | rfl
      · simp only [Nat.sub_zero]; rw [s0, t0]; push_cast; rw [hq]; ring
      · have h1 : (sg g ((d + 1) * g ^ (k + 1) - 1 - 1) : ℤ) = d + (k + 1) * ((g : ℤ) - 1) - 1 := by
          rw [← hq]; have := congrArg (fun t : ℕ => (t : ℤ)) s1; push_cast at this; linarith
        have h2 : (sg g ((d + 1) * g ^ (k + 2 + 1) - 1 - 1) : ℤ)
            = d + (k + 2 + 1) * ((g : ℤ) - 1) - 1 := by
          rw [← hq]; have := congrArg (fun t : ℕ => (t : ℤ)) t1; push_cast at this; linarith
        rw [h1, h2]; ring
  · apply rs_transfer A (by rw [b1, b2]) (by rw [a2]; omega) (by rw [a1]; omega)
    · intro e he; rw [a1, a2]
      rcases e_cases he with rfl | rfl
      · simp only [Nat.sub_zero]; exact ⟨fun _ => sp0, fun _ => tp0⟩
      · exact ⟨fun h => absurd h tp1, fun h => absurd h sp1⟩
    · intro e he; refine ⟨-1, ?_⟩; rw [a1, a2]
      rcases e_cases he with rfl | rfl
      · simp only [Nat.sub_zero]; rw [s0, t0]; push_cast; rw [hq]; ring
      · have h1 : (sg g ((d + 1) * g ^ (k + 1) - 1 - 1) : ℤ) = d + (k + 1) * ((g : ℤ) - 1) - 1 := by
          rw [← hq]; have := congrArg (fun t : ℕ => (t : ℤ)) s1; push_cast at this; linarith
        have h2 : (sg g ((d + 1) * g ^ (k + 2 + 1) - 1 - 1) : ℤ)
            = d + (k + 2 + 1) * ((g : ℤ) - 1) - 1 := by
          rw [← hq]; have := congrArg (fun t : ℕ => (t : ℤ)) t1; push_cast at this; linarith
        rw [h1, h2]; ring

/-- **Periodicity of the family `[d 0^k l]` in `k`.** -/
theorem fam0_period (g : ℕ) (hg : 2 ≤ g) (A : AdmData) {d l : ℕ} (hd1 : 1 ≤ d)
    (hd : d ≤ g - 1) (hl : l < g ^ A.r) (k : ℕ) :
    RuleSolvable g A (fam0 g A.r d (k + 1) l) ↔ RuleSolvable g A (fam0 g A.r d (k + 3) l) := by
  obtain ⟨a1, b1⟩ := div_mod_fam (H := d * g ^ (k + 1)) hg hl
  obtain ⟨a2, b2⟩ := div_mod_fam (H := d * g ^ (k + 2 + 1)) hg hl
  obtain ⟨s0, s1, sp0, sp1, p1⟩ := fam0_facts hg hd1 hd k
  obtain ⟨t0, t1, tp0, tp1, q1⟩ := fam0_facts hg hd1 hd (k + 2)
  unfold fam0
  rw [show k + 3 = k + 2 + 1 by ring]
  have hq : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by push_cast [Nat.cast_sub (show 1 ≤ g by omega)]; ring
  have hd' : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by push_cast [Nat.cast_sub hd1]; ring
  constructor
  · apply rs_transfer A (by rw [b1, b2]) (by rw [a1]; omega) (by rw [a2]; omega)
    · intro e he; rw [a1, a2]
      rcases e_cases he with rfl | rfl
      · simp only [Nat.sub_zero]; exact ⟨fun h => absurd h sp0, fun h => absurd h tp0⟩
      · exact ⟨fun _ => tp1, fun _ => sp1⟩
    · intro e he; rw [a1, a2]
      rcases e_cases he with rfl | rfl
      · refine ⟨0, ?_⟩; simp only [Nat.sub_zero]; rw [s0, t0]; ring
      · refine ⟨1, ?_⟩; rw [s1, t1]; push_cast; rw [hq, hd']; ring
  · apply rs_transfer A (by rw [b1, b2]) (by rw [a2]; omega) (by rw [a1]; omega)
    · intro e he; rw [a1, a2]
      rcases e_cases he with rfl | rfl
      · simp only [Nat.sub_zero]; exact ⟨fun h => absurd h tp0, fun h => absurd h sp0⟩
      · exact ⟨fun _ => sp1, fun _ => tp1⟩
    · intro e he; rw [a1, a2]
      rcases e_cases he with rfl | rfl
      · refine ⟨0, ?_⟩; simp only [Nat.sub_zero]; rw [s0, t0]; ring
      · refine ⟨-1, ?_⟩; rw [s1, t1]; push_cast; rw [hq, hd']; ring

theorem h_ge_of_ge {g : ℕ} (hg : 2 ≤ g) {r n : ℕ} (hn : g ^ (r + 1) ≤ n) : g ≤ n / g ^ r := by
  rw [Nat.le_div_iff_mul_le (pow_pos (by omega) _), ← pow_succ']; exact hn

/-- For `h ≥ g`: either neither `h` nor `h-1` is special, or `h = [d (g-1)^k]` or `h = [d 0^k]`
with `1 ≤ d ≤ g-1`, `k ≥ 1`. -/
theorem structure_iii_cover {g : ℕ} (hg : 2 ≤ g) {h : ℕ} (hh : g ≤ h) :
    (¬ Special g h ∧ ¬ Special g (h - 1)) ∨
    ∃ d k, 1 ≤ d ∧ d ≤ g - 1 ∧ (h = (d + 1) * g ^ (k + 1) - 1 ∨ h = d * g ^ (k + 1)) := by
  by_cases h1 : Special g h
  · right
    rcases h1 with h0 | ⟨d, K, hd1, hd, hK⟩
    · omega
    rcases K with _ | K
    · simp at hK; omega
    · exact ⟨d, K, hd1, hd, Or.inl hK⟩
  by_cases h2 : Special g (h - 1)
  · right
    rcases h2 with h0 | ⟨d, K, hd1, hd, hK⟩
    · omega
    have hP : 1 ≤ (d + 1) * g ^ K := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
    have hK' : h = (d + 1) * g ^ K := by omega
    rcases Nat.lt_or_ge (d + 1) g with hlt | hge
    · rcases K with _ | K
      · simp at hK'; omega
      · exact ⟨d + 1, K, by omega, by omega, Or.inr hK'⟩
    · refine ⟨1, K, le_rfl, by omega, Or.inr ?_⟩
      rw [hK', show d + 1 = g by omega, one_mul, pow_succ']
  · left; exact ⟨h1, h2⟩

/-- **`thm:structure`(iii), generic case.**  For `n ≥ g^{r+1}` with neither `h` nor `h-1`
special (`h = ⌊n/g^r⌋`), `n` is rule-solvable iff it is locally admissible (the paper: "If
neither is, the rule is the Claim"). -/
theorem structure_iii_generic (g : ℕ) (hg : 2 ≤ g) (A : AdmData) {n : ℕ}
    (hn : g ^ (A.r + 1) ≤ n) (h0 : ¬ Special g (n / g ^ A.r))
    (h1 : ¬ Special g (n / g ^ A.r - 1)) : RuleSolvable g A n ↔ LocAdm g A n := by
  have hh := h_ge_of_ge hg hn
  constructor
  · rintro ⟨u, v, e, hl, ⟨π, hπ, hP⟩, -⟩; exact locAdm_of_lowPair hg A hl hπ hP
  · intro hla
    obtain ⟨u, v, e, π, hl, hπ, hP⟩ := lowPair_of_locAdm hg A (by omega) hla
    refine ⟨u, v, e, hl, ⟨π, hπ, hP⟩, Or.inl ?_⟩
    rcases e_cases hl.2.2.2.2.1 with rfl | rfl
    · simpa using h0
    · exact h1

/-- The family `{[d (g-1)^k l] : k ≥ 1, k ≡ κ (2)}` *occurs* (all its members are not
rule-solvable). -/
def BadFam9 (g : ℕ) (A : AdmData) (d l κ : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k % 2 = κ → ¬ RuleSolvable g A (fam9 g A.r d k l)

/-- The family `{[d 0^k l] : k ≥ 1, k ≡ κ (2)}` occurs. -/
def BadFam0 (g : ℕ) (A : AdmData) (d l κ : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k % 2 = κ → ¬ RuleSolvable g A (fam0 g A.r d k l)

theorem parity_transfer {P : ℕ → Prop} (hP : ∀ k, P (k + 1) ↔ P (k + 3)) {k k' : ℕ}
    (hk : 1 ≤ k) (hk' : 1 ≤ k') (hpar : k % 2 = k' % 2) : P k ↔ P k' := by
  have step : ∀ k j, 1 ≤ k → (P k ↔ P (k + 2 * j)) := by
    intro k j hk
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ih]
      obtain ⟨m, hm⟩ : ∃ m, k + 2 * j = m + 1 := ⟨k + 2 * j - 1, by omega⟩
      rw [hm, hP m, show k + 2 * (j + 1) = m + 3 by omega]
  rcases Nat.le_total k k' with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, k' = k + 2 * j := ⟨(k' - k) / 2, by omega⟩
    exact step k j hk
  · obtain ⟨j, rfl⟩ : ∃ j, k = k' + 2 * j := ⟨(k - k') / 2, by omega⟩
    exact (step k' j hk').symm

/-- "Whether a family occurs is decided by testing one of its members." -/
theorem badFam9_of_one (g : ℕ) (hg : 2 ≤ g) (A : AdmData) {d l k : ℕ} (hd1 : 1 ≤ d)
    (hd : d ≤ g - 1) (hl : l < g ^ A.r) (hk : 1 ≤ k)
    (hbad : ¬ RuleSolvable g A (fam9 g A.r d k l)) : BadFam9 g A d l (k % 2) := by
  intro k' hk' hpar
  rwa [← parity_transfer (P := fun k => RuleSolvable g A (fam9 g A.r d k l))
    (fam9_period g hg A hd1 hd hl) hk hk' hpar.symm]

theorem badFam0_of_one (g : ℕ) (hg : 2 ≤ g) (A : AdmData) {d l k : ℕ} (hd1 : 1 ≤ d)
    (hd : d ≤ g - 1) (hl : l < g ^ A.r) (hk : 1 ≤ k)
    (hbad : ¬ RuleSolvable g A (fam0 g A.r d k l)) : BadFam0 g A d l (k % 2) := by
  intro k' hk' hpar
  rwa [← parity_transfer (P := fun k => RuleSolvable g A (fam0 g A.r d k l))
    (fam0_period g hg A hd1 hd hl) hk hk' hpar.symm]

/-- `n` lies in a family that occurs. -/
def InBadFamily (g : ℕ) (A : AdmData) (n : ℕ) : Prop :=
  ∃ d l κ, 1 ≤ d ∧ d ≤ g - 1 ∧ l < g ^ A.r ∧ κ ≤ 1 ∧
    ((BadFam9 g A d l κ ∧ ∃ k, 1 ≤ k ∧ k % 2 = κ ∧ n = fam9 g A.r d k l) ∨
     (BadFam0 g A d l κ ∧ ∃ k, 1 ≤ k ∧ k % 2 = κ ∧ n = fam0 g A.r d k l))

theorem not_rs_of_bad {g : ℕ} {A : AdmData} {n : ℕ} (h : InBadFamily g A n) :
    ¬ RuleSolvable g A n := by
  obtain ⟨d, l, κ, -, -, -, -, ⟨hb, k, hk, hκ, rfl⟩ | ⟨hb, k, hk, hκ, rfl⟩⟩ := h
  · exact hb k hk hκ
  · exact hb k hk hκ

/-- **Theorem `thm:structure`(iii).**

Paper: D9 §2, Theorem \ref{thm:structure}(iii) (label thm:structure).  An integer
`n ≥ g^{r+1}` is not rule-solvable iff it is not locally admissible or it belongs to one of the
families `{[d (g-1)^k l] : k ≥ 1, k ≡ κ (2)}`, `{[d 0^k l] : k ≥ 1, k ≡ κ (2)}`
(`1 ≤ d ≤ g-1`, `0 ≤ l < g^r`, `κ ∈ {0,1}`) that occur, a family occurring when its members are
not rule-solvable.  That a family occurs as soon as one member is not rule-solvable is
`badFam9_of_one` / `badFam0_of_one`.  The number of families, `2·(g-1)·g^r·2 = 4(g-1)g^r`, is the
size of the index range `(shape, d, l, κ)` and is not restated as a cardinality. -/
theorem structure_iii (g : ℕ) (hg : 2 ≤ g) (A : AdmData) {n : ℕ} (hn : g ^ (A.r + 1) ≤ n) :
    ¬ RuleSolvable g A n ↔ ¬ LocAdm g A n ∨ InBadFamily g A n := by
  have hh := h_ge_of_ge hg hn
  have hG : 0 < g ^ A.r := pow_pos (by omega) _
  have hl : n % g ^ A.r < g ^ A.r := Nat.mod_lt _ hG
  have hn' : n = n % g ^ A.r + g ^ A.r * (n / g ^ A.r) := (Nat.mod_add_div n _).symm
  constructor
  · intro hno
    rcases structure_iii_cover hg hh with ⟨h0, h1⟩ | ⟨d, k, hd1, hd, h9 | h0⟩
    · left; rwa [← structure_iii_generic g hg A hn h0 h1]
    · right
      have hfam : n = fam9 g A.r d (k + 1) (n % g ^ A.r) := by
        unfold fam9; rw [← h9]; exact hn'
      refine ⟨d, n % g ^ A.r, (k + 1) % 2, hd1, hd, hl, by omega, Or.inl ⟨?_, k + 1, by omega,
        rfl, hfam⟩⟩
      exact badFam9_of_one g hg A hd1 hd hl (by omega) (by rw [← hfam]; exact hno)
    · right
      have hfam : n = fam0 g A.r d (k + 1) (n % g ^ A.r) := by
        unfold fam0; rw [← h0]; exact hn'
      refine ⟨d, n % g ^ A.r, (k + 1) % 2, hd1, hd, hl, by omega, Or.inr ⟨?_, k + 1, by omega,
        rfl, hfam⟩⟩
      exact badFam0_of_one g hg A hd1 hd hl (by omega) (by rw [← hfam]; exact hno)
  · rintro (hla | hbad)
    · rintro ⟨u, v, e, hlp, ⟨π, hπ, hP⟩, -⟩; exact hla (locAdm_of_lowPair hg A hlp hπ hP)
    · exact not_rs_of_bad hbad

/-- Local admissibility depends only on `n mod g^r (g-1)`. -/
theorem locAdm_periodic (g : ℕ) (A : AdmData) (n : ℕ) :
    LocAdm g A n ↔ LocAdm g A (n % (g ^ A.r * (g - 1))) := by
  unfold LocAdm; rw [Nat.mod_mod]

/-- **Theorem `thm:structure`, "In particular".**

Paper: D9 §2, Theorem \ref{thm:structure}, last sentence.  The set of `n` with `Sol(n) = ∅` is
the union of the residue classes modulo `g^r(g-1)` of the `n` that are not locally admissible
(`locAdm_periodic`), of the families of (iii) that occur, and of a finite set contained in
`[0, g^{3r+5})`: `Sol(n) = ∅` iff `n` is not locally admissible, or lies in a family that occurs,
or `n < g^{3r+5}` (and `Sol(n) = ∅`). -/
theorem structure_in_particular (g : ℕ) (hg : 2 ≤ g) (A : AdmData) (n : ℕ) :
    Sol g A n = ∅ ↔ ¬ LocAdm g A n ∨ InBadFamily g A n ∨ (n < g ^ (3 * A.r + 5) ∧ Sol g A n = ∅) := by
  constructor
  · intro hs
    rcases Nat.lt_or_ge n (g ^ (3 * A.r + 5)) with hlt | hge
    · exact Or.inr (Or.inr ⟨hlt, hs⟩)
    · have hrs : ¬ RuleSolvable g A n := fun h => by
        have := structure_ii g hg A n hge h
        rw [hs] at this; exact Set.not_nonempty_empty this
      have hn : g ^ (A.r + 1) ≤ n :=
        le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hge
      rcases (structure_iii g hg A hn).1 hrs with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · rintro (h | h | ⟨-, h⟩)
    · rw [Set.eq_empty_iff_forall_notMem]
      intro p hp; exact h ((threeshapes_i_ii g hg A n).1 ⟨p, hp⟩)
    · exact structure_i g hg A n (not_rs_of_bad h)
    · exact h

/-! ## Further results: Theorem `pvr6-thm:dichotomy` (balanced primes) -/

/-- Number of occurrences of the digit `j` in the base-`g` expansion of `p`. -/
def dcount (g p j : ℕ) : ℕ := (Nat.digits g p).count j

/-- Perfectly balanced in base `g`: all `g` digits occur equally often. -/
def PerfBal (g p : ℕ) : Prop := ∃ t, ∀ j < g, dcount g p j = t

/-- `1`-balanced in base `g`: the digit counts differ by at most `1`. -/
def OneBal (g p : ℕ) : Prop := ∀ i < g, ∀ j < g, dcount g p i ≤ dcount g p j + 1

theorem sum_count_mul {g : ℕ} (L : List ℕ) (hL : ∀ x ∈ L, x < g) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.range g, L.count j * f j = (L.map f).sum := by
  rw [Finset.sum_list_map_count]
  symm
  apply Finset.sum_subset
  · intro x hx; simp only [List.mem_toFinset] at hx; exact Finset.mem_range.mpr (hL x hx)
  · intro x _ hx
    simp only [List.mem_toFinset] at hx
    simp [List.count_eq_zero_of_not_mem hx]

theorem perfBal_facts {g p t : ℕ} (hg : 2 ≤ g) (h : ∀ j < g, dcount g p j = t) :
    sg g p * 2 = t * (g * (g - 1)) ∧ (Nat.digits g p).length = g * t := by
  have hL : ∀ x ∈ Nat.digits g p, x < g := fun x hx => Nat.digits_lt_base (by omega) hx
  constructor
  · have := sum_count_mul (Nat.digits g p) hL id
    simp only [List.map_id, id] at this
    unfold sg; rw [← this]
    rw [Finset.sum_congr rfl (fun j hj => by rw [show (Nat.digits g p).count j = t from
      h j (Finset.mem_range.mp hj)]), ← Finset.mul_sum, mul_assoc, Finset.sum_range_id_mul_two]
  · have := sum_count_mul (Nat.digits g p) hL (fun _ => 1)
    simp only [mul_one, List.map_const', List.sum_replicate, smul_eq_mul] at this
    rw [← this, Finset.sum_congr rfl (fun j hj => show (Nat.digits g p).count j = t from
      h j (Finset.mem_range.mp hj))]
    simp

/-- **Theorem `pvr6-thm:dichotomy`(a), first sentence.**

Paper: D9 Appendix (Further results), Theorem \ref{pvr6-thm:dichotomy}(a) (label
pvr6-thm:dichotomy); the paper attributes it to Martin–Mauduit–Rivat [MMR19, Remarque 2.5]; the
proof is elementary and is formalized here, no published input is used.  For `g ≥ 4`, no prime
`p > g - 1` is perfectly balanced in base `g`. -/
theorem pvr6_a_large (g : ℕ) (hg : 4 ≤ g) (p : ℕ) (hp : p.Prime) (hpg : g - 1 < p) :
    ¬ PerfBal g p := by
  rintro ⟨t, ht⟩
  obtain ⟨hs, -⟩ := perfBal_facts (by omega) ht
  have hmod := sg_modEq g (by omega) p
  rcases Nat.even_or_odd g with ⟨m, hm⟩ | ⟨H, hH⟩
  · -- `s = t m (g-1)`, so `(g-1) ∣ p`
    have hs' : sg g p = t * m * (g - 1) := by
      have : sg g p * 2 = (t * m * (g - 1)) * 2 := by rw [hs, hm]; ring
      omega
    have hdvd : (g - 1) ∣ p := by
      apply Nat.dvd_of_mod_eq_zero; rw [hmod, hs']; simp
    rcases (Nat.dvd_prime hp).1 hdvd with h | h <;> omega
  · -- `g = 2H + 1`, `s = t g H`, so `H ∣ p`
    have hs' : sg g p = t * g * H := by
      have : sg g p * 2 = (t * g * H) * 2 := by rw [hs, hH]; simp; ring
      omega
    have hH2 : (g - 1) = 2 * H := by omega
    have hdvd : H ∣ p := by
      have h1 : p % (2 * H) = sg g p % (2 * H) := by rw [← hH2]; exact hmod
      have h2 : H ∣ sg g p := ⟨t * g, by rw [hs']; ring⟩
      have hd2 : H ∣ 2 * H := Dvd.intro_left 2 rfl
      have e1 : p % H = sg g p % H := by
        rw [← Nat.mod_mod_of_dvd p hd2, h1, Nat.mod_mod_of_dvd _ hd2]
      exact Nat.dvd_of_mod_eq_zero (by rw [e1]; exact Nat.mod_eq_zero_of_dvd h2)
    rcases (Nat.dvd_prime hp).1 hdvd with h | h <;> omega

/-- **Theorem `pvr6-thm:dichotomy`(a), base 3.**  Perfectly balanced base-3 primes lie in
`[3^{6k+2}, 3^{6k+3})` for some `k`. -/
theorem pvr6_a_three (p : ℕ) (hp : p.Prime) (hpb : PerfBal 3 p) :
    ∃ k, 3 ^ (6 * k + 2) ≤ p ∧ p < 3 ^ (6 * k + 3) := by
  obtain ⟨t, ht⟩ := hpb
  obtain ⟨hs, hlen⟩ := perfBal_facts (by norm_num) ht
  have hp0 : p ≠ 0 := hp.ne_zero
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h0 := ht 0 (by norm_num); have h2 := ht 2 (by norm_num)
    simp [dcount] at h0 h2; omega
  have hodd : p % 2 = 1 := hp.eq_one_or_self_of_dvd 2 |> fun h => by
    rcases Nat.even_or_odd p with ⟨m, hm⟩ | ⟨m, hm⟩
    · exfalso
      rcases h ⟨m, by omega⟩ with h | h <;> omega
    · omega
  have hmod := sg_modEq 3 (by norm_num) p
  norm_num at hmod hs
  -- `s = 3t` is odd, so `t` is odd
  have ht2 : t % 2 = 1 := by omega
  refine ⟨t / 2, ?_, ?_⟩
  · have := Nat.base_pow_length_digits_le 3 p (by norm_num) hp0
    rw [hlen, show 3 * t = 6 * (t / 2) + 2 + 1 by omega, pow_succ'] at this
    omega
  · have := Nat.lt_base_pow_length_digits (b := 3) (m := p) (by norm_num)
    rwa [hlen, show 3 * t = 6 * (t / 2) + 3 by omega] at this

/-- Sum of three perfectly balanced base-3 primes. -/
def ThreePB3 (n : ℕ) : Prop :=
  ∃ p q s, p.Prime ∧ q.Prime ∧ s.Prime ∧ PerfBal 3 p ∧ PerfBal 3 q ∧ PerfBal 3 s ∧ n = p + q + s

theorem pb3_gap {p k : ℕ} (hp : p.Prime) (hpb : PerfBal 3 p) (h1 : 3 ^ (6 * k + 3) ≤ p) :
    3 ^ (6 * k + 8) ≤ p := by
  obtain ⟨k', hk1, hk2⟩ := pvr6_a_three p hp hpb
  have : k < k' := by
    by_contra h
    have : 3 ^ (6 * k' + 3) ≤ 3 ^ (6 * k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hk1

/-- **Theorem `pvr6-thm:dichotomy`(a), consequence for `g = 3`.**  No integer in
`[3^{6k+4}, 3^{6k+8})` is a sum of three perfectly balanced base-3 primes.  (The paper's
"positive lower density" of the odd non-representable integers follows from this; the density
bound itself is `pvr6_a_density`.) -/
theorem pvr6_a_three_gap (k n : ℕ) (h1 : 3 ^ (6 * k + 4) ≤ n) (h2 : n < 3 ^ (6 * k + 8)) :
    ¬ ThreePB3 n := by
  rintro ⟨p, q, s, hp, hq, hs, hbp, hbq, hbs, rfl⟩
  have h34 : 3 ^ (6 * k + 4) = 3 * 3 ^ (6 * k + 3) := by rw [pow_succ']
  -- the largest of the three primes is `≥ 3^{6k+3}`
  rcases le_or_gt (3 ^ (6 * k + 3)) p with hp' | hp'
  · have := pb3_gap hp hbp hp'; omega
  rcases le_or_gt (3 ^ (6 * k + 3)) q with hq' | hq'
  · have := pb3_gap hq hbq hq'; omega
  rcases le_or_gt (3 ^ (6 * k + 3)) s with hs' | hs'
  · have := pb3_gap hs hbs hs'; omega
  omega

/-- A one-balanced number with `g t` digits is perfectly balanced (proof of
`pvr6-thm:dichotomy`(b)). -/
theorem oneBal_perfBal {g p t : ℕ} (hg : 2 ≤ g) (hlen : (Nat.digits g p).length = g * t)
    (h1 : OneBal g p) : PerfBal g p := by
  have hL : ∀ x ∈ Nat.digits g p, x < g := fun x hx => Nat.digits_lt_base (by omega) hx
  have hsum : ∑ j ∈ Finset.range g, dcount g p j = g * t := by
    have := sum_count_mul (Nat.digits g p) hL (fun _ => 1)
    simp only [mul_one, List.map_const', List.sum_replicate, smul_eq_mul] at this
    rw [← hlen]; simpa [dcount] using this
  -- take `m = dcount g p 0`
  by_contra hno
  apply hno
  refine ⟨t, fun j hj => ?_⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · -- some count `< t`; then all counts `≤ t`, sum `< g t`
    have hall : ∀ i ∈ Finset.range g, dcount g p i ≤ t := by
      intro i hi; have := h1 i (Finset.mem_range.mp hi) j hj; omega
    have : ∑ i ∈ Finset.range g, dcount g p i < ∑ _i ∈ Finset.range g, t :=
      Finset.sum_lt_sum hall ⟨j, Finset.mem_range.mpr hj, hlt⟩
    simp at this; omega
  · have hall : ∀ i ∈ Finset.range g, t ≤ dcount g p i := by
      intro i hi; have := h1 j hj i (Finset.mem_range.mp hi); omega
    have : ∑ _i ∈ Finset.range g, t < ∑ i ∈ Finset.range g, dcount g p i :=
      Finset.sum_lt_sum hall ⟨j, Finset.mem_range.mpr hj, hgt⟩
    simp at this; omega

/-- **Theorem `pvr6-thm:dichotomy`(b), first two sentences.**

Paper: D9 Appendix, Theorem \ref{pvr6-thm:dichotomy}(b) (label pvr6-thm:dichotomy); attributed
to [MMR19, §7 (29)] with Remarque 2.5; formalized here from the paper's own elementary proof.
For `g ≥ 4` and `t ≥ 1` (the paper: `t ≥ 2`), no prime in `[g^{gt-1}, g^{gt})` is `1`-balanced,
and no `n ∈ (3 g^{gt-1}, g^{gt})` is a sum of three `1`-balanced base-`g` primes.  The density
value `(g-3)/(6(g^g-1))` is not formalized. -/
theorem pvr6_b (g t : ℕ) (hg : 4 ≤ g) (ht : 1 ≤ t) :
    (∀ p, p.Prime → g ^ (g * t - 1) ≤ p → p < g ^ (g * t) → ¬ OneBal g p) ∧
    (∀ n, 3 * g ^ (g * t - 1) < n → n < g ^ (g * t) →
      ¬ ∃ p q s, p.Prime ∧ q.Prime ∧ s.Prime ∧ OneBal g p ∧ OneBal g q ∧ OneBal g s ∧
        n = p + q + s) := by
  have hA : ∀ p, p.Prime → g ^ (g * t - 1) ≤ p → p < g ^ (g * t) → ¬ OneBal g p := by
    intro p hp h1 h2 hob
    have hp0 : p ≠ 0 := hp.ne_zero
    -- the number of digits is `g t`
    have hlen : (Nat.digits g p).length = g * t := by
      have a := Nat.base_pow_length_digits_le g p (by omega) hp0
      have b := Nat.lt_base_pow_length_digits (b := g) (m := p) (by omega)
      apply le_antisymm
      · by_contra hc
        have : g ^ (g * t + 1) ≤ g ^ (Nat.digits g p).length :=
          Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_succ] at this
        have := Nat.mul_le_mul_right g h2.le  -- p * g < g^{gt} * g
        nlinarith
      · by_contra hc
        have : g ^ (Nat.digits g p).length ≤ g ^ (g * t - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
    have hgp : g - 1 < p := by
      have : g ≤ g ^ (g * t - 1) := by
        calc g = g ^ 1 := (pow_one g).symm
          _ ≤ g ^ (g * t - 1) := Nat.pow_le_pow_right (by omega)
            (by have : 4 ≤ g * t := by nlinarith
                omega)
      omega
    exact pvr6_a_large g hg p hp hgp (oneBal_perfBal (by omega) hlen hob)
  refine ⟨hA, ?_⟩
  rintro n h1 h2 ⟨p, q, s, hp, hq, hs, hbp, hbq, hbs, rfl⟩
  have ep : p < g ^ (g * t - 1) := by
    by_contra hc; exact hA p hp (by omega) (by omega) hbp
  have eq' : q < g ^ (g * t - 1) := by
    by_contra hc; exact hA q hq (by omega) (by omega) hbq
  have es : s < g ^ (g * t - 1) := by
    by_contra hc; exact hA s hs (by omega) (by omega) hbs
  omega

open Classical in
/-- **Theorem `pvr6-thm:dichotomy`(a), the density claim for `g = 3`**, with an explicit
constant: for `X ≥ 3^8`, at least `X / 3^{10}` odd `n < X` are not sums of three perfectly
balanced base-3 primes.  So this set has lower density `≥ 3^{-10} > 0`. -/
theorem pvr6_a_density (X : ℕ) (hX : 3 ^ 8 ≤ X) :
    X ≤ 3 ^ 10 * ((Finset.range X).filter (fun n => n % 2 = 1 ∧ ¬ ThreePB3 n)).card := by
  set j := Nat.log 3 X
  have hj1 : 3 ^ j ≤ X := Nat.pow_log_le_self 3 (by omega)
  have hj2 : X < 3 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  have hj8 : 8 ≤ j := Nat.le_log_of_pow_le (by norm_num) hX
  set k := (j - 8) / 6
  set A := 3 ^ (6 * k + 4)
  have hA81 : 3 ^ (6 * k + 8) = 81 * A := by simp only [A]; rw [show 6 * k + 8 = 4 + (6 * k + 4) by ring, pow_add]; norm_num
  have hAX : 81 * A ≤ X := by
    rw [← hA81]; exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hj1
  have hXA : X < 3 ^ 10 * A := by
    have : 3 ^ (j + 1) ≤ 3 ^ (6 * k + 14) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 3 ^ (6 * k + 14) = 3 ^ 10 * A := by
      simp only [A]; rw [show 6 * k + 14 = 10 + (6 * k + 4) by ring, pow_add]
    omega
  have hAodd : A % 2 = 1 := by
    simp only [A]; rw [Nat.pow_mod]; norm_num
  have hcard : 40 * A ≤ ((Finset.range X).filter (fun n => n % 2 = 1 ∧ ¬ ThreePB3 n)).card := by
    have := Finset.card_le_card_of_injOn (fun i => A + 2 * i) (s := Finset.range (40 * A))
      (t := (Finset.range X).filter (fun n => n % 2 = 1 ∧ ¬ ThreePB3 n)) ?_ ?_
    · simpa using this
    · intro i hi
      simp only [Finset.coe_range, Set.mem_Iio] at hi
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      refine ⟨by omega, by omega, pvr6_a_three_gap k _ (by omega) (by omega)⟩
    · intro a _ b _ h; simp only at h; omega
  omega

/-! ## Theorem `thm:closed`(b), even `g` -/

/-- The model `M_1` (`def:data`): `r = 1`, `X` the units of `{1,…,g-1}` (prime to `g`), `Y` all
digits, `R` the classes prime to `g - 1`. -/
def M1 (g : ℕ) : AdmData :=
  ⟨1, {u | 1 ≤ u ∧ u < g ∧ Nat.Coprime u g}, {v | v < g}, {z | Int.gcd z ((g : ℤ) - 1) = 1}⟩

theorem q_cast {g : ℕ} (hg : 2 ≤ g) : (g : ℤ) - 1 = ((g - 1 : ℕ) : ℤ) := by
  push_cast [Nat.cast_sub (show 1 ≤ g by omega)]; ring

theorem gcd_int_nat {g : ℕ} (hg : 2 ≤ g) (a : ℕ) :
    Int.gcd ((a : ℤ) % ((g : ℤ) - 1)) ((g : ℤ) - 1) = Nat.gcd a (g - 1) := by
  rw [Int.gcd_emod, q_cast hg, Int.gcd_natCast_natCast]

theorem coprime_g_pred {g : ℕ} (hg : 2 ≤ g) : Nat.Coprime g (g - 1) := by
  simpa using coprime_pow_pred hg 1

/-- `thm:closed`(b), local admissibility for even `g`: `n` is locally admissible for `M_1` iff
`gcd(n, g-1) = 1`. -/
theorem closed_b_locAdm_even (g : ℕ) (hg : 2 ≤ g) (heven : g % 2 = 0) (n : ℕ) :
    LocAdm g (M1 g) n ↔ Nat.Coprime n (g - 1) := by
  have hodd : Nat.Coprime 2 (g - 1) := Nat.coprime_two_left.mpr ⟨g / 2 - 1, by omega⟩
  have hco := coprime_pow_pred hg 1
  constructor
  · rintro ⟨a, b, hab, -, -, hmod, hR⟩
    have hR' : Int.gcd ((a : ℤ) % ((g : ℤ) - 1)) ((g : ℤ) - 1) = 1 := hR
    rw [gcd_int_nat hg] at hR'
    have h1 : Nat.ModEq (g - 1) (a + b) n := Nat.ModEq.of_mul_left (g ^ (M1 g).r) hab
    have h2 : Nat.ModEq (g - 1) (a + b) (2 * a) := by
      rw [two_mul]; exact Nat.ModEq.add_left a (show Nat.ModEq (g - 1) b a from hmod.symm)
    have : Nat.gcd n (g - 1) = Nat.gcd (2 * a) (g - 1) := (h1.symm.trans h2).gcd_eq
    rw [Nat.Coprime, this]
    exact Nat.coprime_mul_iff_left.mpr ⟨hodd, hR'⟩
  · intro hn
    set S := n * (g / 2)
    obtain ⟨a, ha1, ha2⟩ := Nat.chineseRemainder hco 1 S
    obtain ⟨b, hb1, hb2⟩ := Nat.chineseRemainder hco (n + g - 1) S
    have hg1 : g ^ (M1 g).r = g := by simp [M1]
    refine ⟨a, b, ?_, ?_, ?_, ha2.trans hb2.symm, ?_⟩
    · apply (Nat.modEq_and_modEq_iff_modEq_mul hco).mp
      constructor
      · have : Nat.ModEq (g ^ 1) (a + b) (1 + (n + g - 1)) := Nat.ModEq.add ha1 hb1
        refine this.trans ?_
        show (1 + (n + g - 1)) % g ^ 1 = n % g ^ 1
        rw [pow_one, show 1 + (n + g - 1) = n + g * 1 by omega, Nat.add_mul_mod_self_left]
      · have h1 : Nat.ModEq (g - 1) (a + b) (S + S) := Nat.ModEq.add ha2 hb2
        have h2 : S + S = n * g := by simp only [S]; rw [← mul_add]; congr 1; omega
        have h3 : Nat.ModEq (g - 1) g 1 := Nat.modEq_sub (by omega)
        have h4 : Nat.ModEq (g - 1) (n * g) n := by simpa using h3.mul_left n
        rw [h2] at h1
        exact h1.trans h4
    · show a % g ^ 1 ∈ {u | 1 ≤ u ∧ u < g ∧ Nat.Coprime u g}
      rw [ha1, pow_one, Nat.mod_eq_of_lt (by omega)]
      exact ⟨le_rfl, by omega, Nat.coprime_one_left _⟩
    · show b % g ^ 1 < g
      rw [pow_one]; exact Nat.mod_lt _ (by omega)
    · show Int.gcd ((a : ℤ) % ((g : ℤ) - 1)) ((g : ℤ) - 1) = 1
      rw [gcd_int_nat hg, ha2.gcd_eq]
      exact Nat.coprime_mul_iff_left.mpr ⟨hn,
        Nat.Coprime.coprime_dvd_left ⟨2, by omega⟩ (coprime_g_pred hg)⟩

/-- For even `g` and `gcd(n, g-1) = 1`, `π ∈ Π(u,v,e)` iff `s(h-e) + n_0 + π` is even. -/
theorem piCond_M1_even {g : ℕ} (hg : 2 ≤ g) (heven : g % 2 = 0) {n u v e π : ℕ}
    (hn : Nat.Coprime n (g - 1)) (hl : LowPair g (M1 g) n u v e) (hπ : π ≤ 1) :
    PiCond g (M1 g) n u v e π ↔ (sg g (n / g - e) + n % g + π) % 2 = 0 := by
  obtain ⟨-, -, hu, hv, he, heh, huv⟩ := hl
  have hg1 : g ^ (M1 g).r = g := by simp [M1]
  rw [hg1] at hu hv heh huv
  have hsu : sg g u = u := sg_lt hg hu
  have hsv : sg g v = v := sg_lt hg hv
  unfold PiCond
  rw [hg1, hsu, hsv]
  set M := n / g - e with hM
  set q : ℤ := (g : ℤ) - 1
  have key1 : ((sg g M : ℤ) + q * π - ((u : ℤ) - v)) % 2 = 0 ↔ (sg g M + n % g + π) % 2 = 0 := by
    have huvZ : (u : ℤ) + v = (n % g : ℕ) + e * g := by exact_mod_cast huv
    rcases e_cases he with rfl | rfl <;> rcases e_cases hπ with rfl | rfl <;>
      simp only [q] <;> push_cast at huvZ ⊢ <;> omega
  rw [key1]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    show Int.gcd _ q = 1
    rw [Int.gcd_emod]
    set S : ℤ := (u : ℤ) + ((sg g M : ℤ) + q * π - ((u : ℤ) - v)) / 2
    have hT : ((sg g M : ℤ) + q * π - ((u : ℤ) - v)) % 2 = 0 := key1.2 h
    obtain ⟨k7, hk7⟩ : (2 : ℤ) ∣ (sg g M : ℤ) + q * π - ((u : ℤ) - v) := Int.dvd_of_emod_eq_zero hT
    have hS : S = u + k7 := by simp only [S]; rw [hk7]; simp
    obtain ⟨k5, hk5⟩ := dvd_sub_sg hg M
    have hnZ : (n : ℤ) = u + v + g * M := by
      have h1 := Nat.mod_add_div n g
      have h2 : ((n / g - e : ℕ) : ℤ) = (n / g : ℕ) - e := Nat.cast_sub heh
      have h3 : (u : ℤ) + v = (n % g : ℕ) + e * g := by exact_mod_cast huv
      have h4 : (n : ℤ) = (n % g : ℕ) + g * (n / g : ℕ) := by exact_mod_cast h1.symm
      rw [hM, h2]; linear_combination h4 - h3
    -- `n = 2S - q (π - M) + (M - s(M))`
    have hn2 : (n : ℤ) = 2 * S + q * (k5 - π + M) := by
      rw [hS]; simp only [q] at hk7 ⊢; linear_combination hnZ + hk7 + hk5
    set d := Int.gcd S q
    have hdS : (d : ℤ) ∣ S := Int.gcd_dvd_left S q
    have hdq : (d : ℤ) ∣ q := Int.gcd_dvd_right S q
    have hdn : (d : ℤ) ∣ (n : ℤ) := by
      rw [hn2]; exact dvd_add (dvd_mul_of_dvd_right hdS 2) (dvd_mul_of_dvd_left hdq _)
    have hdq' : (d : ℤ) ∣ ((g - 1 : ℕ) : ℤ) := by rw [← q_cast hg]; exact hdq
    have := Int.dvd_gcd hdn hdq'
    rw [Int.gcd_natCast_natCast, hn] at this
    exact Nat.dvd_one.mp this

/-- The rule for `M_1`, even `g`, `gcd(n, g-1) = 1`: `n` is rule-solvable iff
(`n_0 ≥ 1` and (`h` not special or `s(h) + n_0` even)) or (`n_0 ≤ g-2`, `h ≥ 1` and (`h-1` not
special or `s(h-1) + n_0` even)). -/
theorem rs_M1_even {g : ℕ} (hg : 2 ≤ g) (heven : g % 2 = 0) {n : ℕ}
    (hn : Nat.Coprime n (g - 1)) :
    RuleSolvable g (M1 g) n ↔
      (1 ≤ n % g ∧ (¬ Special g (n / g) ∨ (sg g (n / g) + n % g) % 2 = 0)) ∨
      (n % g ≤ g - 2 ∧ 1 ≤ n / g ∧
        (¬ Special g (n / g - 1) ∨ (sg g (n / g - 1) + n % g) % 2 = 0)) := by
  have hg1 : g ^ (M1 g).r = g := by simp [M1]
  have hn0 : n % g < g := Nat.mod_lt _ (by omega)
  constructor
  · rintro ⟨u, v, e, hl, ⟨π, hπ, hP⟩, hor⟩
    have hl' := hl
    obtain ⟨⟨hu1, -, -⟩, -, hu, hv, he, heh, huv⟩ := hl'
    rw [hg1] at hu hv heh huv
    have hor' : ¬ Special g (n / g - e) ∨ (sg g (n / g - e) + n % g) % 2 = 0 := by
      rcases hor with h | h
      · left; rwa [hg1] at h
      · right; have := (piCond_M1_even hg heven hn hl (by omega)).1 h; simpa using this
    rcases e_cases he with rfl | rfl
    · left; exact ⟨by omega, by simpa using hor'⟩
    · right; exact ⟨by omega, heh, hor'⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · have hl : LowPair g (M1 g) n 1 (n % g - 1) 0 := by
        refine ⟨⟨le_rfl, by omega, Nat.coprime_one_left _⟩, show n % g - 1 < g by omega, ?_, ?_,
          by omega, Nat.zero_le _, ?_⟩ <;> simp only [hg1] <;> omega
      refine ⟨1, n % g - 1, 0, hl, ⟨(sg g (n / g) + n % g) % 2, by omega,
        (piCond_M1_even hg heven hn hl (by omega)).2 (by simp; omega)⟩, ?_⟩
      rcases h2 with h | h
      · left; rw [hg1]; simpa using h
      · right; exact (piCond_M1_even hg heven hn hl (by omega)).2 (by simp; omega)
    · have hl : LowPair g (M1 g) n (g - 1) (n % g + 1) 1 := by
        refine ⟨⟨by omega, by omega, (coprime_g_pred hg).symm⟩, show n % g + 1 < g by omega,
          ?_, ?_, le_rfl, ?_, ?_⟩ <;> simp only [hg1] <;> omega
      refine ⟨g - 1, n % g + 1, 1, hl, ⟨(sg g (n / g - 1) + n % g) % 2, by omega,
        (piCond_M1_even hg heven hn hl (by omega)).2 (by omega)⟩, ?_⟩
      rcases h3 with h | h
      · left; rw [hg1]; exact h
      · right; exact (piCond_M1_even hg heven hn hl (by omega)).2 (by omega)

theorem not_both_special {g : ℕ} (hg : 2 ≤ g) {h : ℕ} (hh : g ≤ h) :
    ¬ (Special g h ∧ Special g (h - 1)) := by
  rintro ⟨h0, h1⟩
  rcases structure_iii_cover hg hh with ⟨a, -⟩ | ⟨d, k, hd1, hd, rfl | rfl⟩
  · exact a h0
  · exact (fam9_facts hg hd1 hd k).2.2.2.1 h1
  · exact (fam0_facts hg hd1 hd k).2.2.1 h0

/-- **Theorem `thm:closed`(b), even `g`.**

Paper: D9 §2, Theorem \ref{thm:closed}(b) (label thm:closed), the case `g` even.  For the model
`M_1`: (1) `n` is locally admissible iff `gcd(n, g-1) = 1`; (2) a locally admissible `n` of the
form `n = d g^K` or `n = (d+1) g^K - 1` with `1 ≤ d ≤ g-1`, `K ≥ 0`, `d + K` odd has
`Sol(n) = ∅`; (3) every other locally admissible `n ≥ g^8` has `Sol(n) ≠ ∅`.
The cases `g ≡ 1, 3 (mod 4)` of (b) are not formalized. -/
theorem closed_b_even (g : ℕ) (hg : 2 ≤ g) (heven : g % 2 = 0) :
    (∀ n, LocAdm g (M1 g) n ↔ Nat.Coprime n (g - 1)) ∧
    (∀ n d K, 1 ≤ d → d ≤ g - 1 → (d + K) % 2 = 1 → (n = d * g ^ K ∨ n = (d + 1) * g ^ K - 1) →
      LocAdm g (M1 g) n → Sol g (M1 g) n = ∅) ∧
    (∀ n, g ^ 8 ≤ n → LocAdm g (M1 g) n → Sol g (M1 g) n = ∅ →
      ∃ d K, 1 ≤ d ∧ d ≤ g - 1 ∧ (d + K) % 2 = 1 ∧ (n = d * g ^ K ∨ n = (d + 1) * g ^ K - 1)) := by
  have hq : ((g - 1 : ℕ)) % 2 = 1 := by omega
  refine ⟨closed_b_locAdm_even g hg heven, ?_, ?_⟩
  · intro n d K hd1 hd hpar hform hla
    have hn := (closed_b_locAdm_even g hg heven n).1 hla
    rcases K with _ | K
    · -- `n = d < g`, `d` odd
      have hnd : n = d := by rcases hform with rfl | rfl <;> simp
      subst hnd
      rw [Set.eq_empty_iff_forall_notMem]
      rintro ⟨x, y⟩ ⟨hxy, hs, -⟩
      simp only at hxy hs
      rw [sg_lt hg (show x < g by omega), sg_lt hg (show y < g by omega)] at hs
      omega
    apply structure_i g hg (M1 g) n
    rw [rs_M1_even hg heven hn]
    rcases hform with rfl | rfl
    · -- `n = d g^{K+1}`: `n_0 = 0`, `h = d g^K`
      have hdec : d * g ^ (K + 1) = 0 + g * (d * g ^ K) := by ring
      rw [hdec, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega),
        Nat.zero_mod, Nat.zero_div, zero_add]
      rintro (⟨h1, -⟩ | ⟨-, -, h3⟩)
      · omega
      rcases K with _ | K
      · simp only [pow_zero, mul_one, add_zero] at h3 ⊢
        rcases h3 with h | h
        · apply h
          rcases Nat.lt_or_ge d 2 with h2 | h2
          · left; omega
          · right; exact ⟨d - 1, 0, by omega, by omega, by simp⟩
        · rw [sg_lt hg (by omega)] at h; omega
      · obtain ⟨-, s1, -, sp1, -⟩ := fam0_facts hg hd1 hd K
        rcases h3 with h | h
        · exact h sp1
        · rw [s1, add_zero] at h
          have : (K + 1) * (g - 1) % 2 = (K + 1) % 2 := by
            rw [Nat.mul_mod, hq, mul_one, Nat.mod_mod]
          omega
    · -- `n = (d+1) g^{K+1} - 1`: `n_0 = g - 1`, `h = (d+1) g^K - 1`
      rw [special_decomp g d K hg, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), zero_add]
      rintro (⟨-, h2⟩ | ⟨h1, -⟩)
      · rcases h2 with h | h
        · exact h (Or.inr ⟨d, K, hd1, hd, rfl⟩)
        · rw [sg_special hg hd1 hd K] at h
          have : K * (g - 1) % 2 = K % 2 := by rw [Nat.mul_mod, hq, mul_one, Nat.mod_mod]
          omega
      · omega
  · intro n hn8 hla hsol
    have hn := (closed_b_locAdm_even g hg heven n).1 hla
    have hrs : ¬ RuleSolvable g (M1 g) n := fun h => by
      have := structure_ii g hg (M1 g) n (by simpa [M1] using hn8) h
      rw [hsol] at this; exact Set.not_nonempty_empty this
    rw [rs_M1_even hg heven hn] at hrs
    have hh : g ≤ n / g := by
      have := h_ge_of_ge (r := 1) hg (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hn8)
      simpa using this
    have hn0 : n % g < g := Nat.mod_lt _ (by omega)
    have hndec : n = n % g + g * (n / g) := (Nat.mod_add_div n g).symm
    push Not at hrs
    obtain ⟨hA, hB⟩ := hrs
    rcases Nat.lt_or_ge (n % g) 1 with h0 | h0
    · -- `n_0 = 0`: `h - 1` special and `s(h-1)` odd
      obtain ⟨hs, hodd⟩ := hB (by omega) (by omega)
      rcases structure_iii_cover hg hh with ⟨-, a⟩ | ⟨d, k, hd1, hd, h9 | h0'⟩
      · exact absurd hs a
      · rw [h9] at hs; exact absurd hs (fam9_facts hg hd1 hd k).2.2.2.1
      · obtain ⟨-, s1, -, -, -⟩ := fam0_facts hg hd1 hd k
        rw [h0', s1] at hodd
        have : (k + 1) * (g - 1) % 2 = (k + 1) % 2 := by rw [Nat.mul_mod, hq, mul_one, Nat.mod_mod]
        refine ⟨d, k + 2, hd1, hd, by omega, Or.inl ?_⟩
        rw [hndec, h0', show n % g = 0 by omega]; ring
    · rcases Nat.lt_or_ge (n % g) (g - 1) with h1 | h1
      · -- both low pairs: both `h`, `h - 1` special: impossible
        exact absurd ⟨(hA h0).1, (hB (by omega) (by omega)).1⟩ (not_both_special hg hh)
      · -- `n_0 = g - 1`: `h` special and `s(h) + g - 1` odd
        obtain ⟨hs, hodd⟩ := hA h0
        rcases structure_iii_cover hg hh with ⟨a, -⟩ | ⟨d, k, hd1, hd, h9 | h0'⟩
        · exact absurd hs a
        · rw [h9, sg_special hg hd1 hd (k + 1)] at hodd
          have : (k + 1) * (g - 1) % 2 = (k + 1) % 2 := by
            rw [Nat.mul_mod, hq, mul_one, Nat.mod_mod]
          refine ⟨d, k + 2, hd1, hd, by omega, Or.inr ?_⟩
          rw [hndec, h9, show n % g = g - 1 by omega, special_decomp g d (k + 1) hg]
        · rw [h0'] at hs; exact absurd hs (fam0_facts hg hd1 hd k).2.2.1

end D9Complete
end DigitSums

#print axioms DigitSums.D9Complete.threeshapes_iii
#print axioms DigitSums.D9Complete.locAdm_of_lowPair
#print axioms DigitSums.D9Complete.locAdm_iff_lowPair
#print axioms DigitSums.D9Complete.fam9_period
#print axioms DigitSums.D9Complete.fam0_period
#print axioms DigitSums.D9Complete.badFam9_of_one
#print axioms DigitSums.D9Complete.badFam0_of_one
#print axioms DigitSums.D9Complete.structure_iii_generic
#print axioms DigitSums.D9Complete.structure_iii
#print axioms DigitSums.D9Complete.locAdm_periodic
#print axioms DigitSums.D9Complete.structure_in_particular
#print axioms DigitSums.D9Complete.pvr6_a_large
#print axioms DigitSums.D9Complete.pvr6_a_three
#print axioms DigitSums.D9Complete.pvr6_a_three_gap
#print axioms DigitSums.D9Complete.pvr6_b
#print axioms DigitSums.D9Complete.pvr6_a_density
#print axioms DigitSums.D9Complete.closed_b_locAdm_even
#print axioms DigitSums.D9Complete.closed_b_even
