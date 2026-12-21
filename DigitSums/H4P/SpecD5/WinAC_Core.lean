import DigitSums.H4P.SpecD5.WinAC_Var
import DigitSums.H4P.SpecD5.WinAC_Transfer
import DigitSums.H4P.HL.UR.CubeBox.IntMCQD2_Q12275

/-!
# H4P.SpecD5.WinAC_Core — the exact (non-asymptotic) core of the proof of `thm:window-autocorr`
(Paper 4 v8, App. L, l.1546–1569), with `μ = 3L`, `ν = 4L`, `n = b^L`. Main result `core_bound`.
No `sorry`.
-/

open Finset

namespace H4P.SpecD5.WinAC

open H4P.SpecHL H4P.SpecD5 H4P.SpecD5.WinAC.Fourier

/-- Digit split `s_b(y) = s_b(y mod b^k) + s_b(⌊y/b^k⌋)` for `y ≥ 0` (tree: `Q12275.sb_split_pow`). -/
lemma sb_split_int (b : ℕ) (hb : 2 ≤ b) (k : ℕ) (y : ℤ) (hy : 0 ≤ y) :
    sb b y = sb b (y % ((b ^ k : ℕ) : ℤ)) + sb b (y / ((b ^ k : ℕ) : ℤ)) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hy
  have h := H4P.HL.UR.DC.IntMCQD2.Q12275.sb_split_pow b hb k m
  simp only [H4P.HL.UR.DC.IntMCQD2.Q12275.sb, Int.natAbs_natCast] at h
  simp only [sb, Int.toNat_natCast]
  have e1 : ((m : ℤ) % ((b ^ k : ℕ) : ℤ)) = ((m % b ^ k : ℕ) : ℤ) := by push_cast; rfl
  have e2 : ((m : ℤ) / ((b ^ k : ℕ) : ℤ)) = ((m / b ^ k : ℕ) : ℤ) := by push_cast; rfl
  rw [e1, e2, Int.toNat_natCast, Int.toNat_natCast]
  exact h

/-- `(y / m) mod n = (y mod mn) / m` for `m, n > 0`. -/
lemma div_mod_eq (y m n : ℤ) (hm : 0 < m) (hn : 0 < n) : y / m % n = y % (m * n) / m := by
  have e1 := Int.mul_ediv_add_emod y (m * n)
  set q := y / (m * n)
  set r := y % (m * n)
  have r0 : 0 ≤ r := Int.emod_nonneg _ (mul_pos hm hn).ne'
  have r1 : r < m * n := Int.emod_lt_of_pos _ (mul_pos hm hn)
  have hy : y = r + (n * q) * m := by linear_combination -e1
  have h1 : y / m = r / m + n * q := by rw [hy, Int.add_mul_ediv_right _ _ hm.ne']
  have h2 : 0 ≤ r / m := Int.ediv_nonneg r0 hm.le
  have h3 : r / m < n := by rw [Int.ediv_lt_iff_lt_mul hm]; linarith [mul_comm m n]
  rw [h1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h2 h3]

/-- Three-block digit split: `s_b(y) = s_b(y mod b^μ) + s_b(⌊y/b^μ⌋ mod b^L) + s_b(⌊y/b^{μ+L}⌋)`. -/
lemma sb_split3 (b : ℕ) (hb : 2 ≤ b) (μ L : ℕ) (y : ℤ) (hy : 0 ≤ y) :
    sb b y = sb b (y % ((b ^ μ : ℕ) : ℤ)) + sb b (y / ((b ^ μ : ℕ) : ℤ) % ((b ^ L : ℕ) : ℤ)) +
      sb b (y / ((b ^ (μ + L) : ℕ) : ℤ)) := by
  have hbpos : (0 : ℤ) < ((b ^ μ : ℕ) : ℤ) := by positivity
  have h1 := sb_split_int b hb μ y hy
  have hy2 : 0 ≤ y / ((b ^ μ : ℕ) : ℤ) := Int.ediv_nonneg hy hbpos.le
  have h2 := sb_split_int b hb L (y / ((b ^ μ : ℕ) : ℤ)) hy2
  have e : y / ((b ^ μ : ℕ) : ℤ) / ((b ^ L : ℕ) : ℤ) = y / ((b ^ (μ + L) : ℕ) : ℤ) := by
    rw [Int.ediv_ediv_of_nonneg hbpos.le, pow_add]; push_cast; rfl
  rw [h1, h2, e]; ring

/-- Quadratic window linearization (`lem:appJ-lin` for `Q = Ax²+Bx+C`), digit form:
for `n ∣ m`, `Q(u + mt) ≡ Q(u) (mod m)` and
`⌊Q(u+mt)/m⌋ mod n = (c(u) + κ(u) t) mod n`, `c(u) = ⌊(Q(u) mod mn)/m⌋`, `κ(u) = (2Au+B) mod n`. -/
lemma lin_quad (m n : ℤ) (hm : 0 < m) (hn : 0 < n) (hnm : n ∣ m) (A B C u t : ℤ) :
    quadZ A B C (u + m * t) % m = quadZ A B C u % m ∧
    quadZ A B C (u + m * t) / m % n =
      (quadZ A B C u % (m * n) / m + (2 * A * u + B) % n * t) % n := by
  obtain ⟨j, hj⟩ := hnm
  constructor
  · have : quadZ A B C (u + m * t) = quadZ A B C u + m * ((2 * A * u + B) * t + A * m * t ^ 2) := by
      simp only [quadZ]; ring
    rw [this, Int.add_mul_emod_self_left]
  · set R := quadZ A B C u
    set c := R % (m * n) / m
    set w := (c + (2 * A * u + B) % n * t) % n
    have hmn : 0 < m * n := mul_pos hm hn
    have h1 : R % (m * n) + m * n * (R / (m * n)) = R := by linarith [Int.mul_ediv_add_emod R (m * n)]
    have h2 : R % (m * n) % m + m * c = R % (m * n) := by
      linarith [Int.mul_ediv_add_emod (R % (m * n)) m]
    have h3 : R % (m * n) % m = R % m := Int.emod_emod_of_dvd R (Dvd.intro n rfl)
    have h4 : (2 * A * u + B) % n + n * ((2 * A * u + B) / n) = 2 * A * u + B := by
      linarith [Int.mul_ediv_add_emod (2 * A * u + B) n]
    have h5 : w + n * ((c + (2 * A * u + B) % n * t) / n) = c + (2 * A * u + B) % n * t := by
      linarith [Int.mul_ediv_add_emod (c + (2 * A * u + B) % n * t) n]
    have hr0 : 0 ≤ R % m := Int.emod_nonneg _ (ne_of_gt hm)
    have hr1 : R % m < m := Int.emod_lt_of_pos _ hm
    have hw0 : 0 ≤ w := Int.emod_nonneg _ (ne_of_gt hn)
    have hw1 : w < n := Int.emod_lt_of_pos _ hn
    have hV0 : 0 ≤ R % m + m * w := by positivity
    have hV1 : R % m + m * w < m * n := by nlinarith
    have hdvd : m * n ∣ (R % m + m * w) - quadZ A B C (u + m * t) := by
      refine ⟨-(R / (m * n)) - ((2 * A * u + B) / n) * t - A * j * t ^ 2
        - (c + (2 * A * u + B) % n * t) / n, ?_⟩
      simp only [R, quadZ] at h1 h2 h3 ⊢
      linear_combination m * h5 + h1 + h2 - h3 + (m * t) * h4 - (A * m * t ^ 2) * hj
    have hmod : quadZ A B C (u + m * t) % (m * n) = R % m + m * w := by
      rw [Int.ModEq.eq (Int.modEq_iff_dvd.2 hdvd), Int.emod_eq_of_lt hV0 hV1]
    rw [div_mod_eq _ m n hm hn, hmod, Int.add_mul_ediv_left _ _ hm.ne',
      Int.ediv_eq_zero_of_lt hr0 hr1, zero_add]

/-- `y mod mn = (y mod m) + m (⌊y/m⌋ mod n)`. -/
lemma emod_mul_split (y m n : ℤ) (hm : 0 < m) (hn : 0 < n) :
    y % (m * n) = y % m + m * (y / m % n) := by
  rw [div_mod_eq y m n hm hn]
  have h := Int.mul_ediv_add_emod (y % (m * n)) m
  have h3 : y % (m * n) % m = y % m := Int.emod_emod_of_dvd y (Dvd.intro n rfl)
  linarith

/-- No carry into the top block: if `0 ≤ D`, `y mod b^ν + D < b^ν` then `⌊(y+D)/b^ν⌋ = ⌊y/b^ν⌋`. -/
lemma div_add_of_small (y D N : ℤ) (hN : 0 < N) (hD : 0 ≤ D) (h : y % N + D < N) :
    (y + D) / N = y / N := by
  have e := Int.mul_ediv_add_emod y N
  have h0 := Int.emod_nonneg y hN.ne'
  have : y + D = (y % N + D) + N * (y / N) := by linarith
  rw [this, Int.add_mul_ediv_left _ _ hN.ne', Int.ediv_eq_zero_of_lt (by linarith) h, zero_add]

lemma e_sub_star (x y : ℝ) : H4P.SpecHL.e x * star (H4P.SpecHL.e y) = H4P.SpecHL.e (x - y) := by
  rw [← e_eq_specHL, ← e_neg, ← e_add]; ring_nf

/-- `c(u) = ⌊(Q(u) mod b^{4L})/b^{3L}⌋`. -/
def cU (N3 n A B C u : ℤ) : ℤ := quadZ A B C u % (N3 * n) / N3

/-- `κ(u) = (2Au+B) mod n`. -/
def kU (n A B u : ℤ) : ℤ := (2 * A * u + B) % n

/-- `φ(u) = g(Q(u+r) mod b^μ) \overline{g(Q(u) mod b^μ)}`. -/
noncomputable def phiU (b : ℕ) (γ : ℝ) (N3 A B C r u : ℤ) : ℂ :=
  H4P.SpecHL.e (γ * (sb b (quadZ A B C (u + r) % N3) : ℝ) - γ * (sb b (quadZ A B C u % N3) : ℝ))

lemma norm_phiU (b : ℕ) (γ : ℝ) (N3 A B C r u : ℤ) : ‖phiU b γ N3 A B C r u‖ = 1 := by
  unfold phiU; rw [← e_eq_specHL]; exact norm_e _

/-- **Pointwise identity** (the window linearization at `x = u + b^{3L}t` with no top carry):
`g(Q(x+r)) \overline{g(Q(x))} = φ(u) F_{D₀(u)+ρt}(c(u) + κ(u)t)`, `ρ = 2Ar`,
`D₀(u) = c(u+r) - c(u) mod n`. -/
lemma point_eq (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L T : ℕ) [NeZero (b ^ L)] (hT : T ∣ b ^ L)
    (hT0 : 0 < T) (A B C r u t : ℤ)
    (hQ : 0 < quadZ A B C (u + ((b ^ (3 * L) : ℕ) : ℤ) * t))
    (hQr : 0 < quadZ A B C (u + ((b ^ (3 * L) : ℕ) : ℤ) * t + r))
    (hD0 : 0 ≤ quadZ A B C (u + ((b ^ (3 * L) : ℕ) : ℤ) * t + r) -
      quadZ A B C (u + ((b ^ (3 * L) : ℕ) : ℤ) * t))
    (hDT : (quadZ A B C (u + ((b ^ (3 * L) : ℕ) : ℤ) * t + r) -
      quadZ A B C (u + ((b ^ (3 * L) : ℕ) : ℤ) * t)) * T ≤ ((b ^ (3 * L + L) : ℕ) : ℤ))
    (hw : (cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C u + kU ((b ^ L : ℕ) : ℤ) A B u * t) %
        ((b ^ L : ℕ) : ℤ) < ((b ^ L : ℕ) : ℤ) - ((b ^ L / T : ℕ) : ℤ)) :
    gDig b γ (quadZ A B C (u + ((b ^ (3 * L) : ℕ) : ℤ) * t + r)) *
        star (gDig b γ (quadZ A B C (u + ((b ^ (3 * L) : ℕ) : ℤ) * t))) =
      phiU b γ ((b ^ (3 * L) : ℕ) : ℤ) A B C r u *
        Fd (gL b γ L)
          (((cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C (u + r) -
              cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C u : ℤ) : ZMod (b ^ L)) +
            ((2 * A * r : ℤ) : ZMod (b ^ L)) * ((t : ℤ) : ZMod (b ^ L)))
          (((cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C u : ℤ) : ZMod (b ^ L)) +
            ((kU ((b ^ L : ℕ) : ℤ) A B u : ℤ) : ZMod (b ^ L)) * ((t : ℤ) : ZMod (b ^ L))) := by
  set N3 : ℤ := ((b ^ (3 * L) : ℕ) : ℤ) with hN3
  set n : ℤ := ((b ^ L : ℕ) : ℤ) with hn
  set N4 : ℤ := ((b ^ (3 * L + L) : ℕ) : ℤ) with hN4
  have hN3p : 0 < N3 := by positivity
  have hnp : 0 < n := by positivity
  have hN4e : N4 = N3 * n := by simp only [hN4, hN3, hn]; rw [pow_add]; push_cast; ring
  have hnN3 : n ∣ N3 := by
    simp only [hn, hN3]; exact_mod_cast pow_dvd_pow b (by omega : L ≤ 3 * L)
  set x := u + N3 * t with hx
  have hxr : x + r = (u + r) + N3 * t := by ring
  -- linearization at `u` and `u + r`
  obtain ⟨l1, l2⟩ := lin_quad N3 n hN3p hnp hnN3 A B C u t
  obtain ⟨l3, l4⟩ := lin_quad N3 n hN3p hnp hnN3 A B C (u + r) t
  rw [← hx] at l1 l2
  rw [← hxr] at l3 l4
  set w := (cU N3 n A B C u + kU n A B u * t) % n with hwdef
  set w' := (cU N3 n A B C (u + r) + kU n A B (u + r) * t) % n with hw'def
  have hl2 : quadZ A B C x / N3 % n = w := by rw [l2]; rfl
  have hl4 : quadZ A B C (x + r) / N3 % n = w' := by rw [l4]; rfl
  -- top block unchanged
  have hhigh : quadZ A B C (x + r) / N4 = quadZ A B C x / N4 := by
    set D := quadZ A B C (x + r) - quadZ A B C x
    have hsplit := emod_mul_split (quadZ A B C x) N3 n hN3p hnp
    rw [hl2, l1] at hsplit
    have hTn : (T : ℤ) ∣ n := by simp only [hn]; exact_mod_cast hT
    obtain ⟨k, hk⟩ := hTn
    have hk' : ((b ^ L / T : ℕ) : ℤ) = k := by
      have hT' : (T : ℤ) ≠ 0 := by exact_mod_cast hT0.ne'
      have : ((b ^ L / T : ℕ) : ℤ) = n / T := by simp only [hn]; push_cast; rfl
      rw [this, hk, Int.mul_ediv_cancel_left _ hT']
    rw [hk'] at hw
    have hr1 : quadZ A B C u % N3 < N3 := Int.emod_lt_of_pos _ hN3p
    have hTz : (0 : ℤ) < T := by exact_mod_cast hT0
    have hwle : w + 1 ≤ n - k := by rw [hwdef]; linarith
    have hmod : quadZ A B C x % N4 + D < N4 := by
      rw [hN4e, hsplit]
      have h1 : N3 * w + N3 ≤ N3 * (n - k) := by nlinarith
      have h2 : D * T ≤ N3 * n := by rw [← hN4e]; exact hDT
      have h3 : N3 * k * T = N3 * n := by rw [hk]; ring
      have h4 : D ≤ N3 * k := by
        by_contra hc; push_neg at hc
        have : N3 * k * T < D * T := mul_lt_mul_of_pos_right hc hTz
        linarith
      linarith
    have := div_add_of_small (quadZ A B C x) D N4 (by rw [hN4e]; positivity) hD0 hmod
    rw [show quadZ A B C x + D = quadZ A B C (x + r) by ring] at this
    exact this
  -- digit sums
  have hs1 := sb_split3 b hb (3 * L) L (quadZ A B C x) hQ.le
  have hs2 := sb_split3 b hb (3 * L) L (quadZ A B C (x + r)) hQr.le
  rw [← hN3, ← hn, ← hN4, hl2, l1] at hs1
  rw [← hN3, ← hn, ← hN4, hl4, l3, hhigh] at hs2
  -- the `ZMod` side
  have hW : ((cU N3 n A B C u : ℤ) : ZMod (b ^ L)) + ((kU n A B u : ℤ) : ZMod (b ^ L)) *
      ((t : ℤ) : ZMod (b ^ L)) = ((w : ℤ) : ZMod (b ^ L)) := by
    rw [hwdef]; simp only [hn]
    rw [ZMod.intCast_mod]; push_cast; ring
  have hκ : ((kU n A B (u + r) : ℤ) : ZMod (b ^ L)) =
      ((kU n A B u : ℤ) : ZMod (b ^ L)) + ((2 * A * r : ℤ) : ZMod (b ^ L)) := by
    simp only [kU, hn]; rw [ZMod.intCast_mod, ZMod.intCast_mod]; push_cast; ring
  have hW' : ((w : ℤ) : ZMod (b ^ L)) +
      ((((cU N3 n A B C (u + r) - cU N3 n A B C u : ℤ) : ZMod (b ^ L))) +
        ((2 * A * r : ℤ) : ZMod (b ^ L)) * ((t : ℤ) : ZMod (b ^ L))) =
      ((w' : ℤ) : ZMod (b ^ L)) := by
    rw [← hW, hw'def]; simp only [hn]
    rw [ZMod.intCast_mod]; push_cast
    have := hκ; simp only [hn] at this; push_cast at this; rw [this]; ring
  have hval : ∀ z : ℤ, (((z % n : ℤ) : ZMod (b ^ L)).val : ℤ) = z % n := by
    intro z; rw [ZMod.val_intCast]; simp only [hn]; push_cast; rw [Int.emod_emod_of_dvd _ dvd_rfl]
  have hgw : gL b γ L ((w : ℤ) : ZMod (b ^ L)) = gDig b γ w := by
    unfold gL; rw [hwdef, hval]
  have hgw' : gL b γ L ((w' : ℤ) : ZMod (b ^ L)) = gDig b γ w' := by
    unfold gL; rw [hw'def, hval]
  rw [hW]
  unfold Fd
  rw [hW', hgw, hgw']
  unfold gDig phiU
  rw [hs1, hs2]
  rw [e_sub_star, e_sub_star]
  rw [← e_eq_specHL, ← e_add]
  congr 1; push_cast; ring

lemma floor_add_bounds (y D N : ℤ) (hN : 0 < N) :
    y / N + D / N ≤ (y + D) / N ∧ (y + D) / N ≤ y / N + D / N + 1 := by
  have e1 := Int.mul_ediv_add_emod y N
  have e2 := Int.mul_ediv_add_emod D N
  have a0 := Int.emod_nonneg y hN.ne'
  have a1 := Int.emod_lt_of_pos y hN
  have b0 := Int.emod_nonneg D hN.ne'
  have b1 := Int.emod_lt_of_pos D hN
  have hs : y + D = (y % N + D % N) + N * (y / N + D / N) := by linarith
  rw [hs, Int.add_mul_ediv_left _ _ hN.ne']
  have c0 : 0 ≤ (y % N + D % N) / N := Int.ediv_nonneg (by linarith) hN.le
  have c1 : (y % N + D % N) / N ≤ 1 := by
    rw [Int.ediv_le_iff_le_mul hN]; linarith
  constructor <;> linarith

/-- **`|𝒟| ≤ 2Ar + 2`**: the shifts `D₀(u) = c(u+r) - c(u) mod n`, `0 ≤ u < b^{3L}`, take at most
`2Ar + 2` values (`A ≥ 0`, `r ≥ 0`). -/
lemma card_Dset (N3 n A B C r : ℤ) (hN3 : 0 < N3) (hn : 0 < n) (hA : 0 ≤ A) (hr : 0 ≤ r)
    {M : ℕ} [NeZero M] (hM : (M : ℤ) = n) :
    ((Ico (0 : ℤ) N3).image (fun u => ((cU N3 n A B C (u + r) - cU N3 n A B C u : ℤ) : ZMod M))).card
      ≤ 2 * A * r + 2 := by
  set D : ℤ → ℤ := fun u => quadZ A B C (u + r) - quadZ A B C u with hD
  set k0 := D 0 / N3
  have hsub : (Ico (0 : ℤ) N3).image
      (fun u => ((cU N3 n A B C (u + r) - cU N3 n A B C u : ℤ) : ZMod M)) ⊆
      (Icc k0 (k0 + 2 * A * r + 1)).image (fun k : ℤ => (k : ZMod M)) := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hz
    have hu' := Finset.mem_Ico.1 hu
    refine Finset.mem_image.2 ⟨quadZ A B C (u + r) / N3 - quadZ A B C u / N3, ?_, ?_⟩
    · have hfl := floor_add_bounds (quadZ A B C u) (D u) N3 hN3
      have he : quadZ A B C u + D u = quadZ A B C (u + r) := by simp only [hD]; ring
      rw [he] at hfl
      have hDu : D u = D 0 + 2 * A * r * u := by simp only [hD, quadZ]; ring
      have hlo : k0 ≤ D u / N3 := by
        apply Int.ediv_le_ediv hN3
        rw [hDu]; have : 0 ≤ 2 * A * r * u := by
          have := mul_nonneg (mul_nonneg (by norm_num : (0:ℤ) ≤ 2) hA) hr
          exact mul_nonneg this hu'.1
        linarith
      have hhi : D u / N3 ≤ k0 + 2 * A * r := by
        have h1 : D u ≤ D 0 + (2 * A * r) * N3 := by
          rw [hDu]
          have h2 : 0 ≤ 2 * A * r := by positivity
          nlinarith
        calc D u / N3 ≤ (D 0 + (2 * A * r) * N3) / N3 := Int.ediv_le_ediv hN3 h1
          _ = k0 + 2 * A * r := by rw [Int.add_mul_ediv_right _ _ hN3.ne']
      rw [Finset.mem_Icc]; constructor <;> linarith
    · simp only [cU]
      rw [← div_mod_eq _ N3 n hN3 hn, ← div_mod_eq _ N3 n hN3 hn]
      push_cast
      rw [← hM]
      try simp only [Int.cast_sub]
      rw [ZMod.intCast_mod, ZMod.intCast_mod]
  calc (((Ico (0 : ℤ) N3).image _).card : ℤ) ≤ ((Icc k0 (k0 + 2 * A * r + 1)).image
        (fun k : ℤ => (k : ZMod M))).card := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ (Icc k0 (k0 + 2 * A * r + 1)).card := by exact_mod_cast Finset.card_image_le
    _ = 2 * A * r + 2 := by
      rw [Int.card_Icc]
      have : 0 ≤ k0 + 2 * A * r + 1 + 1 - k0 := by
        have : 0 ≤ 2 * A * r := by positivity
        linarith
      rw [Int.toNat_of_nonneg this]; ring

/-- `j(κ) = ⌊(κ - B)/g₁⌋ mod m`: the index of `κ ∈ K` in `K = {B + g₁j}`. -/
def jmap (g₁ m B κ : ℤ) : ℕ := ((κ - B) / g₁ % m).toNat

lemma jmap_spec (M g₁ m : ℕ) [NeZero M] (hM : M = g₁ * m) (hm : 0 < m) (B κ : ℤ)
    (hκ : κ ∈ Kset M g₁ B) :
    jmap g₁ m B κ < m ∧
      ((κ : ℤ) : ZMod M) = ((B : ℤ) : ZMod M) + (g₁ : ZMod M) * ((jmap g₁ m B κ : ℕ) : ZMod M) := by
  have hκ' := Finset.mem_filter.1 hκ
  obtain ⟨q, hq⟩ := hκ'.2
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have hg0 : (g₁ : ℤ) ≠ 0 := by
    intro h; have : g₁ = 0 := by exact_mod_cast h
    have hM0 : M ≠ 0 := NeZero.ne M
    rw [hM, this, zero_mul] at hM0; exact hM0 rfl
  have hdiv : (κ - B) / g₁ = q := by rw [hq, Int.mul_ediv_cancel_left _ hg0]
  have j0 := Int.emod_nonneg q hmz.ne'
  have j1 := Int.emod_lt_of_pos q hmz
  have hj : ((jmap g₁ m B κ : ℕ) : ℤ) = q % m := by
    unfold jmap; rw [hdiv, Int.toNat_of_nonneg j0]
  constructor
  · have : ((jmap g₁ m B κ : ℕ) : ℤ) < m := by rw [hj]; exact j1
    exact_mod_cast this
  · have e := Int.mul_ediv_add_emod q m
    have hκe : κ = B + g₁ * (q % m) + (M : ℤ) * (q / m) := by
      rw [hM]; push_cast; linear_combination hq - (g₁ : ℤ) * e
    have : ((κ : ℤ) : ZMod M) = ((B + g₁ * ((jmap g₁ m B κ : ℕ) : ℤ) : ℤ) : ZMod M) := by
      rw [hj]; conv_lhs => rw [hκe]
      push_cast; rw [ZMod.natCast_self]; ring
    rw [this]; push_cast; ring

/-- `∑_{κ∈K} H(κ) ≤ ∑_{j<m} H(B + g₁j)` for `H ≥ 0` (`K ↪ [0,m)` via `jmap`). -/
lemma sum_Kset_le (M g₁ m : ℕ) [NeZero M] (hM : M = g₁ * m) (hm : 0 < m) (B : ℤ)
    (H : ZMod M → ℝ) (hH : ∀ z, 0 ≤ H z) :
    ∑ κ ∈ Kset M g₁ B, H ((κ : ℤ) : ZMod M) ≤
      ∑ j ∈ range m, H (((B : ℤ) : ZMod M) + (g₁ : ZMod M) * ((j : ℕ) : ZMod M)) := by
  classical
  have hinj : Set.InjOn (jmap g₁ m B) (Kset M g₁ B : Set ℤ) := by
    intro κ1 h1 κ2 h2 heq
    have s1 := (jmap_spec M g₁ m hM hm B κ1 h1).2
    have s2 := (jmap_spec M g₁ m hM hm B κ2 h2).2
    rw [heq, ← s2] at s1
    have r1 := Finset.mem_Ico.1 (Finset.mem_filter.1 h1).1
    have r2 := Finset.mem_Ico.1 (Finset.mem_filter.1 h2).1
    rw [ZMod.intCast_eq_intCast_iff'] at s1
    rwa [Int.emod_eq_of_lt r1.1 r1.2, Int.emod_eq_of_lt r2.1 r2.2] at s1
  calc ∑ κ ∈ Kset M g₁ B, H ((κ : ℤ) : ZMod M)
      = ∑ κ ∈ Kset M g₁ B,
          H (((B : ℤ) : ZMod M) + (g₁ : ZMod M) * ((jmap g₁ m B κ : ℕ) : ZMod M)) := by
        apply Finset.sum_congr rfl; intro κ hκ; rw [← (jmap_spec M g₁ m hM hm B κ hκ).2]
    _ = ∑ j ∈ (Kset M g₁ B).image (jmap g₁ m B),
          H (((B : ℤ) : ZMod M) + (g₁ : ZMod M) * ((j : ℕ) : ZMod M)) :=
        (Finset.sum_image (f := fun j : ℕ => H (((B : ℤ) : ZMod M) + (g₁ : ZMod M) * ((j : ℕ) : ZMod M)))
          hinj).symm
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.1 hj
          exact Finset.mem_range.2 (jmap_spec M g₁ m hM hm B κ hκ).1
        · intro _ _ _; exact hH _

lemma card_Kset_le (M g₁ m : ℕ) [NeZero M] (hM : M = g₁ * m) (hm : 0 < m) (B : ℤ) :
    ((Kset M g₁ B).card : ℝ) ≤ m := by
  have := sum_Kset_le M g₁ m hM hm B (fun _ => 1) (fun _ => zero_le_one)
  simpa using this

/-- `∑_{0≤c<M} G(c) = ∑_{c ∈ ℤ/M} G(c)`. -/
lemma sum_Ico_zmod (M : ℕ) [NeZero M] (G : ZMod M → ℝ) :
    ∑ c ∈ Ico (0 : ℤ) M, G ((c : ℤ) : ZMod M) = ∑ c : ZMod M, G c := by
  refine Finset.sum_nbij (fun c : ℤ => ((c : ℤ) : ZMod M)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro c1 h1 c2 h2 heq
    have r1 := Finset.mem_Ico.1 h1
    have r2 := Finset.mem_Ico.1 h2
    simp only at heq
    rw [ZMod.intCast_eq_intCast_iff'] at heq
    rwa [Int.emod_eq_of_lt r1.1 r1.2, Int.emod_eq_of_lt r2.1 r2.2] at heq
  · intro z _
    refine ⟨(z.val : ℤ), ?_, ?_⟩
    · simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨by positivity, by exact_mod_cast z.val_lt⟩
    · simp
  · intro _ _; rfl

/-- `#{0 ≤ c < M : (c + a) mod M ≥ M - k} ≤ k`. -/
lemma card_top_le (M : ℕ) (hM : 0 < M) (k : ℤ) (a : ℤ) :
    (((Ico (0 : ℤ) M).filter (fun c => (M : ℤ) - k ≤ (c + a) % M)).card : ℤ) ≤ max k 0 := by
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM
  have h1 : ((Ico (0 : ℤ) M).filter (fun c => (M : ℤ) - k ≤ (c + a) % M)).card ≤
      (Ico ((M : ℤ) - k) M).card := by
    apply Finset.card_le_card_of_injOn (fun c => (c + a) % M)
    · intro c hc
      have hc' := Finset.mem_filter.1 hc
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨hc'.2, Int.emod_lt_of_pos _ hMz⟩
    · intro c1 h1 c2 h2 heq
      have r1 := Finset.mem_Ico.1 (Finset.mem_filter.1 h1).1
      have r2 := Finset.mem_Ico.1 (Finset.mem_filter.1 h2).1
      simp only at heq
      have : (c1 + a) % M = (c2 + a) % M := heq
      have h := Int.emod_emod_of_dvd c1 (dvd_refl (M : ℤ))
      have hc : c1 % M = c2 % M := by
        have := Int.ModEq.add_right_cancel' a (show c1 + a ≡ c2 + a [ZMOD M] from this)
        exact this
      rwa [Int.emod_eq_of_lt r1.1 r1.2, Int.emod_eq_of_lt r2.1 r2.2] at hc
  have h2 : ((Ico ((M : ℤ) - k) M).card : ℤ) = max k 0 := by
    rw [Int.card_Ico]; rw [show (M : ℤ) - (M - k) = k by ring]
    rcases le_total 0 k with hk | hk
    · rw [Int.toNat_of_nonneg hk, max_eq_left hk]
    · rw [Int.toNat_eq_zero.2 hk, max_eq_right hk]; rfl
  calc _ ≤ ((Ico ((M : ℤ) - k) M).card : ℤ) := by exact_mod_cast h1
    _ = _ := h2

lemma toNat_cast_real (z : ℤ) (hz : 0 ≤ z) : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
  have : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz
  exact_mod_cast this

lemma sum_Ico_shift {M : Type*} [AddCommMonoid M] (a : ℤ) (k : ℕ) (f : ℤ → M) :
    ∑ x ∈ Ico a (a + k), f x = ∑ y ∈ Ico (0 : ℤ) k, f (a + y) := by
  symm
  refine Finset.sum_nbij' (fun y => a + y) (fun x => x - a) ?_ ?_ ?_ ?_ ?_
  · intro y hy; simp only [Finset.mem_Ico] at hy ⊢; constructor <;> linarith
  · intro x hx; simp only [Finset.mem_Ico] at hx ⊢; constructor <;> linarith
  · intro y _; ring
  · intro x _; ring
  · intro _ _; rfl

set_option maxHeartbeats 1000000 in
/-- Block decomposition of the `I`-sum, with the uncovered ends bounded trivially. -/
lemma split_I (N3 : ℕ) (hN3 : 0 < N3) (lo hi t0 : ℤ) (J : ℕ) (hlo : lo ≤ N3 * t0)
    (hhi : N3 * (t0 + J) ≤ hi) (f : ℤ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖∑ x ∈ Ico lo hi, f x‖ ≤ ((N3 * t0 - lo : ℤ) : ℝ) + ((hi - N3 * (t0 + J) : ℤ) : ℝ) +
      ‖∑ u ∈ Ico (0 : ℤ) N3, ∑ t ∈ Ico t0 (t0 + J), f (u + N3 * t)‖ := by
  have hJ0 : (0 : ℤ) ≤ J := by positivity
  have hN3z : (0 : ℤ) < N3 := by exact_mod_cast hN3
  have ha : N3 * t0 ≤ N3 * (t0 + J) := by nlinarith
  have hsplit1 : Ico lo hi = Ico lo (N3 * t0) ∪ Ico (N3 * t0) hi :=
    (Finset.Ico_union_Ico_eq_Ico hlo (by linarith)).symm
  have hsplit2 : Ico (N3 * t0) hi = Ico (N3 * t0) (N3 * (t0 + J)) ∪ Ico (N3 * (t0 + J)) hi :=
    (Finset.Ico_union_Ico_eq_Ico ha hhi).symm
  rw [hsplit1, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _), hsplit2,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
  have hmid : ∑ x ∈ Ico (N3 * t0) (N3 * (t0 + J)), f x =
      ∑ u ∈ Ico (0 : ℤ) N3, ∑ t ∈ Ico t0 (t0 + J), f (u + N3 * t) := by
    have e : N3 * (t0 + J) = N3 * t0 + ((N3 * J : ℕ) : ℤ) := by push_cast; ring
    rw [e, sum_Ico_shift]
    have := sum_Ico_mul (M := ℂ) N3 J hN3 (fun y => f (N3 * t0 + y))
    push_cast at this ⊢
    rw [this]
    apply Finset.sum_congr rfl; intro u _
    rw [sum_Ico_shift t0 J (fun t => f (u + N3 * t))]
    apply Finset.sum_congr rfl; intro v _
    congr 1; ring
  rw [hmid]
  have hb1 : ‖∑ x ∈ Ico lo (N3 * t0), f x‖ ≤ ((N3 * t0 - lo : ℤ) : ℝ) := by
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum (fun x _ => hf x)) ?_
    simp only [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, mul_one]
    rw [toNat_cast_real _ (by linarith)]
  have hb2 : ‖∑ x ∈ Ico (N3 * (t0 + J)) hi, f x‖ ≤ ((hi - N3 * (t0 + J) : ℤ) : ℝ) := by
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum (fun x _ => hf x)) ?_
    simp only [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, mul_one]
    rw [toNat_cast_real _ (by linarith)]
  calc ‖∑ x ∈ Ico lo (N3 * t0), f x + (∑ u ∈ Ico (0 : ℤ) N3, ∑ t ∈ Ico t0 (t0 + J), f (u + N3 * t) +
        ∑ x ∈ Ico (N3 * (t0 + J)) hi, f x)‖
      ≤ ‖∑ x ∈ Ico lo (N3 * t0), f x‖ + (‖∑ u ∈ Ico (0 : ℤ) N3, ∑ t ∈ Ico t0 (t0 + J), f (u + N3 * t)‖
        + ‖∑ x ∈ Ico (N3 * (t0 + J)) hi, f x‖) :=
        le_trans (norm_add_le _ _) (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ _ := by linarith

lemma norm_Fd_gL (b : ℕ) (γ : ℝ) (L : ℕ) [NeZero (b ^ L)] (D w : ZMod (b ^ L)) :
    ‖Fd (gL b γ L) D w‖ = 1 := by
  unfold Fd; rw [norm_mul, norm_star, norm_gL, norm_gL, mul_one]

lemma norm_gDig' (b : ℕ) (γ : ℝ) (y : ℤ) : ‖gDig b γ y‖ = 1 := by
  unfold gDig; rw [← e_eq_specHL]; exact norm_e _

/-- **Per-block replacement**: for fixed `u`, the `t`-sum equals `φ(u)|J|Γ_u` up to `2` per
exceptional `t` (those with `w_t ≥ n - n/T`). -/
lemma per_u (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L T : ℕ) [NeZero (b ^ L)] (hT : T ∣ b ^ L)
    (hT0 : 0 < T) (A B C r u t0 : ℤ) (J : ℕ) (hJ : 0 < J)
    (hgood : ∀ t ∈ Ico t0 (t0 + J),
      0 < quadZ A B C (u + ((b ^ (3 * L) : ℕ) : ℤ) * t) ∧
      0 < quadZ A B C (u + ((b ^ (3 * L) : ℕ) : ℤ) * t + r) ∧
      0 ≤ quadZ A B C (u + ((b ^ (3 * L) : ℕ) : ℤ) * t + r) -
        quadZ A B C (u + ((b ^ (3 * L) : ℕ) : ℤ) * t) ∧
      (quadZ A B C (u + ((b ^ (3 * L) : ℕ) : ℤ) * t + r) -
        quadZ A B C (u + ((b ^ (3 * L) : ℕ) : ℤ) * t)) * T ≤ ((b ^ (3 * L + L) : ℕ) : ℤ)) :
    ‖∑ t ∈ Ico t0 (t0 + J), gDig b γ (quadZ A B C (u + ((b ^ (3 * L) : ℕ) : ℤ) * t + r)) *
        star (gDig b γ (quadZ A B C (u + ((b ^ (3 * L) : ℕ) : ℤ) * t)))‖ ≤
      J * ‖Gam (gL b γ L)
          (((cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C (u + r) -
              cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C u : ℤ) : ZMod (b ^ L)))
          (2 * A * r) t0 J
          ((cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C u : ℤ) : ZMod (b ^ L))
          ((kU ((b ^ L : ℕ) : ℤ) A B u : ℤ) : ZMod (b ^ L))‖ +
        2 * (((Ico t0 (t0 + J)).filter (fun t =>
          ((b ^ L : ℕ) : ℤ) - ((b ^ L / T : ℕ) : ℤ) ≤
            (cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C u +
              kU ((b ^ L : ℕ) : ℤ) A B u * t) % ((b ^ L : ℕ) : ℤ))).card : ℝ) := by
  classical
  set f : ℤ → ℂ := fun t => gDig b γ (quadZ A B C (u + ((b ^ (3 * L) : ℕ) : ℤ) * t + r)) *
        star (gDig b γ (quadZ A B C (u + ((b ^ (3 * L) : ℕ) : ℤ) * t))) with hf
  set F : ℤ → ℂ := fun t => phiU b γ ((b ^ (3 * L) : ℕ) : ℤ) A B C r u *
        Fd (gL b γ L)
          (((cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C (u + r) -
              cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C u : ℤ) : ZMod (b ^ L)) +
            ((2 * A * r : ℤ) : ZMod (b ^ L)) * ((t : ℤ) : ZMod (b ^ L)))
          (((cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C u : ℤ) : ZMod (b ^ L)) +
            ((kU ((b ^ L : ℕ) : ℤ) A B u : ℤ) : ZMod (b ^ L)) * ((t : ℤ) : ZMod (b ^ L))) with hF
  set exc : ℤ → Prop := fun t => ((b ^ L : ℕ) : ℤ) - ((b ^ L / T : ℕ) : ℤ) ≤
            (cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C u +
              kU ((b ^ L : ℕ) : ℤ) A B u * t) % ((b ^ L : ℕ) : ℤ) with hexc
  have hdiff : ∀ t ∈ Ico t0 (t0 + J), ‖f t - F t‖ ≤ if exc t then 2 else 0 := by
    intro t ht
    by_cases h : exc t
    · rw [if_pos h]
      refine le_trans (norm_sub_le _ _) ?_
      simp only [hf, hF, norm_mul, norm_star, norm_gDig', norm_phiU, norm_Fd_gL]; norm_num
    · rw [if_neg h]
      have hw : (cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C u +
              kU ((b ^ L : ℕ) : ℤ) A B u * t) % ((b ^ L : ℕ) : ℤ) <
            ((b ^ L : ℕ) : ℤ) - ((b ^ L / T : ℕ) : ℤ) := by
        simp only [hexc] at h; push_neg at h; exact h
      obtain ⟨g1, g2, g3, g4⟩ := hgood t ht
      have := point_eq b hb γ L T hT hT0 A B C r u t g1 g2 g3 g4 hw
      simp only [hf, hF]; rw [this, sub_self, norm_zero]
  have hsumF : ∑ t ∈ Ico t0 (t0 + J), F t = phiU b γ ((b ^ (3 * L) : ℕ) : ℤ) A B C r u *
      ((J : ℂ) * Gam (gL b γ L)
          (((cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C (u + r) -
              cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C u : ℤ) : ZMod (b ^ L)))
          (2 * A * r) t0 J
          ((cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C u : ℤ) : ZMod (b ^ L))
          ((kU ((b ^ L : ℕ) : ℤ) A B u : ℤ) : ZMod (b ^ L))) := by
    rw [Gam, ← Finset.mul_sum]
    have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ.ne'
    rw [← mul_assoc (J : ℂ), mul_one_div_cancel hJc, one_mul]
  have h1 : ‖∑ t ∈ Ico t0 (t0 + J), f t‖ ≤ ‖∑ t ∈ Ico t0 (t0 + J), F t‖ +
      ∑ t ∈ Ico t0 (t0 + J), ‖f t - F t‖ := by
    have : ∑ t ∈ Ico t0 (t0 + J), f t = ∑ t ∈ Ico t0 (t0 + J), F t +
        ∑ t ∈ Ico t0 (t0 + J), (f t - F t) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro t _; ring
    rw [this]
    exact le_trans (norm_add_le _ _) (add_le_add le_rfl (norm_sum_le _ _))
  have h2 : ∑ t ∈ Ico t0 (t0 + J), ‖f t - F t‖ ≤
      2 * (((Ico t0 (t0 + J)).filter exc).card : ℝ) := by
    refine le_trans (Finset.sum_le_sum hdiff) ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h3 : ‖∑ t ∈ Ico t0 (t0 + J), F t‖ = J * ‖Gam (gL b γ L)
          (((cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C (u + r) -
              cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C u : ℤ) : ZMod (b ^ L)))
          (2 * A * r) t0 J
          ((cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C u : ℤ) : ZMod (b ^ L))
          ((kU ((b ^ L : ℕ) : ℤ) A B u : ℤ) : ZMod (b ^ L))‖ := by
    rw [hsumF, norm_mul, norm_phiU, one_mul, norm_mul, Complex.norm_natCast]
  rw [h3] at h1
  linarith

lemma N3_eq (b L : ℕ) : (((b ^ L * b ^ L * 1 : ℕ) : ℤ) * ((b ^ L : ℕ) : ℤ)) = ((b ^ (3 * L) : ℕ) : ℤ) := by
  push_cast; ring

/-- `lem:appJ-transfer` at `μ = 3L`, `n = b^L`, in the notation `cU`, `kU`. -/
lemma transfer_bL (b : ℕ) (hb : 2 ≤ b) (L : ℕ) (A B C : ℤ)
    (hg : (Int.gcd (2 * A) (((b ^ L : ℕ) : ℤ) * ((b ^ L : ℕ) : ℤ)) : ℤ) ∣ ((b ^ L : ℕ) : ℤ))
    (Ψ : ℤ → ℤ → ℝ) (hΨ : ∀ c κ, 0 ≤ Ψ c κ) :
    ∑ u ∈ Ico (0 : ℤ) ((b ^ (3 * L) : ℕ) : ℤ),
        Ψ (cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C u) (kU ((b ^ L : ℕ) : ℤ) A B u) ≤
      (1 + 4 * ((b ^ L).divisors.card : ℝ)) * (Int.gcd (2 * A) ((b ^ L : ℕ) : ℤ) * (b ^ L : ℕ)) *
        ∑ κ ∈ Kset ((b ^ L : ℕ) : ℤ) (Int.gcd (2 * A) ((b ^ L : ℕ) : ℤ)) B,
          ∑ c ∈ Ico (0 : ℤ) ((b ^ L : ℕ) : ℤ), Ψ c κ := by
  have hn : 0 < b ^ L := by positivity
  have h := appJ_transfer (b ^ L) 1 hn one_pos A B C hg Ψ hΨ
  rw [N3_eq] at h
  have hc : ∀ u, cTop (((b ^ L * b ^ L * 1 : ℕ) : ℤ)) ((b ^ L : ℕ) : ℤ) A B C u =
      cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C u := by
    intro u; unfold cTop cU
    rw [← N3_eq]; congr 1; congr 1; ring
  simp_rw [hc] at h
  simpa [kU] using h

/-- The shift set `𝒟 = {D₀(u) : 0 ≤ u < b^{3L}}`. -/
noncomputable def Dset (b L : ℕ) (A B C r : ℤ) : Finset (ZMod (b ^ L)) :=
  (Ico (0 : ℤ) ((b ^ (3 * L) : ℕ) : ℤ)).image (fun u =>
    ((cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C (u + r) -
      cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C u : ℤ) : ZMod (b ^ L)))

/-- The variance quantity `V = 1/|J| + g₁ τ(n/g₁) (gcd(ρ,n) + n/|J|) (9/8) n^{-σ^*}`. -/
noncomputable def Vq (b : ℕ) (γ : ℝ) (L : ℕ) (A r : ℤ) (J : ℕ) : ℝ :=
  1 / J + (Int.gcd (2 * A) ((b ^ L : ℕ) : ℤ) : ℝ) *
    ((b ^ L / Int.gcd (2 * A) ((b ^ L : ℕ) : ℤ)).divisors.card : ℝ) *
    ((Int.gcd (2 * A * r) ((b ^ L : ℕ) : ℤ) : ℝ) + ((b ^ L : ℕ) : ℝ) / J) *
    (9 / 8 * ((b : ℝ) ^ L) ^ (-(sigmaStar b γ)))

lemma Vq_nonneg (b : ℕ) (γ : ℝ) (L : ℕ) (A r : ℤ) (J : ℕ) : 0 ≤ Vq b γ L A r J := by
  have h : 0 ≤ ((b : ℝ) ^ L) ^ (-(sigmaStar b γ)) := Real.rpow_nonneg (by positivity) _
  unfold Vq
  refine add_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) (add_nonneg (Nat.cast_nonneg _) (by positivity))) (mul_nonneg (by norm_num) h))

/-- `Γ_u = Γ_{D₀(u)}(c(u), κ(u))`. -/
noncomputable def GamU (b : ℕ) (γ : ℝ) (L : ℕ) [NeZero (b ^ L)] (A B C r t0 : ℤ) (J : ℕ) (u : ℤ) : ℂ :=
  Gam (gL b γ L)
    (((cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C (u + r) -
        cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C u : ℤ) : ZMod (b ^ L)))
    (2 * A * r) t0 J
    ((cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C u : ℤ) : ZMod (b ^ L))
    ((kU ((b ^ L : ℕ) : ℤ) A B u : ℤ) : ZMod (b ^ L))

noncomputable def GmD (b : ℕ) (γ : ℝ) (L : ℕ) [NeZero (b ^ L)] (A r t0 : ℤ) (J : ℕ)
    (D c κ : ZMod (b ^ L)) : ℝ :=
  ‖Gam (gL b γ L) D (2 * A * r) t0 J c κ‖ ^ 2

/-- Per `D`: `∑_{κ∈K} ∑_{c<n} |Γ_D(c,κ)|² ≤ n (n/g₁) V` (`prop:appJ-var` + `lem:appJ-sup`). -/
lemma per_D (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L : ℕ) [NeZero (b ^ L)] (A B r t0 : ℤ) (J : ℕ)
    (hJ : 0 < J) (D : ZMod (b ^ L)) :
    ∑ κ ∈ Kset ((b ^ L : ℕ) : ℤ) (Int.gcd (2 * A) ((b ^ L : ℕ) : ℤ)) B,
      ∑ c ∈ Ico (0 : ℤ) ((b ^ L : ℕ) : ℤ),
        GmD b γ L A r t0 J D (c : ZMod (b ^ L)) (κ : ZMod (b ^ L)) ≤
      (b ^ L : ℕ) * (b ^ L / Int.gcd (2 * A) ((b ^ L : ℕ) : ℤ) : ℕ) * Vq b γ L A r J := by
  have hnpos : 0 < b ^ L := Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨g₁, hg₁⟩ : ∃ g, g = Int.gcd (2 * A) ((b ^ L : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m, m = b ^ L / g₁ := ⟨_, rfl⟩
  have hg₁n : g₁ ∣ b ^ L := by
    have : ((g₁ : ℕ) : ℤ) ∣ ((b ^ L : ℕ) : ℤ) := by rw [hg₁]; exact Int.gcd_dvd_right _ _
    exact_mod_cast this
  have hnm : b ^ L = g₁ * m' := by rw [hm']; exact (Nat.mul_div_cancel' hg₁n).symm
  have hm'pos : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h | h
    · rw [h, mul_zero] at hnm; omega
    · exact h
  rw [← hg₁, ← hm']
  unfold Vq
  rw [← hg₁, ← hm']
  have h1 : ∀ κ : ℤ, ∑ c ∈ Ico (0 : ℤ) ((b ^ L : ℕ) : ℤ), GmD b γ L A r t0 J D (c : ZMod (b ^ L))
      (κ : ZMod (b ^ L)) = ∑ c : ZMod (b ^ L), GmD b γ L A r t0 J D c (κ : ZMod (b ^ L)) :=
    fun κ => sum_Ico_zmod (b ^ L) (fun c => GmD b γ L A r t0 J D c _)
  simp_rw [h1]
  refine le_trans (sum_Kset_le (b ^ L) g₁ m' hnm hm'pos B
    (fun κ => ∑ c : ZMod (b ^ L), GmD b γ L A r t0 J D c κ)
    (fun κ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))) ?_
  have hvar := appJ_var (gL b γ L) (norm_gL b γ L) g₁ m' hnm hm'pos ((B : ℤ) : ZMod (b ^ L)) D
    (2 * A * r) t0 J hJ _ (psiHat_gL_sq_le b hb γ L)
  have hnr : (0 : ℝ) < ((b ^ L : ℕ) : ℝ) := by exact_mod_cast hnpos
  have hmr : (0 : ℝ) < m' := by exact_mod_cast hm'pos
  rw [Finset.sum_comm]
  have e : ∑ c : ZMod (b ^ L), ∑ j ∈ range m',
      GmD b γ L A r t0 J D c (((B : ℤ) : ZMod (b ^ L)) + (g₁ : ZMod (b ^ L)) * (j : ZMod (b ^ L)))
      = ((b ^ L : ℕ) : ℝ) * m' * ((1 / ((b ^ L : ℕ) : ℝ)) * ∑ c : ZMod (b ^ L), (1 / (m' : ℝ)) *
        ∑ j ∈ range m', ‖Gam (gL b γ L) D (2 * A * r) t0 J c
          (((B : ℤ) : ZMod (b ^ L)) + (g₁ : ZMod (b ^ L)) * (j : ZMod (b ^ L)))‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _
    unfold GmD
    field_simp
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact hvar

/-- **Main term** (Cauchy–Schwarz, `lem:appJ-transfer`, `prop:appJ-var`, `lem:appJ-sup`):
`∑_u |Γ_u| ≤ b^{3L} √((1+4τ(n)) |𝒟| V)`. -/
lemma main_term (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L : ℕ) [NeZero (b ^ L)] (A B C r t0 : ℤ) (J : ℕ)
    (hJ : 0 < J)
    (hg : (Int.gcd (2 * A) (((b ^ L : ℕ) : ℤ) * ((b ^ L : ℕ) : ℤ)) : ℤ) ∣ ((b ^ L : ℕ) : ℤ)) :
    ∑ u ∈ Ico (0 : ℤ) ((b ^ (3 * L) : ℕ) : ℤ), ‖GamU b γ L A B C r t0 J u‖ ≤
      (b ^ (3 * L) : ℕ) * Real.sqrt ((1 + 4 * ((b ^ L).divisors.card : ℝ)) *
        (Dset b L A B C r).card * Vq b γ L A r J) := by
  classical
  have hnpos : 0 < b ^ L := Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨g₁, hg₁⟩ : ∃ g, g = Int.gcd (2 * A) ((b ^ L : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m, m = b ^ L / g₁ := ⟨_, rfl⟩
  have hg₁n : g₁ ∣ b ^ L := by
    have : ((g₁ : ℕ) : ℤ) ∣ ((b ^ L : ℕ) : ℤ) := by rw [hg₁]; exact Int.gcd_dvd_right _ _
    exact_mod_cast this
  have hnm : b ^ L = g₁ * m' := by rw [hm']; exact (Nat.mul_div_cancel' hg₁n).symm
  let Ψ : ℤ → ℤ → ℝ := fun c κ =>
    ∑ D ∈ Dset b L A B C r, GmD b γ L A r t0 J D (c : ZMod (b ^ L)) (κ : ZMod (b ^ L))
  have hΨ0 : ∀ c κ, 0 ≤ Ψ c κ := fun c κ => Finset.sum_nonneg (fun D _ => sq_nonneg _)
  have hpt : ∀ u ∈ Ico (0 : ℤ) ((b ^ (3 * L) : ℕ) : ℤ), ‖GamU b γ L A B C r t0 J u‖ ^ 2 ≤
      Ψ (cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C u) (kU ((b ^ L : ℕ) : ℤ) A B u) := by
    intro u hu
    have hmem : (((cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C (u + r) -
              cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C u : ℤ) : ZMod (b ^ L))) ∈
        Dset b L A B C r := Finset.mem_image.2 ⟨u, hu, rfl⟩
    exact Finset.single_le_sum (f := fun D => GmD b γ L A r t0 J D _ _) (fun D _ => sq_nonneg _) hmem
  have hsq := Finset.sum_le_sum hpt
  have htr := transfer_bL b hb L A B C hg Ψ hΨ0
  have hsumΨ : ∑ κ ∈ Kset ((b ^ L : ℕ) : ℤ) (Int.gcd (2 * A) ((b ^ L : ℕ) : ℤ)) B,
      ∑ c ∈ Ico (0 : ℤ) ((b ^ L : ℕ) : ℤ), Ψ c κ ≤
      (Dset b L A B C r).card * ((b ^ L : ℕ) * (b ^ L / Int.gcd (2 * A) ((b ^ L : ℕ) : ℤ) : ℕ) *
        Vq b γ L A r J) := by
    simp only [Ψ]
    rw [Finset.sum_congr rfl (fun κ _ => Finset.sum_comm), Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum (fun D _ => per_D b hb γ L A B r t0 J hJ D)) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hVq0 : 0 ≤ Vq b γ L A r J := Vq_nonneg b γ L A r J
  obtain ⟨W, hW⟩ : ∃ W, W = (1 + 4 * ((b ^ L).divisors.card : ℝ)) * (Dset b L A B C r).card *
    Vq b γ L A r J := ⟨_, rfl⟩
  rw [← hW]
  have hW0 : 0 ≤ W := by
    rw [hW]
    exact mul_nonneg (mul_nonneg (add_nonneg zero_le_one (mul_nonneg (by norm_num)
      (Nat.cast_nonneg _))) (Nat.cast_nonneg _)) hVq0
  have htot : ∑ u ∈ Ico (0 : ℤ) ((b ^ (3 * L) : ℕ) : ℤ), ‖GamU b γ L A B C r t0 J u‖ ^ 2 ≤
      (b ^ (3 * L) : ℕ) * W := by
    refine le_trans hsq (le_trans htr ?_)
    rw [← hg₁] at hsumΨ htr
    rw [← hm'] at hsumΨ
    rw [← hg₁]
    calc (1 + 4 * ((b ^ L).divisors.card : ℝ)) * (g₁ * (b ^ L : ℕ)) *
          ∑ κ ∈ Kset ((b ^ L : ℕ) : ℤ) g₁ B, ∑ c ∈ Ico (0 : ℤ) ((b ^ L : ℕ) : ℤ), Ψ c κ
        ≤ (1 + 4 * ((b ^ L).divisors.card : ℝ)) * (g₁ * (b ^ L : ℕ)) *
          ((Dset b L A B C r).card * ((b ^ L : ℕ) * m' * Vq b γ L A r J)) :=
          mul_le_mul_of_nonneg_left hsumΨ (mul_nonneg (add_nonneg zero_le_one (mul_nonneg
            (by norm_num) (Nat.cast_nonneg _))) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      _ = ((b ^ (3 * L) : ℕ) : ℝ) * W := by
          have hc : ((b ^ (3 * L) : ℕ) : ℝ) = (g₁ * m' : ℕ) * (b ^ L : ℕ) * (b ^ L : ℕ) := by
            rw [← hnm]; push_cast; ring
          rw [hc, hW]; push_cast; ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := Ico (0 : ℤ) ((b ^ (3 * L) : ℕ) : ℤ))
    (f := fun u => ‖GamU b γ L A B C r t0 J u‖)
  have hcard : ((Ico (0 : ℤ) ((b ^ (3 * L) : ℕ) : ℤ)).card : ℝ) = (b ^ (3 * L) : ℕ) := by
    rw [Int.card_Ico, sub_zero, Int.toNat_natCast]
  rw [hcard] at hcs
  have hS0 : 0 ≤ ∑ u ∈ Ico (0 : ℤ) ((b ^ (3 * L) : ℕ) : ℤ), ‖GamU b γ L A B C r t0 J u‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hN3r : (0 : ℝ) ≤ (b ^ (3 * L) : ℕ) := Nat.cast_nonneg _
  have hS2 : (∑ u ∈ Ico (0 : ℤ) ((b ^ (3 * L) : ℕ) : ℤ), ‖GamU b γ L A B C r t0 J u‖) ^ 2 ≤
      ((b ^ (3 * L) : ℕ) * Real.sqrt W) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hW0]
    calc _ ≤ ((b ^ (3 * L) : ℕ) : ℝ) * _ := hcs
      _ ≤ (b ^ (3 * L) : ℕ) * ((b ^ (3 * L) : ℕ) * W) := mul_le_mul_of_nonneg_left htot hN3r
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ hS0 (mul_nonneg hN3r (Real.sqrt_nonneg _)) two_ne_zero).1 hS2

/-- **Exceptional term** (`lem:appJ-transfer` with `Ψ₁`): the number of pairs `(u, t)` with
`w_t(u) ≥ n - n/T` is at most `(1 + 4τ(n)) b^{3L} |J| / T`. -/
lemma exc_term (b : ℕ) (hb : 2 ≤ b) (L T : ℕ) [NeZero (b ^ L)] (hT : T ∣ b ^ L) (hT0 : 0 < T)
    (A B C t0 : ℤ) (J : ℕ)
    (hg : (Int.gcd (2 * A) (((b ^ L : ℕ) : ℤ) * ((b ^ L : ℕ) : ℤ)) : ℤ) ∣ ((b ^ L : ℕ) : ℤ)) :
    ∑ u ∈ Ico (0 : ℤ) ((b ^ (3 * L) : ℕ) : ℤ), (((Ico t0 (t0 + J)).filter (fun t =>
          ((b ^ L : ℕ) : ℤ) - ((b ^ L / T : ℕ) : ℤ) ≤
            (cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C u +
              kU ((b ^ L : ℕ) : ℤ) A B u * t) % ((b ^ L : ℕ) : ℤ))).card : ℝ) ≤
      (1 + 4 * ((b ^ L).divisors.card : ℝ)) * (b ^ (3 * L) : ℕ) * J / T := by
  classical
  have hnpos : 0 < b ^ L := Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨g₁, hg₁⟩ : ∃ g, g = Int.gcd (2 * A) ((b ^ L : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m, m = b ^ L / g₁ := ⟨_, rfl⟩
  have hg₁n : g₁ ∣ b ^ L := by
    have : ((g₁ : ℕ) : ℤ) ∣ ((b ^ L : ℕ) : ℤ) := by rw [hg₁]; exact Int.gcd_dvd_right _ _
    exact_mod_cast this
  have hnm : b ^ L = g₁ * m' := by rw [hm']; exact (Nat.mul_div_cancel' hg₁n).symm
  have hm'pos : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h | h
    · rw [h, mul_zero] at hnm; omega
    · exact h
  let Ψ : ℤ → ℤ → ℝ := fun c κ => (((Ico t0 (t0 + J)).filter (fun t =>
          ((b ^ L : ℕ) : ℤ) - ((b ^ L / T : ℕ) : ℤ) ≤ (c + κ * t) % ((b ^ L : ℕ) : ℤ))).card : ℝ)
  have hΨ0 : ∀ c κ, 0 ≤ Ψ c κ := fun _ _ => Nat.cast_nonneg _
  have htr := transfer_bL b hb L A B C hg Ψ hΨ0
  rw [← hg₁] at htr
  have hk0 : (0 : ℤ) ≤ ((b ^ L / T : ℕ) : ℤ) := Nat.cast_nonneg _
  have hκ : ∀ κ : ℤ, ∑ c ∈ Ico (0 : ℤ) ((b ^ L : ℕ) : ℤ), Ψ c κ ≤ J * ((b ^ L / T : ℕ) : ℝ) := by
    intro κ
    have hswap : ∑ c ∈ Ico (0 : ℤ) ((b ^ L : ℕ) : ℤ), Ψ c κ =
        ∑ t ∈ Ico t0 (t0 + J), (((Ico (0 : ℤ) ((b ^ L : ℕ) : ℤ)).filter (fun c =>
          ((b ^ L : ℕ) : ℤ) - ((b ^ L / T : ℕ) : ℤ) ≤ (c + κ * t) % ((b ^ L : ℕ) : ℤ))).card : ℝ) := by
      simp only [Ψ, Finset.card_filter]
      push_cast
      exact Finset.sum_comm
    rw [hswap]
    calc _ ≤ ∑ _t ∈ Ico t0 (t0 + (J : ℤ)), ((b ^ L / T : ℕ) : ℝ) := by
          apply Finset.sum_le_sum; intro t _
          have h := card_top_le (b ^ L) hnpos ((b ^ L / T : ℕ) : ℤ) (κ * t)
          rw [max_eq_left hk0] at h
          exact_mod_cast h
      _ = J * ((b ^ L / T : ℕ) : ℝ) := by
          rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
          rw [show t0 + (J : ℤ) - t0 = J by ring, Int.toNat_natCast]
  have hsumK : ∑ κ ∈ Kset ((b ^ L : ℕ) : ℤ) g₁ B, ∑ c ∈ Ico (0 : ℤ) ((b ^ L : ℕ) : ℤ), Ψ c κ ≤
      m' * (J * ((b ^ L / T : ℕ) : ℝ)) := by
    refine le_trans (Finset.sum_le_sum (fun κ _ => hκ κ)) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_Kset_le (b ^ L) g₁ m' hnm hm'pos B)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  refine le_trans htr ?_
  have hc4 : (0 : ℝ) ≤ (1 + 4 * ((b ^ L).divisors.card : ℝ)) * (g₁ * (b ^ L : ℕ)) :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  refine le_trans (mul_le_mul_of_nonneg_left hsumK hc4) (le_of_eq ?_)
  have hTr : (T : ℝ) ≠ 0 := by exact_mod_cast hT0.ne'
  have hdiv : ((b ^ L / T : ℕ) : ℝ) = ((b ^ L : ℕ) : ℝ) / T := by
    rw [Nat.cast_div hT hTr]
  have hc : ((b ^ (3 * L) : ℕ) : ℝ) = (g₁ * m' : ℕ) * (b ^ L : ℕ) * (b ^ L : ℕ) := by
    rw [← hnm]; push_cast; ring
  rw [hdiv, hc]
  push_cast
  ring

/-- **Exact core of the proof of `thm:window-autocorr`** (App. L, l.1553–1563), for `μ = 3L`,
`ν = 4L`, `n = b^L`, `T ∣ n`, block range `J = [t₀, t₀ + |J|)` inside `I = [lo, hi)`:
`|E_{x∈I} g(Q(x+r)) \overline{g(Q(x))}| ≤ (uncovered)/|I| + √((1+4τ(n))(2Ar+2) V) + 2(1+4τ(n))/T`,
provided `Q(x), Q(x+r) > 0`, `0 ≤ D(x)`, `T·D(x) ≤ b^{4L}` on `I`, and `gcd(2A, n²) ∣ n`. -/
theorem core_bound (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L T : ℕ) [NeZero (b ^ L)] (hT : T ∣ b ^ L)
    (hT0 : 0 < T) (A B C r : ℤ) (hA : 0 ≤ A) (hr : 0 ≤ r) (lo hi t0 : ℤ) (J : ℕ) (hJ : 0 < J)
    (hlo : lo ≤ ((b ^ (3 * L) : ℕ) : ℤ) * t0) (hhi : ((b ^ (3 * L) : ℕ) : ℤ) * (t0 + J) ≤ hi)
    (hI : ∀ x ∈ Ico lo hi, 0 < quadZ A B C x ∧ 0 < quadZ A B C (x + r) ∧
      0 ≤ quadZ A B C (x + r) - quadZ A B C x ∧
      (quadZ A B C (x + r) - quadZ A B C x) * T ≤ ((b ^ (3 * L + L) : ℕ) : ℤ))
    (hg : (Int.gcd (2 * A) (((b ^ L : ℕ) : ℤ) * ((b ^ L : ℕ) : ℤ)) : ℤ) ∣ ((b ^ L : ℕ) : ℤ)) :
    ‖autoCorr b γ A B C r lo hi‖ ≤
      ((((b ^ (3 * L) : ℕ) : ℤ) * t0 - lo : ℤ) + (hi - ((b ^ (3 * L) : ℕ) : ℤ) * (t0 + J) : ℤ) : ℝ) /
          ((hi - lo : ℤ) : ℝ) +
        Real.sqrt ((1 + 4 * ((b ^ L).divisors.card : ℝ)) * (2 * A * r + 2 : ℤ) * Vq b γ L A r J) +
        2 * (1 + 4 * ((b ^ L).divisors.card : ℝ)) / T := by
  classical
  have hN3pos : 0 < b ^ (3 * L) := by positivity
  have hN3z : (0 : ℤ) < ((b ^ (3 * L) : ℕ) : ℤ) := by exact_mod_cast hN3pos
  have hJz : (0 : ℤ) < J := by exact_mod_cast hJ
  have hlen : ((b ^ (3 * L) : ℕ) : ℤ) * J ≤ hi - lo := by nlinarith
  have hlenpos : (0 : ℤ) < hi - lo := lt_of_lt_of_le (mul_pos hN3z hJz) hlen
  set f : ℤ → ℂ := fun x => gDig b γ (quadZ A B C (x + r)) * star (gDig b γ (quadZ A B C x)) with hf
  have hf1 : ∀ x, ‖f x‖ ≤ 1 := by
    intro x; simp only [hf, norm_mul, norm_star, norm_gDig']; norm_num
  have hsplit := split_I (b ^ (3 * L)) hN3pos lo hi t0 J hlo hhi f hf1
  -- per-block bound
  have hblock : ∀ u ∈ Ico (0 : ℤ) ((b ^ (3 * L) : ℕ) : ℤ),
      ‖∑ t ∈ Ico t0 (t0 + J), f (u + ((b ^ (3 * L) : ℕ) : ℤ) * t)‖ ≤
        J * ‖GamU b γ L A B C r t0 J u‖ +
        2 * (((Ico t0 (t0 + J)).filter (fun t =>
          ((b ^ L : ℕ) : ℤ) - ((b ^ L / T : ℕ) : ℤ) ≤
            (cU ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C u +
              kU ((b ^ L : ℕ) : ℤ) A B u * t) % ((b ^ L : ℕ) : ℤ))).card : ℝ) := by
    intro u hu
    have hu' := Finset.mem_Ico.1 hu
    apply per_u b hb γ L T hT hT0 A B C r u t0 J hJ
    intro t ht
    have ht' := Finset.mem_Ico.1 ht
    have hx : u + ((b ^ (3 * L) : ℕ) : ℤ) * t ∈ Ico lo hi := by
      rw [Finset.mem_Ico]; constructor <;> nlinarith
    exact hI _ hx
  have hsum : ‖∑ u ∈ Ico (0 : ℤ) ((b ^ (3 * L) : ℕ) : ℤ),
      ∑ t ∈ Ico t0 (t0 + J), f (u + ((b ^ (3 * L) : ℕ) : ℤ) * t)‖ ≤
      J * ((b ^ (3 * L) : ℕ) * Real.sqrt ((1 + 4 * ((b ^ L).divisors.card : ℝ)) *
        (Dset b L A B C r).card * Vq b γ L A r J)) +
      2 * ((1 + 4 * ((b ^ L).divisors.card : ℝ)) * (b ^ (3 * L) : ℕ) * J / T) := by
    refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum hblock) ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hm := main_term b hb γ L A B C r t0 J hJ hg
    have he := exc_term b hb L T hT hT0 A B C t0 J hg
    have hJr : (0 : ℝ) ≤ J := Nat.cast_nonneg _
    exact add_le_add (mul_le_mul_of_nonneg_left hm hJr) (mul_le_mul_of_nonneg_left he (by norm_num))
  -- `|𝒟| ≤ 2Ar + 2`
  have hD : ((Dset b L A B C r).card : ℝ) ≤ ((2 * A * r + 2 : ℤ) : ℝ) := by
    have := card_Dset ((b ^ (3 * L) : ℕ) : ℤ) ((b ^ L : ℕ) : ℤ) A B C r hN3z (by positivity) hA hr
      (M := b ^ L) rfl
    exact_mod_cast this
  have hτ : (0 : ℝ) ≤ 1 + 4 * ((b ^ L).divisors.card : ℝ) :=
    add_nonneg zero_le_one (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hsq : Real.sqrt ((1 + 4 * ((b ^ L).divisors.card : ℝ)) * (Dset b L A B C r).card *
      Vq b γ L A r J) ≤ Real.sqrt ((1 + 4 * ((b ^ L).divisors.card : ℝ)) * (2 * A * r + 2 : ℤ) *
      Vq b γ L A r J) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hτ) (Vq_nonneg _ _ _ _ _ _)
  -- assemble
  have hcard : (((Ico lo hi).card : ℂ)) = (((hi - lo : ℤ) : ℝ) : ℂ) := by
    rw [Int.card_Ico]; push_cast
    rw [show ((hi - lo).toNat : ℂ) = (((hi - lo).toNat : ℕ) : ℝ) by push_cast; rfl,
      toNat_cast_real _ hlenpos.le]; push_cast; ring
  have hauto : ‖autoCorr b γ A B C r lo hi‖ = (1 / ((hi - lo : ℤ) : ℝ)) * ‖∑ x ∈ Ico lo hi, f x‖ := by
    unfold autoCorr
    rw [hcard, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by exact_mod_cast hlenpos)]
    rfl
  rw [hauto]
  have hL : (0 : ℝ) < ((hi - lo : ℤ) : ℝ) := by exact_mod_cast hlenpos
  have hlenr : ((b ^ (3 * L) : ℕ) : ℝ) * J ≤ ((hi - lo : ℤ) : ℝ) := by exact_mod_cast hlen
  set S := Real.sqrt ((1 + 4 * ((b ^ L).divisors.card : ℝ)) * (Dset b L A B C r).card *
        Vq b γ L A r J) with hS
  set S' := Real.sqrt ((1 + 4 * ((b ^ L).divisors.card : ℝ)) * (2 * A * r + 2 : ℤ) *
      Vq b γ L A r J) with hS'
  set E := 2 * (1 + 4 * ((b ^ L).divisors.card : ℝ)) / T with hE
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hE0 : 0 ≤ E := by rw [hE]; exact div_nonneg (mul_nonneg (by norm_num) hτ) (Nat.cast_nonneg _)
  have hNJ0 : (0 : ℝ) ≤ ((b ^ (3 * L) : ℕ) : ℝ) * J := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hmid : J * ((b ^ (3 * L) : ℕ) * S) + 2 * ((1 + 4 * ((b ^ L).divisors.card : ℝ)) *
      (b ^ (3 * L) : ℕ) * J / T) = ((b ^ (3 * L) : ℕ) * J) * (S + E) := by
    rw [hE]; ring
  rw [hmid] at hsum
  have h1 : ‖∑ x ∈ Ico lo hi, f x‖ ≤ ((((b ^ (3 * L) : ℕ) : ℤ) * t0 - lo : ℤ) +
      (hi - ((b ^ (3 * L) : ℕ) : ℤ) * (t0 + J) : ℤ) : ℝ) + ((hi - lo : ℤ) : ℝ) * (S' + E) := by
    refine le_trans hsplit ?_
    have : ((b ^ (3 * L) : ℕ) * J : ℝ) * (S + E) ≤ ((hi - lo : ℤ) : ℝ) * (S' + E) :=
      mul_le_mul hlenr (add_le_add hsq le_rfl) (add_nonneg hS0 hE0) hL.le
    linarith
  calc (1 / ((hi - lo : ℤ) : ℝ)) * ‖∑ x ∈ Ico lo hi, f x‖
      ≤ (1 / ((hi - lo : ℤ) : ℝ)) * (((((b ^ (3 * L) : ℕ) : ℤ) * t0 - lo : ℤ) +
          (hi - ((b ^ (3 * L) : ℕ) : ℤ) * (t0 + J) : ℤ) : ℝ) + ((hi - lo : ℤ) : ℝ) * (S' + E)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by field_simp; ring

end H4P.SpecD5.WinAC
