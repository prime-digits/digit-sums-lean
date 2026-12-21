import DigitSums.H4P.SpecD5.SublatFourier

/-!
# Q12909: factorization `ĝ_{W0+W1}(u' + v b^{W0}) = ĝ_{W0}(u') · F_{W1}(v + u'/b^{W0})`.
-/

open Finset
open scoped BigOperators

namespace H4P.SpecD5
open H4P.SpecHL

/-- digit sum on `ℕ` -/
def ds (b n : ℕ) : ℕ := (b.digits n).sum

theorem sb_eq_ds (b n : ℕ) : sb b (n : ℤ) = ds b n := by simp [sb, ds]

theorem ds_rec (b : ℕ) (hb : 2 ≤ b) (n : ℕ) : ds b n = n % b + ds b (n / b) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ds]
  · unfold ds
    rw [Nat.digits_def' (by omega) hn]; simp

theorem ds_split (b : ℕ) (hb : 2 ≤ b) (k : ℕ) :
    ∀ lo hi : ℕ, lo < b ^ k → ds b (hi * b ^ k + lo) = ds b lo + ds b hi := by
  induction k with
  | zero => intro lo hi h; have : lo = 0 := by simpa using h
            subst this; simp [ds]
  | succ k ih =>
    intro lo hi h
    have hb0 : 0 < b := by omega
    have e1 : hi * b ^ (k + 1) + lo = lo + b * (hi * b ^ k) := by ring
    have e2 : (hi * b ^ (k + 1) + lo) / b = hi * b ^ k + lo / b := by
      rw [e1, Nat.add_mul_div_left _ _ hb0]; ring
    have e3 : (hi * b ^ (k + 1) + lo) % b = lo % b := by
      rw [e1, Nat.add_mul_mod_self_left]
    have e4 : lo / b < b ^ k := by
      rw [Nat.div_lt_iff_lt_mul hb0]; rw [pow_succ] at h; linarith
    rw [ds_rec b hb (hi * b ^ (k + 1) + lo), e2, e3, ih (lo / b) hi e4, ds_rec b hb lo]
    ring


/-- the digit-sum phase `r ↦ e(γ s_b(r))` -/
noncomputable def gfun (b : ℕ) (γ : ℝ) (r : ℕ) : ℂ := e (γ * (ds b r : ℝ))

theorem ghat_eq_dft (b : ℕ) (γ : ℝ) (W : ℕ) (t : ℤ) :
    ghat b γ W t = dft (b ^ W) (gfun b γ) t := by
  unfold ghat dft
  have h1 : (1 / ((b : ℂ) ^ W)) = 1 / (((b ^ W : ℕ)) : ℂ) := by push_cast; rfl
  have hs : ∑ r ∈ range (b ^ W), e (γ * (sb b ((r % b ^ W : ℕ) : ℤ) : ℝ)) *
        e (-((r : ℝ) * (t : ℝ) / ((b : ℝ) ^ W))) =
      ∑ r ∈ range (b ^ W), gfun b γ r * e (-((r : ℝ) * (t : ℝ) / (((b ^ W : ℕ)) : ℝ))) := by
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [Nat.mod_eq_of_lt (mem_range.mp hr), sb_eq_ds]
    unfold gfun
    rw [Nat.cast_pow]
  rw [h1, hs]

theorem phase_split (rh rl u v B M : ℕ) (hB : 0 < B) (hM : 0 < M) :
    e (-(((rh * M + rl : ℕ) : ℝ) * ((u + v * B : ℕ) : ℝ) / ((B * M : ℕ) : ℝ))) =
      e (-((rh : ℝ) * (u : ℝ) / (B : ℝ))) * e (-(((v : ℝ) + (u : ℝ) / (B : ℝ)) * (rl : ℝ) / (M : ℝ))) := by
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have : -(((rh * M + rl : ℕ) : ℝ) * ((u + v * B : ℕ) : ℝ) / ((B * M : ℕ) : ℝ)) =
      (-((rh : ℝ) * (u : ℝ) / (B : ℝ)) + -(((v : ℝ) + (u : ℝ) / (B : ℝ)) * (rl : ℝ) / (M : ℝ)))
        + (((-((rh * v : ℕ) : ℤ)) : ℤ) : ℝ) := by
    push_cast; field_simp; ring
  rw [this, e_add, e_add, e_int, mul_one]

theorem ghat_factor (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W0 W1 u v : ℕ) :
    ghat b γ (W0 + W1) ((u + v * b ^ W0 : ℕ) : ℤ) =
      dft (b ^ W0) (gfun b γ) (u : ℤ) *
        Fb (b ^ W1) (gfun b γ) ((v : ℝ) + (u : ℝ) / ((b ^ W0 : ℕ) : ℝ)) := by
  have hB : 0 < b ^ W0 := by positivity
  have hM : 0 < b ^ W1 := by positivity
  rw [ghat_eq_dft]
  unfold dft Fb
  simp only [Int.cast_natCast]
  rw [pow_add, sum_range_blocks _ (b ^ W1) (b ^ W0)]
  have hBc : ((b ^ W0 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have hMc : ((b ^ W1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have rhs : (1 / ((b ^ W0 : ℕ) : ℂ) * ∑ r ∈ range (b ^ W0), gfun b γ r * e (-((r : ℝ) * (u : ℝ) / ((b ^ W0 : ℕ) : ℝ)))) *
      (1 / ((b ^ W1 : ℕ) : ℂ) * ∑ r ∈ range (b ^ W1), gfun b γ r *
        e (-(((v : ℝ) + (u : ℝ) / ((b ^ W0 : ℕ) : ℝ)) * (r : ℝ) / ((b ^ W1 : ℕ) : ℝ)))) =
      1 / (((b ^ W0 : ℕ) : ℂ) * ((b ^ W1 : ℕ) : ℂ)) *
        ∑ rh ∈ range (b ^ W0), ∑ rl ∈ range (b ^ W1), 
          (gfun b γ rh * e (-((rh : ℝ) * (u : ℝ) / ((b ^ W0 : ℕ) : ℝ)))) *
          (gfun b γ rl * e (-(((v : ℝ) + (u : ℝ) / ((b ^ W0 : ℕ) : ℝ)) * (rl : ℝ) / ((b ^ W1 : ℕ) : ℝ)))) := by
    rw [← Finset.sum_mul_sum]; ring
  rw [rhs, Nat.cast_mul]
  congr 1
  refine Finset.sum_congr rfl (fun rh hrh => Finset.sum_congr rfl (fun rl hrl => ?_))
  have hg : gfun b γ (rh * b ^ W1 + rl) = gfun b γ rl * gfun b γ rh := by
    unfold gfun
    rw [ds_split b hb W1 rl rh (mem_range.mp hrl)]
    push_cast; rw [mul_add, e_add]
  have hph := phase_split rh rl u v (b ^ W0) (b ^ W1) hB hM
  rw [hg, hph]; ring

end H4P.SpecD5
