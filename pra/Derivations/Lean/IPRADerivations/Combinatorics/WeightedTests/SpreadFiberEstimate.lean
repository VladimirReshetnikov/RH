import IPRADerivations.Combinatorics.WeightedTests.SpreadWeightedFibers
import IPRADerivations.Combinatorics.WeightedTests.SpreadPowerComparison

/-! # Sum a comparison normalized separately in each fiber

A power of the reference mass in each class is bounded by its scale.
Compare each term using the same scale and exponent. The proof uses
the mass itself as the normalizing factor, including empty classes. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers subst_covers)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {tag W V T : PTm 2} {N J z x y t A B k j i : PTm n}

def limits (tag V T : PTm 2) (N J z y t k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    le one (inst2 T (var 0) (Syn.shift t)) ⋏
    le (pw (mass tag V (Syn.shift N) (var 0) (Syn.shift z) (Syn.shift y)) (Syn.shift k))
      (inst2 T (var 0) (Syn.shift t)))

def rates (tag W V T : PTm 2) (N z x y t A B k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (inst2 T (inst2 tag (var 0) (Syn.shift z)) (Syn.shift t) *
      pw (Syn.shift A * inst2 W (var 0) (Syn.shift x)) (Syn.shift k))
      (pw (Syn.shift B * inst2 V (var 0) (Syn.shift y)) (Syn.shift k)))

ipra_subst limits [Syn.shift_subst,Syn.subst_shift]
ipra_subst rates [Syn.shift_subst,Syn.subst_shift]

theorem limit_at (h : Γ ⊢[PRAAx] limits tag V T N J z y t k) (hj : Γ ⊢[PRAAx] lt j J) :
    Γ ⊢[PRAAx] le one (inst2 T j t) ⋏ le (pw (mass tag V N j z y) k) (inst2 T j t) := by
  ipra_elim h at j with [hj] using [limits,subst_mass,subst_inst2]

theorem rate_at (h : Γ ⊢[PRAAx] rates tag W V T N z x y t A B k) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (inst2 T (inst2 tag i z) t * pw (A * inst2 W i x) k)
      (pw (B * inst2 V i y) k) := by
  ipra_elim h at i with [hi] using [rates,subst_inst2]

theorem scaled_mass {S : PTm n} (hk : Γ ⊢[PRAAx] le one k)
    (hT : Γ ⊢[PRAAx] le one (inst2 T j t))
    (hs : Γ ⊢[PRAAx] le (pw S k) (inst2 T j t))
    (h : Γ ⊢[PRAAx] rates tag W V T N z x y t A B k) :
    Γ ⊢[PRAAx] le (positive S * (A * mass tag W N j z x)) (B * mass tag V N j z y) := by
  unfold mass
  ipra_sum_lin on N [hi] with [hk,hT,hs,h] using [subst_positive,subst_inst2,subst_rates]
  have e := rate_at h hi
  ipra_rw [cell_at,cell_at]
  ipra_rcases eq_or_ne (inst2 tag (var 0) (Syn.shift z)) (Syn.shift j) as same | diff
    with [hk,hT,hs,e]
  · ipra_rw [eqb_of_eq same,one_mul,one_mul]
    ipra_rw [same] at e using [subst_inst2]
    exact remove_scale hk hT hs e
  · ipra_rw [eqb_of_ne diff,zero_mul,zero_mul,mul_zero,mul_zero,mul_zero]
    exact le_refl _

theorem mass_le (hk : Γ ⊢[PRAAx] le one k)
    (cap : Γ ⊢[PRAAx] limits tag V T N J z y t k)
    (h : Γ ⊢[PRAAx] rates tag W V T N z x y t A B k) (hj : Γ ⊢[PRAAx] lt j J) :
    Γ ⊢[PRAAx] le (A * mass tag W N j z x) B := by
  have u := limit_at cap hj
  apply Common.mul_cancel_le (one_le_positive (mass tag V N j z y))
  exact le_trans (scaled_mass hk u.andE₁ u.andE₂ h)
    (le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_left B (le_positive _)))

theorem sum_le (hk : Γ ⊢[PRAAx] le one k) (range : Γ ⊢[PRAAx] covers tag N J z)
    (cap : Γ ⊢[PRAAx] limits tag V T N J z y t k)
    (h : Γ ⊢[PRAAx] rates tag W V T N z x y t A B k) :
    Γ ⊢[PRAAx] le (A * ap2 (sumF W) N x) (J * B) := by
  refine le_congr (congrMul (.eqRefl _) (partition tag W N J z x range)) (.eqRefl _) ?_
  ipra_sum_lin on J [hj] with [hk,cap,h] using [subst_limits,subst_rates]
  ipra_rw [body_at]
  exact mass_le hk cap h hj

theorem sum_of_rates (hk : Γ ⊢[PRAAx] le one k) (hJ : Γ ⊢[PRAAx] le one J)
    (range : Γ ⊢[PRAAx] covers tag N J z)
    (cap : Γ ⊢[PRAAx] limits tag V T N J z y t k)
    (h : Γ ⊢[PRAAx] rates tag W V T N z x y t (J * A) B k) :
    Γ ⊢[PRAAx] le (A * ap2 (sumF W) N x) B :=
  Common.mul_cancel_le hJ (le_congr (mul_assoc _ _ _) (.eqRefl _) (sum_le hk range cap h))

#print axioms sum_of_rates
#print axioms mass_le
#print axioms sum_le

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
