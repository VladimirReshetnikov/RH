import IPRADerivations.Analysis.Polynomials.RootFinding.RealRoots.PolynomialBisection
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ProductUpperBound
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimePowerMixed

/-! # Rounding the total prime charge

For an integer X the estimate k·2^p·X ≤ c·((L·v(A)+k·v(B))·2^p+k·u)
implies X ≤ cap. In particular each selected factor may be charged
a common fraction, with any positive denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerDyadic

open_ipra
open LeanProofs.IPRA.Analysis.PolynomialBisection (zle_scale_cancel zle_trans)
open LeanProofs.IPRA.Analysis.RationalProductValues (bounded bounded_total total)
open LeanProofs.IPRA.Foundations.SignedFloor (le_zfloor zfloor_le_quo)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A B L k u c m d R y : PTm n}

private theorem round {a : ZT n} (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat d * a) (ZT.ofNat R)) :
    Γ ⊢[PRAAx] zle a (ZT.ofNat (quo R d)) :=
  zle_trans (le_zfloor _ _ _ hd h) (zfloor_le_quo _ _ hd)

def numerator (p A B L k u c : PTm n) :=
  c*((L*val p A + k*val p B)*pw two p + k*u)

theorem le_cap {a : ZT n} (hk : Γ ⊢[PRAAx] le one k)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat (k*pw two p)*a) (ZT.ofNat (numerator p A B L k u c))) :
    Γ ⊢[PRAAx] zle a (ZT.ofNat (cap p A B L k u c)) := by
  have rearrange : Γ ⊢[PRAAx] zle
      (ZT.ofNat (pw two p)*(ZT.ofNat k*a - ZT.ofNat (c*(L*val p A + k*val p B))))
      (ZT.ofNat (c*k*u)) := by
    unfold numerator at h
    ipra_zle zsl h
  have dyadic := round (pw_one_le Common.one_le_two _) rearrange
  unfold cap
  apply round hk
  ipra_zle zsl dyadic

def fits (p A B L k u c m d R : PTm n) :=
  le one k ⋏ le one d ⋏ le (k*pw two p*(m*R)) (d*numerator p A B L k u c)

theorem total_le_cap {f : PTm 2} (cost : Γ ⊢[PRAAx] bounded f p m y d R)
    (h : Γ ⊢[PRAAx] fits p A B L k u c m d R) :
    Γ ⊢[PRAAx] zle (total f p m y) (ZT.ofNat (cap p A B L k u c)) := by
  refine le_cap h.andE₁ (zle_scale_cancel h.andE₂.andE₁ ?_)
  ipra_zle 𝔞 (k*pw two p)*zsl (bounded_total cost) + sl h.andE₂.andE₂

theorem fits_per_factor (p A B L u : PTm n) (hk : Γ ⊢[PRAAx] le one k)
    (hc : Γ ⊢[PRAAx] le m c) :
    Γ ⊢[PRAAx] fits p A B L k u c m (k*pw two p)
      ((L*val p A + k*val p B)*pw two p + k*u) := by
  refine .andI hk (.andI (Common.one_le_mul _ _ hk (pw_one_le Common.one_le_two _)) ?_)
  unfold numerator
  ipra_le 𝔞 (k*pw two p*((L*val p A + k*val p B)*pw two p + k*u))*sl hc

#print axioms le_cap
#print axioms total_le_cap
#print axioms fits_per_factor

end LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerDyadic
