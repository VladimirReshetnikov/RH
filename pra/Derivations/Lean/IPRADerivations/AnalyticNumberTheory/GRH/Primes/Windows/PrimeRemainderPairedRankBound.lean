import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderNearScalePayment
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleRanks

/-! The exact paired window pays the tolerance in the original
rank-normalized near inequality. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPairedRankBound

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open PrimeRemainderAdmissibleRanks (place_ratio_payment)
open PrimeRemainderCenterName (source)
open PrimeRemainderHarmonicBound (remainderDen remainderNeg remainderPos)
open PrimeRemainderNearScalePayment (rank_scaled_remainder window_error_le_one_rank)
open PrimeRemainderPairScale (pairScaleFloor pair_scale_guards)
open PrimeRemainderPairedNearBound (nearSource paired_near_bound terminalComparisons)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)}

/-- The original rank inequality at the near cutoff, with one unit
for selection of the far cutoff and an explicit polynomial level loss. -/
theorem paired_rank_bound (s : Inputs)
    (u c n m a₀ k logB logDen r dim level height vp vm gp gm eu el : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (scale : Γ ⊢[PRAAx] le
      (pairScaleFloor s.leftModulus s.rightModulus s.twist s.length s.exponent) s.geometry.scale)
    (hu : Γ ⊢[PRAAx] le one u)
    (smallScale : Γ ⊢[PRAAx] le a₀ s.geometry.scale)
    (smallPlaces : Γ ⊢[PRAAx] le c (u*pw a₀ (num 6)))
    (modulus : Γ ⊢[PRAAx] le s.leftModulus (pw s.geometry.scale (num 6)))
    (rank : Γ ⊢[PRAAx] le m (pw s.geometry.scale k))
    (tolerance : Γ ⊢[PRAAx] le (num 13+k) s.exponent)
    (logPositive : Γ ⊢[PRAAx] le one logDen)
    (logBound : Γ ⊢[PRAAx] le logB (num 4*pw s.geometry.scale (num 24)*logDen))
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r dim)
    (hLevel : Γ ⊢[PRAAx] le (num 5) level)
    (terminal : Γ ⊢[PRAAx] terminalComparisons s u c n m logB logDen r dim level height vp vm gp gm eu el) :
    let x : PTm 1 := var 0
    let a := s.geometry.scale
    let f := originalSource s s.leftModulus
    let near := nearSource s n
    let cp := scalarAt f.centerPos x
    let cn := scalarAt f.centerNeg x
    let D := remainderDen near x
    let K := num 11*phi (scalarAt near.modulus x)*pw a (num 6)*pw (num 4*pw a (num 24)) (num 4)+one
    Γ ⊢[PRAAx] le (m*remainderPos near x cn) (m*remainderNeg near x cp+D*K) := by
  intro x a f near cp cn D K
  have floor := (pair_scale_guards s.leftModulus s.rightModulus s.twist s.length s.exponent a scale).andE₁
  have h5 : Γ ⊢[PRAAx] le (num 5) a := le_trans
    (le_of_eq_add (d := s.exponent+num 3) (by ipra_ring)) floor
  have h1 := le_trans (Common.one_le_succ (num 4)) h5
  have hRatio := le_trans smallPlaces (mul_le_mul_left u (pw_le_pw (num 6) smallScale))
  have hRatioWide : Γ ⊢[PRAAx] le c (u*pw a (num 12)) := le_trans hRatio
    (mul_le_mul_left u (pw_le_pw_exp h1 (le_of_eq_add (d := num 6) (by ipra_ring))))
  have farError := window_error_le_one_rank a s.exponent m k u c h5 rank hRatioWide tolerance
  have hPlace := place_ratio_payment a a₀ u c s.leftModulus smallScale smallPlaces modulus
  have bound := paired_near_bound s u c n m logB logDen r dim level height vp vm gp gm eu el
    srcF srcG scale hu hPlace hr hrv hLevel terminal
  exact rank_scaled_remainder (scalarAt near.modulus x) m logB logDen (pw a (num 6)) (num 4*pw a (num 24))
    (pw a s.exponent) u c D (remainderPos near x cn) (remainderNeg near x cp)
    (pw_one_le h1 _) hu logPositive hRatio logBound farError bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPairedRankBound
