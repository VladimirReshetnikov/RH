import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalPrincipalLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainCofinalSource
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.ScaledOppositeWeights

/-! # The twist prime is small at the principal cutoff

The principal floor pays the twist in the common near scale, whose
2500th power is still below x. This supplies both exceptional layer
bounds for the actual lift count and source rank. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource

open_ipra
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor cofinal_guards)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_scale_separation)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal field_count_fits)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (layer_bounds)

variable {Γ : List (Fm PTm 1)}

theorem twist_square_le (s : Inputs) (x t : PTm 1)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x) :
    Γ ⊢[PRAAx] le (num 4*(s.twist*s.twist)) x := by
  let a := (atNear s x t).geometry.scale
  have d : Γ ⊢[PRAAx] le s.twist a :=
    le_trans (le_add_right _ _) (field_count_fits s x t large)
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  ipra_rcases cofinal_guards s x t floor as ⟨_,_,_,_,near,wide,_⟩
  have four : Γ ⊢[PRAAx] le (num 4) a := le_trans (by ipra_le!) wide
  exact le_trans (Common.mul_le_mul four (Common.mul_le_mul d d))
    (le_trans (by ipra_pow_le with [wide]) near)

theorem ramified_layers (s : Inputs) (x t B P p : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (same : Γ ⊢[PRAAx] p ≐ s.twist) :
    let z := data s x t B P
    Γ ⊢[PRAAx] le (p*z.lifts) x ⋏ le (p*z.lifts*succ z.rank) z.far := by
  intro z
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) large
  ipra_rcases geometry s x t B P srcF srcG places hB as ⟨hx,aux,period,rank,_⟩
  ipra_rcases fixed_scale_separation s x t B srcF srcG places hB as ⟨pos,far,_⟩
  have hp := le_congr (congrMul (.eqRefl _) (congrMul same same)).eqSymm
    (.eqRefl _) (twist_square_le s x t large)
  exact layer_bounds hx hp period aux rank (le_trans (pw_le_pw_exp pos (by ipra_le!)) far)

#print axioms twist_square_le
#print axioms ramified_layers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource
