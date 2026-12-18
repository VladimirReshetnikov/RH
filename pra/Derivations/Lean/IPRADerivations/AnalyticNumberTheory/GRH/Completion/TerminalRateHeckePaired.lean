import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PairedOrders
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalPrincipalLevel

/-! # The two level orders fit below the far cutoff

For level primes q,p at most the eleventh power of the weight base,
the fourth power of (q−1)(p−1) has at most far−2 binary exponent.
This leaves two units for a separate finite contribution. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.RationalProductValues (pairedOrder paired_size)
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_absorb)
open PrimeRemainderAdmissibleMultiple (base_exponent_upper weight_base_window)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase cofinal_cutoff_bounds farCutoff)
open PrimeRemainderPairedSourceConfiguration (Inputs)

variable {Γ : List (Fm PTm 1)}

theorem paired_fits (s : Inputs) (x t q p : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (qwin : Γ ⊢[PRAAx] le q (pw (cofinalBase s x t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le p (pw (cofinalBase s x t) (num 11))) :
    Γ ⊢[PRAAx] le (pairedOrder q p (num 4)) (pw two (monus (farCutoff s x t) two)) := by
  let a := (atNear s x t).geometry.scale
  let N := farCutoff s x t
  let J := pw a (num 25)
  ipra_rcases cofinal_cutoff_bounds s x t srcF srcG large as ⟨ha,hc,hcN,lo,hi⟩
  have window := weight_base_window _ _ hc (le_trans hc hcN) hcN
  have hb : Γ ⊢[PRAAx] le (cofinalBase s x t) (pw two J) :=
    le_trans (le_of_lt window.andE₂.andE₂)
      (pw_le_pw_exp Common.one_le_two (base_exponent_upper _ _ ha hi))
  have exp : Γ ⊢[PRAAx] le (a*num 26) (pw a two) := by
    exact le_congr (.eqRefl _) (Common.pw_two a).eqSymm
      (mul_le_mul_left a (le_trans (by ipra_le!) ha))
  have room : Γ ⊢[PRAAx] le (J*a) N := by
    have h := le_congr (pw_succ a (num 25)) (pw_pow two a (num 26))
      (pw_le_pw (num 26) (amplitude_absorb (Γ := Γ) a))
    exact le_trans h (le_trans (pw_le_pw_exp Common.one_le_two exp) lo)
  have pos : Γ ⊢[PRAAx] le one J :=
    pw_one_le (le_trans (Common.one_le_succ (num 62500)) ha) _
  refine le_trans (paired_size (num 4) hb qwin pwin) (pw_le_pw_exp Common.one_le_two ?_)
  ipra_le! with [mul_le_mul_left J ha,pos,room,Common.le_add_monus (Γ := Γ) N two]

#print axioms paired_fits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
