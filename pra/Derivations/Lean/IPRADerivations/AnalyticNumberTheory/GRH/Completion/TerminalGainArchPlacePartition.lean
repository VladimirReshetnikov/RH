import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelPlaceCount
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totatives

/-! All class-one places carry the first-row excess. The sparse
weight-`b` places lie in class minus one. These disjoint blocks fit
in the full place count with the original conductor multiplicities. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchPlacePartition

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (phi_even_at)
open CenteredGeometricPrimeModelGuard (totient_positive)
open FinalLevelPlaceCount (cofinal_place_bounds fullCount full_count_eq)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixedPlaces totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs)

variable {Δ : List (Fm PTm 1)}

theorem cofinal (s : Inputs) (x t : PTm 1) (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hq : Δ ⊢[PRAAx] le one s.leftModulus) (six : Δ ⊢[PRAAx] dvd (num 6) s.leftModulus) :
    let u := length (fixedPlaces s x t)
    let c := totalPlaceCount x
    let f := fullCount s.leftModulus x
    Δ ⊢[PRAAx] le u c ⋏ le (c+u) f := by
  intro u c f
  let q := s.leftModulus
  have hu := (cofinal_place_bounds s x t large).andE₂.andE₁
  have q₃ : Δ ⊢[PRAAx] le (num 3) q :=
    le_trans (by ipra_le 3) (dvd_le_of_pos six (Common.pos_of_one_le hq))
  have phi₂ := dvd_le_of_pos (dvd_of_multiple (phi_even_at q₃))
    (Common.pos_of_one_le (totient_positive q hq))
  have read : Δ ⊢[PRAAx] f ≐ c*phi q := full_count_eq q x hq six
  have room : Δ ⊢[PRAAx] le (c+c) f := le_congr (by ipra_ring) read.eqSymm (mul_le_mul_left c phi₂)
  exact .andI hu (le_trans (add_le_add_left c hu) room)

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchPlacePartition
