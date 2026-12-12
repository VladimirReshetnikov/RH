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
open BehrendOriginalPlaces (coefficient l0)
open CenteredGeometricPrimeModelGuard (totient_positive)
open FinalLevelPlaceCount (fullCount full_count_eq marked_count_le_binary_order)
open PrimeRemainderAdmissibleRanks (fieldExponent placePeriodExponent)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces field_fit fixedPlaces radix_room totalPlaceCount width)
open PrimeRemainderPairedSourceConfiguration (Inputs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem positive_double (a b : PTm n) (ha : Γ ⊢[PRAAx] le one a)
    (eq : Γ ⊢[PRAAx] a ≐ two*b) : Γ ⊢[PRAAx] le two a := by
  have hb : Γ ⊢[PRAAx] le one b := OrderTactics.one_le_of_ne_zero (.impI (by
    have zeroEq := eq.wk.eqTrans ((congrMul (.eqRefl two) Prf.hyp0).eqTrans (mul_zero _))
    exact lt_zero_absurd _ (le_congr (.eqRefl _) zeroEq ha.wk)))
  exact le_congr (Common.mul_one_right two) eq.eqSymm (mul_le_mul_left two hb)

variable {Δ : List (Fm PTm 1)}

theorem cofinal (s : Inputs) (x t : PTm 1) (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hq : Δ ⊢[PRAAx] le one s.leftModulus) (six : Δ ⊢[PRAAx] dvd (num 6) s.leftModulus) :
    let u := length (fixedPlaces s x t)
    let c := totalPlaceCount x
    let f := fullCount s.leftModulus x
    Δ ⊢[PRAAx] le u c ⋏ le (c+u) f := by
  intro u c f
  let q := s.leftModulus
  let e := placePeriodExponent (fieldExponent x)
  ipra_rcases field_fit s x t (le_trans (le_add_right _ _) large) as ⟨h1,h2,h3,h4⟩
  have shell : Δ ⊢[PRAAx] le u (pw two (fieldExponent x)) :=
    marked_count_le_binary_order (width t) (atNear s x t).geometry.scale q (fieldExponent x) h2 h1 h3 h4
      (radix_room s x t large)
  have factor : Δ ⊢[PRAAx] le one (coefficient e) := by ipra_pos using [coefficient,l0]
  have tower : Δ ⊢[PRAAx] le (pw two (fieldExponent x)) c :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ factor)
  have hu := le_trans shell tower
  have sixQ := dvd_le six (Common.pos_of_one_le hq)
  have q₃ : Δ ⊢[PRAAx] le (num 3) q := le_trans (by ipra_le!) sixQ
  have phi₂ := positive_double (phi q) _ (totient_positive q hq)
    (LeanProofs.IPRA.AnalyticNumberTheory.Totatives.phi_even_at q₃)
  have read : Δ ⊢[PRAAx] f ≐ c*phi q := full_count_eq q x hq six
  have room : Δ ⊢[PRAAx] le (c+c) f := le_congr (by ipra_ring) read.eqSymm (mul_le_mul_left c phi₂)
  exact .andI hu (le_trans (add_le_add_left c hu) room)

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchPlacePartition
