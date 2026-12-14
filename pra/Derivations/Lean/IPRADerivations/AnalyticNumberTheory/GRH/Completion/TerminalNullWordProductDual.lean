import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordProductPrecision

/-! Read the cleared pairing as the finite dual column and compare at the remaining precision. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply multiply_guard)
open RationalAlgebra (multiply_associative multiply_congr multiply_commutative multiply_add multiply_negative add_congr)
open RationalDeterminantPrimeIntegral (integral)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open SpreadCodedPAdicIntegrality (sDivisible sDivisible_normalize sDivisible_mono sDivisible_congr
  sDivisible_multiply sDivisible_congr_exp)
open LiftDual (integral_of_cleared_agreement pairing pairing_agrees columnAt clearing scaleAt)
open ReplayLinear (commonOrder common_scale_order)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ReplayLinear (needed network tariffsAt)
open SiteRead (unitInput)
open LiftDual (dualMatrix gradedRows)
open MinorSubst (volume)
open TerminalJetExponential (scales)

variable {Γ : List (Fm PTm 1)}

def columnValue (p F d U i J l : PTm 1) (G : PTm 2) (B : PTm 3) :=
  let K := commonOrder p d J (jetFunctional d U G)
  entry (ReplayLinear.dualColumn p K F d U i J (jetFunctional d U G) B) l

theorem column_integral (p F d U i J l h y : PTm 1) (G : PTm 2) (B : PTm 3)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l F)
    (paid : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p h)) y))
    (eq : Γ ⊢[PRAAx] agreesAt p (monus (commonOrder p d J (jetFunctional d U G)) h)
      (natCode (columnValue p F d U i J l G B)) (multiply (natCode (clearing d U J G)) y)) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p h)) (LiftDual.pairing d U i G B J (var 0) l)) := by
  let W := jetFunctional d U G
  let K := commonOrder p d J W
  let x := LiftDual.pairing d U i G B J (var 0) l
  let c := clearing d U J G
  let z := natCode (columnValue p F d U i J l G B)
  let u := natCode (pw p h)
  have read : Γ ⊢[PRAAx] agreesAt p K (multiply (natCode c) x) z := by
    have a := pairing_agrees (Γ := Γ) p K F d U i J G B (var 0) l
      (by rw [slot_inst]; exact hp) (by rw [slot_inst]; exact hl)
    simp only [scaleAt,columnAt,slot_inst] at a
    exact a
  have pos : Γ ⊢[PRAAx] le one (clearing d U J G) :=
    Common.one_le_mul _ _ (VectorJet.common_positive W J (var 0))
      (LeanProofs.IPRA.Probability.SortingBound.fact_pos d)
  have scaled := paid_agreement p K h c x z y hp read eq
  exact integral_of_cleared_agreement p c (multiply u x) (multiply u y) hp pos (multiply_guard u x)
    paid (sDivisible_congr_exp p _ (common_scale_order p d J W hp).eqSymm scaled)

#print axioms column_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
