import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotSigns

/-! At the precision determined by any nonzero target entry, evaluate every row with the same sign convention and exponent. The detected coordinate may be the pivot of a different member. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weighted_coordinate_single)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open SourceCoefficientReductionCertificate (pivotIdentity subst_pivotIdentity)
open SourceCoefficientReductionTriangularIdentity (pivotsBelow)
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_sub' dvd_of_eq')
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf)
open RationalPrimeValuation (nonzero)
open Valuation (val val_not_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowOrder (p u R i : PTm n) :=
  val p (pw p u*zabs (numeratorOf (entry R i)))
ipra_subst rowOrder [Foundations.GapDecision.subst_zabs]

namespace Family

variable (a : Family n)

def rowSample (p F S J u R i : PTm n) :=
  let H := rowOrder p u R i
  evaluateRows p F S H J a.radix a.extent (rowWeights p H u R a.size) a.coefficients a.size a.extent

def detection (p J u R i : PTm n) :=
  let H := rowOrder p u R i
  a.pivotIndex p J H (rowWeights p H u R a.size)

theorem target_detected (p F S J u R i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] a.valid)
    (fit : Γ ⊢[PRAAx] le (a.fieldDegree p J) F)
    (hi : Γ ⊢[PRAAx] lt i a.size) (hq : Γ ⊢[PRAAx] nonzero (entry R i)) :
    let j := a.detection p J u R i
    let Y := a.rowSample p F S J u R i
    Γ ⊢[PRAAx] lt j F ⋏ neg (rem (entry Y j) (pw p (succ (rowOrder p u R i))) ≐ zero) :=
  eval_pivot p F S (rowOrder p u R i) J a.radix a.extent _ _ _ _ _ i hp (Common.one_le_succ _)
    a.extent_bound fit (a.table_identity h) hi (row_weights_live _ _ _ _ _ hp hi hq)

end Family

#print axioms Family.target_detected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
