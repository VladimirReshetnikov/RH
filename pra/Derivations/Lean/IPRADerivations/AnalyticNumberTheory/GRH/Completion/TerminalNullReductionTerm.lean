import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionCoordinate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracyProjected

/-! Each marked contribution agrees with the corresponding signed matrix term at the selected coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open HeckeColengthResidueSums (coordinateBody)
open Primes (prime)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalFubini (rowBody)
open RationalGaussianRealPart (embedBody)
open GaussianRationalPowerAlgebra (qmul_commutative)

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1) (H s v t : PTm 1)

def markedCell (b : FamilyNetwork 1) (P : PTm 1) :=
  projectedCell b.records b.fullBase (b.markedSamples P)

theorem projected_term_agrees (i : PTm 1) (hp : Γ ⊢[PRAAx] prime a.p)
    (hv : Γ ⊢[PRAAx] lt (digit a.fullBase v s) (a.family s).retained)
    (hi : Γ ⊢[PRAAx] lt i (a.family s).size) :
    Γ ⊢[PRAAx] qAgrees a.p (succ H)
      (inst2 (embedBody (natCode (coordinateBody rowProductWeight transportBody))) i (a.siteTerms H s v t))
      (inst2 (rowBody (a.markedCell H)) i (pairT s (pairT v (pairT t (var 0))))) := by
  have h := projected_live_cell (Γ := Γ) a.records a.fullBase (a.markedSamples H) s i v t (var 0 : PTm 1)
    (by simp only [slot_inst]; exact hv) (by simp only [slot_inst]; exact hi)
  have e := coordinate_sample_at (Γ := Γ) a.degree (a.replayFactors H) s i t (var 0 : PTm 1)
  simp only [slot_inst] at h e
  rw [visible_body_at]
  refine q_agree_congr ((visible_congr (a.site_coordinate_at H s v t i)).eqTrans
    ((visible_mul _ _).eqTrans (qmul_commutative _ _))).eqSymm h.eqSymm ?_
  refine q_agree_natural_qmul hp ?_ ?_
  · exact q_agree_congr (.eqRefl _) e.eqSymm (q_agree_self _ _ hp)
  · exact visible_basis _ _ _ _ _ _ hp hi

#print axioms projected_term_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
