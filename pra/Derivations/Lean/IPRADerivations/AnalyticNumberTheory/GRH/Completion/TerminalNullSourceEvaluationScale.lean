import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridMatch

/-! Restore the outside scalar after the exact grid exchange. -/

set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)
open MinorAxis (setup)
open MinorSource (family words width active)
open GaussianRationalHorner (qzero qmul)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalFubini (rowSumBody row_sum_at)
open HeckeColengthResidueSums (coordinateBody coordinate_body_at)
open RationalGaussianRealPart (embedBody)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalFubini (columnFirst rowFirst fubini)
open HeckeColengthResidueSums (weightedVector weighted_vector_at)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem scaled_coordinate (g : Generated M x) (P b l T d c J z : PTm 1)
    (hp : prime a.p ∈ theory M x) (hl : lt l a.degree ∈ theory M x)
    (h : setup T a.records a.Q ∈ theory M x) (ok : MinorSite.valid a.records a.Q ∈ theory M x)
    (wide : le (extent a T d) J ∈ theory M x) :
    qAgrees a.p (succ P)
      (visibleNat (entry (VectorGrid.sourceValue a P b (fillings T a.records a.Q)
        (width a.records a.Q) d c J z) l))
      (qmul (visibleNat c) (expanded a P b l T d z)) ∈ theory M x := by
  have base := coordinate_agrees a g P b l T d J z hp hl h ok wide
  have use := prepend hp (prepend hl (prepend base (by simp [Uses] : Uses (theory M x) [])))
  apply close (maximal M x) use
  have pr := item use 0
  have e := HeckeColengthResidueSums.scalar_vector_at (pw a.p (succ P)) a.degree c
    (unscaled a P b T d J z) l (item use 1)
  refine q_agree_trans pr (visible_remainder _ _ _ _ pr e) ?_
  refine q_agree_congr (visible_mul _ _).eqSymm (.eqRefl _) ?_
  exact q_agree_mul pr (visible_integral _ _ pr) (visible_integral _ _ pr)
    (q_agree_self _ _ pr) (item use 2)

#print axioms scaled_coordinate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
