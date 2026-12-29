import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameChartPowerLift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameStabilizerCut
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGeneratorCut
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeanRestriction

/-! # A generator and its restriction to the chart quotient

A generator commuting with both line operators gives a cut for all its
power tests. The chart maps read the generator and mark on the quotient
without a separate compression hypothesis for each power. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalDivision (positive_nonzero reciprocal reciprocal_nonzero)
open RationalEqualizerTrace (generatorCut meanRestriction)
open RationalMatrixAlgebra
open RationalRepresentationOrder (positive_natCode_of_pos)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G g r h D E s : PTm 2}
  {p t i m x y z v K X B P : PTm n}

theorem stabilizer_generator_cut (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le two t)
    (hi : Γ ⊢[PRAAx] lt i t) (paths : Γ ⊢[PRAAx] linePaths g r h p t i m x y z)
    (charts : Γ ⊢[PRAAx] lineCharts g D E p t m y)
    (pos : Γ ⊢[PRAAx] stabilizersPositive s m v)
    (rev : Γ ⊢[PRAAx] edgeReversal F G r h s p t i m x z v)
    (tk : Γ ⊢[PRAAx] RationalCyclicAction.commutes (forwardMatrix r p t i m x) K m)
    (sk : Γ ⊢[PRAAx] RationalCyclicAction.commutes (lineReturn h p t i m z) K m) :
    Γ ⊢[PRAAx] generatorCut (stabilizerMetric s m v) K (forwardMatrix r p t i m x)
      (lineReturn h p t i m z) (lineMean g p t m y) (natCode (pred (pw p t)))
      (reciprocal (natCode (pw p (monus t two)))) m := by
  have u := le_trans Common.one_le_two hp.andE₁
  have adj := lineReturn_adjoint (lineBalance_of_reversal u pos rev)
  have scale := positive_natCode_of_pos (pw_one_le u (monus t two))
  exact ipra_and [stabilizerMetric_symmetric s m v,stabilizerMetric_pivots pos,adj,
    reciprocal_nonzero _ (positive_nonzero scale),tk,sk,positive_natCode_of_pos (line_mass_pos hp.andE₁ ht),
    lineMean_idempotent hp.andE₁ ht charts,line_shift hp ht hi paths]

theorem chart_meanRestriction (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] le two t)
    (hi : Γ ⊢[PRAAx] lt i t) (paths : Γ ⊢[PRAAx] linePaths g r h p t i m x y z)
    (charts : Γ ⊢[PRAAx] lineCharts g D E p t m y)
    (act : let d := chartOrder g p t m y
      Γ ⊢[PRAAx] matEq (chartRestriction g p t m y K) B d d)
    (sel : let d := chartOrder g p t m y
      Γ ⊢[PRAAx] matEq (chartRestriction g p t m y X) P d d) :
    Γ ⊢[PRAAx] meanRestriction K (lineMean g p t m y) X m B P
      (chartInclusion g p t m y) (chartRetraction g p t m y) (chartOrder g p t m y) :=
  ipra_and [chart_retract hp ht hi paths charts,chart_project hp hi paths charts,act,sel]

#print axioms stabilizer_generator_cut
#print axioms chart_meanRestriction

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
