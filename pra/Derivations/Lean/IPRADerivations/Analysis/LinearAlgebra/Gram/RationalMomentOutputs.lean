import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentTerms
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairScanSupport

/-! # Share the term estimates over the union of two output masks -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkConditions (tests)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkFilling (bessel)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra (matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace MomentParameters

variable {s : MomentParameters n} {H Z A E : PTm n}

open RationalMatrixFamilies (PairData)
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalMetricTraceInequalities (nonzero_of_positive_pairing)
open LeanProofs.IPRA.Foundations.FilteredTriples (count out row col data subst_count subst_data)
open RationalMatrixFamilies.PairScan

variable {c : Cut 2} {X g g' tag : PTm 2} {i k y B M v v' z w u : PTm n}

def prices (s : MomentParameters n) (c : Cut 2) (X g g' : PTm 2) (H M B y v v' : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    (neg (inst2 g (var 0) (Syn.shift v) ≐ zero) ⋎ neg (inst2 g' (var 0) (Syn.shift v') ≐ zero)) ⟶
    s.shift.pricesAt c X (Syn.shift H) (Syn.shift B) (var 0) (Syn.shift y))

theorem output_prices (ok : Γ ⊢[PRAAx] s.prices c X g g' H M B y v v')
    (hi : Γ ⊢[PRAAx] lt i M)
    (hg : Γ ⊢[PRAAx] neg (inst2 g i v ≐ zero) ⋎ neg (inst2 g' i v' ≐ zero)) :
    Γ ⊢[PRAAx] s.pricesAt c X H B i y := by
  refine Prf.impE (Prf.impE ?_ hi) hg
  simpa [prices,pricesAt,normChecks,openNorm,minorNorm,
    Cut.read,Cut.maximum,shift,level,halfPower,cost,amount,divisor,Frame.subst_amount,
    Frame.subst_divisor,subst_matEq,subst_zeroMat,PairData.subst_sizeTest,Gauges.subst_peak,
    Syn.shift_subst,Syn.subst_shift] using! (ok.allE i)

theorem shift_prices (ok : Γ ⊢[PRAAx] s.prices c X g g' H M B y v v') :
    Γ.map Fm.shift ⊢[PRAAx] s.shift.prices c X g g' (Syn.shift H) (Syn.shift M) (Syn.shift B)
      (Syn.shift y) (Syn.shift v) (Syn.shift v') := by
  simpa [Fm.shift,Syn.shift,prices,pricesAt,normChecks,openNorm,minorNorm,Cut.read,Cut.maximum,shift,
    level,halfPower,cost,amount,divisor,Frame.subst_amount,Frame.subst_divisor,
    subst_matEq,subst_zeroMat,PairData.subst_sizeTest,Gauges.subst_peak,
    pw,quo,Syn.subst_subst] using! ok.shift

#print axioms output_prices
#print axioms shift_prices

end MomentParameters

end LeanProofs.IPRA.Analysis.PairedDiscriminants
