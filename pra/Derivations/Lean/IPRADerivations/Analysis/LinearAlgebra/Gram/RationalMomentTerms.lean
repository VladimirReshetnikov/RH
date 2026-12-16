import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentTableCosts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairingNonzero

/-! # Index matrix norm bounds by individual terms -/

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

variable {c : Cut 2} {X : PTm 2} {i k y B : PTm n}

/-- The common basis and auxiliary columns may depend on the partner.
Only four numerical fields enter the term estimate. -/
def sameGauge (x z : Cut n) :=
  x.rank ≐ z.rank ⋏ x.term ≐ z.term ⋏ x.minor ≐ z.minor ⋏ x.index ≐ z.index

theorem norm_of_sameGauge {x z : Cut n}
    (eq : Γ ⊢[PRAAx] sameGauge x z) (ok : Γ ⊢[PRAAx] s.normChecks z H Z) :
    Γ ⊢[PRAAx] s.normChecks x H Z := by
  unfold sameGauge at eq
  ipra_rcases eq as ⟨j,t,d,a⟩
  dsimp only [normChecks,openNorm,minorNorm,Cut.maximum]
  ipra_rw* [j,t,d,a] using [PairData.subst_sizeTest,Gauges.subst_peak]
  exact ok

def pricesAt (s : MomentParameters n) (c : Cut 2) (X : PTm 2) (H B i y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift B) ⟶
    let z := pairT (Syn.shift i) (Syn.shift y)
    let A := inst2 X (var 0) z
    neg (matEq A (zeroMat (Syn.shift s.m) (Syn.shift s.m)) (Syn.shift s.m) (Syn.shift s.m)) ⟶
    s.shift.normChecks (c.read (var 0) z) (Syn.shift H) A)

theorem price_at (ok : Γ ⊢[PRAAx] s.pricesAt c X H B i y) (hk : Γ ⊢[PRAAx] lt k B)
    (nz : Γ ⊢[PRAAx] neg (matEq (inst2 X k (pairT i y)) (zeroMat s.m s.m) s.m s.m)) :
    Γ ⊢[PRAAx] s.normChecks (c.read k (pairT i y)) H (inst2 X k (pairT i y)) := by
  ipra_elim ok at k with [hk,nz] using [pricesAt,normChecks,openNorm,minorNorm,Cut.read,Cut.maximum,
    shift,level,halfPower,cost,amount,divisor,Frame.subst_amount,Frame.subst_divisor,
    subst_matEq,subst_zeroMat,PairData.subst_sizeTest,Gauges.subst_peak]

#print axioms norm_of_sameGauge
#print axioms price_at

end MomentParameters

end LeanProofs.IPRA.Analysis.PairedDiscriminants
