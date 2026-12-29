import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAdjointCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAdjointCut
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotProductTests
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTransportedProjection

/-! # Comparing marked actions on two metric summands

Each inclusion and retraction intertwines the test and forward map.
The adjoint relation in the common space supplies the reverse tests
and the remaining commutation laws. All input trace rows are on the
two original spaces. -/

set_option autoImplicit false
set_option maxHeartbeats 1420000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalCyclicAction (commutes)
open RationalEqualizerTrace (cutSystem cutMark cutComparison cutDepth cutMark_of_adjoint
  cutComparison_of_adjoint transport transport_orthProjector transport_commutes)
open RationalMatrixAlgebra
open RationalMetricTraceInequalities (selfAdjoint orthProjector scaledAdjoint)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a U V : PTm 2}
  {q p d f w H J r s x y Z B G A T S e c m C D E F G₁ A₁ T₁ G₂ A₂ T₂ N δ : PTm n}

def metricSummand (G A T C D G₁ A₁ T₁ m r : PTm n) :=
  lifts A T C D A₁ T₁ m r ⋏
  matEq (matMul D A r m m) (matMul A₁ D r r m) r m ⋏
  matEq (matMul D T r m m) (matMul T₁ D r r m) r m ⋏
  matEq (matMul G C m m r) (matMul (transpose D r m) G₁ m r r) m r

ipra_subst metricSummand [subst_lifts,subst_matEq,subst_matMul,subst_transpose]

theorem summand_cut_mark
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (adj : Γ ⊢[PRAAx] scaledAdjoint G T S δ m)
    (inc : Γ ⊢[PRAAx] metricSummand G A T C D G₁ A₁ T₁ m r)
    (hs : Γ ⊢[PRAAx] symmetric G₁ r) (pr : Γ ⊢[PRAAx] orthProjector G₁ H r)
    (ca : Γ ⊢[PRAAx] commutes A₁ H r) (ct : Γ ⊢[PRAAx] commutes T₁ H r) :
    let P := transport C H D m r
    Γ ⊢[PRAAx] cutMark A T S P m ⋏ selfAdjoint G P m := by
  ipra_obtain ⟨up,da,dt,pair⟩ := inc
  ipra_obtain ⟨ret,ac,tc⟩ := up
  have mark := transport_orthProjector gs hs pr ret pair
  exact .andI (cutMark_of_adjoint gs gp mark.andE₁ mark.andE₂
    (transport_commutes ca ac da) (transport_commutes ct tc dt) adj) mark.andE₂

theorem comparison_of_summands
    (sys : Γ ⊢[PRAAx] cutSystem G A T S e c m)
    (adj : Γ ⊢[PRAAx] scaledAdjoint G T S δ m)
    (left : Γ ⊢[PRAAx] metricSummand G A T C D G₁ A₁ T₁ m r)
    (right : Γ ⊢[PRAAx] metricSummand G A T E F G₂ A₂ T₂ m s)
    (hs : Γ ⊢[PRAAx] symmetric G₁ r) (js : Γ ⊢[PRAAx] symmetric G₂ s)
    (ph : Γ ⊢[PRAAx] orthProjector G₁ H r) (pj : Γ ⊢[PRAAx] orthProjector G₂ J s)
    (ha : Γ ⊢[PRAAx] commutes A₁ H r) (ht : Γ ⊢[PRAAx] commutes T₁ H r)
    (ja : Γ ⊢[PRAAx] commutes A₂ J s) (jt : Γ ⊢[PRAAx] commutes T₂ J s)
    (data : Γ ⊢[PRAAx] slotComparison a U V q p d f w H J r s x y Z B)
    (b : Γ ⊢[PRAAx] le (cutDepth A m) N)
    (rows : Γ ⊢[PRAAx] slotProductRows U V q p d f Z A₁ T₁ A₂ T₂ r s x y N (m*m)) :
    Γ ⊢[PRAAx] cutComparison G A T S e c (transport C H D m r) (transport E J F m s) m N := by
  ipra_obtain ⟨gs,gp,_⟩ := sys
  have l := summand_cut_mark gs gp adj left hs ph ha ht
  have r := summand_cut_mark gs gp adj right js pj ja jt
  exact cutComparison_of_adjoint sys l.andE₁ r.andE₁ l.andE₂ r.andE₂ adj b
    (mixedTests_of_slotProducts data rows left.andE₁ right.andE₁)

#print axioms summand_cut_mark
#print axioms comparison_of_summands

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
