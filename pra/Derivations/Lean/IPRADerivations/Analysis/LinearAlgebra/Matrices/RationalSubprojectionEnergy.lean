import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEnergyOverlap
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalQuarterTurn

/-! # A trace pairing is monotone under orthogonal compression

If the range of P is contained in the range of K, then the squared
norm captured by P on both sides of a real matrix is bounded by
the corresponding quantity for K. No isometry assumption on U is
needed. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalIdentityMetric (sym pivots)
open RationalLocalOptimalCarry (transpose_matMul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq)
open RationalMetricTraceInequalities (orthProjector)
open RationalRealification (adjoint_id_metric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P K m : PTm n}

def traceOverlap (P U m : PTm n) :=
  matTrace (matMul (transpose P m m)
    (matMul (matMul U P m m m) (transpose U m m) m m m) m m m) m

theorem transpose_projector (h : Γ ⊢[PRAAx] orthProjector (identityMat m) P m) :
    Γ ⊢[PRAAx] matEq (transpose P m m) P m m :=
  matEq_trans (matEq_symm (matMul_id_right _ _ _)) (matEq_trans (matEq_symm h.andE₂)
    (matMul_id_left _ _ _))

theorem energy_projector (h : Γ ⊢[PRAAx] orthProjector (identityMat m) P m) :
    Γ ⊢[PRAAx] matEq (energy (identityMat m) (identityMat m) P m m) P m m :=
  matEq_trans (matMul_congr_right _ _ _ _
    (matEq_trans (adjoint_id_metric _ _ _) (transpose_projector h))) h.andE₁

theorem energy_image (U : PTm n) (h : Γ ⊢[PRAAx] orthProjector (identityMat m) P m) :
    let Y := matMul U P m m m
    Γ ⊢[PRAAx] matEq (energy (identityMat m) (identityMat m) Y m m)
      (matMul Y (transpose U m m) m m m) m m := by
  intro Y
  have adj := matEq_trans (adjoint_id_metric Y m m) (transpose_matMul U P m m m) (Γ := Γ)
  have left := matEq_trans (matMul_congr_right Y _ _ _ (transpose_projector h))
    (matEq_trans (matMul_assoc U P P m m m m) (matMul_congr_right U _ _ _ h.andE₁))
  refine matEq_trans (matMul_congr_right Y _ _ _ adj) ?_
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (matMul_congr_left _ _ _ _ left)

theorem overlap_projector (U : PTm n) (h : Γ ⊢[PRAAx] orthProjector (identityMat m) P m) :
    Γ ⊢[PRAAx] overlap (identityMat m) (identityMat m) P (matMul U P m m m) m m ≐
      traceOverlap P U m :=
  matTrace_congr_matEq (matEq_trans (matMul_congr_left _ _ _ _
    (matEq_trans (energy_projector h) (matEq_symm (transpose_projector h))))
    (matMul_congr_right _ _ _ _ (energy_image U h)))

theorem traceOverlap_le (U : PTm n)
    (hp : Γ ⊢[PRAAx] orthProjector (identityMat m) P m)
    (hk : Γ ⊢[PRAAx] orthProjector (identityMat m) K m)
    (sub : Γ ⊢[PRAAx] matEq (matMul K P m m m) P m m) :
    Γ ⊢[PRAAx] rationalLE (traceOverlap P U m) (traceOverlap K U m) := by
  let Y := matMul U K m m m
  have right := matEq_trans (matMul_assoc U K P m m m m) (matMul_congr_right U _ _ _ sub)
  have e := overlap_compression K Y (sym m) (pivots m) (sym m) (pivots m) hp
  refine rationalLE_congr (Prf.eqTrans ?_ (overlap_projector U hp)) (overlap_projector U hk) e
  refine (overlap_eq _ _ (sym m) (pivots m) (sym m) (pivots m)).eqTrans ?_
  refine Prf.eqTrans ?_ (overlap_eq _ _ (sym m) (pivots m) (sym m) (pivots m)).eqSymm
  apply RationalMetricTraceInequalities.hsNormSq_congr_matEq
  exact matEq_trans (matMul_congr_right _ _ _ _ right)
    (matMul_congr_left _ _ _ _ (RationalMetricTraceInequalities.rectMetricAdjoint_congr_matEq sub))

#print axioms energy_image
#print axioms overlap_projector
#print axioms traceOverlap_le

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
