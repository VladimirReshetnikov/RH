import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarLocalData
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarSolution

/-! # The central correction from the pairing and the residue data -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}


open RationalBlockRank (KernelFamily)
open RationalCosetCode (Family)
open RationalMetricPairing (GramFamily)

variable {C : Motion} {W : GramFamily} {P : Padding} {F : KernelFamily} {Z : Closing} {I : Family}
variable {T N x y a c p d : PTm n}

namespace OrbitMap

variable {K : PTm n}

open RationalStarAlgebraTraceForm (isCommRatAlg isRatAlg inRegAlg)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
variable {J : PTm n}

theorem central_of_data (y : PTm n)
    (pad : Γ ⊢[PRAAx] P.checks C F T N x)
    (data : Γ ⊢[PRAAx] Z.data C P F I N x)
    (sca : Γ ⊢[PRAAx] scalarData K J Z C W P F N x) :
    let h := inst1 F.degree x
    let p := N*h
    let b := inst1 C.dimension x
    Γ ⊢[PRAAx] respectsRect (headScalar K p b h) (footScalar K p b h)
      (Z.correction C P F I N x y) p p h := by
  intro h p b
  have adj := adjugate_of_data pad data sca
  unfold Closing.data at data
  ipra_rcases data as ⟨_,_,_,width,act,_⟩
  unfold scalarData at sca
  ipra_rcases sca as ⟨inv,proj,_,_,_,_,pair⟩
  have d := table_dual (Γ := Γ) (evaluator (inst1 F.fieldData x) N h) J p h
  have base := respects_linear (inst1 C.lower x) N N act.andE₁.andE₁
  have rhs := respects_quotient y width act.andE₁ d pair
  have diag := respects_regular N act.andE₁ act.andE₂.andE₂.andE₁
  exact transport_corner proj (respects_solution inv d base rhs adj diag)

#print axioms central_of_data

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
