import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarLocalData

/-! # Both normalization moves from the data of one row -/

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

theorem normal_of_data (a c : PTm n)
    (setup : Γ ⊢[PRAAx] C.setup W x)
    (pad : Γ ⊢[PRAAx] P.checks C F T N x)
    (data : Γ ⊢[PRAAx] Z.data C P F I N x)
    (sca : Γ ⊢[PRAAx] scalarData K J Z C W P F N x) :
    Γ ⊢[PRAAx] normalBlocks K C W P F N x a c := by
  have adj := adjugate_of_data pad data sca
  unfold Padding.checks at pad
  ipra_rcases pad as ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,deg⟩
  unfold Closing.data at data
  ipra_rcases data as ⟨_,_,_,_,act,_⟩
  unfold scalarData at sca
  ipra_rcases sca as ⟨inv,proj,form,src,emb,_,_⟩
  have first := Motion.respects_correction (N := N) (a := a) deg src
  have second := Padding.respects_second (C := C) (c := c) act.andE₁.andE₁ emb adj
  exact .andI (projected_restrictions proj)
    (.andI (projected_correction proj inv form setup.andE₁ first)
      (projected_correction proj inv form setup.andE₁ second))

#print axioms normal_of_data

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
