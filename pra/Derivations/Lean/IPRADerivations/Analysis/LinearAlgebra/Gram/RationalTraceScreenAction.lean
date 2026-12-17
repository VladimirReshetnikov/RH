import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductCode

/-! # The action key of one trace term

Use the transport at its output and the section selected by its
computed rank. Equal actions have equal codes, since the final
operation is a product of rational matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open RationalBlockMatrices (subst_hcatMat subst_vcatMat subst_blockDiagMat)
open RationalBlockPartitions (subst_upper subst_lower)
open RationalBlockTriangular (subst_zeroMat)
open RationalIntegralPlane
open RationalIntegralSplitting (subst_head)
open RationalMatrixAlgebra
open RationalMetricGraph (Coordinates induced)
open RationalPositiveDefiniteInverse (subst_ratInv)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram subst_traceForm subst_blockMetric)
open private choose from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRankSection

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sectionAt (T X P N g t u h r : PTm n) :=
  let z : FrameModel n := ⟨coordinates P N g t h, lattice N g t h, X, t, zero⟩
  z.byRank T g u h r

ipra_subst sectionAt [FrameModel.byRank,choose,FrameModel.lowerSection,FrameModel.traceHead,
  Coordinates.system,Coordinates.compose,Coordinates.weighted,coordinates,rows,extend,middleChange,
  subst_vcatMat,subst_matMul,subst_head,subst_blockMetric,subst_traceForm,subst_lattice,
  subst_inclusions,subst_sourceColumns,TraceProgram.subst_sharedSection,subst_upper,subst_lower,
  subst_hcatMat,subst_zeroMat,subst_blockDiagMat,subst_identityMat,subst_change]

def action (X A P N E C g t f r : PTm n) :=
  let u := g+one+(t+t)
  let h := two*f
  let d := u*h
  let Y := matMul (positiveAction A N g t h) X d d d
  let V := sectionAt (basisTraceGram E C h) Y P N g t u h r
  planeAction P N g t u h Y V

ipra_subst action [planeAction,subst_sectionAt,subst_basisTraceGram,subst_positiveAction,
  Coordinates.exchangeWith,Coordinates.compose,coordinates,rows,extend,middleChange,
  induced,subst_matMul,subst_ratInv,subst_vcatMat,subst_upper,subst_lower,
  subst_hcatMat,subst_zeroMat,subst_blockDiagMat,subst_identityMat,subst_change]

theorem equal_action_code {z : TraceDiagram.MotionPair n} {d : TraceDiagram n} {L R h : PTm n} :
    let p := z.selectActions d L R h
    let b := (d.g+one)*h
    (Γ ⊢[PRAAx] matEq p.U p.V b b) → (Γ ⊢[PRAAx] p.U ≐ p.V) := by
  intro p b eq
  have dim : Γ ⊢[PRAAx] b ≐ d.g*h+h := by unfold b; ipra_ring
  ipra_rw [dim] at eq using [subst_matEq]
  exact product_code eq

#print axioms subst_action
#print axioms equal_action_code

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
