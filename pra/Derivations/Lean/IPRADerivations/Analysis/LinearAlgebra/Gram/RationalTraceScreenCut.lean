import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenRead
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSearchCell

/-! # Computing the three cut entries from a trace motion

Store the level and two order tables after the dimension header.
The rank, coupled term and determinant size then depend only on the
individual motion, before any other member of the pair is known. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalSyntheticBounds (subst_natCode)
open RationalBlockMatrices (subst_vcatMat subst_hcatMat)
open RationalBlockPartitions (subst_upper subst_lower)
open RationalBlockTriangular (subst_matNeg subst_zeroMat)
open RationalBorderScale (subst_border)
open RationalLocalInversion (subst_scaleMat)
open RationalMatrixAlgebra (subst_identityMat subst_matMul)
open RationalScalarDeterminantGaussianEmbedding (subst_determinant)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram subst_starAdjoint)

namespace RationalIntegralPlane

ipra_subst negativeProjection [lastBlock,subst_hcatMat,subst_zeroMat,subst_scaleMat,
  subst_natCode,subst_identityMat]
ipra_subst sourceProducts [subst_vcatMat,subst_matMul,subst_matNeg,subst_upper,subst_lower,
  subst_negativeProjection,subst_sourceColumns]

end RationalIntegralPlane

open RationalIntegralPlane
open PairedDiscriminants (subst_magnitude)

namespace PairedDiscriminants.TracePair

ipra_subst frameTerm [subst_magnitude,subst_determinant,RationalCoupled.subst_coupled,
  RationalCoupled.corner,RationalCoupled.subst_tailCols,subst_vcatMat,subst_zeroMat,
  subst_matNeg,subst_border]

end PairedDiscriminants.TracePair

namespace RationalIntegralPlane

ipra_subst sourceTerm [subst_sourceProducts,PairedDiscriminants.TracePair.subst_frameTerm,
  subst_starAdjoint]

end RationalIntegralPlane

namespace PairedDiscriminants.TraceProgram

open private choose from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRankSection

ipra_subst cutSize [choose,TracePair.productMinor,subst_magnitude,subst_determinant,
  RationalBorderedColumns.minorBlock,RationalBorderedColumns.leading,RationalBorderedColumns.initial,
  subst_matMul,subst_upper,subst_vcatMat,subst_identityMat,subst_zeroMat]

end PairedDiscriminants.TraceProgram

namespace PairedDiscriminants.TraceScreen

open TraceProgram (cutSize subst_cutSize)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def tables (N E C y : PTm n) := pairT N (pairT E (pairT C y))
def trailer : PTm 2 := sndT (sndT (sndT (sndT (sndT (sndT (var 1))))))
def degree : PTm 2 := two*fstT (sndT (sndT (sndT (sndT (sndT (var 1))))))
def dimension : PTm 2 := (base+one+(blocks+blocks))*degree

ipra_subst tables

def computed (c : Cut 2) (X : PTm 2) :=
  let N := fstT trailer
  let E := fstT (sndT trailer)
  let C := fstT (sndT (sndT trailer))
  let T := basisTraceGram E C degree
  let r := cutRank X (base*degree) dimension blocks degree
  let M := sourceProducts X N base blocks degree dimension
  {c with
    rank := r
    term := sourceTerm T X N base blocks degree dimension
    minor := cutSize M blocks degree N r}

def entries (r Z D X E C g t f N : PTm n) :=
  let h := two*f
  let d := (g+one+(t+t))*h
  r ≐ cutRank X (g*h) d t h ⋏
    Z ≐ sourceTerm (basisTraceGram E C h) X N g t h d ⋏
    D ≐ cutSize (sourceProducts X N g t h d) t h N r

ipra_subst entries [subst_cutRank,subst_sourceTerm,subst_sourceProducts,subst_cutSize,
  subst_basisTraceGram]

theorem evaluated (c : Cut 2) (X : PTm 2) (i j a m g t f N E C y : PTm n) :
    let p := pairT i (input a m g t f (tables N E C y))
    let b := computed c X
    Γ ⊢[PRAAx] entries (inst2 b.rank j p) (inst2 b.term j p) (inst2 b.minor j p)
      (inst2 X j p) E C g t f N := by
  intro p b
  dsimp only [entries]
  have rank : Γ ⊢[PRAAx] inst2 b.rank j p ≐
      cutRank (inst2 X j p) (g*(two*f)) ((g+one+(t+t))*(two*f)) t (two*f) := by
    dsimp only [b,computed,p]
    ipra_eval [base,blocks,dimension,degree,input,header,subst_cutRank]
  refine .andI rank (.andI ?_ ?_)
  · dsimp only [b,computed,p]
    ipra_eval [base,blocks,dimension,degree,input,header,tables,trailer,
      subst_sourceTerm,subst_basisTraceGram]
  · ipra_rw [rank] using [subst_cutSize]
    dsimp only [b,computed,p]
    ipra_eval [base,blocks,dimension,degree,input,header,tables,trailer,
      subst_cutSize,subst_cutRank,subst_sourceProducts]

#print axioms evaluated

end PairedDiscriminants.TraceScreen
end LeanProofs.IPRA.Analysis
