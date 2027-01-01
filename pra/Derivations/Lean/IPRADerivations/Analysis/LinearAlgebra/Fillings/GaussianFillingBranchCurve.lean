import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchGroup
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBufferValues
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingClearingPower
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingGroupValues
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalNaturalScale

/-! # Evaluating a scaled restriction along the power curve

The powers arising from pivot clearing and the signed multiplier
remain on their respective sides of the identity. Hence the same
formula holds when the parameter or a pivot vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianFillingAction (assignedDimensions byGroup columns coordinateCount flagBuffer
  flagDegree flagProjection subst_flagProjection groupEvaluations initialFilling labelled
  subst_labelled labelled_group_values labelled_power_in_buffer operator vector)
open GaussianPowerColumn (powerColumn)
open GaussianRationalHorner (qmul)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalReciprocal (power)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianScalarDeterminantLaplace (unitSign)
open SpreadCodedMatrixAlgebra (matScale subst_matScale matScale_congr same_refl scale_columns)
open SpreadMassFibers (covers)
open SpreadMatrixTrace (same chain assoc flip pre)
open SpreadOrthogonalProjector (adjoint subst_adjoint)
open TerminalDiagramRadix (diagramRadix)
open TerminalFillingProductAction (fillingValid retainedFillingCount subst_retainedFillingCount)
open TerminalNullFrame.MinorSubst (powerVector)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D E F d M y H : PTm n} {g : PTm 2}

def restrictionMatrix (g : PTm 2) (A D E d M y a : PTm n) :=
  let m := retainedFillingCount D d
  let k := retainedFillingCount A d
  let P := flagProjection (labelled g A E d M y) d
  matScale (naturalPoint a) (rightMap P (adjoint (embedding A D d) m k) k k m) k m

ipra_subst restrictionMatrix [subst_retainedFillingCount,subst_flagProjection,subst_labelled,
  subst_matScale,subst_naturalPoint,subst_rightMap,subst_adjoint,subst_embedding]

theorem restriction_curve (a z : PTm n) (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g A E d y)
    (u : Γ ⊢[PRAAx] assignedDimensions g D F d y)
    (size : Γ ⊢[PRAAx] le (flagDegree (labelled g D F d M y) d) H) :
    let m := retainedFillingCount D d
    let k := retainedFillingCount A d
    let P := flagProjection (labelled g A E d M y) d
    let L := labelled g D F d M y
    let t := diagramRadix L d
    let w := powerVector t z (coordinateCount F M)
    let X := byGroup g (groupEvaluations F w M) d y
    let U := operator A (transformed A X d) d
    let S := matScale (naturalPoint a) (rightMap P (branchSeed A D d) k k one) k one
    let B := rightMap (restrictionMatrix g A D E d M y a) (flagBuffer L d H) k m (succ H)
    Γ ⊢[PRAAx] same
      (matScale (power z (clearingDegree g A D F d y t))
        (rightMap B (powerColumn z (succ H)) k (succ H) one) k one)
      (matScale (qmul (unitSign (multiplierSign A D d)) (power z (multiplierDegree g A D F d y t)))
        (rightMap U S k k one) k one) k one := by
  intro m k P L t w X U S B
  let R := restrictionMatrix g A D E d M y a
  let J := adjoint (embedding A D d) m k
  have sample := chain (flip (labelled_power_in_buffer z hd c u size)) (labelled_group_values w c u)
  have action := chain (matScale_congr (.eqRefl (clearingProduct A D X d))
    (assoc P J (vector D X d) k k m one))
    (projected_branch (groupEvaluations F w M) ha hd b r init c h)
  refine chain (matScale_congr (clearingProduct_power t z b c u).eqSymm
    (chain (assoc R (flagBuffer L d H) (powerColumn z (succ H)) k m (succ H) one) (pre R k sample))) ?_
  exact chain (scale_columns (naturalPoint a) action)
    (matScale_congr (multiplierProduct_power t z b c u) (same_refl _ _ _))

#print axioms subst_restrictionMatrix
#print axioms restriction_curve

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
