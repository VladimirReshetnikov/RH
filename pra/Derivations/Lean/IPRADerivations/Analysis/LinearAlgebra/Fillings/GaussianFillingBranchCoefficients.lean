import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchAction
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchCurve
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRotationDenominator
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPolynomialMatrixTransfer

/-! # Integrality of restriction on source coefficients

On the power curve the two sides of the cleared restriction identity
are polynomial columns. The smaller action has integer coefficients,
and the only clearing factor on the source is a power of the parameter.
Recovering the shifted coefficients therefore transfers integrality
from the projected seed to every column of the source flag table. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianFillingAction
open GaussianIntegerCells (integerRect)
open GaussianPolynomialMatrixColumn (shiftedAction integer_transfer)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra (matScale subst_matScale matScale_congr rightMap_canonical)
open SpreadMassFibers (covers subst_covers)
open SpreadMatrixTrace (chain flip post subst_same)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix diagram_radix_positive)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount
  fillingValid subst_fillingValid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D E F d M y a H : PTm n} {g : PTm 2}

theorem restriction_shifted (a : PTm n) (ha : Γ ⊢[PRAAx] fillingValid A d)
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
    let S := matScale (naturalPoint a) (rightMap P (branchSeed A D d) k k one) k one
    let B := rightMap (restrictionMatrix g A D E d M y a) (flagBuffer L d H) k m (succ H)
    Γ ⊢[PRAAx] shiftedAction B (branchAction g A F d M y t) S k (succ H) k
      (clearingDegree g A D F d y t) (multiplierSign A D d) (multiplierDegree g A D F d y t) := by
  dsimp only [shiftedAction]
  ipra_enter [_hc,_hz] with [ha,hd,b,r,init,c,h,u,size] using
    [subst_fillingValid,subst_branches,subst_room,subst_columns,subst_initialFilling,subst_covers,
     subst_assignedDimensions,subst_flagDegree,subst_labelled,subst_restrictionMatrix,subst_flagBuffer,
     subst_rightMap,subst_branchAction,subst_matScale,subst_naturalPoint,subst_flagProjection,
     subst_branchSeed,subst_retainedFillingCount,subst_diagramRadix,subst_clearingDegree,
     subst_multiplierSign,subst_multiplierDegree]
  ipra_scope z sh Δ shifting [a,D,d,F,M,y]
  have radix := le_of_lt (diagram_radix_positive (Γ := Δ) (labelled g D' F' d' M' y') d')
  refine chain (restriction_curve a' z ha hd b r init c h u size) ?_
  exact matScale_congr (.eqRefl _) (post _ one (flip (branch_action_value z ha b c u radix)))

theorem restriction_integral (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g A E d y)
    (u : Γ ⊢[PRAAx] assignedDimensions g D F d y)
    (size : Γ ⊢[PRAAx] le (flagDegree (labelled g D F d M y) d) H)
    (seed : Γ ⊢[PRAAx] clearsSeed g A D E d M y a) :
    let m := retainedFillingCount D d
    let k := retainedFillingCount A d
    let L := labelled g D F d M y
    Γ ⊢[PRAAx] integerRect (rightMap (restrictionMatrix g A D E d M y a)
      (flagBuffer L d H) k m (succ H)) k (succ H) :=
  integer_transfer (rightMap_canonical _ _ _ _ _) (branch_action_integral g F M y _ ha) seed
    (restriction_shifted a ha hd b r init c h u size)

#print axioms restriction_shifted
#print axioms restriction_integral

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
