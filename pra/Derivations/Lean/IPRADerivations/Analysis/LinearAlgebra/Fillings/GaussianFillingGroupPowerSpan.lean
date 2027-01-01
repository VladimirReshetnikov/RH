import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingGroupValues
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRadixSpan
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPolynomialColumns

/-! # Testing the image of a flag projection on grouped powers

The auxiliary polynomial G may require a larger radix than the flag
itself. First extend the identity across its roots at the chosen radix,
then return to the original table and pass to its projection. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPowerColumn (powerColumn subst_powerColumn fixesOffRoots fixesOffRoots_product)
open GaussianRationalHorner (canonical subst_canonical qzero subst_qzero evaluate subst_evaluate)
open GaussianRationalPolynomialDegree (nonzeroCoefficients)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadMassFibers (covers subst_covers)
open SpreadMatrixTrace (same subst_same chain pre)
open SpreadSplit.RegularFrame (replace_columns)
open TerminalDiagramRadix (diagramDegree diagramRadix)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount
  fillingValid subst_fillingValid)
open TerminalNullFrame.MinorSubst (powerVector subst_powerVector)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g : PTm 2} {G Q J D E d M y b m z H : PTm n}

def fixesGroupPowers (g : PTm 2) (G Q J D E d M y b m : PTm n) :=
  let w := powerVector (Syn.shift b) (var 0) (coordinateCount (Syn.shift E) (Syn.shift M))
  let A := groupEvaluations (Syn.shift E) w (Syn.shift M)
  let v := vector (Syn.shift D) (byGroup g A (Syn.shift d) (Syn.shift y)) (Syn.shift d)
  let r := retainedFillingCount (Syn.shift D) (Syn.shift d)
  let V := rightMap (Syn.shift J) v (Syn.shift m) r one
  Fm.all (canonical (var 0) ⟶ neg (evaluate (Syn.shift G) (var 0) ≐ qzero) ⟶
    same (rightMap (Syn.shift Q) V (Syn.shift m) (Syn.shift m) one) V (Syn.shift m) one)

ipra_subst fixesGroupPowers [Syn.subst_shift,Syn.shift_subst,subst_same,subst_rightMap,
  subst_retainedFillingCount,subst_vector,subst_byGroup,subst_groupEvaluations,subst_powerVector,
  subst_coordinateCount,subst_canonical,subst_evaluate,subst_qzero]

theorem fixesGroupPowers_at (fixed : Γ ⊢[PRAAx] fixesGroupPowers g G Q J D E d M y b m)
    (hz : Γ ⊢[PRAAx] canonical z) (good : Γ ⊢[PRAAx] neg (evaluate G z ≐ qzero)) :
    let A := groupEvaluations E (powerVector b z (coordinateCount E M)) M
    let V := rightMap J (vector D (byGroup g A d y) d) m (retainedFillingCount D d) one
    Γ ⊢[PRAAx] same (rightMap Q V m m one) V m one := by
  dsimp only
  ipra_elim fixed at z with [hz,good] using [fixesGroupPowers,subst_same,subst_rightMap,
    subst_retainedFillingCount,subst_vector,subst_byGroup,subst_groupEvaluations,subst_powerVector,
    subst_coordinateCount,subst_canonical,subst_evaluate,subst_qzero]

theorem group_radix_power (b z : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    let L := labelled g D E d M y
    let r := retainedFillingCount D d
    let W := succ (radixDegree L d b)
    let A := groupEvaluations E (powerVector b z (coordinateCount E M)) M
    Γ ⊢[PRAAx] same (rightMap (radixTable L d b) (powerColumn z W) r W one)
      (vector D (byGroup g A d y) d) r one := by
  have e := radix_power b z (labelled_valid g E M y hd) (labelled_bounds c h)
  ipra_rw [labelled_count g D E d M y] at e using [subst_same,subst_rightMap]
  exact chain e (labelled_group_values _ c h)

theorem group_radix_fixed (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (fixed : Γ ⊢[PRAAx] fixesGroupPowers g G Q J D E d M y b m)
    (hz : Γ ⊢[PRAAx] canonical z) (good : Γ ⊢[PRAAx] neg (evaluate G z ≐ qzero)) :
    let L := labelled g D E d M y
    let r := retainedFillingCount D d
    let W := succ (radixDegree L d b)
    let V := rightMap J (rightMap (radixTable L d b) (powerColumn z W) r W one) m r one
    Γ ⊢[PRAAx] same (rightMap Q V m m one) V m one :=
  replace_columns _ _ _ _ _ (pre J m (group_radix_power b z hd c h))
    (fixesGroupPowers_at fixed hz good)

theorem group_radix_table (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (len : Γ ⊢[PRAAx] length G ≐ succ H) (nz : Γ ⊢[PRAAx] nonzeroCoefficients G H)
    (fixed : Γ ⊢[PRAAx] fixesGroupPowers g G Q J D E d M y b m) :
    let L := labelled g D E d M y
    let W := succ (radixDegree L d b)
    let V := rightMap J (radixTable L d b) m (retainedFillingCount L d) W
    Γ ⊢[PRAAx] same (rightMap Q V m m W) V m W := by
  dsimp only
  ipra_rw [labelled_count g D E d M y] using [subst_same,subst_rightMap]
  refine fixesOffRoots_product len nz ?_
  ipra_enter [hz,good] with [hd,c,h,fixed] using [fixesOffRoots,subst_fixesGroupPowers,
    subst_fillingValid,subst_covers,subst_assignedDimensions,subst_labelled,subst_retainedFillingCount,
    subst_radixDegree,subst_radixTable,subst_same,subst_rightMap,subst_powerColumn,
    subst_canonical,subst_evaluate,subst_qzero]
  exact group_radix_fixed hd c h fixed hz good

theorem group_flag_table (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (size : Γ ⊢[PRAAx] lt (diagramDegree (labelled g D E d M y) d) b)
    (len : Γ ⊢[PRAAx] length G ≐ succ H) (nz : Γ ⊢[PRAAx] nonzeroCoefficients G H)
    (fixed : Γ ⊢[PRAAx] fixesGroupPowers g G Q J D E d M y b m) :
    let L := labelled g D E d M y
    let W := succ (flagDegree L d)
    let V := rightMap J (flagTable L d) m (retainedFillingCount L d) W
    Γ ⊢[PRAAx] same (rightMap Q V m m W) V m W :=
  radix_transfer (diagramRadix (labelled g D E d M y) d) (labelled_valid g E M y hd)
    (labelled_bounds c h) size (group_radix_table hd c h len nz fixed)

theorem group_flag_projection (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (size : Γ ⊢[PRAAx] lt (diagramDegree (labelled g D E d M y) d) b)
    (len : Γ ⊢[PRAAx] length G ≐ succ H) (nz : Γ ⊢[PRAAx] nonzeroCoefficients G H)
    (fixed : Γ ⊢[PRAAx] fixesGroupPowers g G Q J D E d M y b m) :
    let r := retainedFillingCount D d
    let P := flagProjection (labelled g D E d M y) d
    let V := rightMap J P m r r
    Γ ⊢[PRAAx] same (rightMap Q V m m r) V m r := by
  dsimp only
  ipra_rw [← labelled_count g D E d M y] using [subst_same,subst_rightMap]
  exact GaussianProjectionCommute.image (group_flag_table hd c h size len nz fixed)

#print axioms subst_fixesGroupPowers
#print axioms fixesGroupPowers_at
#print axioms group_radix_power
#print axioms group_radix_fixed
#print axioms group_radix_table
#print axioms group_flag_table
#print axioms group_flag_projection

end LeanProofs.IPRA.Analysis.GaussianFillingAction
