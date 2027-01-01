import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFullMinors
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingGroupPowerSpan

/-! # Testing the flag image on families with nonzero determinant product

Choose a radix large enough both for the original diagram and for one
full determinant per group. The identity family witnesses a nonzero
determinant polynomial, so cancellation on the power curve recovers
the entire image of the original flag projection. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.RangeMaximum (maxT le_maxT_l le_maxT_r)
open GaussianRationalHorner (qzero subst_qzero subst_canonical subst_evaluate)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadMassFibers (covers)
open SpreadMatrixTrace (same subst_same)
open TerminalDiagramRadix (diagramDegree)
open TerminalFillingPolynomialProduct (fillingPolynomial subst_fillingPolynomial filling_polynomial_length)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount fillingValid)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open TerminalNullFrame.MinorSubst (subst_powerVector)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g : PTm 2} {Q J D E d M y m X : PTm n}

def regularImage (g : PTm 2) (Q J D E d M y m : PTm n) :=
  let v := vector (Syn.shift D) (byGroup g (var 0) (Syn.shift d) (Syn.shift y)) (Syn.shift d)
  let r := retainedFillingCount (Syn.shift D) (Syn.shift d)
  let V := rightMap (Syn.shift J) v (Syn.shift m) r one
  Fm.all (neg (determinantProduct (Syn.shift E) (var 0) (Syn.shift M) ≐ qzero) ⟶
    same (rightMap (Syn.shift Q) V (Syn.shift m) (Syn.shift m) one) V (Syn.shift m) one)

ipra_subst regularImage [Syn.subst_shift,Syn.shift_subst,subst_determinantProduct,subst_qzero,
  subst_same,subst_rightMap,subst_vector,subst_byGroup,subst_retainedFillingCount]

theorem regularImage_at (fixed : Γ ⊢[PRAAx] regularImage g Q J D E d M y m)
    (nz : Γ ⊢[PRAAx] neg (determinantProduct E X M ≐ qzero)) :
    let V := rightMap J (vector D (byGroup g X d y) d) m (retainedFillingCount D d) one
    Γ ⊢[PRAAx] same (rightMap Q V m m one) V m one := by
  dsimp only
  ipra_elim fixed at X with [nz] using [regularImage,subst_determinantProduct,subst_qzero,
    subst_same,subst_rightMap,subst_vector,subst_byGroup,subst_retainedFillingCount]

theorem regular_powers (b : PTm n) (fixed : Γ ⊢[PRAAx] regularImage g Q J D E d M y m) :
    Γ ⊢[PRAAx] fixesGroupPowers g (fillingPolynomial (fullMinors E M) b M) Q J D E d M y b m := by
  ipra_enter [_hz,good] with [fixed] using [fixesGroupPowers,subst_regularImage,subst_same,
    subst_rightMap,subst_retainedFillingCount,subst_vector,subst_byGroup,subst_groupEvaluations,
    subst_powerVector,subst_coordinateCount,subst_canonical,subst_evaluate,subst_qzero,
    subst_fillingPolynomial,subst_fullMinors]
  ipra_scope z sh _ shifting [E,M,b]
  exact regularImage_at fixed (.impI (good.wk.impE ((fullMinors_power E' M' b' z).eqTrans Prf.hyp0)))

theorem regular_projection (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (fixed : Γ ⊢[PRAAx] regularImage g Q J D E d M y m) :
    let r := retainedFillingCount D d
    let P := flagProjection (labelled g D E d M y) d
    let V := rightMap J P m r r
    Γ ⊢[PRAAx] same (rightMap Q V m m r) V m r := by
  let t := diagramDegree (labelled g D E d M y) d
  let u := traceHeightSum (fullMinors E M) M M
  let b := succ (maxT t u)
  have size : Γ ⊢[PRAAx] lt t b := Order.lt_succ_of_le (le_maxT_l t u)
  have room : Γ ⊢[PRAAx] lt u b := Order.lt_succ_of_le (le_maxT_r t u)
  exact group_flag_projection hd c h size (filling_polynomial_length (fullMinors E M) b M)
    (fullMinors_nonzero room) (regular_powers b fixed)

#print axioms subst_regularImage
#print axioms regularImage_at
#print axioms regular_powers
#print axioms regular_projection

end LeanProofs.IPRA.Analysis.GaussianFillingAction
