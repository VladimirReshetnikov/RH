import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalAbel
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticVariation

/-!
# Abel summation for the literal complex quartic evaluator

The difference of two finite evaluations is the sum of the weighted phase
drops against the actual partial sums of the character, with one boundary
term at the right edge.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticAbel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (ofGaussian qzero qadd qmul qmul_canonical)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qzero_add)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open ComplexQuarticVariation (weightedPhase)
open ComplexQuarticEvaluator (classCode finiteValue)

variable {k : Nat} {Γ : List (Fm PTm k)}

abbrev productBody (c g : PTm 2) : PTm 2 := GaussianRationalAbel.productBody c g

abbrev dropBody (c g : PTm 2) : PTm 2 := GaussianRationalAbel.dropBody c g

@[simp] theorem drop_at (c g : PTm 2) (i x : PTm k) : inst2 (dropBody c g) i x =
    qmul (sum c (succ i) x) (qsub (inst2 g i x) (inst2 g (succ i) x)) :=
  GaussianRationalAbel.drop_at c g i x

/-- Finite summation by parts of the actual Gaussian rational folds. -/
theorem finite_abel_eq (c g : PTm 2) (x N : PTm k) : Γ ⊢[PRAAx]
    sum (productBody c g) N x ≐
      qadd (qmul (sum c N x) (inst2 g N x)) (sum (dropBody c g) N x) :=
  GaussianRationalAbel.finite_abel_eq c g x N

/-- The exact character term read from the original evaluator data. -/
def classBody : PTm 2 := ofGaussian (classCode (sndT (fstT (fstT (var 1)))) (succ (var 0))) one

/-- The weighted phase term, using the evaluator's original parameter layout. -/
def phaseBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  weightedPhase (fstT (fstT x)) (fstT (fstT y)) (fstT (sndT x)) (sndT (sndT x))
    (fstT (sndT y)) (sndT (sndT y)) (sndT (fstT y)) (succ (var 0))

private theorem factor_body_at (i x : PTm k) : Γ ⊢[PRAAx]
    inst2 ComplexQuarticEvaluator.body i x ≐ qmul (inst2 classBody i x) (inst2 phaseBody i x) := by
  simp only [inst2, ComplexQuarticEvaluator.body, classBody, phaseBody, ComplexQuarticEvaluator.subst_summand,
    ComplexQuarticEvaluator.subst_classCode, ComplexQuarticVariation.subst_weightedPhase, GaussianRationalHorner.subst_ofGaussian,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, one]
  exact ComplexQuarticVariation.summand_factor _ _ _ _ _ _ _ _ _

private theorem offset_at (f : PTm 2) (i start x : PTm k) : Γ ⊢[PRAAx]
    inst2 (offB f) i (pairT start x) ≐ inst2 f (start+i) x := by
  rw [inst2_offB]
  exact congrInst2 f (congrAdd (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)

/-- The character prefix at an arbitrary offset in the evaluator. -/
def characterWindow (L y : PTm k) : PTm k := sum (offB classBody) L y

/-- The sum of the actual phase drops weighted by the corresponding character prefixes. -/
def variationWindow (L y : PTm k) : PTm k := sum (dropBody (offB classBody) (offB phaseBody)) L y

/-- The finite difference of two actual complex evaluator prefixes satisfies Abel's identity. -/
theorem window_abel (start L K p m a b tpos tneg den : PTm k) :
    let x := ComplexQuarticEvaluator.data K p m a b tpos tneg den
    let y := pairT start x
    Γ ⊢[PRAAx] qsub (finiteValue (start+L) K p m a b tpos tneg den) (finiteValue start K p m a b tpos tneg den) ≐
      qadd (qmul (characterWindow L y) (inst2 (offB phaseBody) L y)) (variationWindow L y) := by
  dsimp only
  let x := ComplexQuarticEvaluator.data K p m a b tpos tneg den
  let y := pairT start x
  have spl := GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) ComplexQuarticEvaluator.body start L x
  have lift : Γ ⊢[PRAAx] sum (offB ComplexQuarticEvaluator.body) L y ≐
      sum (productBody (offB classBody) (offB phaseBody)) L y := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simp only [Syn.shift, y, x, subst_pairT, ComplexQuarticEvaluator.subst_data]
    rw [GaussianRationalAbel.product_at]
    exact ((offset_at _ _ _ _).eqTrans (factor_body_at _ _)).eqTrans
      (qmul_congr (offset_at _ _ _ _).eqSymm (offset_at _ _ _ _).eqSymm)
  exact ((GaussianRationalSyntheticDivision.qsub_congr spl (.eqRefl _)).eqTrans
    (GaussianRationalSyntheticDivision.qadd_sub_cancel _ _ (sum_canonical _ _ _))).eqTrans
    (lift.eqTrans (finite_abel_eq _ _ y L))

/-- A complete character window with exact zero mean has no boundary contribution. -/
theorem window_abel_zero_boundary (start L K p m a b tpos tneg den : PTm k)
    (h : Γ ⊢[PRAAx] characterWindow L (pairT start (ComplexQuarticEvaluator.data K p m a b tpos tneg den)) ≐ qzero) :
    Γ ⊢[PRAAx] qsub (finiteValue (start+L) K p m a b tpos tneg den) (finiteValue start K p m a b tpos tneg den) ≐
      variationWindow L (pairT start (ComplexQuarticEvaluator.data K p m a b tpos tneg den)) :=
  (window_abel _ _ _ _ _ _ _ _ _ _).eqTrans
    ((qadd_congr ((qmul_congr h (.eqRefl _)).eqTrans (qmul_zero_left _)) (.eqRefl _)).eqTrans
      (qzero_add _ (sum_canonical _ _ _)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticAbel
