import IPRADerivations.Analysis.Exponential.Polynomials.GaussianRationalPolynomialExponential
import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticCoefficientValues
import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianLocalPolynomialFold
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics

/-! Serialize a finite sum of weighted affine exponentials as a rational polynomial. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianAffineExponentialFold

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLocalPolynomialFold (fold lengthRows fold_length fold_evaluation sumValues value_row_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMonicReduction (singleton singleton_length singleton_evaluation)
open GaussianRationalPolynomialBuffers (added added_length added_evaluation appendZero append_length append_evaluation
  leftPad pad_length pad_evaluation)
open GaussianRationalPolynomialExponential (polynomial polynomial_length polynomial_evaluation scalarSum)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left qadd_recode_right)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def affine (a b : PTm n) : PTm n := added (appendZero (singleton b)) (leftPad (singleton a) one) two

theorem affine_length (a b : PTm n) : Γ ⊢[PRAAx] length (affine a b) ≐ succ one := added_length _ _ _

theorem affine_evaluation (a b z : PTm n) : Γ ⊢[PRAAx] evaluate (affine a b) z ≐ qadd (qmul b z) a :=
  (added_evaluation _ _ _ _
    ((append_length (singleton b)).eqTrans (congrSucc (singleton_length b)))
    ((pad_length (singleton a) one).eqTrans ((congrAdd (.eqRefl _) (singleton_length a)).eqTrans
      (show Γ ⊢[PRAAx] one+one ≐ two by ipra_ring)))).eqTrans
    ((qadd_congr
      ((append_evaluation (singleton b) z).eqTrans ((qmul_congr (singleton_evaluation b z) (.eqRefl z)).eqTrans (qmul_recode_left b z)))
      ((pad_evaluation (singleton a) one z).eqTrans (singleton_evaluation a z))).eqTrans (qadd_recode_right _ _))

/-- A row holds its weight, constant exponent, and linear exponent coefficient. -/
def rowPolynomial (K u : PTm n) : PTm n :=
  scaled (polynomial (affine (fstT (sndT u)) (sndT (sndT u))) one K) (fstT u)
def rowValue (K u z : PTm n) : PTm n :=
  qmul (fstT u) (scalarSum (qadd (qmul (sndT (sndT u)) z) (fstT (sndT u))) K)

ipra_subst affine
ipra_subst rowPolynomial
ipra_subst rowValue

theorem row_length (K u : PTm n) : Γ ⊢[PRAAx] length (rowPolynomial K u) ≐ succ K :=
  (scaled_length _ _).eqTrans ((polynomial_length _ _ _).eqTrans (congrSucc (Common.mul_one_right K)))

theorem row_evaluation (K u z : PTm n) : Γ ⊢[PRAAx] evaluate (rowPolynomial K u) z ≐ rowValue K u z :=
  (evaluation_linearity _ _ z).eqTrans (qmul_congr (.eqRefl _)
    ((polynomial_evaluation _ one K z (affine_length _ _)).eqTrans (by
      ipra_congr (scalarSum (var 0) (var 1) : PTm 2) with [affine_evaluation _ _ z, .eqRefl K])))

private def polynomialBody (t : PTm 2) : PTm 2 :=
  rowPolynomial (fstT (var 1)) (inst2 t (var 0) (sndT (var 1)))

def polynomialRows (t : PTm 2) (K N x : PTm n) : PTm n := sequence (polynomialBody t) N (pairT K x)
def polynomialFold (t : PTm 2) (K N x : PTm n) : PTm n := fold (polynomialRows t K N x) (succ K) N

def valueBody (t : PTm 2) : PTm 2 := rowValue (fstT (fstT (var 1)))
  (inst2 t (var 0) (sndT (fstT (var 1)))) (sndT (var 1))
def valueData (K x z : PTm n) : PTm n := pairT (pairT K x) z
def valueFold (t : PTm 2) (K N x z : PTm n) : PTm n := sum (valueBody t) N (valueData K x z)

ipra_subst polynomialRows
ipra_subst polynomialFold
ipra_subst valueData
ipra_subst valueFold

theorem row_at (t : PTm 2) (K N x i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (polynomialRows t K N x) i ≐ rowPolynomial K (inst2 t i x) := by
  refine (sequence_decode (polynomialBody t) hi).eqTrans ?_
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT K x] (polynomialBody t) ≐ _
  simp only [polynomialBody, subst_rowPolynomial, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (rowPolynomial (var 0) (inst2 t (var 1) (var 2)) : PTm 3)
    with [fst_pair K x, .eqRefl i, snd_pair K x]

theorem value_at (t : PTm 2) (K x z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (valueBody t) i (valueData K x z) ≐ rowValue K (inst2 t i x) z := by
  change Γ ⊢[PRAAx] Syn.subst ![i, valueData K x z] (valueBody t) ≐ _
  simp only [valueBody, valueData, subst_inst2, subst_rowValue, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have fields : Γ ⊢[PRAAx] fstT (pairT (pairT K x) z) ≐ pairT K x := fst_pair _ _
  ipra_congr (rowValue (var 0) (inst2 t (var 1) (var 2)) (var 3) : PTm 4)
    with [(congrFst fields).eqTrans (fst_pair K x), .eqRefl i,
      (congrSnd fields).eqTrans (snd_pair K x), snd_pair (pairT K x) z]

theorem polynomial_fold_length (t : PTm 2) (K N x : PTm n) :
    Γ ⊢[PRAAx] length (polynomialFold t K N x) ≐ succ K := fold_length _ _ _

/-- The actual stored finite polynomial and the literal exponential quadrature
have equal evaluations, including the empty quadrature. -/
theorem polynomial_fold_evaluation (t : PTm 2) (K N x z : PTm n) :
    Γ ⊢[PRAAx] evaluate (polynomialFold t K N x) z ≐ valueFold t K N x z := by
  refine (fold_evaluation (polynomialRows t K N x) (succ K) N z (by
    ipra_enter [hi] using [Syn.shift]
    exact (congrFst (row_at t _ _ _ (var 0) hi)).eqTrans (row_length _ _))).eqTrans ?_
  ipra_qsum_congr [hi] using [sumValues, valueFold, Syn.shift]
  ipra_scope i sh Δ
  exact (value_row_at _ (sh z) i).eqTrans
    ((GaussianRationalTranslation.evaluate_congr (row_at t (sh K) (sh N) (sh x) i hi) (.eqRefl _)).eqTrans
      ((row_evaluation _ _ (sh z)).eqTrans (value_at t (sh K) (sh x) (sh z) i).eqSymm))

#print axioms polynomial_fold_evaluation

end LeanProofs.IPRA.Analysis.GaussianAffineExponentialFold
