import IPRADerivations.Analysis.Exponential.Polynomials.GaussianRationalPolynomialExponential
import IPRADerivations.Analysis.Polynomials.Products.GaussianRationalPolynomialProduct
import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianLocalPolynomialFold
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics

/-! # A finite sum of polynomials times truncated exponentials

Each row stores two coefficient lists for polynomials C and D. The sum
of C(z) times the order K exponential series at D(z) has a single
coefficient list of degree at most m + K*r, independent of the row count. -/

set_option autoImplicit false
set_option maxHeartbeats 1870000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianExponentialPolynomialSum

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLocalPolynomialFold
  (fold fold_length fold_evaluation sumValues value_row_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalPolynomialExponential (polynomial polynomial_length polynomial_evaluation scalarSum)
open GaussianRationalPolynomialProduct (product product_length product_evaluation)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTranslation (evaluate_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowShape (m r u : PTm n) :=
  (length (fstT u) ≐ succ m) ⋏ (length (sndT u) ≐ succ r)

def shape (f : PTm 2) (m r N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rowShape (Syn.shift m) (Syn.shift r) (inst2 f (var 0) (Syn.shift x)))

ipra_subst rowShape [subst_length,subst_fstT,subst_sndT,PTm.subst_succ]
ipra_subst shape [Syn.shift_subst,Syn.subst_shift,subst_rowShape,subst_inst2]

theorem shape_at (f : PTm 2) (m r N x i : PTm n)
    (h : Γ ⊢[PRAAx] shape f m r N x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rowShape m r (inst2 f i x) := by
  ipra_elim h at i with [hi] using [shape,subst_rowShape,subst_inst2]

def rowPolynomial (m r K u : PTm n) :=
  product (fstT u) (polynomial (sndT u) r K) m (K*r)

def rowValue (K u z : PTm n) :=
  qmul (evaluate (fstT u) z) (scalarSum (evaluate (sndT u) z) K)

ipra_subst rowPolynomial
ipra_subst rowValue

theorem row_length (m r K u : PTm n) :
    Γ ⊢[PRAAx] length (rowPolynomial m r K u) ≐ succ (m+K*r) :=
  product_length _ _ _ _

theorem row_evaluation (m r K u z : PTm n) (h : Γ ⊢[PRAAx] rowShape m r u) :
    Γ ⊢[PRAAx] evaluate (rowPolynomial m r K u) z ≐ rowValue K u z :=
  (product_evaluation _ _ m (K*r) z h.andE₁ (polynomial_length (sndT u) r K)).eqTrans
    (qmul_congr (.eqRefl _) (polynomial_evaluation (sndT u) r K z h.andE₂))

private def rowBody (f : PTm 2) : PTm 2 :=
  let p := fstT (var 1)
  let q := sndT (var 1)
  rowPolynomial (fstT p) (sndT p) (fstT q) (inst2 f (var 0) (sndT q))

def rows (f : PTm 2) (m r K N x : PTm n) :=
  sequence (rowBody f) N (pairT (pairT m r) (pairT K x))

def table (f : PTm 2) (m r K N x : PTm n) :=
  fold (rows f m r K N x) (succ (m+K*r)) N

def valueBody (f : PTm 2) : PTm 2 :=
  rowValue (fstT (fstT (var 1))) (inst2 f (var 0) (sndT (fstT (var 1)))) (sndT (var 1))

def valueData (K x z : PTm n) := pairT (pairT K x) z

def values (f : PTm 2) (K N x z : PTm n) :=
  sum (valueBody f) N (valueData K x z)

ipra_subst rows
ipra_subst table
ipra_subst valueData
ipra_subst values

theorem row_at (f : PTm 2) (m r K N x i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (rows f m r K N x) i ≐ rowPolynomial m r K (inst2 f i x) := by
  refine (sequence_decode (rowBody f) hi).eqTrans ?_
  ipra_eval! [rowBody,subst_rowPolynomial,subst_inst2]

theorem body_at (f : PTm 2) (K x z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (valueBody f) i (valueData K x z) ≐ rowValue K (inst2 f i x) z := by
  ipra_eval! [valueBody,valueData,subst_rowValue,subst_inst2]

theorem table_length (f : PTm 2) (m r K N x : PTm n) :
    Γ ⊢[PRAAx] length (table f m r K N x) ≐ succ (m+K*r) :=
  fold_length _ _ _

theorem table_evaluation (f : PTm 2) (m r K N x z : PTm n)
    (h : Γ ⊢[PRAAx] shape f m r N x) :
    Γ ⊢[PRAAx] evaluate (table f m r K N x) z ≐ values f K N x z := by
  refine (fold_evaluation (rows f m r K N x) (succ (m+K*r)) N z (by
    ipra_enter [hi] using [Syn.shift,PTm.subst_succ,PTm.subst_add,PTm.subst_mul,subst_rows]
    exact (congrFst (row_at f _ _ _ _ _ (var 0) hi)).eqTrans (row_length _ _ _ _))).eqTrans ?_
  ipra_qsum_congr [hi] with [h] using [sumValues,values,Syn.shift,subst_shape,subst_rows,subst_valueData]
  ipra_scope i sh Δ
  have hs := shape_at f (sh m) (sh r) (sh N) (sh x) i h hi
  exact (value_row_at _ (sh z) i).eqTrans
    ((evaluate_congr (row_at f (sh m) (sh r) (sh K) (sh N) (sh x) i hi) (.eqRefl _)).eqTrans
      ((row_evaluation (sh m) (sh r) (sh K) _ (sh z) hs).eqTrans
        (body_at f (sh K) (sh x) (sh z) i).eqSymm))

#print axioms shape_at
#print axioms row_length
#print axioms row_evaluation
#print axioms row_at
#print axioms body_at
#print axioms table_length
#print axioms table_evaluation

end LeanProofs.IPRA.Analysis.GaussianExponentialPolynomialSum
