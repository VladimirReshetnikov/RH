import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramVariation
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicMatrixEvaluation

/-! # A common bound for a polynomial matrix and its input column

Compute the Horner bound for each list of rational coefficients on
the prescribed disk. Sum those bounds before sampling any points.
The extra unit keeps the bound positive for empty matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramVariation (entriesBounded rowBound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.Table (cell subst_cell)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalVariableHornerBudget (size subst_size)
open RationalConstantEvaluation (value evaluated subst_evaluated evaluated_at)
open RationalDeterminantRemainder (horner)
open RationalPolynomialGaussianEmbedding (coefficients subst_coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def listBody : PTm 2 :=
  let d := sndT (var 1)
  let C := coefficients (entry (fstT (var 1)) (var 0)) (fstT d)
  size C (sndT d) (length C)

def listBound (H k m R : PTm n) :=
  ap2 (sumF listBody) k (pairT H (pairT m R))

ipra_subst listBound [subst_ap2,subst_pairT]

theorem list_bound_at (H k m R z p : PTm n)
    (hp : Γ ⊢[PRAAx] lt p k) (hz : Γ ⊢[PRAAx] bounded z R one) :
    Γ ⊢[PRAAx] bounded (value (entry H p) m z) (listBound H k m R) one := by
  refine bounded_radius_mono_one ?_ (horner _ R z hz)
  refine le_congr ?_ (.eqRefl _) (sum_term_le listBody hp)
  ipra_eval! [listBody,subst_size,subst_length,subst_coefficients,subst_entry]

private def matrixBoundBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  listBound (entry (fstT a) (var 0)) (sndT a) (fstT b) (sndT b)

def matrixBound (A r k m R : PTm n) :=
  ap2 (sumF matrixBoundBody) r (pairT (pairT A k) (pairT m R))

ipra_subst matrixBound [subst_ap2,subst_pairT]

theorem matrix_bound_at (A r k m R z i p : PTm n)
    (hi : Γ ⊢[PRAAx] lt i r) (hp : Γ ⊢[PRAAx] lt p k)
    (hz : Γ ⊢[PRAAx] bounded z R one) :
    Γ ⊢[PRAAx] bounded (cell (matrixAt A r k m z) i p) (matrixBound A r k m R) one := by
  refine bound_congr (matrixAt_cell _ _ _ _ _ _ _ hi hp).eqSymm (.eqRefl _) (.eqRefl _) ?_
  refine bounded_radius_mono_one ?_ (list_bound_at (entry A i) k m R z p hp hz)
  refine le_congr ?_ (.eqRefl _) (sum_term_le matrixBoundBody hi)
  ipra_eval! [matrixBoundBody,subst_listBound,subst_entry]

def stepBound (A r k H m R : PTm n) := succ (matrixBound A r k m R + listBound H k m R)

ipra_subst stepBound [subst_matrixBound,subst_listBound]

theorem stepBound_positive (A r k H m R : PTm n) : Γ ⊢[PRAAx] le one (stepBound A r k H m R) :=
  Common.one_le_succ _

theorem matrix_bound (A r k H m R z : PTm n)
    (_hm : Γ ⊢[PRAAx] le one m) (hz : Γ ⊢[PRAAx] bounded z R one) :
    Γ ⊢[PRAAx] entriesBounded (matrixAt A r k m z) r k (stepBound A r k H m R) := by
  unfold entriesBounded rowBound stepBound
  ipra_enter [hi,hp] with [hz] using [subst_bounded,subst_cell,subst_matrixAt,subst_matrixBound,subst_listBound]
  exact bounded_radius_mono_one (le_trans (le_add_right _ _) (le_succ_self _))
    (matrix_bound_at _ _ _ _ _ _ _ _ hi hp hz)

theorem column_bound (A r k H m R z : PTm n)
    (_hm : Γ ⊢[PRAAx] le one m) (hz : Γ ⊢[PRAAx] bounded z R one) :
    Γ ⊢[PRAAx] entriesBounded (evaluated H k m z) k one (stepBound A r k H m R) := by
  unfold entriesBounded rowBound stepBound
  ipra_enter [hp,hj] with [hz] using [subst_bounded,subst_cell,subst_evaluated,subst_matrixBound,subst_listBound]
  ipra_rw [Order.eq_zero_of_lt_one hj,evaluated_at _ _ _ hp] using [subst_bounded,subst_cell]
  exact bounded_radius_mono_one (le_trans (le_add_left _ _) (le_succ_self _))
    (list_bound_at _ _ _ _ _ _ hp hz)

#print axioms subst_listBound
#print axioms list_bound_at
#print axioms subst_matrixBound
#print axioms matrix_bound_at
#print axioms subst_stepBound
#print axioms stepBound_positive
#print axioms matrix_bound
#print axioms column_bound

end LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms
