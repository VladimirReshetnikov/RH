import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommutingBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwoByTwoProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrderPairing

/-! # Two-dimensional algebras from a single companion matrix -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalTwoByTwo

open_ipra

open LeanProofs.IPRA.Foundations.BackwardViability (bit_of_lt_two)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalCommutingBasis (algebra)
open RationalCyclicAction (commutes subst_commutes commute_id flip)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol subst_stdCol matMul_stdCol colOfMat subst_colOfMat
  colOfMat_at regRep subst_regRep isCommRatAlg isAlgRightUnit subst_algCoords isAlgComm)
open private lt_one_eq_zero from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

open RationalMetricGraph (powerBasis powerRow)
variable {n : ℕ} {Γ : List (Fm PTm n)} {A B i j : PTm n}

theorem columns (a : Γ ⊢[PRAAx] cell A zero i ≐ cell B zero j)
    (b : Γ ⊢[PRAAx] cell A one i ≐ cell B one j) :
    Γ ⊢[PRAAx] matEq (colOfMat A i two) (colOfMat B j two) two one := by
  unfold matEq matEqRow
  ipra_enter [hr,hz] with [a,b] using [subst_cell,subst_colOfMat,subst_rationalEq]
  ipra_rw [lt_one_eq_zero hz] using [subst_rationalEq,subst_cell]
  refine rationalEq_of_eq ((colOfMat_at _ _ _ _ hr).eqTrans (Prf.eqTrans ?_ (colOfMat_at _ _ _ _ hr).eqSymm))
  ipra_rcases bit_of_lt_two hr as l | r with [a,b]
  · ipra_rw [l] using [subst_cell]
    exact a
  · ipra_rw [r] using [subst_cell]
    exact b

def generators (A : PTm n) := pair (identityMat two) A

ipra_subst generators [subst_pair,subst_identityMat]

theorem central (e : Γ ⊢[PRAAx] commutes A B two) (hi : Γ ⊢[PRAAx] lt i two) :
    Γ ⊢[PRAAx] commutes (entry (generators A) i) B two := by
  unfold generators
  ipra_rcases bit_of_lt_two hi as l | r with [e]
  · ipra_rw [l,first _ A] using [subst_commutes,subst_entry]
    exact flip (commute_id _ _)
  · ipra_rw [r,second _ A] using [subst_commutes,subst_entry]
    exact e

theorem commute (A : PTm n) : Γ ⊢[PRAAx] isAlgComm (generators A) two := by
  unfold isAlgComm
  ipra_enter [hi,hj] using [subst_entry,subst_generators,subst_matEq,subst_matMul]
  exact central (flip (central (matEq_refl _ _ _) hj)) hi

theorem powers (col : Γ ⊢[PRAAx] matEq (colOfMat A zero two) (stdCol two one) two one) :
    Γ ⊢[PRAAx] powerBasis (generators A) two := by
  unfold powerBasis powerRow generators
  ipra_enter [hi,hj,bound] with [col] using [subst_matEq,subst_colOfMat,subst_stdCol,subst_entry,
    subst_pair,subst_identityMat]
  ipra_scope [r,t] sh Δ
  ipra_rcases bit_of_lt_two hi as l | b with [col,hj,bound]
  · ipra_rw [l,first _ (sh A),zero_add t] using [subst_matEq,subst_colOfMat,subst_entry,subst_stdCol]
    exact matEq_refl _ _ _
  · have l : (r ≐ one) :: Δ ⊢[PRAAx] lt t one := by
      ipra_rw [b] at bound
      exact Order.le_of_lt_succ (lt_congr ((add_comm one t).eqTrans (succ_eq_add_one t).eqSymm) (.eqRefl _) bound)
    have z := lt_one_eq_zero l
    ipra_rw [b,z,second _ (sh A),add_zero one] using [subst_matEq,subst_colOfMat,subst_entry,subst_stdCol]
    exact col

theorem companion_algebra (col : Γ ⊢[PRAAx] matEq (colOfMat A zero two) (stdCol two one) two one) :
    Γ ⊢[PRAAx] isCommRatAlg (generators A) (stdCol two zero) two := by
  refine algebra ?_ (commute A)
  unfold isAlgRightUnit generators
  ipra_enter [hi] with [col] using [subst_matEq,subst_algCoords,subst_entry,subst_pair,subst_identityMat,
    subst_colOfMat,subst_stdCol]
  ipra_scope i sh _
  ipra_rcases bit_of_lt_two hi as l | r with [col]
  · ipra_rw [l,first _ (sh A)] using [subst_matEq,subst_algCoords,subst_entry,subst_stdCol]
    exact matMul_id_left _ _ one
  · ipra_rw [r,second _ (sh A)] using [subst_matEq,subst_algCoords,subst_entry,subst_stdCol]
    exact matEq_trans (matMul_stdCol _ _ _ _ low) col

theorem regular {v : PTm n}
    (col : Γ ⊢[PRAAx] matEq (colOfMat A zero two) (stdCol two one) two one)
    (e : Γ ⊢[PRAAx] commutes A B two)
    (value : Γ ⊢[PRAAx] matEq (colOfMat B zero two) v two one) :
    Γ ⊢[PRAAx] matEq (regRep (generators A) two v) B two two := by
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hi] with [col,e,value] using [subst_matEq,subst_matMul,subst_regRep,subst_stdCol,
    subst_colOfMat,subst_commutes,subst_generators]
  have alg := companion_algebra col
  exact RationalCommutingBasis.regular_action alg.andE₁.andE₁ alg.andE₂ hi (central e hi)
    (matEq_trans (matMul_stdCol _ _ _ _ low) value)

#print axioms regular
#print axioms powers
#print axioms companion_algebra

end LeanProofs.IPRA.Analysis.RationalTwoByTwo
