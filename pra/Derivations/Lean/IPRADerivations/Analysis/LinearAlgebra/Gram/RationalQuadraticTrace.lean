import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticStar

/-! # The quadratic trace metric in the integral power basis -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalQuadratic

open_ipra

open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (add multiply negative subst_negative)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalMatrixAlgebra
open RationalTwoByTwo


open GaussianPolynomialDeterminantTerms (cell)
open RationalAlgebra (add_congr)
open RationalFiniteSum (term)
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matTrace_id diagSumBody
  inst2_diagSumBody)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_at regRep colOfMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j A B : PTm n}

def metric (c : PTm n) := square (natCode two) scalarOne scalarOne (natCode (two*c))

ipra_subst metric [subst_square,subst_natCode,subst_scalarOne]

theorem trace_square (a b c d : PTm n) :
    Γ ⊢[PRAAx] matTrace (square a b c d) two ≐ add a d := by
  refine (sum_two diagSumBody _).eqTrans ?_
  simp only [term,inst2_diagSumBody]
  exact add_congr (at00 _ _ _ _) (at11 _ _ _ _)

theorem gram_at (c : PTm n) (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two)
    (a : Γ ⊢[PRAAx] matEq (regRep (basis c) two (colOfMat conjugation i two)) A two two)
    (b : Γ ⊢[PRAAx] LeanProofs.IPRA.Foundations.MasterCertificate.entry (basis c) j ≐ B) :
    Γ ⊢[PRAAx] cell (basisTraceGram (basis c) conjugation two) i j ≐ matTrace (matMul A B two two two) two :=
  (basisTraceGram_at _ _ _ _ _ hi hj).eqTrans (matTrace_congr_matEq
    (matEq_trans (matMul_congr_left _ _ _ _ a) (matMul_congr_right _ _ _ _ (matEq_of_eq b))))

theorem gram00 (c : PTm n) :
    Γ ⊢[PRAAx] cell (basisTraceGram (basis c) conjugation two) zero zero ≐ natCode two :=
  (gram_at c low low (regular_zero c) (basis_zero c)).eqTrans
    ((matTrace_congr_matEq (matMul_id_left _ _ _)).eqTrans (matTrace_id _))

theorem gram01 (c : PTm n) :
    Γ ⊢[PRAAx] cell (basisTraceGram (basis c) conjugation two) zero one ≐ scalarOne := by
  refine (gram_at c low high (regular_zero c) (basis_one c)).eqTrans
    ((matTrace_congr_matEq (matMul_id_left _ _ _)).eqTrans ((trace_square _ _ _ _).eqTrans ?_))
  ipra_natcode

theorem gram10 (c : PTm n) :
    Γ ⊢[PRAAx] cell (basisTraceGram (basis c) conjugation two) one zero ≐ scalarOne := by
  refine (gram_at c high low (regular_one c) (basis_zero c)).eqTrans
    ((matTrace_congr_matEq (matMul_id_right _ _ _)).eqTrans ((trace_square _ _ _ _).eqTrans ?_))
  ipra_natcode

theorem gram11 (c : PTm n) :
    Γ ⊢[PRAAx] cell (basisTraceGram (basis c) conjugation two) one one ≐ natCode (two*c) :=
  (gram_at c high high (regular_one c) (basis_one c)).eqTrans
    ((matTrace_congr_matEq (norm c)).eqTrans ((trace_square _ _ _ _).eqTrans (NaturalCodeTactic.double c)))

theorem trace_metric (c : PTm n) :
    Γ ⊢[PRAAx] matEq (basisTraceGram (basis c) conjugation two) (metric c) two two :=
  of_entries ((gram00 c).eqTrans (at00 _ _ _ _).eqSymm) ((gram01 c).eqTrans (at01 _ _ _ _).eqSymm)
    ((gram10 c).eqTrans (at10 _ _ _ _).eqSymm) ((gram11 c).eqTrans (at11 _ _ _ _).eqSymm)

#print axioms trace_square
#print axioms trace_metric

end LeanProofs.IPRA.Analysis.RationalQuadratic
