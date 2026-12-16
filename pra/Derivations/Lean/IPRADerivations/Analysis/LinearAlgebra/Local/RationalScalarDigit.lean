import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeResidue
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowPrefix

/-! # Euclidean division of an integral one-by-one matrix

The digit is the least nonnegative residue of the signed entry.
Its quotient is integral even when the entry is negative. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Analysis.RationalScalarDigit

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (add_commutative add_congr multiply_congr)
open RationalArithmetic (add multiply)
open RationalBlockTriangular (matAdd matAdd_at)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalIntegerNormalization (integerCode subst_integerCode integerCode_congr)
open RationalIntegralBlocks (integerRect integer_at)
open RationalLocalInversion (scaleMat scaleMat_at)
open RationalMatrixAlgebra (matEq)
open RationalRowPrefix (signed_value)
open RationalSignedInteger (normalize_one code_mul code_add)
open RationalSingleBlock (single subst_single single_at single_integer one_by_one)
open RationalSupMetric (numeratorOf)
open private whole subst_whole read_whole from
  IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeResidue

variable {n : ℕ} {Γ : List (Fm PTm n)}

def digit (A d : PTm n) := RationalLatticeBox.digit d (cell A zero zero)
def quotient (A d : PTm n) := single (integerCode (whole d (cell A zero zero)))

ipra_subst digit [RationalLatticeBox.subst_digit,subst_cell]
ipra_subst quotient [subst_single,subst_integerCode,subst_whole,subst_cell]

theorem digit_lt (A : PTm n) {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] lt (digit A d) d :=
  RationalLatticeBox.digit_lt _ hd

theorem integer_quotient (A d : PTm n) : Γ ⊢[PRAAx] integerRect (quotient A d) one one :=
  single_integer _

private theorem expand (x : PTm n) {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] add (natCode (RationalLatticeBox.digit d x))
      (multiply (natCode d) (integerCode (whole d x))) ≐ integerCode (numeratorOf x) := by
  have mul := (multiply_congr (normalize_one (Γ := Γ) (ZT.ofNat d))
    (.eqRefl (integerCode (whole d x)))).eqTrans (code_mul _ _)
  refine (add_commutative _ _).eqTrans ((add_congr mul (normalize_one _)).eqTrans ?_)
  exact (code_add _ _).eqTrans (integerCode_congr (read_whole x hd)).eqSymm

theorem split {A d : PTm n} (ia : Γ ⊢[PRAAx] integerRect A one one)
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] lt (digit A d) d ⋏ integerRect (quotient A d) one one ⋏
      matEq A (matAdd (single (natCode (digit A d))) (scaleMat (natCode d) (quotient A d) one one)
        one one) one one := by
  have h : Γ ⊢[PRAAx] lt zero one := le_refl one
  refine .andI (digit_lt A hd) (.andI (integer_quotient A d) (one_by_one ?_))
  refine rationalEq_trans (signed_value (integer_at ia h h)) (rationalEq_of_eq ?_)
  refine (expand _ hd).eqSymm.eqTrans (Prf.eqSymm ?_)
  exact (matAdd_at _ _ _ _ _ _ h h).eqTrans (add_congr (single_at _)
    ((scaleMat_at _ _ _ _ _ _ h h).eqTrans (multiply_congr (.eqRefl _) (single_at _))))

#print axioms split

end LeanProofs.IPRA.Analysis.RationalScalarDigit
