import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicIntegral
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixIntegralityTactic
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalResidueTrace

/-! # Integral images of translated columns

If G and Gv are integral, then G(v+Z) is integral for any integral Z.
In particular this holds for the shift placing v in the unit cube. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralBlocks

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockMatrices (subMat)
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalKernelTail (integer_submatrix)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_right)
open RationalNegacyclic (integer_standard)
open RationalResidueColumn (integralShift)
open RationalStarAlgebraTraceForm (stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integer_gram_add {G v Z m : PTm n} (g : Γ ⊢[PRAAx] integerRect G m m)
    (a : Γ ⊢[PRAAx] integerRect (matMul G v m m one) m one)
    (z : Γ ⊢[PRAAx] integerRect Z m one) :
    Γ ⊢[PRAAx] integerRect (matMul G (matAdd v Z m one) m m one) m one := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] with [g,a,z] using
    [rectTests,subst_prime,subst_integralRect,subst_integerRect,subst_matMul,subst_matAdd]
  ipra_mat_integral [integral_of_integer hp g,integral_of_integer hp a,integral_of_integer hp z]
    using matMul_add_right _ _ _ _ _ _

theorem integer_integralShift (v m : PTm n) :
    Γ ⊢[PRAAx] integerRect (integralShift v m) m one :=
  (RationalResidueColumn.round (RationalMatrixDenominator.integer v m one)
    (RationalMatrixDenominator.positive v m one) (le_refl _)).andE₂.andE₁

theorem integer_gram_translate (G v m : PTm n) (g : Γ ⊢[PRAAx] integerRect G m m)
    (a : Γ ⊢[PRAAx] integerRect (matMul G v m m one) m one) :
    let Z := integralShift v m
    Γ ⊢[PRAAx] integerRect (matMul G (matAdd v Z m one) m m one) m one :=
  integer_gram_add g a (integer_integralShift v m)

theorem integer_gram_unit (G m k : PTm n) (g : Γ ⊢[PRAAx] integerRect G m m)
    (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] integerRect (matMul G (stdCol m k) m m one) m one :=
  integer_mul g (integer_standard hk)

theorem integer_column_block (v U h i : PTm n) (hv : Γ ⊢[PRAAx] integerRect v (U*h) one)
    (hi : Γ ⊢[PRAAx] lt i U) :
    Γ ⊢[PRAAx] integerRect (subMat v (i*h) zero h one) h one :=
  integer_submatrix (le_congr (succ_mul i h) (.eqRefl _) (mul_le_mul_right h hi))
    (le_congr (zero_add one).eqSymm (.eqRefl _) (le_refl one)) hv

#print axioms integer_gram_add
#print axioms integer_integralShift
#print axioms integer_gram_translate
#print axioms integer_gram_unit
#print axioms integer_column_block

end LeanProofs.IPRA.Analysis.RationalIntegralBlocks
