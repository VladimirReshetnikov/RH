import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRadicalIntertwiner
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBorderValuation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelImageColumns
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerColumns

/-! # The ideal test for local maximality from a radical generator

If multiplication by X maps a full ideal I into pI, then X/p
preserves I. Apply the integrality criterion in a basis of I
and read the column of X by evaluating at the order unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBorderScale (border)
open RationalCosetCode (latticeMem factor_of_columns)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_mul integer_regular integral_of_integer)
open RationalMatrixAlgebra (matEq_symm)
open RationalMatrixValuation (radicalAt nilpotentAt scaled_intertwiner border_iff_bound
  of_equal integral_right)
open RationalPositiveDefiniteInverse (ratInv_mul_right)
open RationalStarAlgebraTraceForm (inRegAlg inRegAlg_regRep algCoords_regRep)

theorem radical_maximal_at {n : ℕ} {Γ : List (Fm PTm n)} {E a d b p T e A X : PTm n}
    (ord : Γ ⊢[PRAAx] orderData E a d b) (hp : Γ ⊢[PRAAx] prime p)
    (r : Γ ⊢[PRAAx] radicalAt p E a T d) (t : Γ ⊢[PRAAx] inRegAlg E a d T)
    (nil : Γ ⊢[PRAAx] nilpotentAt p T d e)
    (ide : Γ ⊢[PRAAx] fullIdeal E A d) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (h : Γ ⊢[PRAAx] stabilizes E A d X p) :
    Γ ⊢[PRAAx] latticeMem (border p d) d X := by
  have ia := ide.andE₁
  have nz := ide.andE₂.andE₁
  have pos := le_trans Common.one_le_two hp.andE₁
  have f := factor_of_columns (integer_scale p ia) (scale_positive ia nz pos)
    (integer_mul (integer_regular ord.andE₂.andE₁ ix) ia) h
  have alg := ord.andE₁.andE₁
  have op := scaled_intertwiner hp alg r t nil (inRegAlg_regRep E a d X alg.andE₁)
    (integral_of_integer hp ia) (integral_of_integer hp f.andE₁) f.andE₂ (ratInv_mul_right A d nz)
  have u := integral_of_integer hp ord.andE₂.andE₂.andE₁
  exact (border_iff_bound hp ord.andE₂.andE₂.andE₂.andE₂ ix).iffMpr
    (of_equal hp (matEq_symm (algCoords_regRep E a d X alg.andE₁)) (integral_right hp op u))

theorem MaximalAt.of_radical {M : PRAModel} {x : M.V} {E a d b p T e : PTm 1}
    (ord : orderData E a d b ∈ theory M x) (hp : prime p ∈ theory M x)
    (r : radicalAt p E a T d ∈ theory M x) (t : inRegAlg E a d T ∈ theory M x)
    (nil : nilpotentAt p T d e ∈ theory M x) :
    MaximalAt M x E d p := by
  intro A X ide ix h
  exact ipra_fact [ord,hp,r,t,nil,ide,ix,h] => radical_maximal_at ord hp r t nil ide ix h

#print axioms radical_maximal_at
#print axioms MaximalAt.of_radical

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
