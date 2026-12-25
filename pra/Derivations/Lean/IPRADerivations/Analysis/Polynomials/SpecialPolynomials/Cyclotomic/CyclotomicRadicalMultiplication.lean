import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStructureTable
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.ObservedRadicalTable
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totatives

/-! # Multiplication matrices for a radical over a cyclotomic quotient

In the basis Y^u X^b, a product of two basis vectors crosses the
degree of Y at most once. The two cases are selected by comparing
the sum of the block indices with that degree. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.Algebra.CubeRootTwo (sg)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open RationalArithmetic (select select_zero select_one subst_select)
open RationalMatrixAlgebra (matEq matEq_trans subst_matEq)
open RationalStarAlgebraTraceForm (algMul stdCol)
open RationalStructureTable (table algMul_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N P A d i k : PTm n}

def output (N P A d i k : PTm n) :=
  let h := phi P
  let t := quo i h + quo k h
  let b := rem i h
  let c := rem k h
  select (sg (monus N t))
    (intoBlock N P d (monus t N) (wrapped P A b c))
    (intoBlock N P d t (reduced P b c))

ipra_subst output [subst_select,subst_intoBlock,subst_reduced,subst_wrapped,phi,quo,rem,PTm.subst_monus,sg,subst_ap1]

private def body : PTm 3 :=
  let x : PTm 3 := var 2
  output (fstT (fstT x)) (sndT (fstT x)) (fstT (sndT x)) (sndT (sndT x)) (var 0) (var 1)

def multiplication (N P A d : PTm n) :=
  table body d (pairT (pairT N P) (pairT A d))

ipra_subst multiplication [RationalStructureTable.subst_table]

private theorem body_at (N P A d i k : PTm n) :
    Γ ⊢[PRAAx] inst3 body i k (pairT (pairT N P) (pairT A d)) ≐ output N P A d i k := by
  ipra_eval [body,subst_output]

theorem basis_multiplication (N P A : PTm n)
    (hi : Γ ⊢[PRAAx] lt i d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] matEq (algMul (multiplication N P A d) d (stdCol d i) (stdCol d k))
      (output N P A d i k) d one := by
  have h := algMul_stdCol body (pairT (pairT N P) (pairT A d)) hi hk
  ipra_rw [body_at N P A d i k] at h using [subst_matEq]
  exact h

theorem multiplication_entry (N P A : PTm n)
    (hi : Γ ⊢[PRAAx] lt i d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] tableEntry N P A (multiplication N P A d) d i k := by
  have h := basis_multiplication N P A hi hk
  dsimp only [output] at h
  refine .andI (.impI ?_) (.impI ?_)
  · exact matEq_trans h.wk
      (RationalLiftChainExchange.matEq_of_eq (select_one _ _ _ (sg_lt Prf.hyp0)))
  · exact matEq_trans h.wk
      (RationalLiftChainExchange.matEq_of_eq (select_zero _ _ _ (sg_le Prf.hyp0)))

#print axioms subst_output
#print axioms subst_multiplication
#print axioms basis_multiplication
#print axioms multiplication_entry

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
