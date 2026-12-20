import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernelAdjoint
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernelModels
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra

/-! Apply the finite adjoint formula at a point of an arithmetic model.
The result is integral at a prime if every weighted column has integral value. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.RationalKernel

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_iff)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArithmetic (multiply)
open RationalFiniteFubini (row subst_row column columnFirst column_sum_at columnSumBody)
open RationalDeterminantPrimeIntegral (integral integralTerms integral_sum subst_integral)
open RationalMatrixAlgebra (integral_congr)

variable {M : PRAModel} {x : M.V}

theorem weighted_sum (W Y B : PTm 2) (A : PTm 3) (r m t : PTm 1)
    (data : ∀ i : PTm 1, lt i r ∈ theory M x →
      (inst2 Y i t ≐ row (second B A) i m t) ∈ theory M x) :
    (pairing W Y r t ≐ columnFirst (tensor W B A) r m t) ∈ theory M x := by
  have h : pulls B A Y r m t ∈ theory M x := by
    unfold pulls
    refine (bounded_iff M x _ ?_ r).mpr ?_
    · exact trivial
    simpa only [Fm.subst_eq, subst_inst2, subst_row, Syn.subst_inst_shift,
      Syn.subst_var, Syn.inst_zero] using data
  exact of_derivation (ipra_uses [h]) ((row_pair W B A Y r m t Prf.hyp0).eqTrans
    (RationalFiniteFubini.fubini _ _ _ _))

theorem integral_of_weighted_columns (W Q : PTm 2) (A : PTm 3) (p r m t : PTm 1)
    {z : PTm 1} (hp : prime p ∈ theory M x)
    (eq : (z ≐ columnFirst (tensor W Q A) r m t) ∈ theory M x)
    (terms : ∀ l : PTm 1, lt l m ∈ theory M x →
      integral p (multiply (inst2 Q l t) (column (first W A) l r t)) ∈ theory M x) :
    integral p z ∈ theory M x := by
  let K := tensor W Q A
  have h : integralTerms (columnSumBody K) p (pairT r t) m ∈ theory M x := by
    unfold integralTerms
    refine (bounded_iff M x _ ?_ m).mpr ?_
    · simp [integral, dvd, neg, Fm.QF]
    simp only [subst_integral, subst_inst2, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero]
    intro l hl
    exact of_derivation (ipra_uses [terms l hl]) (integral_congr (.eqRefl p)
      ((column_sum_at K l r t).eqTrans (column_value W Q A l r t)).eqSymm Prf.hyp0)
  exact of_derivation (ipra_uses [hp, h, eq]) (integral_congr (.eqRefl p) Prf.hyp2.eqSymm
    (integral_sum (columnSumBody K) p (pairT r t) m Prf.hyp0 Prf.hyp1))

#print axioms weighted_sum
#print axioms integral_of_weighted_columns

end LeanProofs.IPRA.Analysis.RationalKernel
