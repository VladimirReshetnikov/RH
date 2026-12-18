import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSumCode
import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Slices

/-! # Evaluation uses only the coordinates in the given range

A point may have arbitrary trailing entries or a different encoding.
Agreement of its first s entries suffices for identical value codes. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalCyclicAction (subst_power)
open RationalMatrixAlgebra
open RationalMatrixFamilies (agrees sum_code_eq)
open RationalTableExt (sameList subst_sameList)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y s t : PTm n}

theorem monomial_congr (m C E : PTm n) (a : Γ ⊢[PRAAx] sameList X Y s) (ht : Γ ⊢[PRAAx] le t s) :
    Γ ⊢[PRAAx] monomial m C E X s t ≐ monomial m C E Y s t := by
  ipra_binduct_upto t using [subst_monomial]
  · exact (monomial_zero _ _ _ _ _).eqTrans (monomial_zero _ _ _ _ _).eqSymm
  · ipra_step [ih,hi] with [a,ht] using [subst_monomial,subst_sameList]
    ipra_scope i sh _
    have b := lt_of_lt_of_le hi ht
    have ne := Common.ne_of_lt b
    ipra_specialize a at i as e with [b] using [sameList,subst_entry]
    refine (include_factor _ _ _ _ ne).eqTrans (Prf.eqTrans ?_ (include_factor _ _ _ _ ne).eqSymm)
    unfold factor
    ipra_rw [ih,e] using [subst_matMul,subst_power]

theorem value_congr (m P K : PTm n) (a : Γ ⊢[PRAAx] sameList X Y s) :
    Γ ⊢[PRAAx] value m P X s K ≐ value m P Y s K := by
  apply sum_code_eq
  unfold agrees
  ipra_enter [hi] with [a] using [subst_sameList,subst_matEq,subst_inst2,subst_data]
  ipra_rw [terms_at,terms_at] using [subst_matEq]
  exact matEq_of_eq (monomial_congr _ _ _ a (le_refl _))

#print axioms monomial_congr
#print axioms value_congr

end LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate
