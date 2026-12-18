import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalActionAverage
import IPRADerivations.Analysis.Polynomials.Horner.MatrixTables.Commutation
import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Slices

/-! # Multivariate matrix evaluation in a centralizer

If the coefficients and the point coordinates commute with W, so
does the value. No pairwise commutation assumptions are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate

open_ipra
open RationalCyclicAction (commutes subst_commutes commute_mul commute_power flip)
open RationalMatrixAlgebra
open RationalProjectedEnergy (preserves commute_matSum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m P X W K s C i t : PTm n}

def centralPolynomial (m P K W : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    commutes (coefficient (Syn.shift P) (var 0)) (Syn.shift W) (Syn.shift m))
ipra_subst centralPolynomial [subst_commutes,subst_coefficient,Syn.subst_shift,Syn.shift_subst]

theorem coefficient_commutes (c : Γ ⊢[PRAAx] centralPolynomial m P K W) (hi : Γ ⊢[PRAAx] lt i K) :
    Γ ⊢[PRAAx] commutes (coefficient P i) W m := by
  ipra_elim c at i with [hi] using [centralPolynomial,subst_commutes,subst_coefficient]

theorem monomial_commutes (E : PTm n) (c : Γ ⊢[PRAAx] commutes C W m)
    (a : Γ ⊢[PRAAx] central m s X W) (ht : Γ ⊢[PRAAx] le t s) :
    Γ ⊢[PRAAx] commutes (monomial m C E X s t) W m := by
  ipra_binduct_upto t using [subst_commutes,subst_monomial]
  · ipra_rw [monomial_zero] using [subst_commutes]
    exact c
  · ipra_step [ih,hi] with [a,ht] using [subst_central,subst_commutes,subst_monomial]
    have h := lt_of_lt_of_le hi ht
    ipra_rw [include_factor _ _ _ _ (Common.ne_of_lt h)] using [subst_commutes]
    exact flip (commute_mul (flip ih) (commute_power _ (flip (central_at a h))))

theorem value_commutes (c : Γ ⊢[PRAAx] centralPolynomial m P K W)
    (a : Γ ⊢[PRAAx] central m s X W) :
    Γ ⊢[PRAAx] commutes (value m P X s K) W m := by
  refine flip (commute_matSum ?_)
  unfold preserves
  ipra_enter [hi] with [c,a] using [subst_centralPolynomial,subst_central,subst_matEq,
    subst_matMul,subst_inst2,subst_data]
  ipra_rw [terms_at] using [subst_matEq,subst_matMul]
  exact flip (monomial_commutes _ (coefficient_commutes c hi) a (le_refl _))

#print axioms coefficient_commutes
#print axioms monomial_commutes
#print axioms value_commutes

end LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate
