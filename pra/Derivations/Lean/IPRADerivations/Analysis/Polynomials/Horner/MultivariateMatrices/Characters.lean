import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicFamily
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPowerReduction
import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Monomial

/-!
# Characters defined by a commuting family of matrices

For a vector E, evaluate the monomial with exponents E and
identity coefficient at the tuple T. A prefix ending before k
commutes with Tₖ. Consequently powers distribute over the
ordered product and a common period is preserved.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalCyclicAction
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {m T E s t i N : PTm n}

def prefixValue (m T E s t : PTm n) := monomial m (identityMat m) E T s t
ipra_subst prefixValue [subst_monomial,subst_identityMat]

def character (m T E s : PTm n) := prefixValue m T E s s
ipra_subst character [subst_prefixValue]

theorem prefix_zero (m T E s : PTm n) :
    Γ ⊢[PRAAx] prefixValue m T E s zero ≐ identityMat m :=
  monomial_zero _ _ _ _ _

theorem prefix_succ (m T E : PTm n) (ht : Γ ⊢[PRAAx] lt t s) :
    Γ ⊢[PRAAx] prefixValue m T E s (succ t) ≐
      matMul (prefixValue m T E s t) (factor m E T t) m m m :=
  include_factor _ _ _ _ (Common.ne_of_lt ht)

theorem prefix_commutes (E : PTm n) (c : Γ ⊢[PRAAx] RationalCyclicAction.commuting T m s)
    (hi : Γ ⊢[PRAAx] lt i s) (h : Γ ⊢[PRAAx] le t i) :
    Γ ⊢[PRAAx] commutes (entry T i) (prefixValue m T E s t) m := by
  ipra_binduct_upto t using [subst_commutes,subst_entry,subst_prefixValue]
  · ipra_rw [prefix_zero] using [subst_commutes]
    exact commute_id _ _
  · ipra_step [ih,hk] with [c,hi,h] using [RationalCyclicAction.subst_commuting,subst_commutes,subst_entry,subst_prefixValue]
    have b := lt_of_lt_of_le hk h
    ipra_rw [prefix_succ _ _ _ (lt_of_lt_of_le b (le_of_lt hi))] using [subst_commutes]
    exact commute_mul ih (commute_power _ (centralizes_at (RationalCyclicAction.commuting_at c hi) b))

theorem factor_commutes_prefix (E F : PTm n) (c : Γ ⊢[PRAAx] RationalCyclicAction.commuting T m s)
    (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] commutes (factor m E T i) (prefixValue m T F s i) m :=
  flip (commute_power _ (flip (prefix_commutes F c hi (le_refl _))))

theorem prefix_power_zero (m T E s j : PTm n) :
    Γ ⊢[PRAAx] matEq (power (prefixValue m T E s zero) m j) (identityMat m) m m := by
  have e := (prefix_zero (Γ := Γ) m T E s).eqTrans (power_zero T m).eqSymm
  refine matEq_trans (power_of_matEq j (matEq_of_eq e)) (matEq_trans (power_mul _ _ _ _) ?_)
  ipra_rw [mul_zero,power_zero] using [subst_matEq,subst_power]
  exact matEq_refl _ _ _

theorem prefix_power_step (E j : PTm n) (c : Γ ⊢[PRAAx] RationalCyclicAction.commuting T m s)
    (ht : Γ ⊢[PRAAx] lt t s) :
    Γ ⊢[PRAAx] matEq (power (prefixValue m T E s (succ t)) m j)
      (matMul (power (prefixValue m T E s t) m j) (power (factor m E T t) m j) m m m) m m :=
  power_product _ (matEq_of_eq (prefix_succ _ _ _ ht)) (flip (factor_commutes_prefix E E c ht))

theorem prefix_period (E : PTm n) (c : Γ ⊢[PRAAx] RationalCyclicAction.commuting T m s)
    (a : Γ ⊢[PRAAx] periodic T m N s) (ht : Γ ⊢[PRAAx] le t s) :
    Γ ⊢[PRAAx] matEq (power (prefixValue m T E s t) m N) (identityMat m) m m := by
  ipra_binduct_upto t using [subst_matEq,subst_power,subst_prefixValue,subst_identityMat]
  · exact prefix_power_zero _ _ _ _ _
  · ipra_step [ih,hi] with [c,a,ht] using [RationalCyclicAction.subst_commuting,subst_periodic,subst_matEq,subst_power,
      subst_prefixValue,subst_identityMat]
    have b := lt_of_lt_of_le hi ht
    exact matEq_trans (prefix_power_step _ _ c b) (matEq_trans (matMul_congr_left _ _ _ _ ih)
      (matEq_trans (matMul_id_left _ _ _) (power_period _ (periodic_at a b))))

theorem character_period (E : PTm n) (c : Γ ⊢[PRAAx] RationalCyclicAction.commuting T m s)
    (a : Γ ⊢[PRAAx] periodic T m N s) :
    Γ ⊢[PRAAx] matEq (power (character m T E s) m N) (identityMat m) m m :=
  prefix_period E c a (le_refl _)

#print axioms prefix_zero
#print axioms prefix_succ
#print axioms prefix_commutes
#print axioms factor_commutes_prefix
#print axioms prefix_power_zero
#print axioms prefix_power_step
#print axioms prefix_period
#print axioms character_period

end LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate
