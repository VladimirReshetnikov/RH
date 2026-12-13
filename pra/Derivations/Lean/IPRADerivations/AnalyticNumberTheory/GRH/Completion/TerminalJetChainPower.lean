import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainFinite
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants

/-! Exact rational powers for row charges. The equalities are on codes
even if a matrix entry is not itself a canonical rational. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalFiniteSum (sum subst_sum)
open RationalFiniteFubini (row column subst_row subst_column)
open RationalScalarPowerGaussianEmbedding (power power_zero power_succ power_canonical subst_power)
open RationalSumConstants (multiply_one_right)
open RationalGaussianEmbedding (scalarOne)
open RationalNormalForm (normalize_well_formed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem shuffle (x y z w : PTm n) :
    Γ ⊢[PRAAx] multiply (multiply x y) (multiply z w) ≐
      multiply (multiply x z) (multiply y w) := by
  refine (multiply_associative _ _ _).eqTrans (Prf.eqTrans ?_ (multiply_associative _ _ _).eqSymm)
  refine multiply_congr (.eqRefl _) ?_
  exact (multiply_associative _ _ _).eqSymm.eqTrans
    ((multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans (multiply_associative _ _ _))

theorem one_squared : Γ ⊢[PRAAx] multiply (scalarOne : PTm n) scalarOne ≐ scalarOne :=
  multiply_one_right _ (normalize_well_formed _ _ (le_refl one))

theorem joined (x i j : PTm n) :
    Γ ⊢[PRAAx] power x (i+j) ≐ multiply (power x i) (power x j) := by
  ipra_induct_upto j using [subst_power,subst_multiply]
  · ipra_rw [add_zero,power_zero x] using [subst_power,subst_multiply]
    exact (multiply_one_right _ (power_canonical _ _)).eqSymm
  · ipra_step [ih,_hi] using [subst_power,subst_multiply]
    ipra_rw [add_succ,power_succ,power_succ,ih] using [subst_power,subst_multiply]
    exact multiply_associative _ _ _

theorem iterated (x i j : PTm n) :
    Γ ⊢[PRAAx] power (power x i) j ≐ power x (i*j) := by
  ipra_induct_upto j using [subst_power]
  · ipra_rw [mul_zero,power_zero,power_zero] using [subst_power]
  · ipra_step [ih,_hi] using [subst_power]
    ipra_rw [mul_succ,power_succ,ih] using [subst_power,subst_multiply]
    exact (joined _ _ _).eqSymm

theorem distributed (x y k : PTm n) :
    Γ ⊢[PRAAx] power (multiply x y) k ≐ multiply (power x k) (power y k) := by
  ipra_induct_upto k using [subst_power,subst_multiply]
  · ipra_rw [power_zero,power_zero,power_zero] using [subst_power,subst_multiply]
    exact one_squared.eqSymm
  · ipra_step [ih,_hi] using [subst_power,subst_multiply]
    ipra_rw [power_succ,power_succ,power_succ,ih] using [subst_power,subst_multiply]
    exact shuffle _ _ _ _

theorem divided_scale (x c i j : PTm n) :
    Γ ⊢[PRAAx] dividedPower (multiply (power c i) x) j ≐
      multiply (power c (i*j)) (dividedPower x j) :=
  (multiply_congr ((distributed _ _ _).eqTrans
    (multiply_congr (iterated _ _ _) (.eqRefl _))) (.eqRefl _)).eqTrans (multiply_associative _ _ _)

#print axioms shuffle
#print axioms joined
#print axioms iterated
#print axioms distributed
#print axioms divided_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
