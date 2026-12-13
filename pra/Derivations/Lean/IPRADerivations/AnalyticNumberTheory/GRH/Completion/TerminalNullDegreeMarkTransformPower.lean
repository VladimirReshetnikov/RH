import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkTransformUnit

/-! Compute every weighted coefficient below the cutoff by raising the
transformed base to the actual runtime exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 625000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open RationalPolynomialPowers (powerPrefix subst_powerPrefix)
open GaussianRationalPolynomialPowers (subst_prefix)
open MinorSubst (orderCoefficient)
open GaussianRationalHorner (qmul)
open RationalGaussianEmbedding (embed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem transform_power_step (P A N d U w K j : PTm n)
    (hp : Γ ⊢[PRAAx] rationalSupport P N d U) (ha : Γ ⊢[PRAAx] weightedEntries P A N d U w)
    (hj : Γ ⊢[PRAAx] lt j K)
    (prev : Γ ⊢[PRAAx] weightedEntries (powerPrefix P N K j)
      (GaussianRationalPolynomialPowers.powerPrefix A N K j) (j*N) d U w) :
    Γ ⊢[PRAAx] weightedEntries (powerPrefix P N K (succ j))
      (GaussianRationalPolynomialPowers.powerPrefix A N K (succ j)) (succ j*N) d U w := by
  have width : Γ ⊢[PRAAx] succ j*N ≐ j*N+N := by ipra_ring
  ipra_rw [RationalPolynomialPowers.prefix_succ P N K j hj,
    GaussianRationalPolynomialPowers.prefix_succ A N K j hj,width] using [subst_weightedEntries]
  exact transform_product _ _ _ _ _ _ _ _ _
    (rational_power_prefix _ _ _ _ _ _ hp (le_of_lt hj)) hp prev ha

theorem transform_power_prefix (P A N d U w K j : PTm n)
    (hp : Γ ⊢[PRAAx] rationalSupport P N d U) (ha : Γ ⊢[PRAAx] weightedEntries P A N d U w)
    (hj : Γ ⊢[PRAAx] le j K) :
    Γ ⊢[PRAAx] weightedEntries (powerPrefix P N K j)
      (GaussianRationalPolynomialPowers.powerPrefix A N K j) (j*N) d U w := by
  ipra_binduct_upto j using [subst_weightedEntries,subst_powerPrefix,subst_prefix]
  · ipra_rw [RationalPolynomialPowers.prefix_zero P N K,
      GaussianRationalPolynomialPowers.prefix_zero A N K,zero_mul N] using [subst_weightedEntries]
    exact weighted_one _ _ _
  · ipra_step [ih,hi] with [hp,ha,hj] using [subst_weightedEntries,subst_rationalSupport,
      subst_powerPrefix,subst_prefix]
    exact transform_power_step _ _ _ _ _ _ _ _ hp ha (le_trans hi hj) ih

theorem transform_power (P A N d U w K : PTm n)
    (hp : Γ ⊢[PRAAx] rationalSupport P N d U) (ha : Γ ⊢[PRAAx] weightedEntries P A N d U w) :
    Γ ⊢[PRAAx] weightedEntries (RationalPolynomialPowers.power P N K)
      (GaussianRationalPolynomialPowers.power A N K) (K*N) d U w :=
  transform_power_prefix _ _ _ _ _ _ _ _ hp ha (le_refl _)

def orderTerm (P A N h e : PTm n) :=
  GaussianRationalPolynomialProduct.coefficient P
    (GaussianRationalPolynomialPowers.power A N h) (h*N) (succ N) e
ipra_subst orderTerm [GaussianRationalPolynomialProduct.subst_coefficient,
  GaussianRationalPolynomialPowers.subst_power]

theorem transform_order (W A N h d U w e : PTm n)
    (hw : Γ ⊢[PRAAx] rationalSupport W N d U) (ha : Γ ⊢[PRAAx] rationalSupport A N d U)
    (he : Γ ⊢[PRAAx] lt e (cutoff d U)) :
    Γ ⊢[PRAAx] qmul (weight d U w e) (embed (orderCoefficient W A N e h)) ≐
      orderTerm (transform W N d U w) (transform A N d U w) N h e :=
  transform_coefficient _ _ _ _ _ _ _ _ _ _ _ hw (rational_power _ _ _ _ _ ha)
    (weighted_transform _ _ _ _ _) (transform_power _ _ _ _ _ _ _ ha (weighted_transform _ _ _ _ _))
    he (le_refl _)

#print axioms transform_power_step
#print axioms transform_power_prefix
#print axioms transform_power
#print axioms transform_order

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
