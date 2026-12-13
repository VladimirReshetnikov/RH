import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendReal

/-! Grid monomials are real integral, so projection commutes with multiplying by a monomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalFiniteProduct (product_zero product_succ)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open GaussianRationalReciprocal (power subst_power power_zero power_succ)
open MinorLift (points subst_points point_at)
open MonomialValue (monomial subst_monomial monomial_canonical digit_at)
open RationalArithmetic (multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem grid_power (y k : PTm n) :
    Γ ⊢[PRAAx] realInteger (power (gridPoint y) k) := by
  ipra_induct k (realInteger_QF _) using [subst_realInteger,subst_power,subst_gridPoint]
  · exact realInteger_congr (power_zero _) realInteger_one
  · ipra_step [ih] using [subst_realInteger,subst_power,subst_gridPoint]
    exact realInteger_congr (power_succ _ _) (realInteger_mul ih (real_point _))

theorem grid_monomial (m Q u b e : PTm n) :
    Γ ⊢[PRAAx] realInteger (monomial (points m Q u) b Q e) := by
  suffices h : ∀ i : PTm n, (Γ ⊢[PRAAx] le i Q) →
      (Γ ⊢[PRAAx] realInteger (monomial (points m Q u) b i e)) from h Q (le_refl _)
  intro i hi
  ipra_induct_upto i (realInteger_QF _) using [subst_realInteger,subst_monomial,subst_points]
  · exact realInteger_congr (product_zero _ _) realInteger_one
  · ipra_step [ih,hj] with [hi] using [subst_realInteger,subst_monomial,subst_points]
    refine realInteger_congr (product_succ _ _ _) (realInteger_mul ih ?_)
    refine realInteger_congr (digit_at _ _ _ _) ?_
    exact realInteger_congr (congrAp2 GaussianRationalReciprocal.powerF (.eqRefl _)
      (point_at _ _ _ _ (le_trans hj hi))) (grid_power _ _)

theorem project_monomial (m Q u b e z : PTm n) :
    let t := monomial (points m Q u) b Q e
    Γ ⊢[PRAAx] fstT (qmul z t) ≐ multiply (fstT z) (fstT t) := by
  intro t
  have h := RationalGaussianEmbedding.canonical_axis_roundtrip (Γ := Γ) t
    (monomial_canonical _ _ _ _) (grid_monomial m Q u b e).andE₂
  exact (congrFst (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) h.eqSymm)).eqTrans
    (RationalGaussianRealPart.real_product _ _)

#print axioms grid_power
#print axioms grid_monomial
#print axioms project_monomial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
