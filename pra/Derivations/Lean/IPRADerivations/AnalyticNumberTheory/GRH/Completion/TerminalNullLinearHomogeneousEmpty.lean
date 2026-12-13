import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousTruncate

/-! The empty product contributes just the constant coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero)
open GaussianRationalSyntheticDivision (qone qadd_congr qzero_add qmul_congr qmul_zero_right)
open GaussianRationalMonicReconstruction (spike subst_spike spike_hit spike_miss)
open GaussianScalarExponentialDiagonal (coefficient_congr coefficient_canonical coefficient_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem spike_unit (k : PTm n) :
    Γ ⊢[PRAAx] spike k qone zero ≐ GaussianScalarExponentialDiagonal.coefficient qzero k := by
  ipra_cases (zero_or_succ k) as [hz,hs]
  · exact (spike_hit _ _ _ hz.eqSymm).eqTrans
      ((coefficient_congr (.eqRefl qzero) hz).eqTrans (coefficient_zero _)).eqSymm
  · have ne : _ ⊢[PRAAx] neg (zero ≐ k) :=
      .impI (not_succ_le_self _ _
        (le_congr (Prf.hyp0.eqTrans hs.wk) (.eqRefl _) (zero_le _)))
    refine (spike_miss _ _ _ ne).eqTrans (Prf.eqSymm ?_)
    exact (coefficient_congr (.eqRefl _) hs).eqTrans
      ((qmul_congr (.eqRefl _) ((GaussianRationalReciprocal.power_succ _ _).eqTrans
        (qmul_zero_right _))).eqTrans (qmul_zero_right _))

theorem homogeneous_empty_term (f : PTm 2) (x b k : PTm n) :
    Γ ⊢[PRAAx] inst2 (homogeneousBody f) zero (homogeneousData x b zero k) ≐
      GaussianScalarExponentialDiagonal.coefficient qzero k := by
  refine (homogeneous_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (spike_unit _))
  unfold homogeneousTerm
  have a : Γ ⊢[PRAAx] exponentialWord f x b zero zero ≐ qone := GaussianRationalFiniteProduct.product_zero _ _
  have d : Γ ⊢[PRAAx] digitTotal b zero zero ≐ zero := sum_zero _ _
  ipra_congr (spike (var 0) (var 1) (var 2) : PTm 3) with
    [Prf.eqRefl k,a,d]

theorem homogeneous_empty (f : PTm 2) (x b k : PTm n) :
    Γ ⊢[PRAAx] homogeneous f x b zero k ≐
      GaussianScalarExponentialDiagonal.coefficient (GaussianRationalFiniteSum.sum f zero x) k := by
  refine (GaussianRationalFiniteSum.sum_index_congr _ (pw_zero b) (.eqRefl _)).eqTrans
    ((GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans ?_)
  refine (qadd_congr (GaussianRationalFiniteSum.sum_zero _ _) (homogeneous_empty_term _ _ _ _)).eqTrans ?_
  exact (qzero_add _ (coefficient_canonical _ _)).eqTrans
    (coefficient_congr (GaussianRationalFiniteSum.sum_zero _ _).eqSymm (.eqRefl _))

#print axioms spike_unit
#print axioms homogeneous_empty_term
#print axioms homogeneous_empty

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
