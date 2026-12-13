import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetProjection

/-! A single comparison of the monomial coefficients suffices for every
exponential order, regardless of the source polynomials. -/

set_option autoImplicit false
set_option maxHeartbeats 1760000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open GaussianRationalFubini (column_entry)
open RationalGaussianRealPart (real_sum)
open RationalAlgebra (multiply_congr)
open TerminalJetChain (sum_eq first_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dualWeights (R : PTm 2) (M t U d H i J x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    inst2 R (var 0) (Syn.shift x) ≐
      dualEntry (Syn.shift M) (Syn.shift t) (Syn.shift U) (Syn.shift d)
        (Syn.shift H) (Syn.shift i) (var 0))
ipra_subst dualWeights [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_dualEntry]

def orderImage (M t U d H W A N h J : PTm n) :=
  linearImagePrefix M t U (succ d) H d (orderBuffer W A N h J) J J
ipra_subst orderImage [subst_linearImagePrefix,subst_orderBuffer]

theorem order_image_length (M t U d H W A N h J : PTm n) :
    Γ ⊢[PRAAx] length (orderImage M t U d H W A N h J) ≐ succ (d*H) :=
  linear_image_prefix_length _ _ _ _ _ _ _ _ _

theorem order_image_coefficient (R : PTm 2) (W A N J : PTm 1) (M t U d H i h x : PTm n)
    (dual : Γ ⊢[PRAAx] dualWeights R M t U d H i (inst1 J x) x) :
    let P := orderImage M t U d H (inst1 W x) (inst1 A x) (inst1 N x) h (inst1 J x)
    Γ ⊢[PRAAx] inst2 (orderPullback R W A N J) h x ≐ fstT (exponentCoefficient P (d*H) i) := by
  intro P
  rw [order_pullback_at]
  apply Prf.eqSymm
  refine (congrFst (linear_image_prefix_coefficient _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine (real_sum _ _ _).eqTrans ?_
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_pairT,subst_inst1,subst_linearImageData,subst_orderBuffer]
  simp only [← GaussianRationalFubini.column_body_at]
  refine (order_cell _ _ _ _ _ _ _ _ _ _ _ _ (le_of_lt hj)).eqTrans ?_
  refine Prf.eqTrans ?_ (column_entry _ _ _ _).eqSymm
  rw [first_at,series_matrix_at]
  have dh := dual.allOpen
  simp only [Syn.shift,subst_inst1] at dh
  exact multiply_congr (dh.wk.impE hj).eqSymm (.eqRefl _)

#print axioms order_image_length
#print axioms order_image_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
