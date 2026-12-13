import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetBuffer

/-! The real part of the substituted source coefficient grid is the
ordinary monomial substitution matrix times the real polynomial coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1120000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalFubini (columnBody column_entry)
open RationalGaussianRealPart (realBody real_product)
open RationalArithmetic (multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dualEntry (M t U d H i j : PTm n) :=
  fstT (exponentCoefficient (homogeneousRow M t U (succ d) H j d) (d*H) i)
ipra_subst dualEntry [subst_exponentCoefficient,subst_homogeneousRow]

def orderData (M t U d H W A N h J : PTm n) :=
  linearImageData M t U (succ d) H d (orderBuffer W A N h J) J
ipra_subst orderData [subst_linearImageData,subst_orderBuffer]

theorem order_cell (M t U d H W A N h J i j : PTm n) (hj : Γ ⊢[PRAAx] le j J) :
    Γ ⊢[PRAAx] inst2 (realBody (columnBody linearGrid)) j
      (pairT i (orderData M t U d H W A N h J)) ≐
      multiply (dualEntry M t U d H i j) (orderCoefficient W A N j h) := by
  have eq (B : PTm n) : inst2 (realBody (columnBody linearGrid)) j B =
      fstT (inst2 (columnBody linearGrid) j B) := by
    simp only [inst2,realBody,subst_fstT]
  rw [eq]
  refine (congrFst (column_entry _ _ _ _)).eqTrans ?_
  refine (congrFst (linear_grid_at _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine (congrFst (qmul_commutative _ _)).eqTrans ?_
  exact (congrFst (qmul_congr (.eqRefl _) (order_buffer_at _ _ _ _ _ _ hj))).eqTrans
    (real_product _ _)

#print axioms order_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
