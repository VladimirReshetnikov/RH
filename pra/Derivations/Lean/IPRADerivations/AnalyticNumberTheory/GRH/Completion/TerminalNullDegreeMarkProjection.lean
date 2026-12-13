import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkCompare

/-! Read the real part of a substituted homogeneous buffer as a rational
pairing. With dual weights, the result identifies a target coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalFubini (columnBody column_entry)
open RationalGaussianRealPart (realBody real_product real_sum)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open RationalNormalForm (wellFormed normalize_fixed_point)
open MinorSubst (digitTotal seriesBuffer subst_seriesBuffer dualWeights dualEntry
  linearGrid linear_grid_at linearImageData subst_linearImageData linearInRange
  linear_image_prefix_coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def imageData (F : PTm 2) (x M m N d H J : PTm n) :=
  linearImageData M m N (succ d) H d (seriesBuffer (coefficientBody F) J x) J
ipra_subst imageData [subst_linearImageData,subst_seriesBuffer]

theorem image_cell (F : PTm 2) (x M m N d H J i j : PTm n) (hj : Γ ⊢[PRAAx] le j J) :
    Γ ⊢[PRAAx] inst2 (realBody (columnBody linearGrid)) j (pairT i (imageData F x M m N d H J)) ≐
      multiply (dualEntry M m N d H i j) (inst2 F j x) := by
  have eq (B : PTm n) : inst2 (realBody (columnBody linearGrid)) j B =
      fstT (inst2 (columnBody linearGrid) j B) := by
    simp only [inst2,realBody,subst_fstT]
  rw [eq]
  refine (congrFst (column_entry _ _ _ _)).eqTrans ?_
  refine (congrFst (linear_grid_at _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine (congrFst (qmul_commutative _ _)).eqTrans ?_
  exact (congrFst (qmul_congr (.eqRefl _) (buffer_at F _ _ _ hj))).eqTrans (real_product _ _)

theorem image_coefficient (R F : PTm 2) (x M m N d H J i : PTm n)
    (dual : Γ ⊢[PRAAx] dualWeights R M m N d H i J x) :
    Γ ⊢[PRAAx] TerminalJetChain.pairing R F J x ≐
      fstT (exponentCoefficient (image F x M m N d H J) (d*H) i) := by
  apply Prf.eqSymm
  refine (congrFst (linear_image_prefix_coefficient _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine (real_sum _ _ _).eqTrans ?_
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_pairT,subst_linearImageData,subst_seriesBuffer]
  rw [TerminalJetChain.multiply_at]
  refine (image_cell F _ _ _ _ _ _ _ _ _ (le_of_lt hj)).eqTrans ?_
  exact multiply_congr (dual.allOpen.wk.impE hj).eqSymm (.eqRefl _)

theorem dual_compare (R F V : PTm 2) (x M m N U d J i : PTm n)
    (range : Γ ⊢[PRAAx] linearInRange M m N U)
    (hi : Γ ⊢[PRAAx] lt i (pw (succ d) U)) (di : Γ ⊢[PRAAx] digitTotal (succ d) U i ≐ d)
    (dual : Γ ⊢[PRAAx] dualWeights R M m N d (pw (succ d) U) i J x)
    (agree : Γ ⊢[PRAAx] samePart F V x M m N U d J)
    (wf : Γ ⊢[PRAAx] wellFormed (inst2 V i x)) :
    Γ ⊢[PRAAx] TerminalJetChain.pairing R F J x ≐ inst2 V i x := by
  refine (image_coefficient R F _ _ _ _ _ _ _ _ dual).eqTrans ?_
  refine (congrFst (image_entry F V _ _ _ _ _ _ _ _ range hi di agree)).eqTrans ?_
  exact (fst_pair _ _).eqTrans (normalize_fixed_point _ wf)

#print axioms image_cell
#print axioms image_coefficient
#print axioms dual_compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
