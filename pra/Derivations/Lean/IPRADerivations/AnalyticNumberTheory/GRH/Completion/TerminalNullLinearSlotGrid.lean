import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotCoefficient

/-! The summands in a fixed output coefficient are the input
coefficients multiplied by the corresponding matrix entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (qadd qzero evaluate subst_evaluate)
open GaussianRationalPolynomialBuffers (zeros added zeros_length added_length zeros_evaluation
  added_evaluation subst_zeros subst_added)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalSyntheticDivision (qone subst_qone qone_canonical)
open GaussianRationalMonicReduction (subst_singleton singleton_length singleton_evaluation evaluate_congr)
open TerminalFillingKronecker (totalDegree)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open GaussianRationalPolynomialProduct (product subst_product product_length product_evaluation)
open GaussianRationalPolynomialPowers (power_length power_evaluation)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity subst_scaled)
open GaussianRationalSyntheticDivision (qmul_zero_left qmul_zero_right qadd_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalLowCoefficientConvolution (exponent_inside exponent_outside)
open GaussianRationalSyntheticDivision (qzero_canonical qzero_add)
open GaussianRationalPolynomialBuffers (zeros_lookup added_lookup)
open GaussianRationalCoefficientScaling (scaled_lookup)
open GaussianRationalFubini (column subst_column column_entry columnBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def linearGrid : PTm 3 :=
  let x := fstT (var 2)
  let y := sndT (var 2)
  let u := fstT x
  let v := sndT x
  let t := fstT y
  let p := sndT y
  let R := homogeneousRow (fstT u) (sndT u) (fstT v) (sndT v) (fstT t) (var 0) (sndT t)
  qmul (exponentCoefficient (fstT p) (sndT p) (var 0))
    (exponentCoefficient R (sndT t * fstT t) (var 1))

theorem linear_grid_at (M m N b H d P K e j : PTm n) :
    Γ ⊢[PRAAx] inst3 linearGrid e j (linearImageData M m N b H d P K) ≐
      qmul (exponentCoefficient P K e)
        (exponentCoefficient (homogeneousRow M m N b H e d) (d*H) j) := by
  ipra_eval [linearGrid,linearImageData,subst_homogeneousRow,subst_qmul,subst_exponentCoefficient]

theorem linear_image_next (M m N b H d P K e j : PTm n) :
    Γ ⊢[PRAAx] exponentCoefficient (linearImagePrefix M m N b H d P K (succ e)) (d*H) j ≐
      qadd (exponentCoefficient (linearImagePrefix M m N b H d P K e) (d*H) j)
        (inst2 (columnBody linearGrid) e (pairT j (linearImageData M m N b H d P K))) := by
  ipra_rw [linear_image_step M m N b H d P K e] using [subst_exponentCoefficient]
  refine (linear_add_coefficient _ _ _ _).eqTrans (qadd_congr (.eqRefl _) ?_)
  exact (linear_scaled_coefficient _ _ _ _ (homogeneous_row_length _ _ _ _ _ _ _)).eqTrans
    ((column_entry _ _ _ _).eqTrans (linear_grid_at _ _ _ _ _ _ _ _ _ _)).eqSymm

#print axioms linear_grid_at
#print axioms linear_image_next

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
