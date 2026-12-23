import IPRADerivations.Algebra.FiniteSeries.Convolution
import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction
import IPRADerivations.Algebra.FiniteAlgebra.ResidueVectorSumReading

/-! # Rows of the matrix of multiplication

Read the product YV as a sum of the columns Y·eⱼ with weights Vⱼ.
The input coordinates may be unreduced. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (basisSumBody)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalar_vector_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthResidueAdd (sum_vector_at)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def multiplicationRow : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let i := sndT (sndT (var 1))
  entry (sndT c) (var 0) * entry (coeffMul (fstT a) (sndT a) (fstT b) (sndT b)
    (fstT c) (basis (fstT a) (sndT a) (var 0))) i

theorem multiplication_row_at (q D R S Y V i j : PTm n) :
    Γ ⊢[PRAAx] inst2 multiplicationRow j (crossData q D R S Y V i) ≐
      entry V j * entry (coeffMul q D R S Y (basis q D j)) i := by
  ipra_eval [multiplicationRow,crossData,subst_entry,subst_coeffMul,subst_basis]

variable [CoordinateCoefficients]

private theorem partial_product_row (q D R S Y V i N : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i D) :
    Γ ⊢[PRAAx] entry (coeffMul q D R S Y (coeffSum basisSumBody q D N (pairT q (pairT D V)))) i ≐
      rem (ap2 (sumF multiplicationRow) N (crossData q D R S Y V i)) q := by
  ipra_induct_upto N using [subst_entry,subst_coeffMul,subst_coeffSum,subst_crossData,subst_ap2,rem]
  · ipra_rw [coeff_sum_zero basisSumBody,empty_product,sum_zero multiplicationRow,rem_zero]
      using [subst_entry,subst_coeffMul,rem]
    rw [coordinate_zero]
    exact zero_coordinates_at _ _ _ (packed_zero_coordinates q D) hi
  · ipra_step [ih,_hj] with [hq,hD,hi] using [subst_entry,subst_coeffMul,subst_coeffSum,subst_crossData,subst_ap2,rem]
    ipra_scope j sh Δ shifting [q,D,R,S,Y,V,i]
    ipra_rw [coeff_sum_succ basisSumBody,mul_add_vec q' D' R' S' Y' _ _ hq,
      coordinate_basis_at,coeff_scalar_right q' D' R' S' _ _ _ hq hD]
      using [subst_entry,subst_coeffMul,subst_coeffAdd]
    rw [coordinate_add, coordinate_scale]
    refine (sum_vector_at _ _ _ _ _ hi).eqTrans ?_
    refine (congrAp2 remF (congrAdd ih (scalar_vector_at _ _ _ _ _ hi)) (.eqRefl _)).eqTrans ?_
    refine (rem_add_rems _ _ (Common.pos_of_one_le hq)).eqSymm.eqTrans ?_
    exact congrAp2 remF ((sum_succ' multiplicationRow _ _).eqTrans
      (congrAdd (.eqRefl _) (multiplication_row_at _ _ _ _ _ _ _ _))).eqSymm (.eqRefl _)

theorem multiplication_row (q D R S Y V i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i D) :
    Γ ⊢[PRAAx] entry (coeffMul q D R S Y V) i ≐
      rem (ap2 (sumF multiplicationRow) D (crossData q D R S Y V i)) q := by
  have pos := le_trans Common.one_le_two hq
  refine Prf.eqTrans ?_ (partial_product_row _ _ _ _ _ _ _ _ pos hD hi)
  refine entry_congr (Prf.eqSymm ?_) (.eqRefl _)
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (coordinate_basis_sum _ _ _ hq)).eqTrans
    ((coeff_scalar_right _ _ _ _ _ _ _ pos hD).eqTrans (one_product _ _ _ _ _ _ pos))

#print axioms multiplication_row_at
#print axioms multiplication_row

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
