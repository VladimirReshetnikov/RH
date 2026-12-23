import IPRADerivations.Algebra.FiniteSeries.MonicDualWeight
import IPRADerivations.Algebra.FiniteSeries.LinearFunctionalRules
import IPRADerivations.Algebra.PolynomialWords.PolyLaws

/-! # Representing a linear functional by a single top coefficient

Weight the dual monomials by the values of the functional on the
ordinary monomials. This applies at composite moduli, even if
the trace pairing is degenerate. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 11000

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

def dualCell (f : PTm 2) : PTm 2 :=
  let q := fstT (fstT (fstT (var 1)))
  let D := sndT (fstT (fstT (var 1)))
  let R := fstT (sndT (fstT (var 1)))
  let S := sndT (sndT (fstT (var 1)))
  let x := sndT (var 1)
  coeffScale q D (inst2 f (basis q D (var 0)) x) (dualWeight q D R S (var 0))

def dualData (q D R S x : PTm n) := pairT (pairT (pairT q D) (pairT R S)) x
omit [Coefficients] in
ipra_subst dualData

def functionalWeight (f : PTm 2) (q D R S x : PTm n) :=
  coeffSum (dualCell f) q D D (dualData q D R S x)
omit [Coefficients] in
ipra_subst functionalWeight [subst_coeffSum,subst_dualData]

theorem dual_cell_at (f : PTm 2) (q D R S x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (dualCell f) i (dualData q D R S x) ≐
      coeffScale q D (inst2 f (basis q D i) x) (dualWeight q D R S i) := by
  ipra_eval! [dualCell,dualData,subst_inst2,subst_coeffScale,subst_basis,subst_dualWeight,subst_pairT]

variable [CoordinateCoefficients] [MonicCoefficients]

private theorem dual_product (f : PTm 2) (q D R S x Y i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hi : Γ ⊢[PRAAx] lt i D)
    (lin : Γ ⊢[PRAAx] linearFunctionalModP f q D x) :
    Γ ⊢[PRAAx] entry (coeffMul q D R S Y (inst2 (dualCell f) i (dualData q D R S x)))
        (pred D) ≐ rem (inst2 f (inst2 basisSumBody i (pairT q (pairT D Y))) x) q := by
  have pos := le_trans Common.one_le_two hq
  have last := Common.pred_lt (Common.pos_of_one_le hD)
  have eq := (entry_congr (coeff_mul_comm q D R S Y (dualWeight q D R S i) pos hD)
    (.eqRefl _)).eqTrans (top_dual q D R S i Y hq hD hR hi)
  ipra_rw [dual_cell_at,coordinate_basis_at,coeff_scalar_right q D R S _ _ _ pos hD]
    using [subst_coeffMul,subst_entry,subst_inst2,rem]
  rw [coordinate_scale]
  refine (scalar_vector_at _ _ _ _ _ last).eqTrans ?_
  refine (congrAp2 remF (congrMul (.eqRefl _) eq) (.eqRefl _)).eqTrans ?_
  refine (rem_mul_rem_right _ _ (Common.pos_of_one_le pos)).eqTrans ?_
  exact (congrAp2 remF (mul_comm _ _) (.eqRefl _)).eqTrans
    (linear_functional_scale lin _ _).eqSymm

private theorem functional_partial (f : PTm 2) (q D R S x Y N : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hN : Γ ⊢[PRAAx] le N D)
    (lin : Γ ⊢[PRAAx] linearFunctionalModP f q D x) :
    Γ ⊢[PRAAx] entry (coeffMul q D R S Y (coeffSum (dualCell f) q D N (dualData q D R S x)))
        (pred D) ≐ rem (inst2 f (coeffSum basisSumBody q D N (pairT q (pairT D Y))) x) q := by
  ipra_induct_upto N using [subst_entry,subst_coeffMul,subst_coeffSum,subst_dualData,
    subst_inst2,subst_pairT,rem,subst_ap2]
  · ipra_rw [coeff_sum_zero (dualCell f),coeff_sum_zero basisSumBody,empty_product,lin.andE₁,rem_zero]
      using [subst_entry,subst_coeffMul,subst_inst2,rem]
    rw [coordinate_zero]
    exact zero_coordinates_at _ _ _ (packed_zero_coordinates q D) (Common.pred_lt (Common.pos_of_one_le hD))
  · ipra_step [ih,hi] with [hq,hD,hR,hN,lin] using [subst_entry,subst_coeffMul,subst_coeffSum,
      subst_dualData,subst_inst2,subst_pairT,subst_linearFunctionalModP,pw,rem,subst_ap2]
    ipra_scope j sh Δ shifting [q,D,R,S,x,Y]
    have pos := le_trans Common.one_le_two hq
    have last := Common.pred_lt (Common.pos_of_one_le hD)
    have term := dual_product f q' D' R' S' x' Y' j hq hD hR (lt_of_lt_of_le hi hN) lin
    ipra_rw [coeff_sum_succ (dualCell f),coeff_sum_succ basisSumBody,mul_add_vec _ _ _ _ _ _ _ pos]
      using [subst_entry,subst_coeffMul,subst_inst2,rem]
    rw [coordinate_add]
    refine (sum_vector_at _ _ _ _ _ last).eqTrans ?_
    refine (congrAp2 remF (congrAdd ih term) (.eqRefl _)).eqTrans ?_
    exact (rem_add_rems _ _ (Common.pos_of_one_le pos)).eqSymm.eqTrans
      (linear_functional_add lin _ _).eqSymm

theorem top_functional (f : PTm 2) (q D R S x Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (lin : Γ ⊢[PRAAx] linearFunctionalModP f q D x) :
    Γ ⊢[PRAAx] entry (coeffMul q D R S (functionalWeight f q D R S x) Y)
      (pred D) ≐ rem (inst2 f Y x) q := by
  have pos := le_trans Common.one_le_two hq
  refine (entry_congr (coeff_mul_comm _ _ _ _ _ _ pos hD) (.eqRefl _)).eqTrans ?_
  refine (functional_partial f q D R S x Y D hq hD hR (le_refl _) lin).eqTrans ?_
  ipra_rw [coordinate_basis_sum _ _ _ hq,linear_functional_scale lin,one_mul]
    using [subst_inst2,rem]

#print axioms dual_cell_at
#print axioms top_functional

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
