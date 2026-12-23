import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.ActionResidueColumn
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicExactDegree
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers

/-! # Products of cyclotomic remainders at a root

Assume that the reduced powers evaluate to the corresponding powers of W.
For a conductor with twice the degree at most the period, the full action
matrix then acts on the power row by multiplication by the value of G.
Reading its product with the first column for H gives the product law. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 9900

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CyclotomicProgramTable (cyclotomicRow subst_cyclotomicRow cyclotomic_row_length
  cyclotomic_row_shape)
open CyclotomicRowsIntegerCompanion (integerRows subst_integerRows)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianPolynomialMultiplicationMatrix (slot subst_slot)
open GaussianResidueDot (matrixResidueColumn powerAction)
open RationalMonicSplitProduct (productRemainder)
open SpreadNeighborTraceReduction (reduction subst_reduction)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  {q D F R S W j b G H : PTm n}

def readsPowers (q F R S W D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift D) ⟶
    scalarPowerSum matrixResidueColumn (Syn.shift q) (Syn.shift F) (Syn.shift R)
      (Syn.shift S) (Syn.shift W) (Syn.shift (phi D))
      (pairT (Syn.shift q) (pairT (Syn.shift (reduction D)) (var 0))) ≐
    coeffPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
      (Syn.shift W) (var 0))

omit [Coefficients] in
ipra_subst readsPowers [Syn.shift,Syn.subst_subst,subst_scalarPowerSum,
  subst_pairT,subst_coeffPower,subst_reduction,phi]

theorem reads_powers_at (powers : Γ ⊢[PRAAx] readsPowers q F R S W D)
    (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] scalarPowerSum matrixResidueColumn q F R S W (phi D)
      (pairT q (pairT (reduction D) j)) ≐ coeffPower q F R S W j := by
  ipra_elim powers at j with [hj] using
    [readsPowers,subst_scalarPowerSum,subst_pairT,subst_coeffPower]

variable [ModularCoefficients]

theorem orbit_power_sum (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (bound : Γ ⊢[PRAAx] le (phi D + phi D) D)
    (powers : Γ ⊢[PRAAx] readsPowers q F R S W D)
    (hj : Γ ⊢[PRAAx] lt j (phi D)) (hb : Γ ⊢[PRAAx] lt b (phi D)) :
    Γ ⊢[PRAAx] scalarPowerSum orbitResidue q F R S W (phi D) (pairT b (pairT j (pairT q D))) ≐
      coeffMul q F R S (coeffPower q F R S W j) (coeffPower q F R S W (slot (phi D) b)) := by
  refine Prf.eqTrans ?_ ((reads_powers_at powers (action_orbit_lt _ _ _ bound hj hb)).eqTrans
    (coeff_power_add _ _ _ _ _ _ _ hq hF hR))
  refine scalar_power_sum_congr _ _ _ _ (le_trans Common.one_le_two hq) ?_
  ipra_enter [_hi] using [subst_pairT,subst_reduction,subst_slot,phi]
  exact rem_of_eq (orbit_residue_at _ _ _ _ _)

theorem action_power_sum (G : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (bound : Γ ⊢[PRAAx] le (phi D + phi D) D)
    (powers : Γ ⊢[PRAAx] readsPowers q F R S W D) (hj : Γ ⊢[PRAAx] lt j (phi D)) :
    Γ ⊢[PRAAx] scalarPowerSum actionResidue q F R S W (phi D)
      (pairT j (pairT (pairT q D) G)) ≐
      coeffMul q F R S (rowValue q F R S W (phi D) G) (coeffPower q F R S W j) := by
  have pos := le_trans Common.one_le_two hq
  refine Prf.eqTrans ?_ (coeff_mul_comm _ _ _ _ _ _ pos hF)
  refine (scalar_power_sum_congr (g := columnSum orbitResidue rowResidue)
    (y := pairT (phi D) (pairT (pairT j (pairT q D)) (pairT q G))) F R S W pos ?_).eqTrans ?_
  · ipra_enter [_hi] using [subst_pairT,phi]
    exact rem_of_eq (action_residue_at _ _ _ _ _)
  unfold rowValue
  refine column_power_product_reverse (u := scalarPowerBody rowCoefficient)
    (z := productData q F R S W (pairT q (pairT (phi D) G))) rowResidue (pairT q G) pos ?_
  ipra_enter [hb] with [hq,pos,hF,hR,bound,powers,hj] using
    [subst_productData,subst_pairT,subst_coeffPower,subst_readsPowers,phi,pw]
  exact scalar_power_product_term pos hF (weight_reversed _ _ _ _ hb)
    (orbit_power_sum hq hF hR bound powers hj hb)

theorem cyclotomic_power_action (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hD : Γ ⊢[PRAAx] le one D)
    (bound : Γ ⊢[PRAAx] le (phi D + phi D) D)
    (powers : Γ ⊢[PRAAx] readsPowers q F R S W D)
    (hG : Γ ⊢[PRAAx] integerRows G (phi D) zero) :
    Γ ⊢[PRAAx] powerAction actionResidue q F R S W (phi D) (phi D)
      (action (cyclotomicRow D) G (phi D)) (pairT (pairT q D) G)
      (rowValue q F R S W (phi D) G) := by
  unfold powerAction
  ipra_enter [hj] with [hq,hF,hR,hD,bound,powers,hG] using [subst_cyclotomicRow,
    subst_action,subst_readsPowers,subst_pairT,subst_integerRows,subst_rowValue,phi,pw]
  exact .andI (reads_action_column (le_trans Common.one_le_two hq) hD bound hG hj)
    (action_power_sum _ hq hF hR bound powers hj)

theorem cyclotomic_product_value (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D) (bound : Γ ⊢[PRAAx] le (phi D + phi D) D)
    (powers : Γ ⊢[PRAAx] readsPowers q F R S W D)
    (hG : Γ ⊢[PRAAx] integerRows G (phi D) zero) (hH : Γ ⊢[PRAAx] integerRows H (phi D) zero) :
    Γ ⊢[PRAAx] rowValue q F R S W (phi D) (productRemainder (cyclotomicRow D) G H (phi D)) ≐
      coeffMul q F R S (rowValue q F R S W (phi D) G) (rowValue q F R S W (phi D) H) := by
  have degree := CyclotomicExactDegree.cyclotomic_degree_phi D hD
  have shape : Γ ⊢[PRAAx] rowShape (cyclotomicRow D) (phi D) zero := by
    ipra_rw [← degree] using [subst_rowShape]
    exact cyclotomic_row_shape _
  exact product_of_power_action (le_trans Common.one_le_two hq) hF
    (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_positive hD)
    ((cyclotomic_row_length _).eqTrans degree) shape hH
    (cyclotomic_power_action hq hF hR hD bound powers hG)

#print axioms reads_powers_at
#print axioms orbit_power_sum
#print axioms action_power_sum
#print axioms cyclotomic_power_action
#print axioms cyclotomic_product_value

end LeanProofs.IPRA.Analysis.RationalMonicAction
