import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianScalarDotSupport
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicAnnihilatingMatrix
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalPowerColumnProduct
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.ActionOrbit
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRadicalFactors

/-! # Basis products in the first period of the cyclotomic power table

Multiplication by X^i reads column i+j on input X^j. Below the
degree this column is a standard vector. The same reading applies
at the first reduction, where the exponent equals the degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramTable (cyclotomicRow)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction (modulus reduction at_slot)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_positive)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi phi_le_self)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement)
open GaussianRationalHorner (canonical canonical_congr)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_dot_single)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarColumnSelection (cell_congr)
open RationalArgmin (subst_rationalEq)
open RationalGaussianEmbedding (embed scalarZero embed_congr rational_equal_of_embed)
open RationalMatrixAlgebra (matEq matEqRow)
open RationalMonicAction (actionWeights subst_actionWeights action_weights_at actionOrbit action_dot
  action_orbit_at_of_lt)
open RationalPowerColumn (operator_lift)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol colOfMat subst_colOfMat colOfMat_at)
open private GaussianMonicAnnihilatingMatrix.orbit_canonical from
  IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicAnnihilatingMatrix
open private RationalPowerColumn.standard_delta from
  IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalPowerColumnProduct

variable {n : ℕ} {Γ : List (Fm PTm n)} {P i j t : PTm n}

private theorem select_weight (A r : PTm n) {m b : PTm n} (hb : Γ ⊢[PRAAx] lt b m)
    (hc : Γ ⊢[PRAAx] canonical (cell A r b)) :
    Γ ⊢[PRAAx] scalarDot A (actionWeights (stdCol m b) m) m r zero ≐ cell A r b := by
  refine (scalar_dot_single _ _ _ _ _ _ hb ?_).eqTrans ?_
  · ipra_enter [hu,ne] with [hb] using [subst_actionWeights,subst_stdCol]
    ipra_scope u _ _ shifting [m,b]
    have e := (action_weights_at (stdCol m' b') m' u hu).eqTrans
      ((RationalPowerColumn.standard_delta hu hb).eqTrans (delta_unequal _ _ ne))
    exact (qmul_congr (.eqRefl _) e).eqTrans (qmul_zero_right _)
  · have e := (action_weights_at (stdCol m b) m b hb).eqTrans
      ((RationalPowerColumn.standard_delta hb hb).eqTrans (delta_equal _ _ (.eqRefl b)))
    exact (qmul_congr (.eqRefl _) e).eqTrans (qmul_one_right _ hc)

theorem op_basis_reduction (hP : Γ ⊢[PRAAx] le one P)
    (hi : Γ ⊢[PRAAx] lt i (phi P)) (hj : Γ ⊢[PRAAx] lt j (phi P))
    (ht : Γ ⊢[PRAAx] lt t (phi P)) (hit : Γ ⊢[PRAAx] lt (i+j) P) :
    Γ ⊢[PRAAx] embed (cell (op P (basis (phi P) i)) t j) ≐ cell (reduction P) t (i+j) := by
  let m := phi P
  let G := basis m i
  have hs := slot_range m i hi
  have addr := (congrAdd (.eqRefl j) (slot_complement m i hi)).eqTrans (add_comm j i)
  have read := (action_orbit_at_of_lt P t j (slot m i) ht hs
    (lt_congr addr.eqSymm (.eqRefl P) hit)).eqTrans (cell_congr (.eqRefl _) (.eqRefl _) addr)
  have canon := canonical_congr (at_slot ht hit)
    (GaussianMonicAnnihilatingMatrix.orbit_canonical (modulus P) m zero (embed scalarZero)
      (i+j) (slot m t) (slot_range m t ht))
  have act := operator_lift (cyclotomicRow P) G m (phi_positive hP) (modulus_data hP).andE₂
  exact ipra_chain Prf.eqTrans [
    (matrix_lookup (op P G) m m t j ht hj).eqSymm,
    RationalSquareComposition.get act ht hj,
    action_dot (cyclotomicRow P) G m t j ht hj,
    select_weight (actionOrbit (cyclotomicRow P) m j) (slot m t) hs (canonical_congr read canon), read]

theorem op_basis_low (hP : Γ ⊢[PRAAx] le one P)
    (hi : Γ ⊢[PRAAx] lt i (phi P)) (hj : Γ ⊢[PRAAx] lt j (phi P))
    (low : Γ ⊢[PRAAx] lt (i+j) (phi P)) :
    Γ ⊢[PRAAx] matEq (colOfMat (op P (basis (phi P) i)) j (phi P))
      (stdCol (phi P) (i+j)) (phi P) one := by
  unfold matEq matEqRow
  ipra_enter [ht,hz] with [hP,hi,hj,low] using [subst_rationalEq,subst_cell,subst_colOfMat,
    subst_op,subst_basis,subst_stdCol,phi]
  ipra_scope [t,_] _ _ shifting [P,i,j]
  ipra_rw [Order.eq_zero_of_lt_one hz] using [subst_rationalEq,subst_cell]
  refine rational_equal_of_embed _ _ ?_
  exact ipra_chain Prf.eqTrans [
    embed_congr (colOfMat_at (op P' (basis (phi P') i')) j' (phi P') t ht),
    op_basis_reduction hP hi hj ht (lt_of_lt_of_le low (phi_le_self _)),
    AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction.identity hP ht low,
    (RationalPowerColumn.standard_delta ht low).eqSymm]

#print axioms op_basis_reduction
#print axioms op_basis_low

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
