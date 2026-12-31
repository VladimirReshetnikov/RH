import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicLeadingResidues
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicOrbitOperator

/-! # Divisibility under a power of the companion operator

The coefficient vector is the first column of the multiplication
matrix in reverse order. An integral power operator preserves
vanishing of this column modulo any positive integer. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open CyclotomicRowsIntegerCompanion (integerRows subst_integerRows)
open GaussianMonicTrace (orbitOperator subst_orbitOperator operator_cell)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMultiplicationMatrix (slot slot_range subst_slot)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianResidueDot (dot_zero_right)
open RationalGaussianEmbedding (embed)
open RationalSquareComposition (same mul get subst_same subst_mul)
open SpreadNeighborIntegral (integer)
open SpreadNeighborIntegralResidue (holds subst_holds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem operator_integer (F m t i k : PTm n)
    (hF : Γ ⊢[PRAAx] integerRows F m zero)
    (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] integer (cell (orbitOperator F m t) i k) :=
  SpreadNeighborTraceReduction.transport (operator_cell F m t i k hi hk)
    (action_orbit_integer F m t _ _ hF (slot_range _ _ hi) (slot_range _ _ hk))

theorem shift_zero_at (F G H m t D b : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] integerRows F m zero)
    (e : Γ ⊢[PRAAx] same (mul (orbitOperator F m t) (action F G m) m) (action F H m) m)
    (hG : Γ ⊢[PRAAx] coefficientsZero G m D) (hb : Γ ⊢[PRAAx] lt b m) :
    Γ ⊢[PRAAx] holds (embed (cell H b zero)) D zero := by
  have hm := le_trans (Common.one_le_succ b) hb
  have hr := slot_range m b hb
  have rhs := (get e hr hm).eqTrans (RationalMonicReadback.first_cell F H m b hb)
  have dot := right_map_cell (orbitOperator F m t) (action F G m) m m m (slot m b) zero hr hm
  ipra_rw [rhs.eqSymm.eqTrans dot] using [subst_holds]
  refine dot_zero_right _ _ _ _ _ _ hD ?_ ?_
  · ipra_enter [hk] with [hF,hr] using [subst_slot,subst_orbitOperator,subst_integerRows]
    exact operator_integer _ _ _ _ _ hF hr hk
  · ipra_enter [hk] with [hG] using [subst_action,subst_coefficientsZero]
    ipra_rw [action_first _ _ _ _ hk] using [subst_holds]
    exact coefficient_zero_at _ _ _ _ hG (slot_range _ _ hk)

theorem shift_zero (F G H m t D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] integerRows F m zero)
    (e : Γ ⊢[PRAAx] same (mul (orbitOperator F m t) (action F G m) m) (action F H m) m)
    (hG : Γ ⊢[PRAAx] coefficientsZero G m D) :
    Γ ⊢[PRAAx] coefficientsZero H m D := by
  unfold coefficientsZero
  ipra_enter [hb] with [hD,hF,e,hG] using
    [subst_action,subst_coefficientsZero,subst_integerRows,subst_same,subst_mul,subst_orbitOperator]
  exact shift_zero_at _ _ _ _ _ _ _ hD hF e hG hb

#print axioms operator_integer
#print axioms shift_zero_at
#print axioms shift_zero

end LeanProofs.IPRA.Analysis.RationalMonicAction
