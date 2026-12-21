import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMoments
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalProximity

/-! Read the last summand as the leading monomial and compare the
error with the spacing of the exact rational result. Only the signed
integer table enters this spacing. -/

set_option autoImplicit false
set_option maxHeartbeats 190000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

export LeanProofs.IPRA.Analysis.RationalProximity
  (difference denominator_bound unique nearby subst_nearby integral_of_nearby)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)}


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table)
open GaussianRationalHorner (qadd)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianEmbedding (embed embed_congr)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)
open TerminalGeneratorCoefficients (column coefficient_at)
open TerminalTraceRecovery (trace subst_trace modulus subst_modulus)

open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalMetric (qsub)
open RationalArithmetic (guard_congr select_zero)
open RationalGaussianEmbedding (scalarZero embed_one embed_canonical)
open RationalSupMetric (denominatorOf)

def discrepancy (T m t i : PTm n) :=
  cell (rect (window T m t) (monicColumn T m) m (succ m) one) i zero

ipra_subst discrepancy

private theorem lower_entry (T m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matrix (monicColumn T m) (succ m) one) j zero ≐
      cell (column (modulus T m) m) j zero := by
  have b := lt_of_lt_of_le hj (le_succ_self _)
  have r := (coefficient_cell T m j b).eqTrans ((relation_at T m j).eqTrans
    (select_zero _ _ _ (eqb_of_ne (Common.ne_of_lt hj))))
  exact (matrix_lookup _ _ _ _ _ b (le_refl one)).eqTrans
    ((embed_congr r).eqTrans (coefficient_at _ _ _ hj).eqSymm)

theorem discrepancy_at (T m t i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] embed (discrepancy T m t i) ≐ qadd (cell (observed T (modulus T m) m t) i zero)
      (embed (trace T (i+(t+m)))) := by
  refine (embedded _ _ _ _ _ _ _ hi (le_refl one)).eqTrans
    ((right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqTrans ?_)
  unfold scalarDot
  refine (GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans (qadd_congr ?_ ?_)
  · refine Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi (le_trans (Common.one_le_succ _) hi)).eqSymm
    unfold scalarDot
    ipra_qsum_congr [hj] with [hi]
    ipra_scope j sh Δ shifting [m,T,t,i]
    have b := lt_of_lt_of_le hj (le_succ_self _)
    have e := (matrix_lookup (window T' m' t') m' (succ m') i' j hi b).eqTrans
      (matrix_lookup _ m' m' _ _ hi hj).eqSymm
    exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr e (lower_entry _ _ _ hj)).eqTrans
      (scalar_body_at _ _ _ _ _).eqSymm)
  · have e := (matrix_lookup (window T m t) m (succ m) i m hi (le_refl _)).eqTrans
      (embed_congr (window_at _ _ _ _ _ hi (le_refl _)))
    have f := (matrix_lookup (Γ := Γ) (monicColumn T m) (succ m) one m zero (le_refl _) (le_refl one)).eqTrans
      ((embed_congr ((coefficient_cell T m m (le_refl _)).eqTrans (top_at T m))).eqTrans embed_one)
    exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr e f).eqTrans
      (GaussianReciprocalHorner.qmul_one_right _ (embed_canonical _)))

export LeanProofs.IPRA.Analysis.RationalProximity (exact_small)

private theorem double_negative (x y : PTm n) :
    Γ ⊢[PRAAx] qsub x (qnegative y) ≐ qadd x y := by
  ipra_gauss_eq

theorem exact_row (T m t i B D : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] distanceBounded (cell (observed T (modulus T m) m t) i zero)
      (qnegative (embed (trace T (i+(t+m))))) B D)
    (pay : Γ ⊢[PRAAx] lt (B*denominatorOf (discrepancy T m t i)) D) :
    Γ ⊢[PRAAx] discrepancy T m t i ≐ scalarZero :=
  exact_small _ _ _ (guard_congr (lookup _ _ _ _ _ _ _ hi (le_refl one))
    (RationalFiniteSum.sum_well_formed _ _ _)) (bound_congr ((double_negative _ _).eqTrans
    (discrepancy_at T m t i hi).eqSymm) (.eqRefl _) (.eqRefl _) h) pay

#print axioms discrepancy_at
#print axioms exact_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
