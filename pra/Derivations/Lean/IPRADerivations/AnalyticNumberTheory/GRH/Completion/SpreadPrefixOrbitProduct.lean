import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPrefixOrbitFrame
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianVandermondeCompletionElimination
import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticCoefficientValues

/-! Multiplication by the rectangular inclusion selects the original prefix, up to rational recoding. Multiplying by a second matrix absorbs the recoding for arbitrary entry programs. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPrefixOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalar_body_at subst_scalarData)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRankNullityCriterion (reader reader_at)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianTranslatedNonconstant (recode)
open GaussianVandermondeCompletionElimination (delta_symm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prefix_at (A d m r i : PTm n) (h : Γ ⊢[PRAAx] le m d)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] scalarDot A (inclusion d m) d r i ≐ recode (cell A r i) := by
  refine (GaussianRationalFiniteSum.sum_congr_bounded scalarBody
    (GaussianRationalMatrixFiniteSums.deltaBody reader) d _ (pairT i (entry A r)) ?_).eqTrans ?_
  · ipra_enter [hj] with [hi] using [subst_inclusion,subst_entry,subst_scalarData]
    have e := (at_entry _ _ _ _ hj hi).eqTrans (delta_symm _ _)
    exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) e).eqTrans
      ((qmul_commutative _ _).eqTrans (term_delta _ _ _).eqSymm))
  · simpa only [GaussianRationalMatrixFiniteSums.deltaSum,reader_at,cell] using
      GaussianRationalMatrixFiniteSums.sum_delta (Γ := Γ) reader d i (entry A r) (le_trans hi h)

theorem transport (T : PTm 3) (v d m x B k r j : PTm n)
    (h : Γ ⊢[PRAAx] le m d) (hr : Γ ⊢[PRAAx] lt r v) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] scalarDot (table T v m x) B m r j ≐
      scalarDot (table T v d x) (rightMap (inclusion d m) B d m k) d r j := by
  let A := table T v d x
  refine Prf.eqTrans (t := scalarDot (rightMap A (inclusion d m) v d m) B m r j) ?_
    ((right_map_cell _ _ _ _ _ _ _ hr hj).eqSymm.eqTrans
      ((right_map_assoc_at A (inclusion d m) B v d m k r j hr hj).eqTrans
        (right_map_cell _ _ _ _ _ _ _ hr hj)))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hr,h] using [A,subst_table,subst_scalarData,subst_rightMap,subst_inclusion]
  have a := (table_lookup T _ _ (Syn.shift x) _ _ hr hi).eqTrans
    (table_lookup T _ _ _ _ _ hr (le_trans hi h)).eqSymm
  have b := (right_map_cell (table T (Syn.shift v) (Syn.shift d) (Syn.shift x)) (inclusion _ _) _ _ _ _ _ hr hi).eqTrans
    (prefix_at _ _ _ _ _ h hi)
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr a (.eqRefl _)).eqTrans ((qmul_recode_left _ _).eqSymm.eqTrans
      ((qmul_congr b.eqSymm (.eqRefl _)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)))

#print axioms prefix_at
#print axioms transport

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPrefixOrbit
