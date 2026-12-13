import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeJointDilation

/-! Compute one rational table of mixed targets from the original
Hankel matrix and the uncharged multiplication matrix. Local
weighting recovers each charged rational moment as an equality of
normalized codes, so it also preserves the exact denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open TerminalLatticeMixed (orbit subst_orbit exactMoment subst_exactMoment)
open TerminalIndexedLattice (walk subst_walk start)
open TerminalIndexedMatrix (lift subst_lift lift_product)
open TerminalIndexSplit (dilate subst_dilate)
open TerminalLatticeKrylov (lifted_dilation)
open TerminalLatticeApprox (lift_canonical)
open TerminalIndexedCompanion (unit subst_unit)
open SpreadCodedMatrixAlgebra (matScale matScale_mul matScale_one matScale_congr matScale_at subst_matScale
  rightMap_scale_left rightMap_scale_right)
open RationalGaussianEmbedding (embed embed_multiply subst_embed embed_congr embed_one)
open RationalScalarPowerGaussianEmbedding (power subst_power power_zero power_succ)
open RationalArithmetic (multiply)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalTraceRecovery (hankel)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalMonicScalarNorm (multiplicationMatrix subst_multiplicationMatrix)
open TerminalLatticeMixed (action)
open RationalArithmetic (guard_congr multiply_guard)
open RationalMatrixProductDeterminant (product_cell)
open RationalNormalForm (wellFormed)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def targetBody : PTm 3 :=
  let t := fstT (var 2)
  let m := sndT (sndT (var 2))
  exactMoment t (orbit (fstT (sndT (var 2))) m (var 1)) m (var 0)

def targets (T F G m L : PTm n) :=
  table targetBody m L (pairT T (pairT (multiplicationMatrix F G m) m))

ipra_subst targets [GaussianRationalFiberVandermonde.subst_table]

theorem target_at (T F G m L i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] cell (targets T F G m L) i j ≐
      exactMoment T (orbit (multiplicationMatrix F G m) m j) m i := by
  refine (table_lookup targetBody m L _ _ _ hi hj).eqTrans ?_
  ipra_eval [targetBody,subst_exactMoment,subst_orbit]

theorem exact_well_formed (T Z m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] wellFormed (exactMoment T Z m i) :=
  guard_congr (product_cell _ _ _ _ _ hi (le_trans (Common.one_le_succ _) hi))
    (RationalFiniteSum.sum_well_formed _ _ _)

theorem exact_entry (T Z m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] embed (exactMoment T Z m i) ≐
      cell (rightMap (lift (hankel T m) m) (lift Z m) m m m) i zero := by
  have hm := le_trans (Common.one_le_succ _) hi
  exact (matrix_lookup _ _ _ _ _ hi hm).eqSymm.eqTrans (read (lift_product _ _ _) hi hm)

theorem exact_scale (T c A m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] multiply (power c j) (exactMoment T (orbit A m j) m i) ≐
      exactMoment T (orbit (dilate c A m) m j) m i := by
  have hm := le_trans (Common.one_le_succ _) hi
  have h := chain (pre (lift (hankel T m) m) m (orbit_scale (Γ := Γ) c A m j))
    (rightMap_scale_right _ _ _ _ _ _)
  refine canonical_equal_of_embedding _ _ (multiply_guard _ _) (exact_well_formed _ _ _ _ hi) ?_
  exact (embed_multiply _ _).eqTrans ((qmul_congr (.eqRefl _) (exact_entry _ _ _ _ hi)).eqTrans
    ((matScale_at _ _ _ _ _ _ hi hm).eqSymm.eqTrans
      ((read h hi hm).eqSymm.eqTrans (exact_entry _ _ _ _ hi).eqSymm)))

theorem charged_target (T c F G m L i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] multiply (power c j) (cell (targets T F G m L) i j) ≐
      exactMoment T (orbit (action c F G m) m j) m i :=
  (RationalAlgebra.multiply_congr (.eqRefl _) (target_at _ _ _ _ _ _ _ hi hj)).eqTrans
    (exact_scale _ _ _ _ _ _ hi)

#print axioms target_at
#print axioms exact_well_formed
#print axioms exact_entry
#print axioms exact_scale
#print axioms charged_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint
