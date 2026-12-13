import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePolynomialPropagation

/-! An exact root realizes multiplication in the defining quotient
as an action on the orbit. The product law composes actions even when
the local space has a different dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePolynomial

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra (matId subst_matId rightMap_id_right_at rightMap_id_left_at same_refl)
open TerminalLatticeKrylov (orbit orbit_zero orbit_succ subst_orbit)
open SpreadCodedMatrixAlgebra (matAdd matAdd_at subst_matAdd matScale matScale_at subst_matScale
  matAdd_congr matScale_congr rightMap_add_left rightMap_add_right rightMap_scale_left rightMap_scale_right)
open GaussianRationalHorner (qzero qadd qmul)
open GaussianPolynomialMultiplicationMatrix (slot slot_range subst_slot)
open GaussianRationalSyntheticDivision (qmul_zero_left qmul_congr qadd_congr)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalFiniteSum (sum subst_sum sum_zero sum_succ)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open TerminalLatticeKrylov (reversed subst_reversed back_at column_at only_zero)
open TerminalLatticeKrylov (agrees commutes certificate relation matchesTrace exact_near
  evaluate existsLocal provide charge)
open TerminalLatticeApprox (factor)
open TerminalIndexedDenominator (digits)
open SpreadCodedMatrixAlgebra (matScale_mul)
open RationalGaussianEmbedding (embed subst_embed)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open TerminalLatticeKrylov (col col_at col_product col_orbit subst_col
  reversed subst_reversed columns subst_columns reverse_product down subst_down
  follows subst_follows transition subst_transition top_power positive stages initial_vector)
open TerminalIndexedAction (action subst_action)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open RationalGaussianEmbedding (scalarOne embed_one)
open RationalMonicSplitProduct (productRemainder subst_productRemainder)
open SpreadCodedMatrixAlgebra (matId_at)
open TerminalLocalRemainder (iterate subst_iterate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem represents (F U b H r m : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] root F U b r m) :
    Γ ⊢[PRAAx] mapped (columns U b r m) (action F H m) (value U H r m) r m := by
  refine chain (reverse_product _ _ _ _)
    (propagate _ _ _ _ _ _ _ _ (intertwine _ _ _ _ _ hm h) (value_central _ _ _ _)
      (stages _ _ _) ?_)
  exact chain (pre _ _ (initial_vector _ _ _ hm)) (flip (on_vector _ _ _ _ _))

theorem compose {C A B Z W R r m : PTm n}
    (e : Γ ⊢[PRAAx] same R (rightMap A B m m m) m m)
    (h : Γ ⊢[PRAAx] mapped C A Z r m) (g : Γ ⊢[PRAAx] mapped C B W r m) :
    Γ ⊢[PRAAx] mapped C R (rightMap Z W r r r) r m := by
  refine chain (pre C r e) (chain (flip (assoc _ _ _ _ _ _ _)) ?_)
  refine chain (post B m h) (chain (assoc _ _ _ _ _ _ _) ?_)
  exact chain (pre Z r g) (flip (assoc _ _ _ _ _ _ _))

theorem product {C F G H Z W r m : PTm n}
    (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (h : Γ ⊢[PRAAx] mapped C (action F G m) Z r m)
    (g : Γ ⊢[PRAAx] mapped C (action F H m) W r m) :
    Γ ⊢[PRAAx] mapped C (action F (productRemainder F G H m) m) (rightMap Z W r r r) r m :=
  compose (TerminalIndexedAction.product _ _ _ _ hm len hf) h g

theorem unit_action (F G m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] same (action F (iterate F G m scalarOne zero) m) (matId m) m m := by
  refine chain (TerminalIndexedAction.start _ _ _ _ hm) ?_
  unfold same row
  ipra_enter [hi,hj] using [subst_matId]
  exact (TerminalIndexedScale.entry _ _ _ _ hi hj).eqTrans ((qmul_congr (.eqRefl _) embed_one).eqTrans
    ((GaussianReciprocalHorner.qmul_one_right _ (GaussianRationalFiberVandermonde.delta_canonical _ _)).eqTrans
      (matId_at _ _ _ hi hj).eqSymm))

theorem identity (C r m : PTm n) : Γ ⊢[PRAAx] mapped C (matId m) (matId r) r m := by
  unfold mapped same row
  ipra_enter [hi,hj] using [subst_rightMap,subst_matId]
  exact (rightMap_id_right_at _ _ _ _ _ hi hj).eqTrans (rightMap_id_left_at _ _ _ _ _ hi hj).eqSymm

#print axioms represents
#print axioms compose
#print axioms product
#print axioms unit_action
#print axioms identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePolynomial
