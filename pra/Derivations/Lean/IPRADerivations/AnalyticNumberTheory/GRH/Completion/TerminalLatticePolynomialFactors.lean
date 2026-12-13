import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePolynomialProduct

/-! Read the corrected element through the separate Gram, gamma
and volume operators, with the exact auxiliary exponent. -/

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

theorem iterate_map (C F G Z r m u : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (h : Γ ⊢[PRAAx] mapped C (action F G m) Z r m) :
    Γ ⊢[PRAAx] mapped C (action F (iterate F G m scalarOne u) m) (power Z r u) r m := by
  ipra_binduct_upto u using [subst_mapped,subst_action,subst_iterate,subst_power]
  · ipra_rw [power_zero] using [subst_mapped]
    exact chain (pre _ _ (unit_action _ _ _ hm)) (identity _ _ _)
  · ipra_step [ih,_hu] with [hm,len,hf,h] using [subst_mapped,subst_action,subst_iterate,
      subst_power,subst_length,subst_rowShape]
    ipra_scope j sh Δ shifting [F,G,Z,r,m]
    ipra_rw [power_succ] using [subst_mapped]
    have a := TerminalIndexedAction.advance F' G' m' scalarOne j hm len hf
    exact chain (compose a ih h) (post _ _ (flip (power_central Z' r' j)))

def factors (U D G V r m u : PTm n) :=
  rightMap (rightMap (value U D r m) (power (value U G r m) r u) r r r) (value U V r m) r r r
ipra_subst factors

theorem corrected (F U b D G V r m u : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (h : Γ ⊢[PRAAx] root F U b r m) :
    Γ ⊢[PRAAx] mapped (columns U b r m) (action F (TerminalCorrectedElement.element F D G V m u) m)
      (factors U D G V r m u) r m := by
  have a := iterate_map _ _ _ _ _ _ u hm len hf (represents _ _ _ G _ _ hm h)
  exact product hm len hf (product hm len hf (represents _ _ _ D _ _ hm h) a)
    (represents _ _ _ V _ _ hm h)

def adjusted (c U D G V r m u : PTm n) :=
  matScale (embed c) (factors U D G V r m u) r r
ipra_subst adjusted

#print axioms iterate_map
#print axioms corrected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePolynomial
