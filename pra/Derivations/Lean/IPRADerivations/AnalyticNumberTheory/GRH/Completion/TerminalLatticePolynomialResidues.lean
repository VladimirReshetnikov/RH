import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePolynomialFactors

/-! The charge applies to the complete product. Local integrality
of that one matrix suffices, even if some of its factors have poles. -/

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
open TerminalLatticeKrylov (lifted_dilation rows rows_integral columns_integral recovery
  subst_matchesTrace subst_charge sufficient subst_sufficient)
open TerminalTraceRecovery (hankel subst_hankel)
open TerminalIndexedMatrix (lift)
open TerminalLatticeApprox (witness supply)
open RationalMonicScalarNorm (multiplicationMatrix)
open TerminalCorrectedElement (element)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem charge_map (c C F H Z r m : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hh : Γ ⊢[PRAAx] rowShape H m zero) (h : Γ ⊢[PRAAx] mapped C (action F H m) Z r m) :
    Γ ⊢[PRAAx] mapped C (lift (charge c F H m) m) (matScale (embed c) Z r r) r m := by
  have rep : Γ ⊢[PRAAx] same (lift (multiplicationMatrix F H m) m) (action F H m) m m :=
    TerminalInverseColumn.represented _ _ _ hm hf hh
  have a := chain (lifted_dilation c _ _) (matScale_congr (.eqRefl _) rep)
  refine chain (pre C r a) (chain (rightMap_scale_right _ _ _ _ _ _) ?_)
  exact chain (matScale_congr (.eqRefl _) h) (flip (rightMap_scale_left _ _ _ _ _ _))

def tests (p v T c F D G V m u U a b r : PTm n) :=
  matIntegral p U r r ⋏ matIntegral p a one r ⋏ matIntegral p b r one ⋏
    matchesTrace p (succ v) U a b r T m ⋏ root F U b r m ⋏
    matIntegral p (adjusted c U D G V r m u) r r
ipra_subst tests

theorem residues (p v T c F D G V m u U a b r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (h : Γ ⊢[PRAAx] tests p v T c F D G V m u U a b r) :
    Γ ⊢[PRAAx] witness p v (hankel T m) (charge c F (element F D G V m u) m) m := by
  unfold tests at h
  ipra_rcases h as ⟨hu,ha,hb,ht,he,hz⟩
  have y := corrected F U b D G V r m u hm len hf he
  have w := charge_map c _ _ _ _ _ _ hm hf (TerminalCorrectedElement.shaped _ _ _ _ _ _) y
  refine supply _ _ _ _ (rows U a r m) (columns U b r m) (adjusted c U D G V r m u) r _ ?_
  exact .andI (columns_integral _ _ _ _ _ hp hu hb) (.andI (rows_integral _ _ _ _ _ hp hu ha)
    (.andI hz (.andI (exact_near hp w) (recovery _ _ _ _ _ _ _ _ ht))))

#print axioms charge_map
#print axioms residues

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePolynomial
