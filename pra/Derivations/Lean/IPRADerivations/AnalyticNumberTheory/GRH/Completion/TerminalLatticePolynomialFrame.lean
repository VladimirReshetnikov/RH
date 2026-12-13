import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePolynomialColumns

/-! Read the trace using the image of the unit vector. The ith
basis operator must commute with U and send b to the ith unit column,
as right multiplication does in the regular representation. -/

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
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open SpreadCodedPAdicIntegrality (qIntegral_qone matIntegral_matId qDivisible_congr)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalFiberVandermonde (subst_table)
open SpreadMatrixTrace (tr subst_tr diagonal_at)
open SpreadCodedMatrixAlgebra (rightMap_canonical canonical_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def columnLaw (U b E r i : PTm n) :=
  central U (entry E i) r ⋏
    same (rightMap (entry E i) b r r one) (col (matId r) r i) r one

def frame (U b E r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    columnLaw (Syn.shift U) (Syn.shift b) (Syn.shift E) (Syn.shift r) (var 0))

ipra_subst columnLaw
ipra_subst frame [Syn.subst_shift,Syn.shift_subst]

theorem frame_at {U b E r i : PTm n} (h : Γ ⊢[PRAAx] frame U b E r)
    (hi : Γ ⊢[PRAAx] lt i r) : Γ ⊢[PRAAx] columnLaw U b E r i := by
  ipra_elim h at i with [hi] using [frame,subst_columnLaw]

theorem frame_power (U b E r i j : PTm n) (hi : Γ ⊢[PRAAx] lt i r)
    (h : Γ ⊢[PRAAx] frame U b E r) :
    Γ ⊢[PRAAx] same (rightMap (entry E i) (orbit U b r j) r r one) (col (power U r j) r i) r one := by
  have a := frame_at h hi
  ipra_binduct_upto j using [subst_same,subst_rightMap,subst_col,subst_power,subst_orbit]
  · ipra_rw [orbit_zero,power_zero] using [subst_same,subst_rightMap,subst_col]
    exact a.andE₂
  · ipra_step [ih,_hj] with [hi,a] using [subst_same,subst_rightMap,subst_entry,subst_columnLaw,
      subst_power,subst_orbit,subst_col]
    ipra_scope k sh Δ shifting [U,b,r]
    ipra_rw [orbit_succ,power_succ] using [subst_same,subst_rightMap,subst_col]
    refine chain (flip (assoc _ _ _ _ _ _ _)) (chain (post (orbit U' b' r' k) one (flip a.andE₁)) ?_)
    exact chain (assoc _ _ _ _ _ _ _) (chain (pre _ _ ih) (flip (col_product _ _ _ _ _ _ hi)))

#print axioms frame_at
#print axioms frame_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePolynomial
