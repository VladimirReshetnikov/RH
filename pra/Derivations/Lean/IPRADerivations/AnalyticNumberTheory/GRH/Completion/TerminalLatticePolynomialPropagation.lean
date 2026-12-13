import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePolynomialRoot

/-! Carry the exact action along the multiplication stages. This
version allows rational coefficients at every intermediate stage,
including factors that become integral only after multiplication. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tested (D A Z U b r m j : PTm n) :=
  same (rightMap D (col A m j) r m one) (rightMap Z (orbit U b r j) r r one) r one
ipra_subst tested

theorem along (D A M U Z b r m j : PTm n)
    (e : Γ ⊢[PRAAx] same (rightMap D M r m m) (rightMap U D r r m) r m)
    (g : Γ ⊢[PRAAx] central U Z r) (f : Γ ⊢[PRAAx] follows A M m)
    (h : Γ ⊢[PRAAx] same (rightMap D (col A m zero) r m one) (rightMap Z b r r one) r one)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] tested D A Z U b r m j := by
  ipra_binduct_upto j using [subst_tested]
  · unfold tested
    ipra_rw [orbit_zero] using [subst_same,subst_rightMap]
    exact h
  · ipra_step [ih,hi] with [hj,e,g,f] using [subst_tested,subst_same,subst_rightMap,subst_central,subst_follows]
    ipra_scope i sh Δ shifting [D,A,M,U,Z,b,r,m]
    have hnext := le_trans (Order.succ_le_succ hi) hj
    ipra_specialize f at i as a with [hnext] using [follows,subst_same,subst_rightMap,subst_col]
    unfold tested
    ipra_rw [orbit_succ] using [subst_same,subst_rightMap]
    let x := col A' m' i
    let y := orbit U' b' r' i
    refine chain (pre D' r' a) (chain (flip (assoc D' M' x r' m' m' one)) ?_)
    refine chain (post x one e) (chain (assoc U' D' x r' r' m' one) ?_)
    refine chain (pre U' r' ih) (chain (flip (assoc U' Z' y r' r' r' one)) ?_)
    exact chain (post y one g) (assoc _ _ _ _ _ _ _)

def mapped (C A Z r m : PTm n) :=
  same (rightMap C A r m m) (rightMap Z C r r m) r m
ipra_subst mapped

theorem propagate (D A M U Z b r m : PTm n)
    (e : Γ ⊢[PRAAx] same (rightMap D M r m m) (rightMap U D r r m) r m)
    (g : Γ ⊢[PRAAx] central U Z r) (f : Γ ⊢[PRAAx] follows A M m)
    (h : Γ ⊢[PRAAx] same (rightMap D (col A m zero) r m one) (rightMap Z b r r one) r one) :
    Γ ⊢[PRAAx] same (rightMap D A r m m) (rightMap Z (columns U b r m) r r m) r m := by
  unfold same row
  ipra_enter [hi,hj] with [e,g,f,h] using [subst_rightMap,subst_same,subst_central,subst_follows,
    subst_col,subst_columns]
  ipra_scope [i,j] sh Δ shifting [D,A,U,Z,b,r,m]
  have a := along _ _ _ _ _ _ _ _ _ e g f h hj
  have z := chain (col_product Z' (columns U' b' r' m') r' r' m' j hj) (pre Z' r' (col_orbit _ _ _ _ _ hj))
  have w := chain (col_product D' A' r' m' m' j hj) (chain a (flip z))
  exact (col_at _ _ _ _ _ hi (le_refl one)).eqSymm.eqTrans
    ((read w hi (le_refl one)).eqTrans (col_at _ _ _ _ _ hi (le_refl one)))

#print axioms along
#print axioms propagate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePolynomial
