import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePolynomialSum

/-! Read one term of the polynomial on a vector. The factor of
the identity from degree zero disappears under scalar multiplication. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (U b B r m i : PTm n) := scalarData (reversed U b r m) B i zero
ipra_subst data

theorem term_entry (U b B r m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i r)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (rightMap (term U B r m j) b r r one) i zero ≐
      inst2 scalarBody j (data U b B r m i) := by
  have ht := le_refl (Γ := Γ) (one : PTm n)
  have e := (read (power_on U b r (slot m j)) hi ht).eqTrans (rightMap_id_left_at _ _ _ _ _ hi ht)
  have w := (back_at (TerminalLatticeKrylov.columns U b r m) r m i j hi hj).eqTrans
    (column_at _ _ _ _ _ _ hi (slot_range _ _ hj))
  refine (read (rightMap_scale_left _ _ _ _ _ _) hi ht).eqTrans ((matScale_at _ _ _ _ _ _ hi ht).eqTrans ?_)
  refine (qmul_congr (.eqRefl _) e).eqTrans ((qmul_recode_right _ _).eqTrans ?_)
  exact (qmul_commutative _ _).eqTrans ((qmul_congr w.eqSymm (.eqRefl _)).eqTrans
    (scalar_body_at _ _ _ _ _).eqSymm)

theorem first_entry (U b B r m i : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] cell (rightMap (accum U B r m zero) b r r one) i zero ≐
      sum scalarBody zero (data U b B r m i) := by
  ipra_rw [accum_zero] using [subst_cell,subst_rightMap]
  exact (read (rightMap_scale_left _ _ _ _ _ _) hi (le_refl one)).eqTrans
    ((matScale_at _ _ _ _ _ _ hi (le_refl one)).eqTrans
      ((qmul_zero_left _).eqTrans (GaussianRationalFiniteSum.sum_zero _ _).eqSymm))

#print axioms term_entry
#print axioms first_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePolynomial
