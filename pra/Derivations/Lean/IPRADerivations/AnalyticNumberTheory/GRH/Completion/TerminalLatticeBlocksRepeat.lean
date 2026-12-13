import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassTensorProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePolynomialEndpoint

/-! Act on all columns at once by repeating a square matrix on
the diagonal. The local entries stay integral at the same prime. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra (matId subst_matId matId_at matId_canonical same_refl rightMap_id_left)
open SpreadCodedPAdicIntegrality (matIntegral_matId qDivisible_qmul matDivisible_congr_exp)
open GaussianRationalHorner (qmul qadd qzero subst_qmul)
open GaussianRationalFiberVandermonde (delta delta_canonical)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalSyntheticDivision (qone qzero_canonical qone_canonical qmul_congr qmul_zero_left
  qmul_zero_right qadd_congr)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianReciprocalHorner (qmul_one_right)
open SpreadNeighborKronecker (kron subst_kron outer inner)
open SpreadNeighborTraceReduction (tensor_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def repeatMatrix (A r : PTm n) := kron (matId r) A r r r r
ipra_subst repeatMatrix

theorem at_index (A r i j : PTm n) (hr : Γ ⊢[PRAAx] le one r)
    (hi : Γ ⊢[PRAAx] lt i (r*r)) (hj : Γ ⊢[PRAAx] lt j (r*r)) :
    Γ ⊢[PRAAx] cell (repeatMatrix A r) i j ≐
      qmul (delta (quo i r) (quo j r)) (cell A (rem i r) (rem j r)) :=
  (SpreadNeighborKronecker.read _ _ hi hj).eqTrans
    (qmul_congr (matId_at _ _ _ (outer hr hi) (outer hr hj)) (.eqRefl _))

theorem repeat_same {A B r : PTm n} (hr : Γ ⊢[PRAAx] le one r)
    (h : Γ ⊢[PRAAx] same A B r r) :
    Γ ⊢[PRAAx] same (repeatMatrix A r) (repeatMatrix B r) (r*r) (r*r) := by
  unfold same row
  ipra_enter [hi,hj] with [hr,h] using [subst_same,subst_repeatMatrix]
  ipra_scope [i,j] sh Δ
  exact (at_index _ _ _ _ hr hi hj).eqTrans
    ((qmul_congr (.eqRefl _) (read h (inner i hr) (inner j hr))).eqTrans
      (at_index _ _ _ _ hr hi hj).eqSymm)

theorem repeat_integral (p A r : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] le one r)
    (h : Γ ⊢[PRAAx] matIntegral p A r r) :
    Γ ⊢[PRAAx] matIntegral p (repeatMatrix A r) (r*r) (r*r) := by
  refine matDivisible_congr_exp (zero_add zero) ?_
  unfold matDivisible matDivisibleRow
  ipra_enter [hi,hj] with [hp,hr,h] using [Fermat.subst_prime,subst_matIntegral,subst_repeatMatrix]
  ipra_scope [i,j] sh Δ shifting [A,r]
  have a := matDivisible_at (matIntegral_matId _ _ hp) (outer hr hi) (outer hr hj)
  exact qDivisible_congr _ _ (SpreadNeighborKronecker.read (matId r') A' hi hj).eqSymm
    (qDivisible_qmul hp a (matDivisible_at h (inner i hr) (inner j hr)))

theorem repeat_product (A B r : PTm n) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] same (repeatMatrix (rightMap A B r r r) r)
      (rightMap (repeatMatrix A r) (repeatMatrix B r) (r*r) (r*r) (r*r)) (r*r) (r*r) := by
  unfold same row
  ipra_enter [hi,hj] with [hr] using [subst_rightMap,subst_repeatMatrix]
  have e := read (rightMap_id_left _ _ _ (matId_canonical _)) (outer hr hi) (outer hr hj)
  exact (SpreadNeighborKronecker.read _ _ hi hj).eqTrans
    ((qmul_congr e.eqSymm (.eqRefl _)).eqTrans (tensor_product _ _ _ _ hr hi hj).eqSymm)

#print axioms at_index
#print axioms repeat_same
#print axioms repeat_integral
#print axioms repeat_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks
