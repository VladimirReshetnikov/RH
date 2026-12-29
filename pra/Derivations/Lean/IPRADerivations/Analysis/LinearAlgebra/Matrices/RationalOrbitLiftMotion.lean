import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalJointNumbering
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitClosedColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitLift
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorMotion
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleTransport

/-! # Translation of a tensor product in simultaneous rank order

Row translation projects to the same two-sided translation in each
factor. Number the columns by those same ranks, allowing a separate
change of order within each factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (total subst_total args factorRank factorModulus factor_lt
  factor_move leftRank rightRank leftRank_lt rightRank_lt toProduct toProduct_at
  permutes_product permutation_range)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPermutationSum (range_at)
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_symm rationalEq_trans rationalEq_of_eq multiply_rationalEq_congr)
open RationalKroneckerProduct (liftPair subst_liftPair liftPair_at kron_lt_mul)
open RationalMatrixAlgebra (cell_congr)
open RationalPermutationSum (permutes subst_permutes)
open RationalTensorPower (stableColumns stableColumns_at subst_stableColumns)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f i j a b W Y x y : PTm n}
  {σ σ' τ τ' : PTm 2}

theorem orbitIndex_lt (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) (ha : Γ ⊢[PRAAx] lt a (total q p d f))
    (hb : Γ ⊢[PRAAx] lt b (total q p d f)) :
    Γ ⊢[PRAAx] lt (orbitIndex (args q p d f) i a b) (total q p d f) :=
  range_at _ _ _ _ (permutation_range true hq hp
    (range_at _ _ _ _ (permutation_range true hq hp hi) ha)) hb

theorem factor_motion (side : Bool) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) (ha : Γ ⊢[PRAAx] lt a (total q p d f))
    (hb : Γ ⊢[PRAAx] lt b (total q p d f)) :
    let r := factorRank side q p d f
    Γ ⊢[PRAAx] r (orbitIndex (args q p d f) i a b) ≐
      Tuple.motion (factorModulus side q p) d f (r i) (r a) (r b) := by
  have t := range_at _ _ _ _ (permutation_range true hq hp hi) ha
  exact (factor_move side true hq hp t hb).eqTrans
    (Tuple.move_congr true _ d f (factor_move side true hq hp hi ha) (.eqRefl _))

private theorem factor_stable (side : Bool) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] stableColumns σ W (factorModulus side q p) d f x)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) (hj : Γ ⊢[PRAAx] lt j (total q p d f))
    (ha : Γ ⊢[PRAAx] lt a (total q p d f)) (hb : Γ ⊢[PRAAx] lt b (total q p d f)) :
    let r := factorRank side q p d f
    let t := fun z => orbitIndex (args q p d f) z a b
    Γ ⊢[PRAAx] rationalEq (cell W (r (t i)) (inst2 σ (r (t j)) x)) (cell W (r i) (inst2 σ (r j) x)) := by
  have e := cell_congr (.eqRefl W) (factor_motion side hq hp hi ha hb)
    (congrInst2 σ (factor_motion side hq hp hj ha hb) (.eqRefl x))
  exact rationalEq_congr e.eqSymm (.eqRefl _) (stableColumns_at h
    (factor_lt side hq hp hi) (factor_lt side hq hp hj) (factor_lt side hq hp ha) (factor_lt side hq hp hb))

theorem liftPair_joint_at (W Y : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hσ : Γ ⊢[PRAAx] permutes σ σ' (Tuple.total q d f) x)
    (hτ : Γ ⊢[PRAAx] permutes τ τ' (Tuple.total p d f) y)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) (hj : Γ ⊢[PRAAx] lt j (total q p d f)) :
    let A := Tuple.total q d f
    let B := Tuple.total p d f
    let V := liftPair toProduct (args q p d f) (total q p d f) W Y A A B B
    let k := inst2 (jointNumber σ τ) j (jointData q p d f x y)
    let l := leftRank q p d f
    let r := rightRank q p d f
    Γ ⊢[PRAAx] rationalEq (cell V i k)
      (multiply (cell W (l i) (inst2 σ (l j) x)) (cell Y (r i) (inst2 τ (r j) y))) := by
  intro A B V k l r
  have ha := range_at _ _ _ _ hσ.andE₁ (leftRank_lt hq hj)
  have hb := range_at _ _ _ _ hτ.andE₁ (rightRank_lt hp hj)
  have eq := (jointNumber_at σ τ x y hq hp hj).eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  have qr := div_mod_unique_at (Common.pos_of_one_le (Tuple.total_pos d f hp)) eq hb
  have hk := lt_congr eq.eqSymm (.eqRefl _) (kron_lt_mul ha hb)
  refine rationalEq_trans (liftPair_at W Y A (permutes_product d f hq hp) (toProduct_at q p d f i)
    hi hk (leftRank_lt hq hi) (rightRank_lt hp hi)) (rationalEq_of_eq ?_)
  exact RationalAlgebra.multiply_congr (cell_congr (.eqRefl _) (.eqRefl _) qr.andE₁)
    (cell_congr (.eqRefl _) (.eqRefl _) qr.andE₂)

theorem orbitClosed_liftPair (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hσ : Γ ⊢[PRAAx] permutes σ σ' (Tuple.total q d f) x)
    (hτ : Γ ⊢[PRAAx] permutes τ τ' (Tuple.total p d f) y)
    (hW : Γ ⊢[PRAAx] stableColumns σ W q d f x)
    (hY : Γ ⊢[PRAAx] stableColumns τ Y p d f y) :
    let A := Tuple.total q d f
    let B := Tuple.total p d f
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] orbitClosed (jointNumber σ τ) (liftPair toProduct u N W Y A A B B)
      N u (jointData q p d f x y) := by
  dsimp only [orbitClosed,orbitClosedRow,orbitClosedPair,orbitClosedAt]
  ipra_enter [hi,hj,ha,hb] with [hq,hp,hσ,hτ,hW,hY] using [subst_total,Simultaneous.subst_args,Tuple.subst_total,
    subst_stableColumns,subst_permutes,subst_jointData,subst_liftPair,subst_cell,subst_orbitIndex,
    subst_inst2,subst_rationalEq]
  refine rationalEq_trans (liftPair_joint_at _ _ hq hp hσ hτ (orbitIndex_lt hq hp hi ha hb)
    (orbitIndex_lt hq hp hj ha hb)) (rationalEq_trans (rationalEq_of_eq ?_)
      (rationalEq_symm (liftPair_joint_at _ _ hq hp hσ hτ hi hj)))
  exact multiply_rationalEq_congr (factor_stable false hq hp hW hi hj ha hb)
    (factor_stable true hq hp hY hi hj ha hb)

#print axioms factor_motion
#print axioms liftPair_joint_at
#print axioms orbitClosed_liftPair

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
