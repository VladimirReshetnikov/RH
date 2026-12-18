import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSampleBlocks

/-! # Read the entries of a sample block from its two group elements

The arbitrary common origin in the construction of the block
cancels out of the relative permutation. -/

set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm)
open Simultaneous
open Simultaneous.Samples (size length data place locate common_difference coset_outward place_difference)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f x y i j : PTm n} {K : PTm 2}

theorem sampleBlock_locate (c : PTm 2) (v : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (pos : Γ ⊢[PRAAx] le one (size K p d f y))
    (hi : Γ ⊢[PRAAx] lt i (length K q p d f x y))
    (hj : Γ ⊢[PRAAx] lt j (length K q p d f x y)) :
    let t := data q p d f x y
    let s := inst2 (locate K) i t
    let r := inst2 (locate K) j t
    let g := inst2 (permutation true) s (pairT r (args q p d f))
    Γ ⊢[PRAAx] rationalEq (cell (sampleBlock K c q p d f x y v) i j) (inst2 c g v) := by
  have hz := total_pos d f hq hp
  have a := (coset_outward hq hp pos hz hi).andE₁
  have b := (coset_outward hq hp pos hz hj).andE₁
  have e := (common_difference hq hp a b hz).eqTrans
    (congrInst2 _ (place_difference hq hp pos hz hi)
      (Common.congrPairT (place_difference hq hp pos hz hj) (.eqRefl _)))
  exact rationalEq_trans (rationalEq_symm (sampleBlock_at c v hq hp pos hz hi hj))
    (rationalEq_of_eq (congrInst2 c e (.eqRefl v)))

#print axioms sampleBlock_locate

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
