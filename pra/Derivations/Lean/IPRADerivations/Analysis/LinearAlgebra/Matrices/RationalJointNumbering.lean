import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalCartesianPermutation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalMovedPermutation
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleCardinality

/-! # Column numbering for a product of two tuple groups

Convert a simultaneous rank to its two component ranks, apply the
chosen column permutation of each factor and pack in Cartesian order. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (total args leftRank rightRank rightRank_lt
  toProduct ofProduct toProduct_at total_product permutes_product)
open RationalPermutationSum (cartesian cartesianData subst_cartesianData cartesian_block
  cartesian_permutes permutes subst_permutes undoMoved permutes_moved)
open RationalSignedPairing (moved moved_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f x y i : PTm n} {σ σ' τ τ' : PTm 2}

def jointNumber (σ τ : PTm 2) := moved toProduct (cartesian σ τ)

def jointInverse (σ' τ' : PTm 2) := undoMoved ofProduct (cartesian σ' τ')

def jointData (q p d f x y : PTm n) :=
  pairT (args q p d f) (cartesianData (Tuple.total p d f) x y)

ipra_subst jointData [Simultaneous.subst_args,subst_cartesianData,Tuple.subst_total]

theorem permutes_joint (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hσ : Γ ⊢[PRAAx] permutes σ σ' (Tuple.total q d f) x)
    (hτ : Γ ⊢[PRAAx] permutes τ τ' (Tuple.total p d f) y) :
    Γ ⊢[PRAAx] permutes (jointNumber σ τ) (jointInverse σ' τ') (total q p d f)
      (jointData q p d f x y) := by
  have h := cartesian_permutes (Tuple.total_pos d f hp) hσ hτ
  ipra_rw [(total_product d f hq hp).eqSymm] at h using [subst_permutes]
  exact permutes_moved (permutes_product d f hq hp) h

theorem jointNumber_at (σ τ : PTm 2) (x y : PTm n)
    (_hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    Γ ⊢[PRAAx] inst2 (jointNumber σ τ) i (jointData q p d f x y) ≐
      inst2 σ (leftRank q p d f i) x * Tuple.total p d f + inst2 τ (rightRank q p d f i) y :=
  (moved_at toProduct (cartesian σ τ) i (args q p d f) (cartesianData (Tuple.total p d f) x y)).eqTrans
    ((congrInst2 _ (toProduct_at q p d f i) (.eqRefl _)).eqTrans
      (cartesian_block σ τ _ x y (Tuple.total_pos d f hp) (rightRank_lt hp hi)))

#print axioms permutes_joint
#print axioms jointNumber_at

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
