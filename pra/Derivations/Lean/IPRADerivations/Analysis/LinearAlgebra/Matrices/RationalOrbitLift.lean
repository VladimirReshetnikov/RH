import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerLift
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitRank
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleCardinality

/-! # Lift a seed family from one factor of a product group

Tensor with the identity and then use the simultaneous enumeration
of the rows. The proportion of independent columns cannot go down
when passing to the two-sided orbit. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (total args toProduct total_product permutes_product)
open RationalIndependentColumns (selectedRank)
open RationalKroneckerProduct (liftPair subst_liftPair rank_lift_left rank_lift_right)
open RationalMatrixAlgebra (identityMat subst_identityMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f W k r : PTm n}

def liftLeft (q p d f W k : PTm n) :=
  let B := Tuple.total p d f
  liftPair toProduct (args q p d f) (total q p d f) W (identityMat B) (Tuple.total q d f) k B B

def liftRight (q p d f W k : PTm n) :=
  let A := Tuple.total q d f
  liftPair toProduct (args q p d f) (total q p d f) (identityMat A) W A A (Tuple.total p d f) k

ipra_subst liftLeft [subst_liftPair,Simultaneous.subst_args,Simultaneous.subst_total,
  Tuple.subst_total,subst_identityMat]
ipra_subst liftRight [subst_liftPair,Simultaneous.subst_args,Simultaneous.subst_total,
  Tuple.subst_total,subst_identityMat]

def fractionAtLeast (q p d f W k r M : PTm n) :=
  let N := total q p d f
  le (N*r) (M*selectedRank (identityMat N) (orbit W N k (args q p d f)) N (k*N*N))

theorem fraction_left (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (width : Γ ⊢[PRAAx] le r (selectedRank (identityMat (Tuple.total q d f)) W (Tuple.total q d f) k)) :
    Γ ⊢[PRAAx] fractionAtLeast q p d f (liftLeft q p d f W k) (k*Tuple.total p d f)
      r (Tuple.total q d f) := by
  let A := Tuple.total q d f
  let B := Tuple.total p d f
  have size := total_product d f hq hp
  have eq := rank_lift_left W k size (permutes_product d f hq hp)
  have orbit := rank_orbit (liftLeft q p d f W k) (k*B) d f hq hp
  have h := le_trans (mul_le_mul_right B width) (le_congr eq (.eqRefl _) orbit)
  exact le_congr ((show Γ ⊢[PRAAx] A*(r*B) ≐ A*B*r by ipra_ring).eqTrans
    (congrMul size.eqSymm (.eqRefl _))) (.eqRefl _) (mul_le_mul_left A h)

theorem fraction_right (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (width : Γ ⊢[PRAAx] le r (selectedRank (identityMat (Tuple.total p d f)) W (Tuple.total p d f) k)) :
    Γ ⊢[PRAAx] fractionAtLeast q p d f (liftRight q p d f W k) (Tuple.total q d f*k)
      r (Tuple.total p d f) := by
  let A := Tuple.total q d f
  let B := Tuple.total p d f
  have size := total_product d f hq hp
  have eq := rank_lift_right W k size (permutes_product d f hq hp)
  have orbit := rank_orbit (liftRight q p d f W k) (A*k) d f hq hp
  have h := le_trans (mul_le_mul_left A width) (le_congr eq (.eqRefl _) orbit)
  exact le_congr ((show Γ ⊢[PRAAx] B*(A*r) ≐ A*B*r by ipra_ring).eqTrans
    (congrMul size.eqSymm (.eqRefl _))) (.eqRefl _) (mul_le_mul_left B h)

#print axioms fraction_left
#print axioms fraction_right

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
