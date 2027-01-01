import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianKroneckerOperations
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixScaleBound
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixSum

/-! # Right multiplication of rectangular Gaussian matrix sums

A common change of input coordinates can be applied before or after
summation. Each summand may carry its own Gaussian coefficient, which
is unchanged by the change of coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianKroneckerOperations (matZero subst_matZero matZero_at rightMap_zero_left)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra (matAdd matAdd_at subst_matAdd matAdd_congr matScale matScale_congr
  rightMap_add_left rightMap_scale_left sameBit_of_same same_of_sameBit subst_sameBit)
open SpreadMatrixTrace (same row subst_same chain post)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N x y U m k r i : PTm n} {F G : PTm 2}

theorem matrixSum_zero (F : PTm 2) (x m k : PTm n) :
    Γ ⊢[PRAAx] same (matrixSum F zero x m k) (matZero m k) m k := by
  unfold same row
  ipra_enter [hi,hj] using [subst_matrixSum,subst_matZero]
  exact (matrixSum_zero_at F _ hi hj).eqTrans (matZero_at _ _ _ _ hi hj).eqSymm

theorem matrixSum_succ (F : PTm 2) (N x m k : PTm n) :
    Γ ⊢[PRAAx] same (matrixSum F (succ N) x m k)
      (matAdd (matrixSum F N x m k) (inst2 F N x) m k) m k := by
  unfold same row
  ipra_enter [hi,hj] using [subst_matrixSum,subst_matAdd,subst_inst2]
  exact (matrixSum_succ_at F _ _ hi hj).eqTrans (matAdd_at _ _ _ _ _ _ hi hj).eqSymm

def eachRightMap (F G : PTm 2) (N x y U m k r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    same (rightMap (inst2 F (var 0) (Syn.shift x)) (Syn.shift U)
      (Syn.shift m) (Syn.shift k) (Syn.shift r))
      (inst2 G (var 0) (Syn.shift y)) (Syn.shift m) (Syn.shift r))

ipra_subst eachRightMap [subst_same,subst_rightMap,subst_inst2]

theorem eachRightMap_at (h : Γ ⊢[PRAAx] eachRightMap F G N x y U m k r)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] same (rightMap (inst2 F i x) U m k r) (inst2 G i y) m r := by
  ipra_elim h at i with [hi] using [eachRightMap,subst_same,subst_rightMap,subst_inst2]

theorem matrixSum_rightMap (h : Γ ⊢[PRAAx] eachRightMap F G N x y U m k r) :
    Γ ⊢[PRAAx] same (rightMap (matrixSum F N x m k) U m k r) (matrixSum G N y m r) m r := by
  apply same_of_sameBit
  ipra_induct_upto N (trivial) using [subst_sameBit,subst_rightMap,subst_matrixSum]
  · exact sameBit_of_same (ipra_chain chain with SpreadMatrixTrace.flip [post U r (matrixSum_zero F x m k),
      rightMap_zero_left U m k r, ← matrixSum_zero G y m r])
  · ipra_step [ih,hi] with [h] using [subst_sameBit,subst_rightMap,subst_matrixSum,subst_eachRightMap]
    ipra_scope t sh Δ shifting [x,y,U,m,k,r]
    exact sameBit_of_same (ipra_chain chain with SpreadMatrixTrace.flip [post U' r' (matrixSum_succ F t x' m' k'),
      rightMap_add_left _ _ _ _ _ _,
      matAdd_congr (same_of_sameBit ih) (eachRightMap_at h hi), ← matrixSum_succ G t y' m' r'])

theorem matScale_rightMap_of_same (c : PTm n) {A B : PTm n}
    (h : Γ ⊢[PRAAx] same (rightMap A U m k r) B m r) :
    Γ ⊢[PRAAx] same (rightMap (matScale c A m k) U m k r) (matScale c B m r) m r :=
  chain (rightMap_scale_left c A U m k r) (matScale_congr (.eqRefl _) h)

theorem eachRightMap_scaledBody (H : PTm 2) (z : PTm n)
    (h : Γ ⊢[PRAAx] eachRightMap F G N x y U m k r) :
    Γ ⊢[PRAAx] eachRightMap (scaledBody F H) (scaledBody G H) N
      (pairT (pairT z x) (pairT m k)) (pairT (pairT z y) (pairT m r)) U m k r := by
  unfold eachRightMap
  ipra_enter [hi] with [h] using [subst_same,subst_rightMap,subst_inst2,subst_eachRightMap]
  ipra_scope t sh Δ shifting [z,x,y,m,k,r]
  ipra_rw [scaledBody_at F H t z' x' m' k',scaledBody_at G H t z' y' m' r']
    using [subst_same,subst_rightMap]
  exact matScale_rightMap_of_same _ (eachRightMap_at h hi)

theorem matrixSum_scaledBody_rightMap (H : PTm 2) (z : PTm n)
    (h : Γ ⊢[PRAAx] eachRightMap F G N x y U m k r) :
    Γ ⊢[PRAAx] same
      (rightMap (matrixSum (scaledBody F H) N (pairT (pairT z x) (pairT m k)) m k) U m k r)
      (matrixSum (scaledBody G H) N (pairT (pairT z y) (pairT m r)) m r) m r :=
  matrixSum_rightMap (eachRightMap_scaledBody H z h)

#print axioms subst_eachRightMap
#print axioms matrixSum_zero
#print axioms matrixSum_succ
#print axioms eachRightMap_at
#print axioms matrixSum_rightMap
#print axioms matScale_rightMap_of_same
#print axioms eachRightMap_scaledBody
#print axioms matrixSum_scaledBody_rightMap

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
