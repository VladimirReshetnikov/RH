import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitChainList

/-! Recover the chain data from the actual nested keys in the
character estimate. The only external lookup is the representative
of the local index in the global group. -/

set_option autoImplicit false
set_option maxHeartbeats 115000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support subst_dimension subst_support subst_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

def chainInput (p r k s : PTm n) :=
  pairT (support p r k s) (data p (dimension r k) s (blockPayload p r k s (chainForm p r k s)))

def readShape (p s d g l u : PTm n) :=
  let shape := sndT (sndT (sndT u))
  let dims := sndT (sndT shape)
  chainData p (fstT dims) (sndT dims) s d g l

def readInput (p d g l w : PTm n) :=
  let h := sndT w
  readShape p (sndT (fstT h)) d g l (sndT h)

def readPlace (p g t : PTm n) :=
  let y := sndT t
  readInput p (fstT y) g (fstT t) (sndT y)

def reader (G : PTm 2) : PTm 2 :=
  let x := var 1
  let z := sndT x
  let t := sndT (sndT (sndT z))
  readPlace (fstT (fstT z)) (inst2 G (fstT x) z) t

ipra_subst chainInput
ipra_subst readShape
ipra_subst readInput
ipra_subst readPlace

theorem read_shape (p r k s d g l a b c e f : PTm n) :
    Γ ⊢[PRAAx] readShape p s d g l (pairT a (pairT b (pairT c (pairT e (pairT f (pairT r k)))))) ≐
      chainData p r k s d g l := by
  dsimp only [readShape]
  ipra_pair_simp using [subst_chainData]

theorem read_input (p s d g l a b u : PTm n) :
    Γ ⊢[PRAAx] readInput p d g l (pairT a (pairT (pairT b s) u)) ≐ readShape p s d g l u := by
  dsimp only [readInput]
  ipra_pair_simp using [subst_readShape]

theorem read_place (p d g l w : PTm n) :
    Γ ⊢[PRAAx] readPlace p g (pairT l (pairT d w)) ≐ readInput p d g l w := by
  dsimp only [readPlace]
  ipra_pair_simp using [subst_readInput]

theorem read_index (G : PTm 2) (p N L v j t : PTm n) :
    let z := SpreadKrylov.args p N L (pairT v t)
    Γ ⊢[PRAAx] inst2 (reader G) zero (pairT j z) ≐ readPlace p (inst2 G j z) t := by
  intro z
  change Γ ⊢[PRAAx] Syn.subst ![zero,pairT j z] (reader G) ≐ _
  simp only [reader,subst_readPlace,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold z SpreadKrylov.args
  ipra_pair_simp using [subst_readPlace,subst_inst2]

theorem read_key (G : PTm 2) (p r k s d l v j : PTm n) :
    let t := pairT l (pairT d (chainInput p r k s))
    let z := SpreadKrylov.args p (dimension r k) (r+r) (pairT v t)
    Γ ⊢[PRAAx] inst2 (reader G) zero (pairT j z) ≐ chainData p r k s d (inst2 G j z) l := by
  intro t z
  refine (read_index G p (dimension r k) (r+r) v j t).eqTrans
    ((read_place p d (inst2 G j z) l (chainInput p r k s)).eqTrans ?_)
  unfold chainInput data parameters
  refine (read_input _ _ _ _ _ _ _ _).eqTrans ?_
  unfold blockPayload payload radixData blockParams shapeData
  exact read_shape _ _ _ _ _ _ _ _ _ _ _ _

#print axioms read_key

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
