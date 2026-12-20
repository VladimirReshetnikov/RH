import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithPairCount

/-! Test for a pair of mutually inverse maps by ranging over the
two lists already filtered by the trace and integrality conditions.
Both products are checked on every cell. -/

set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianMatrixTransport (divideMap transport subst_transport subst_divideMap)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same)
open SpreadNeighborSplitChart (halfRank)
open SpreadNeighborSplitWeak (width)
open SpreadCodedTraceFamily (codedRealify subst_codedRealify)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel eqK)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y N : PTm n}

def rawMap (c W y i : PTm n) :=
  let w := sel (eqK pairTest accepted) i (volume c W) y
  let N := two*W
  transport (fstT (sndT y))
    (divideMap (codedRealify (readA c W w) (readB c W w) W) c N) (sndT (sndT y)) N

ipra_subst rawMap [subst_transport,subst_divideMap,subst_codedRealify,subst_readA,subst_readB,
  sel,Foundations.BoundedReflection.wit,subst_volume]

theorem raw_map (s e p k q l i : PTm n) :
    Γ ⊢[PRAAx] rawMap (p*q) (halfRank s e) (arguments s e p k q l) i ≐
      mapAt s e p k q l i := by
  have r (a x u v t : PTm n) :
      Γ ⊢[PRAAx] transport (fstT (sndT (pairT a (pairT u v)))) x
        (sndT (sndT (pairT a (pairT u v)))) t ≐ transport u x v t := by
    ipra_rw* [snd_pair,fst_pair] using [subst_transport]
  exact r _ _ _ _ _

def inverseBits (X Y N : PTm n) :=
  pairT (sameBit (rightMap X Y N N N) (matId N) N N)
    (sameBit (rightMap Y X N N N) (matId N) N N)

def inversePair (X Y N : PTm n) :=
  same (rightMap X Y N N N) (matId N) N N ⋏ same (rightMap Y X N N N) (matId N) N N

ipra_subst inverseBits [subst_sameBit,subst_rightMap,subst_matId]

theorem inverse_of_bits (h : Γ ⊢[PRAAx] inverseBits X Y N ≐ pairT one one) :
    Γ ⊢[PRAAx] inversePair X Y N :=
  .andI (same_of_sameBit ((fst_pair _ _).eqSymm.eqTrans ((congrFst h).eqTrans (fst_pair _ _))))
    (same_of_sameBit ((snd_pair _ _).eqSymm.eqTrans ((congrSnd h).eqTrans (snd_pair _ _))))

theorem bits_of_inverse (h : Γ ⊢[PRAAx] inversePair X Y N) :
    Γ ⊢[PRAAx] inverseBits X Y N ≐ pairT one one :=
  congrPairT (sameBit_of_same h.andE₁) (sameBit_of_same h.andE₂)

def inverseTrial (c d W y z w : PTm n) :=
  let b := rank (eqK pairTest accepted) (volume d W) z
  inverseBits (rawMap c W y (quo w b)) (rawMap d W z (rem w b)) (two*W)

ipra_subst inverseTrial [subst_inverseBits,subst_rawMap,rank,subst_volume,quo,rem]

def inverseTest : PTm 2 :=
  let x := fstT (var 1)
  let t := sndT (var 1)
  inverseTrial (fstT x) (fstT (sndT x)) (sndT (sndT x)) (fstT t) (sndT t) (var 0)

def inverseArgs (s e p k q l : PTm n) :=
  pairT (pairT (p*q) (pairT (q*p) (halfRank s e)))
    (pairT (arguments s e p k q l) (arguments s e q l p k))

theorem inverse_test (s e p k q l w : PTm n) :
    let b := mapCount s e q l p k
    Γ ⊢[PRAAx] inst2 inverseTest w (inverseArgs s e p k q l) ≐
      inverseBits (mapAt s e p k q l (quo w b)) (mapAt s e q l p k (rem w b)) (width s e) := by
  intro b
  have h (c d W y z : PTm n) :
      Γ ⊢[PRAAx] inst2 inverseTest w (pairT (pairT c (pairT d W)) (pairT y z)) ≐
        inverseTrial c d W y z w := by
    ipra_eval [inverseTest,subst_inverseTrial]
  refine (h _ _ _ _ _).eqTrans ?_
  have g {a b c d t : PTm n} (x : Γ ⊢[PRAAx] a ≐ b) (y : Γ ⊢[PRAAx] c ≐ d) :
      Γ ⊢[PRAAx] inverseBits a c t ≐ inverseBits b d t := by
    ipra_rw [x,y] using [subst_inverseBits]
  exact g (t := width s e) (raw_map s e p k q l (quo w b)) (raw_map s e q l p k (rem w b))

#print axioms raw_map
#print axioms inverse_of_bits
#print axioms bits_of_inverse
#print axioms inverse_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
