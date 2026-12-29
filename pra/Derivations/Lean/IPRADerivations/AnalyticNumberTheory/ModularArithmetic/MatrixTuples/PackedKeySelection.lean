import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCellSelection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedListedFrameKeys

/-! # Reading a scaled cell at a common index

A matching index decides the cell indicator and the high signature
test on both sides. The signed coefficients can still differ. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 21500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (integralRect isEq isEq_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p a k m h z d y W T j X Y : PTm n}

def pieceSource (p a k m z X : PTm n) :=
  let c := a+one
  let b := shearCandidateWidth p a c m z
  sourceKey p a k (shearCandidateB p a c m z) (shearCandidateC p a c m z)
    (shearCandidateD p a c m z) (shearCandidateU p a c m z) m b (monus m b) X

ipra_subst pieceSource [subst_sourceKey,subst_shearCandidateWidth,subst_shearCandidateB,
  subst_shearCandidateC,subst_shearCandidateD,subst_shearCandidateU,subst_ap2]

def pieceTarget (p a k m z X : PTm n) :=
  let c := a+one
  let b := shearCandidateWidth p a c m z
  targetKey p a k (shearCandidateB p a c m z) (shearCandidateC p a c m z)
    (shearCandidateD p a c m z) (shearCandidateU p a c m z) m b (monus m b) X

ipra_subst pieceTarget [subst_targetKey,subst_shearCandidateWidth,subst_shearCandidateB,
  subst_shearCandidateC,subst_shearCandidateD,subst_shearCandidateU,subst_ap2]

theorem pieceClass.cellSelection_eq (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j)
    (ix : Γ ⊢[PRAAx] integralRect p X m m) (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (depth : Γ ⊢[PRAAx] le (a+(a+pieceDepth a)) k)
    (eq : Γ ⊢[PRAAx] pieceSource p a k m z X ≐ pieceTarget p a k m z Y) :
    Γ ⊢[PRAAx] cellSelection p a m z j Y ≐ isEq (localPack p (a+pieceDepth a) m m X) j := by
  have f := c.andE₂.andE₂.andE₂.andE₁.andE₁
  ipra_obtain ⟨iz,code,_⟩ := frameKeys_recover zero hp f ix iy depth eq
  have ok := (pieceIntegralBit_iff p a m z Y).iffMpr iz
  exact (congrMul ok (isEq_congr code.eqSymm (.eqRefl j))).eqTrans (IPRA.one_mul _)

theorem pieceClass.listedValue_eq (G : PTm 2) (L u v : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j)
    (ix : Γ ⊢[PRAAx] integralRect p X m m) (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (eq : let k := signatureDepth a m h
      Γ ⊢[PRAAx] pieceSource p a k m z X ≐ pieceTarget p a k m z Y) :
    Γ ⊢[PRAAx] listedValue G p a m h L u X v ≐ listedValue G p a m h L u Y v :=
  listedValue.of_frameKeys (a := a) (h := h) G L u v hp c.andE₂.andE₂.andE₂.andE₁.andE₁ ix iy eq

#print axioms pieceClass.cellSelection_eq
#print axioms pieceClass.listedValue_eq

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
