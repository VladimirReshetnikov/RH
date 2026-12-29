import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSignatureGrouping
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTraceTail

/-! # The signature test can delete only tail terms

Represent each term by a local matrix. For the prefix it suffices
that these are units with the listed signatures. The later terms
may collide with any prefix signature. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 29800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open RationalFiniteSum (tailMask)
open RationalMatrixValuation (traceSignature subst_traceSignature)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G K : PTm 2}
  {p a m h L z N u R x : PTm n}

def signaturePrefix (G K : PTm 2) (p a m h L z N u : PTm n) :=
  let P := Syn.shift p
  let M := Syn.shift m
  let A := Syn.shift a
  let Y := inst2 K (var 0) (Syn.shift u)
  Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (var 0) (Syn.shift L) ⟶
    frameTest P M M (localPack P one M M Y) ≐ one ⋏
    traceSignature P (signatureDepth A M (Syn.shift h)) M (M+A) Y ≐ inst2 (highKey G) (var 0) (Syn.shift z))

ipra_subst signaturePrefix [Syn.shift_subst,Syn.subst_shift,subst_frameTest,subst_localPack,
  subst_inst2,subst_traceSignature,subst_signatureDepth]

theorem signaturePrefix.local (a h u R x : PTm n)
    (rows : Γ ⊢[PRAAx] expansionRows (localFamily G) p m L N (readingContext p a m h u R x)) :
    let z := readingContext p a m h u R x
    Γ ⊢[PRAAx] signaturePrefix G (localFamily G) p a m h L z N z := by
  dsimp only [signaturePrefix]
  ipra_enter [hi,hj] using [subst_frameTest,subst_localPack,subst_inst2,subst_traceSignature,
    subst_signatureDepth,subst_readingContext]
  have t := (rows.allOpen.wk.wk.impE hi).andE₁.impE hj
  simp only [Syn.shift,subst_readingContext] at t
  refine .andI t ?_
  ipra_rw [localFamily_at,highKey_at] using [subst_traceSignature]

theorem signaturePrefix.tail (s : Γ ⊢[PRAAx] signaturePrefix G K p a m h L z N u) :
    Γ ⊢[PRAAx] tailMask (signatureMask G K) L N (filterArgs p a m h L z u) := by
  unfold tailMask
  ipra_enter [hi] using [subst_inst2,subst_filterArgs]
  ipra_scope i _ _ shifting [p,a,m,h,L,z,u]
  have row := s.allOpen.wk.impE hi
  ipra_rw* [signatureMask_at]
  ipra_cases (lt_or_le i L') as [front,back] with [row]
  · have f := row.impE front
    exact .orI₁ (listedBit.of_match front f.andE₁ f.andE₂)
  exact .orE (listedBit_cases G p' a' m' h' L' z' (inst2 K i u'))
    (.orI₂ (.andI back.wk .hyp0)) (.orI₁ .hyp0)

#print axioms signaturePrefix.local
#print axioms signaturePrefix.tail

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
