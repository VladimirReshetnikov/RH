import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSignatureIndex
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalTruncatedGrouping
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalTailMask

/-! # Grouping retained terms by a single index per signature

Group the raw weights, summing only over indices below L. The
unlisted terms all have index L, so this gives exactly the masked
sum even when the list is empty or has repeated signatures. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 29800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open RationalArithmetic (select select_one select_zero subst_select)
open RationalDivision (rationalEq_of_eq)
open RationalFiberSum (grouped total_of_selection selectedTerm subst_selectedTerm)
open RationalFiniteSum (sum maskedSum maskedTerms_at)
open RationalGaussianEmbedding (scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G K W : PTm 2}
  {p a m h L z N u w : PTm n}

def filterArgs (p a m h L z u : PTm n) :=
  pairT (pairT (pairT p a) (pairT m h)) (pairT (pairT L z) u)

ipra_subst filterArgs [subst_pairT]

def signatureMask (G K : PTm 2) : PTm 2 :=
  let t := fstT (var 1)
  let v := sndT (var 1)
  listedBit G (fstT (fstT t)) (sndT (fstT t)) (fstT (sndT t)) (sndT (sndT t))
    (fstT (fstT v)) (sndT (fstT v)) (inst2 K (var 0) (sndT v))

def signatureTag (G K : PTm 2) : PTm 2 :=
  let t := fstT (fstT (var 1))
  let v := sndT (fstT (var 1))
  signatureIndex G (fstT (fstT t)) (sndT (fstT t)) (fstT (sndT t)) (sndT (sndT t))
    (fstT (fstT v)) (sndT (fstT v)) (inst2 K (var 0) (sndT v))

def tagWeight (W : PTm 2) : PTm 2 := inst2 W (var 0) (sndT (var 1))

def signatureSums (G K W : PTm 2) : PTm 2 := grouped (signatureTag G K) (tagWeight W)

theorem signatureMask_at (G K : PTm 2) (p a m h L z u i : PTm n) :
    Γ ⊢[PRAAx] inst2 (signatureMask G K) i (filterArgs p a m h L z u) ≐
      listedBit G p a m h L z (inst2 K i u) := by
  ipra_eval! [signatureMask,filterArgs,subst_listedBit,subst_inst2]

theorem signatureTag_at (G K : PTm 2) (p a m h L z u w i : PTm n) :
    Γ ⊢[PRAAx] inst2 (signatureTag G K) i (pairT (filterArgs p a m h L z u) w) ≐
      signatureIndex G p a m h L z (inst2 K i u) := by
  ipra_eval! [signatureTag,filterArgs,subst_signatureIndex,subst_inst2]

theorem tagWeight_at (W : PTm 2) (x w i : PTm n) :
    Γ ⊢[PRAAx] inst2 (tagWeight W) i (pairT x w) ≐ inst2 W i w := by
  ipra_eval! [tagWeight,subst_inst2]

theorem signatureIndex.select (G : PTm 2) (p a m h L z X v : PTm n) :
    Γ ⊢[PRAAx] selectedTerm (signatureIndex G p a m h L z X) L v
      (RationalArithmetic.select (listedBit G p a m h L z X) scalarZero v) := by
  ipra_cases (listedBit_cases G p a m h L z X) as [off,on]
  · exact .orI₂ (.andI (le_congr (.eqRefl _) (signatureIndex.miss off).eqSymm (le_refl L))
      (rationalEq_of_eq (select_zero _ _ _ off).eqSymm))
  exact .orI₁ (.andI (signatureIndex.hit on) (rationalEq_of_eq (select_one _ _ _ on).eqSymm))

theorem signatureSums.total (G K W : PTm 2) (p a m h L z N u w : PTm n) :
    let t := filterArgs p a m h L z u
    Γ ⊢[PRAAx] sum (signatureSums G K W) L (pairT N (pairT t w)) ≐
      maskedSum W (signatureMask G K) N w t := by
  refine total_of_selection ?_
  ipra_enter [_hi] using [subst_selectedTerm,subst_pairT,subst_filterArgs,subst_inst2]
  ipra_rw [signatureTag_at,tagWeight_at,maskedTerms_at,signatureMask_at]
    using [subst_selectedTerm,subst_select]
  exact signatureIndex.select _ _ _ _ _ _ _ _ _

#print axioms signatureMask_at
#print axioms signatureTag_at
#print axioms tagWeight_at
#print axioms signatureIndex.select
#print axioms signatureSums.total

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
