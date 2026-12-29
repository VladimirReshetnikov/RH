import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSignatureTail
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedListedCoarseSums
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKeyMaps
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalUniformError

/-! # Comparing filtered weights with a finite expansion

An approximation to the unfiltered trace, an absolute tail
envelope, and one comparison per signature index suffice.
The required accuracy per index depends on the number of
prototypes, independently of the size of the residue ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 29800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction subst_fraction)
open RationalArgmin (rationalLE subst_rationalLE transitive)
open RationalFiniteSum (sum subst_sum tailEnvelope subst_tailEnvelope near subst_near
  uniformError subst_uniformError)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G K F E W : PTm 2}
  {p a m h L u R x w N y f e X B T : PTm n}

def signatureEstimate (G K F E W : PTm 2) (p a m h L z w N y f e X B T : PTm n) :=
  let J := keyCount p a m h
  let U := listedLiftArgs p a m h
  let D := two*(two*T)
  near B (sum F N f) (two*T) ⋏ tailEnvelope F E L N f e ⋏
    rationalLE (sum E N e) (fraction one D) ⋏
    uniformError (signatureSums G K F) (signatureSums G deepLifts (coarseTerms deepLifts W)) L
      (pairT N (pairT (filterArgs p a m h L z y) f))
      (pairT J (pairT (filterArgs p a m h L z U) (coarseArgs p m U w X))) (succ L * D)

ipra_subst signatureEstimate [subst_near,subst_sum,subst_tailEnvelope,subst_rationalLE,subst_fraction,
  subst_uniformError,subst_pairT,subst_keyCount,subst_filterArgs,subst_listedLiftArgs,subst_coarseArgs]

theorem signatureEstimate.coarse (ht : Γ ⊢[PRAAx] le one T)
    (s : Γ ⊢[PRAAx] signaturePrefix G K p a m h L (readingContext p a m h u R x) N y)
    (est : Γ ⊢[PRAAx] signatureEstimate G K F E W p a m h L (readingContext p a m h u R x)
      w N y f e X B T) :
    let z := readingContext p a m h u R x
    Γ ⊢[PRAAx] near B (coarseIntegral deepLifts (listedWeights G W) p m
      (keyCount p a m h) (listedLiftArgs p a m h) (listedArgs L z w) X) T := by
  ipra_obtain ⟨full,env,small,rows⟩ := est
  have h2 := Common.one_le_two_mul _ ht
  have err := tailEnvelope.bound env (signaturePrefix.tail s)
  have grouped := uniformError.bound (Common.one_le_two_mul _ h2) rows
  refine near.join ht full (near.join h2 (transitive err small) ?_)
  exact near.congr (signatureSums.total _ _ _ _ _ _ _ _ _ _ _ _)
    (coarseIntegral.grouped G W p a m h L u R x w _ X).eqSymm grouped

#print axioms signatureEstimate.coarse

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
