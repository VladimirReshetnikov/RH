import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedExpansionTotals
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSignatureTail
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalOmissionError

/-! # Omission error for a trace expansion

Two absolute budgets suffice. On the class side, estimate the tail
of the signed totals. On the residue side, compare the expansion with
the raw terms only on codes that fail the signature test. -/

set_option autoImplicit false
set_option maxHeartbeats 1140000
set_option maxRecDepth 23600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction subst_fraction)
open RationalArgmin (rationalLE subst_rationalLE transitive)
open RationalFiniteSum (sum subst_sum near maskedSum tailEnvelope subst_tailEnvelope
  omittedMask selectedError subst_selectedError)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G K C R W F D E : PTm 2}
  {p a m h L z N M u w f d e T : PTm n}

def omissionEstimate (G K C W F D E : PTm 2) (p a m h L z N M u w f d e T : PTm n) :=
  let x := expansionArgs p a m h L z N u f
  let J := keyCount p a m h
  let y := filterArgs p a m h L z (listedLiftArgs p a m h)
  let b := fraction one (two*T)
  tailEnvelope (classWeights C F) D L M x d ⋏ rationalLE (sum D M d) b ⋏
    selectedError W (codeWeights K F) E (omittedMask (signatureMask G deepLifts)) J w x e y ⋏
    rationalLE (sum E J e) b

ipra_subst omissionEstimate [subst_expansionArgs,subst_keyCount,subst_filterArgs,subst_listedLiftArgs,
  subst_tailEnvelope,subst_rationalLE,subst_sum,subst_fraction,subst_selectedError]

theorem omissionEstimate.retain (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (ht : Γ ⊢[PRAAx] le one T)
    (c : Γ ⊢[PRAAx] characteristicClasses K C R p m N M u)
    (s : Γ ⊢[PRAAx] signaturePrefix G R p a m h L z M u)
    (est : Γ ⊢[PRAAx] omissionEstimate G K C W F D E p a m h L z N M u w f d e T) :
    let J := keyCount p a m h
    let y := filterArgs p a m h L z (listedLiftArgs p a m h)
    Γ ⊢[PRAAx] near (sum W J w) (maskedSum W (signatureMask G deepLifts) J w y) T := by
  ipra_obtain ⟨env,small,rows,budget⟩ := est
  have bits := signatureMask.bits (Γ := Γ) G deepLifts p a m h L z (keyCount p a m h)
    (listedLiftArgs p a m h)
  refine selectedError.retain ht bits rows budget ?_
  exact near.congr (characteristicClasses.totals F a h L z f hp c)
    (characteristicClasses.masked G F a h L z f hp hm c)
    (transitive (tailEnvelope.bound env (signaturePrefix.tail s)) small)

#print axioms omissionEstimate.retain

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
