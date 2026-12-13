import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTuplePaddingFit
import IPRADerivations.Foundations.GuardedTotalization

/-! Replace out-of-range words by the rational code with numerator zero
and denominator one. At valid words retain the raw code unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence
  sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def paddedCode (Q D X R w : PTm n) :=
  sel (eqb (firstBadSite Q D X w) Q) (entry R w) (pairT (pairT zero zero) zero)
ipra_subst paddedCode [sel,subst_firstBadSite,subst_entry]

def paddedCodeBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  paddedCode (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

def padded (Q D X R : PTm n) :=
  sequence paddedCodeBody (pw D Q) (pairT (pairT Q D) (pairT X R))
ipra_subst padded

theorem padded_length (Q D X R : PTm n) :
    Γ ⊢[PRAAx] length (padded Q D X R) ≐ pw D Q :=
  sequence_length _ _ _

theorem padded_code_at (Q D X R w : PTm n) (hw : Γ ⊢[PRAAx] lt w (pw D Q)) :
    Γ ⊢[PRAAx] entry (padded Q D X R) w ≐ paddedCode Q D X R w := by
  refine (sequence_decode paddedCodeBody hw).eqTrans ?_
  ipra_eval [paddedCodeBody,subst_paddedCode]

theorem padded_at (Q D X R w : PTm n) (hw : Γ ⊢[PRAAx] lt w (pw D Q))
    (fits : Γ ⊢[PRAAx] tupleFits Q D X w) :
    Γ ⊢[PRAAx] entry (padded Q D X R) w ≐ entry R w :=
  (padded_code_at Q D X R w hw).eqTrans (sel_one (eqb_of_eq (first_bad_site_end Q D X w fits)))

theorem padded_invalid (Q D X R w s : PTm n) (hw : Γ ⊢[PRAAx] lt w (pw D Q))
    (hs : Γ ⊢[PRAAx] lt s Q) (bad : Γ ⊢[PRAAx] le (tupleFamily X s).size (digit D w s)) :
    Γ ⊢[PRAAx] entry (padded Q D X R) w ≐ pairT (pairT zero zero) zero :=
  (padded_code_at Q D X R w hw).eqTrans
    (sel_zero (eqb_of_ne (Common.ne_of_lt (first_bad_site_found Q D X w s hs bad))))

#print axioms padded_length
#print axioms padded_code_at
#print axioms padded_at
#print axioms padded_invalid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
