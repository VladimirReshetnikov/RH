import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRadixSpacing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSelectionRectangle

/-! Pack the raw matrices at separate prime-power spacings, with the
actual diagram radix of each site stored in B. All sites use a common
row and height envelope. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def radixSiteBody : PTm 2 :=
  let z := fstT (var 1)
  let w := sndT (var 1)
  let j := fstT (sndT z)
  let c := sndT (sndT z)
  kroneckerRows (fstT z) (siteShift j c (var 0)) (entry (fstT (fstT w)) (var 0))
    (sndT (fstT w)) (fstT (sndT w)) (sndT (sndT w)) zero

def radixNetwork (p J c B F m N Q : PTm n) :=
  sequence radixSiteBody Q (pairT (pairT p (pairT J c)) (pairT (pairT B F) (pairT m N)))
ipra_subst radixNetwork [subst_sequence]

theorem radix_site (p J c B F m N Q s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (radixNetwork p J c B F m N Q) s ≐
      kroneckerRows p (siteShift J c s) (entry B s) F m N zero := by
  refine (sequence_decode radixSiteBody hs).eqTrans ?_
  ipra_eval [radixSiteBody,subst_kroneckerRows,subst_entry,subst_siteShift]

theorem radix_rectangle (p J c B F m N Q s b k L : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hb : Γ ⊢[PRAAx] entry B s ≐ b)
    (hk : Γ ⊢[PRAAx] le k m) (hL : Γ ⊢[PRAAx] le L N) :
    Γ ⊢[PRAAx] directionRectangle (entry (radixNetwork p J c B F m N Q) s)
      (kroneckerRows p (siteShift J c s) b F k L zero) k L := by
  ipra_rw [radix_site p J c B F m N Q s hs,hb] using [subst_directionRectangle,subst_kroneckerRows]
  unfold directionRectangle directionRowEqual
  ipra_enter [hi,ha] with [hk,hL] using [subst_kroneckerRows,subst_cell,subst_siteShift]
  exact (kronecker_first _ _ _ _ _ _ _ _ (lt_of_lt_of_le ha hk) (lt_of_lt_of_le hi hL)).eqTrans
    (kronecker_first _ _ _ _ _ _ _ _ ha hi).eqSymm

#print axioms radix_site
#print axioms radix_rectangle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
