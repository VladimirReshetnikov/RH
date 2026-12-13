import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRadixNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSelectionNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySelectors

/-! A local site may use its own family, label range and radix. One
global bound supplies the degree hypotheses for all the marks and
all their original columns at that site. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalSourceFamilyTable (horizon)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Family

variable (f : Family n)

def fitsDigit (p c : PTm n) :=
  le f.extent (pw p c) ⋏ le (pw f.radix f.stride) (pw p c)

def siteRectangle (p F J c U s : PTm n) :=
  directionRectangle (entry U s)
    (kroneckerRows p (siteShift J c s) f.radix F f.rank (TerminalSourceFamilyTable.horizon f.shape) zero)
    f.rank (TerminalSourceFamilyTable.horizon f.shape)

theorem digit_capacity (p F J c Q s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] lt s Q)
    (fit : Γ ⊢[PRAAx] le (pw p J * pw (pw p c) Q) F) (localFit : Γ ⊢[PRAAx] f.fitsDigit p c) :
    Γ ⊢[PRAAx] le (f.fieldDegree p (siteShift J c s)) F ⋏
      le (siteWeight p J c s * pw f.radix f.stride) F := by
  have pos := le_trans Common.one_le_two hp.andE₁
  exact .andI (site_capacity p J c Q F s _ pos hs fit localFit.andE₁)
    (site_capacity p J c Q F s _ pos hs fit localFit.andE₂)

theorem radix_site_rectangle (p F J c B m N Q s : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hb : Γ ⊢[PRAAx] entry B s ≐ f.radix)
    (hm : Γ ⊢[PRAAx] le f.rank m) (hN : Γ ⊢[PRAAx] le (TerminalSourceFamilyTable.horizon f.shape) N) :
    Γ ⊢[PRAAx] f.siteRectangle p F J c (radixNetwork p J c B F m N Q) s :=
  radix_rectangle p J c B F m N Q s _ _ _ hs hb hm hN

theorem site_preserves (p F S H m J c U M K A B E N r s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hm : Γ ⊢[PRAAx] le f.rank m) (hN : Γ ⊢[PRAAx] le (TerminalSourceFamilyTable.horizon f.shape) N)
    (same : Γ ⊢[PRAAx] f.siteRectangle p F J c U s) :
    let L := TerminalSourceFamilyTable.horizon f.shape
    let W := replayTable p F S H m J U M K A B E N r s
    Γ ⊢[PRAAx] selectorsPreserved p F S H W
      (kroneckerRows p (siteShift J c s) f.radix F f.rank L zero) f.rank L :=
  restrict_selectors _ _ _ _ _ _ _ _ _ _ _ (replay_selectors _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF)
    same hm hN

end Family

#print axioms Family.digit_capacity
#print axioms Family.radix_site_rectangle
#print axioms Family.site_preserves

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
