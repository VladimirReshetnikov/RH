import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRadixTransfer

/-! Replay at the original network precision and test the target row
at the site's own spacing. The surviving coordinate belongs to the
replayed sum on the common degree F. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Family

variable (f : Family n)

def siteSample (p F S m J U M K A B E N r s u R i : PTm n) :=
  let H := rowOrder p u R i
  let W := replayTable p F S H m J U M K A B E N r s
  transportSum p F S H W (rowWeights p H u R f.size) f.diagram f.marking f.fibres f.count f.size

variable (p F S m J c X M K A B E N r Q s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (valid : Γ ⊢[PRAAx] f.valid)
    (hm : Γ ⊢[PRAAx] le f.rank m) (hN : Γ ⊢[PRAAx] le (TerminalSourceFamilyTable.horizon f.shape) N)
    (hs : Γ ⊢[PRAAx] lt s Q) (fit : Γ ⊢[PRAAx] le (pw p J * pw (pw p c) Q) F)
    (localFit : Γ ⊢[PRAAx] f.fitsDigit p c) (hb : Γ ⊢[PRAAx] entry X s ≐ f.radix)

include hp valid hm hN hs fit localFit hb

theorem radix_sample (u R i : PTm n) :
    let U := radixNetwork p J c X F m N Q
    Γ ⊢[PRAAx] f.rowSample p F S (siteShift J c s) u R i ≐
      f.siteSample p F S m J U M K A B E N r s u R i :=
  f.site_transport p F S _ m J c _ M K A B E N r Q s hp valid hm hN hs fit localFit
    (f.radix_site_rectangle _ _ _ _ _ _ _ _ _ hs hb hm hN) _

theorem radix_sample_live (u R i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i f.size) (hq : Γ ⊢[PRAAx] nonzero (entry R i)) :
    let U := radixNetwork p J c X F m N Q
    let Y := f.siteSample p F S m J U M K A B E N r s u R i
    let l := f.detection p (siteShift J c s) u R i
    Γ ⊢[PRAAx] lt l F ⋏ neg (rem (entry Y l) (pw p (succ (rowOrder p u R i))) ≐ zero) := by
  intro U Y l
  have room := f.digit_capacity p F J c Q s hp hs fit localFit
  have live := f.target_detected p F S (siteShift J c s) u R i hp valid room.andE₁ hi hq
  have eq := entry_congr (f.radix_sample p F S m J c X M K A B E N r Q s hp valid hm hN hs fit
    localFit hb u R i) (.eqRefl l)
  refine .andI live.andE₁ (.impI (live.andE₂.wk.impE ?_))
  exact (congrAp2 remF eq.wk (.eqRefl _)).eqTrans Prf.hyp0

end Family

#print axioms Family.radix_sample
#print axioms Family.radix_sample_live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
