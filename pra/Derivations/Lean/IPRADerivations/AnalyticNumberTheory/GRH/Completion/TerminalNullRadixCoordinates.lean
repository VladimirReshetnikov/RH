import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRadixPivot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRadixTransfer

/-! The actual replayed row has no coefficients off its local digit
positions. At the pivot of any later or equal row its stored
coefficient is the Kronecker delta. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Family

variable (f : Family n) (p F S H m J c U M K A B E N r Q s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (valid : Γ ⊢[PRAAx] f.valid)
    (hm : Γ ⊢[PRAAx] le f.rank m) (hN : Γ ⊢[PRAAx] le (TerminalSourceFamilyTable.horizon f.shape) N)
    (hs : Γ ⊢[PRAAx] lt s Q) (fit : Γ ⊢[PRAAx] le (pw p J * pw (pw p c) Q) F)
    (localFit : Γ ⊢[PRAAx] f.fitsDigit p c) (same : Γ ⊢[PRAAx] f.siteRectangle p F J c U s)

include hp valid hm hN hs fit localFit same

theorem site_transport_row (i : PTm n) (hi : Γ ⊢[PRAAx] lt i f.size) :
    let W := replayTable p F S H m J U M K A B E N r s
    Γ ⊢[PRAAx] transportTerm p F S H W f.diagram f.marking f.fibres f.count f.size i ≐
      evaluateRow p F S H (siteShift J c s) f.radix f.extent f.coefficients f.size f.extent i :=
  (f.site_transport_term p F S H m J c U M K A B E N r Q s hp valid hm hN hs fit localFit same i hi).eqTrans
    (f.evaluate_row _ _ _ _ _ _ hp (f.digit_capacity _ _ _ _ _ _ hp hs fit localFit).andE₁ hi).eqSymm

theorem site_transport_pivot (i j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j f.size) (early : Γ ⊢[PRAAx] le i j) :
    let W := replayTable p F S H m J U M K A B E N r s
    let T := transportTerm p F S H W f.diagram f.marking f.fibres f.count f.size i
    Γ ⊢[PRAAx] entry T (siteWeight p J c s * entry f.pivots j) ≐ eqb i j := by
  have room := (f.digit_capacity p F J c Q s hp hs fit localFit).andE₁
  have row := f.site_transport_row p F S H m J c U M K A B E N r Q s hp valid hm hN hs fit
    localFit same i (lt_of_le_of_lt early hj)
  exact (entry_congr row (.eqRefl _)).eqTrans (radix_row_pivot p F S H (siteShift J c s)
    f.radix f.extent f.coefficients f.pivots f.size f.extent i j hp (Common.one_le_succ _)
    f.extent_bound room (f.table_identity valid) hj early)

theorem site_transport_off (i l : PTm n) (hi : Γ ⊢[PRAAx] lt i f.size)
    (hl : Γ ⊢[PRAAx] lt l F)
    (miss : Γ ⊢[PRAAx] neg (coefficientSlot (siteWeight p J c s) f.extent l)) :
    let W := replayTable p F S H m J U M K A B E N r s
    let T := transportTerm p F S H W f.diagram f.marking f.fibres f.count f.size i
    Γ ⊢[PRAAx] entry T l ≐ zero := by
  have room := (f.digit_capacity p F J c Q s hp hs fit localFit).andE₁
  have row := f.site_transport_row p F S H m J c U M K A B E N r Q s hp valid hm hN hs fit
    localFit same i hi
  exact (entry_congr row (.eqRefl l)).eqTrans
    (evaluate_row_outside _ _ _ _ _ _ _ _ _ _ hp (Common.one_le_succ _) f.extent_bound room i l hl miss)

end Family

#print axioms Family.site_transport_row
#print axioms Family.site_transport_pivot
#print axioms Family.site_transport_off

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
