import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRadixFamily
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayEvaluate

/-! The replayed determinant product at site s realizes its original
filling polynomial at spacing p^(J+c*s). The Frobenius tests and
the replay table continue to use J. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Family

variable (f : Family n) (p F S H m J c U M K A B E N r Q s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (valid : Γ ⊢[PRAAx] f.valid)
    (hm : Γ ⊢[PRAAx] le f.rank m) (hN : Γ ⊢[PRAAx] le (TerminalSourceFamilyTable.horizon f.shape) N)
    (hs : Γ ⊢[PRAAx] lt s Q) (fit : Γ ⊢[PRAAx] le (pw p J * pw (pw p c) Q) F)
    (localFit : Γ ⊢[PRAAx] f.fitsDigit p c) (same : Γ ⊢[PRAAx] f.siteRectangle p F J c U s)

include hp valid hm hN hs fit localFit same

theorem site_transport (Z : PTm n) :
    let W := replayTable p F S H m J U M K A B E N r s
    Γ ⊢[PRAAx] evaluateRows p F S H (siteShift J c s) f.radix f.extent Z f.coefficients f.size f.extent ≐
      transportSum p F S H W Z f.diagram f.marking f.fibres f.count f.size := by
  have bounds := f.digit_capacity p F J c Q s hp hs fit localFit
  have hF := le_trans (f.field_positive p (siteShift J c s) hp) bounds.andE₁
  exact evaluate_transport p F S H (siteShift J c s) f.extent f.diagram f.fibres f.shape f.rows
    f.level f.rank f.marking f.size hp valid (f.marking_valid valid) f.extent_bound
    bounds.andE₁ bounds.andE₂ _ (f.site_preserves p F S H m J c U M K A B E N r s hp hF hm hN same) Z

theorem site_transport_term (i : PTm n) (hi : Γ ⊢[PRAAx] lt i f.size) :
    let W := replayTable p F S H m J U M K A B E N r s
    let T := transportTerm p F S H W f.diagram f.marking f.fibres f.count f.size i
    Γ ⊢[PRAAx] T ≐ polynomialVector (pw p (succ H)) F (siteWeight p J c s)
      (fillingPolynomial (f.filling i) f.radix f.count) (fillingHorizon (f.filling i) f.radix f.count) := by
  have bounds := f.digit_capacity p F J c Q s hp hs fit localFit
  have hF := le_trans (f.field_positive p (siteShift J c s) hp) bounds.andE₁
  have table := f.site_preserves p F S H m J c U M K A B E N r s hp hF hm hN same
  have mark := f.marking_valid valid
  refine (marked_transport_product p F S H (siteShift J c s) f.radix _ _ _ _ _ _ _ _ _ i
    valid mark hi table).eqTrans ?_
  exact (marked_row_product p F S H (siteShift J c s) f.extent _ _ _ _ _ _ _ _
    hp valid mark f.extent_bound bounds.andE₁ bounds.andE₂ i hi).eqTrans
      (f.evaluate_row p F S H (siteShift J c s) i hp bounds.andE₁ hi)

end Family

#print axioms Family.site_transport
#print axioms Family.site_transport_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
