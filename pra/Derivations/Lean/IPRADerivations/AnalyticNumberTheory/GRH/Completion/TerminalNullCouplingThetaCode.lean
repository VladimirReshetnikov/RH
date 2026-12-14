import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTag

/-! Recover the four fields of each legal tag. Decoding and packing arbitrary indices loses no information. -/

set_option autoImplicit false
set_option maxHeartbeats 1110000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem untag (r d U L E J z : PTm n) (hL : Γ ⊢[PRAAx] le L d)
    (hE : Γ ⊢[PRAAx] lt E (pw r L)) (hJ : Γ ⊢[PRAAx] lt J (pw d L))
    (hz : Γ ⊢[PRAAx] lt z (span d U)) :
    let i := tag r d U L E J z
    Γ ⊢[PRAAx] (blocks r d U i ≐ L) ⋏ (labels r d U i ≐ E) ⋏
      (powers r d U i ≐ J) ⋏ (letter d U i ≐ z) := by
  have pos (a b : PTm n) := Common.pos_of_one_le (span_positive (Γ := Γ) a b)
  have out := div_mod_unique_at (pos d U) (.eqRefl (tag r d U L E J z)) hz
  have mid := div_mod_unique_at (pos r d) out.andE₁ (fits_span r d L E hL hE)
  have inn := div_mod_unique_at (pos d d) mid.andE₁ (fits_span d d L J hL hJ)
  exact .andI inn.andE₁ (.andI mid.andE₂ (.andI inn.andE₂ out.andE₂))

theorem tag_decode (r d U i : PTm n) :
    Γ ⊢[PRAAx] tag r d U (blocks r d U i) (labels r d U i) (powers r d U i) (letter d U i) ≐ i := by
  have split (a b x : PTm n) :=
    (div_mod_at (x := x) (Common.pos_of_one_le (span_positive (Γ := Γ) a b))).andE₁
  have inner := split d d (quo (quo i (span d U)) (span r d))
  have mid := (split r d (quo i (span d U))).eqTrans
    (congrAdd (congrMul (.eqRefl _) inner) (.eqRefl _))
  exact ((split d U i).eqTrans (congrAdd (congrMul (.eqRefl _) mid) (.eqRefl _))).eqSymm

theorem letter_bound (d U i : PTm n) : Γ ⊢[PRAAx] lt (letter d U i) (span d U) :=
  (div_mod_at (Common.pos_of_one_le (span_positive _ _))).andE₂

#print axioms untag
#print axioms tag_decode
#print axioms letter_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
