import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceGainStride
import IPRADerivations.Foundations.SequenceRectangle

/-! # The original gain summed by exponent columns

Use the same row index for the reduced residues and the same column
index for the exponent as in the directed matrix. The number of
lifts remains a single factor outside the entire sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (positiveGaps fullGaps subst_positiveGaps subst_fullGaps)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceRectangle (grid column_cell sum_by_columns)
open TerminalOriginalPrimeGainSum (gainNumerator)
open ReducedResidues (labels label subst_labels)
open Totient (phi)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def gainData (Q E z : PTm k) := pairT (labels Q) (pairT E z)
ipra_subst gainData [subst_labels]

def columnGain (Q E r z : PTm k) :=
  ap2 (sumF (pB (grid gainCell))) r (pairT (phi Q) (gainData Q E z))

ipra_subst columnGain [phi,subst_gainData]

theorem gain_column_at (d p q Q places x N b m E s a : PTm k) :
    let z := gainInputs d p q Q places x N b m
    Γ ⊢[PRAAx] inst2 (colB (grid gainCell)) s (pairT a (gainData Q E z)) ≐
      siteGain d p (entry E a) q Q places x N b m (label Q s) :=
  (column_cell gainCell (labels Q) E _ s a).eqTrans (gain_cell_at _ _ _ _ _ _ _ _ _ _ _)

theorem unit_gain_columns (d p q Q places x N b m r ℓ : PTm k)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (far : Γ ⊢[PRAAx] le N (pw p r)) :
    let z := gainInputs d p q Q places x N b m
    Γ ⊢[PRAAx] gainNumerator d p q Q places x N b ℓ m ≐ ℓ*columnGain Q (positiveGaps one r) r z := by
  refine (gain_sites d p q Q places x N b ℓ m).eqTrans (congrMul (.eqRefl ℓ) ?_)
  apply sum_by_columns gainCell siteBody (labels Q) (positiveGaps one r)
  ipra_enter [_hs] with [hp,hQ,hx,hN,hb,div,far] using [subst_labels,subst_siteParams,
    subst_gainInputs,subst_positiveGaps,phi,pw,subst_ap2,dvd,rem]
  exact (site_at _ _ _ _ _ _ _ _ _ _).eqTrans
    (sum_at_unit _ _ _ _ _ _ _ _ _ _ _ hp hQ hx hN hb div far)

theorem odd_gain_columns (d p q Q places x N b m r ℓ : PTm k)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (far : Γ ⊢[PRAAx] le N (pw p r)) (ne : Γ ⊢[PRAAx] neg (p ≐ d)) :
    let z := gainInputs d p q Q places x N b m
    Γ ⊢[PRAAx] gainNumerator d p q Q places x N b ℓ m ≐ ℓ*columnGain Q (positiveGaps two r) r z := by
  refine (gain_sites d p q Q places x N b ℓ m).eqTrans (congrMul (.eqRefl ℓ) ?_)
  apply sum_by_columns gainCell siteBody (labels Q) (positiveGaps two r)
  ipra_enter [_hs] with [hp,hQ,hx,hN,hb,div,far,ne] using [subst_labels,subst_siteParams,
    subst_gainInputs,subst_positiveGaps,phi,pw,subst_ap2,dvd,rem]
  exact (site_at _ _ _ _ _ _ _ _ _ _).eqTrans
    (sum_at_odd _ _ _ _ _ _ _ _ _ _ _ hp hQ hx hN hb div far ne)

theorem full_gain_columns (d p q Q places x N b m r ℓ : PTm k)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (far : Γ ⊢[PRAAx] le N (pw p r)) :
    let z := gainInputs d p q Q places x N b m
    Γ ⊢[PRAAx] gainNumerator d p q Q places x N b ℓ m ≐ ℓ*columnGain Q (fullGaps r) (succ r) z := by
  refine (gain_sites d p q Q places x N b ℓ m).eqTrans (congrMul (.eqRefl ℓ) ?_)
  apply sum_by_columns gainCell siteBody (labels Q) (fullGaps r)
  ipra_enter [_hs] with [hp,hQ,hx,hN,hb,div,far] using [subst_labels,subst_siteParams,
    subst_gainInputs,subst_fullGaps,phi,pw,subst_ap2,dvd,rem]
  exact (site_at _ _ _ _ _ _ _ _ _ _).eqTrans
    (sum_at_full _ _ _ _ _ _ _ _ _ _ _ hp hQ hx hN hb div far)

#print axioms gain_column_at
#print axioms unit_gain_columns
#print axioms odd_gain_columns
#print axioms full_gain_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice
