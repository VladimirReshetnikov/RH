import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingDigits
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingVectors

/-! Identify the projected scalar at every position of the flat vector list with the original network factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1460000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (address subst_address volume subst_volume)
open TerminalFillingKronecker (labelRange subst_labelRange)
open ReplayLinear (transposeInput tariffsAt)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalArithmetic (multiply subst_multiply)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalDeterminantPrimeIntegral (integral_multiply)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LiftDual (subst_flipMatrix)
open GaussianRationalFiberVandermonde (subst_table)
open SiteRead (unitInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def networkSeries (a : FamilyNetwork n) (H b d A L : PTm n) :=
  selectedSeries a.p a.degree a.S H (transposeInput a H (tariffsAt a b) b)
    d (slotCount a.Q b) a.Q b a.m a.edges a.forward A L

def networkVectors (a : FamilyNetwork n) (H b d A J L t : PTm n) :=
  flatVectors a.p J L (networkSeries a H b d A L) (a.Q*b*pw (succ d) (slotCount a.Q b)) t

def networkChoices (a : FamilyNetwork n) (b d A J L t w : PTm n) :=
  enumerated a.p a.Q b a.degree (pw (succ d) (slotCount a.Q b)) A J L t w

theorem network_series_at (a : FamilyNetwork n) (H b d A L i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] entry (networkSeries a H b d A L) i ≐ edgePolynomial a H b d (entry A i) :=
  selected_series_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi

theorem network_factor_at (a : FamilyNetwork n) (H b d A J L t w i v : PTm n)
    (ha : Γ ⊢[PRAAx] labelRange A L a.r)
    (ht : Γ ⊢[PRAAx] lt t (pw (a.Q*b*pw (succ d) (slotCount a.Q b)) (repeatedCount a.p J L)))
    (hw : Γ ⊢[PRAAx] lt w (pw a.degree (repeatedCount a.p J L)))
    (hi : Γ ⊢[PRAAx] lt i L) (hv : Γ ⊢[PRAAx] lt v (pw a.p (entry J i))) :
    let s := repeatedCount a.p J i + v
    let X := factorValues a H b d J (networkChoices a b d A J L t w) L
    Γ ⊢[PRAAx] entry (entry (networkVectors a H b d A J L t) s) (digit a.degree w s) ≐
      occurrence X i v := by
  intro s X
  refine (entry_congr (flat_vectors_at a.p J L (networkSeries a H b d A L)
    (a.Q*b*pw (succ d) (slotCount a.Q b)) t i v hi hv) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (map_occurrence atomValue a.p J (networkChoices a b d A J L t w)
    L (networkDataAt a H b d) i v hi hv).eqSymm
  ipra_rw [network_series_at a H b d A L i hi] using [subst_entry,subst_vector]
  exact (enumerated_atom a H b d A J L t w i v ha ht hw hi hv).andE₂.eqSymm

#print axioms network_series_at
#print axioms network_factor_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
