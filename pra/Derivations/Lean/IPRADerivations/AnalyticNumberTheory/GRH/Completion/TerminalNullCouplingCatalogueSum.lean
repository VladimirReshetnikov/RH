import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingCatalogueValid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordProductSum

/-! The entire generated table incurs only the output allowance. Its hypotheses no longer quantify over records. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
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
open TerminalJetExponential (scales)
open ReplayLinear (needed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem catalogue_term (p Q b F W A J L R c Y i D d N j E X : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (catalogueSize p Q b F W J L)) :
    let f := pw F (repeatedCount p J L)
    Γ ⊢[PRAAx] inst2 wordBody i (wordData p D d N j E X (catalogue p Q b F W A J L R c Y)) ≐
      filtered p D d N j E X J (enumerated p Q b F W A J L (quo i f) (rem i f))
        L R (multiply c (natCode (entry Y (rem i f)))) := by
  intro f
  refine (word_body_at _ _ _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [catalogue_at p Q b F W A J L R c Y i hi] using [subst_recordTerm]
  exact record_term _ _ _ _ _ _ _ _ _ _ _ _

theorem catalogue_integral (a : FamilyNetwork n) (H b D I C d j W A J L R c Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hI : Γ ⊢[PRAAx] le I D)
    (sc : Γ ⊢[PRAAx] scales a.p D I C) (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited)
    (ha : Γ ⊢[PRAAx] labelRange A L a.r) (hc : Γ ⊢[PRAAx] integral a.p c) :
    let V := catalogue a.p a.Q b a.degree W A J L R c Y
    let K := catalogueSize a.p a.Q b a.degree W J L
    Γ ⊢[PRAAx] integral a.p (multiply (natCode (pw a.p (needed a b D I d j)))
      (wordSum a H b D d j V K)) :=
  word_sum_integral a H b D I C d j _ _ hp hI sc hb perm lim
    (catalogue_valid a.p a.Q b a.degree W A J L R c Y a.r hp ha hc)

#print axioms catalogue_term
#print axioms catalogue_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
