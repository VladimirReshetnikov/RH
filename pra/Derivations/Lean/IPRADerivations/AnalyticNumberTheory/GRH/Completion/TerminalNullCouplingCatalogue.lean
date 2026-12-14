import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingEnumerate

/-! Enumerate all polynomial terms and all coordinate choices. The same list of natural multipliers serves every term of the polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1370000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def catalogueSize (p Q b F W J L : PTm n) :=
  pw (Q*b*W) (repeatedCount p J L) * pw F (repeatedCount p J L)
ipra_subst catalogueSize [subst_repeatedCount]

def catalogueRecord (p Q b F W A J L R c Y i : PTm n) :=
  let f := pw F (repeatedCount p J L)
  let w := rem i f
  wordRecord J (enumerated p Q b F W A J L (quo i f) w) L R (multiply c (natCode (entry Y w)))
ipra_subst catalogueRecord [subst_wordRecord,subst_enumerated,subst_multiply,subst_natCode,
  subst_entry,subst_repeatedCount,quo,rem,subst_ap2]

def catalogueCell : PTm 2 :=
  let u := fstT (var 1)
  let v := fstT (sndT (var 1))
  let z := sndT (sndT (var 1))
  catalogueRecord (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    (fstT (fstT v)) (sndT (fstT v)) (fstT (sndT v)) (sndT (sndT v))
    (fstT z) (fstT (sndT z)) (sndT (sndT z)) (var 0)

def catalogue (p Q b F W A J L R c Y : PTm n) :=
  sequence catalogueCell (catalogueSize p Q b F W J L)
    (pairT (pairT (pairT p Q) (pairT b F))
      (pairT (pairT (pairT W A) (pairT J L)) (pairT R (pairT c Y))))
ipra_subst catalogue [subst_sequence,subst_catalogueSize]

theorem catalogue_at (p Q b F W A J L R c Y i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (catalogueSize p Q b F W J L)) :
    Γ ⊢[PRAAx] entry (catalogue p Q b F W A J L R c Y) i ≐ catalogueRecord p Q b F W A J L R c Y i := by
  refine (sequence_decode catalogueCell hi).eqTrans ?_
  ipra_eval [catalogueCell,subst_catalogueRecord]

#print axioms catalogue_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
