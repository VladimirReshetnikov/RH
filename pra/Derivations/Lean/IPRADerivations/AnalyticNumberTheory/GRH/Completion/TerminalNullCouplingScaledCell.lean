import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRaw
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSchedule

/-! Compute the actual rational summand at a term and a coordinate index, retaining both the degree and packed label tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1740000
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
open TerminalFillingKronecker (totalDegree substitutedExponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def combinedDegree (p E A J L R N : PTm n) :=
  couplingTotal p (chosenExponents E A L) J L + totalDegree R N
ipra_subst combinedDegree [subst_couplingTotal,subst_chosenExponents,totalDegree]

theorem scaled_cell (p Q b F W A J L R c Y D d N j E X t w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] lt t (pw (Q*b*W) (repeatedCount p J L)))
    (hw : Γ ⊢[PRAAx] lt w (pw F (repeatedCount p J L))) :
    let f := pw F (repeatedCount p J L)
    let V := catalogue p Q b F W A J L R c Y
    let T := enumerated p Q b F W A J L t w
    Γ ⊢[PRAAx] inst2 (offB wordBody) w (pairT (t*f) (wordData p D d N j E X V)) ≐
      onTarget d (combinedDegree p E A J L R N) j (wordIndex p J T L + substitutedExponent R (succ d) N)
        (multiply (unitScale p D d L c) (natCode (inst2 rawCell w (rawData p X V Y t f)))) := by
  dsimp only
  refine (inst2_offB_pair _ _ _ _).eqTrans ((word_body_at _ _ _ _ _ _ _ _ _).eqTrans ?_)
  have atPair := catalogue_pair p Q b F W A J L R c Y t w ht hw
  ipra_rw [raw_at,atPair,record_term,raw_record] using
    [subst_recordTerm,subst_onTarget,subst_rawProduct,subst_multiply,subst_natCode]
  unfold filtered combinedDegree
  ipra_rw [enumerated_degree,weighted_raw _ _ _ _ _ _ _ _ hp] using [subst_onTarget]

#print axioms scaled_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
