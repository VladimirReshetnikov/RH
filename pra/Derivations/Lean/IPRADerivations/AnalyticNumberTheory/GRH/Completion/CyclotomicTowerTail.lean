import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CoprimeStagesLists
import IPRADerivations.Core.InductTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerSubstitutionMonic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerSubstitution

/-! One cancellation of the leading term gives the whole remainder when the input has the degree of the monic divisor. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerReduction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qadd qmul horner hornerF evaluate horner_zero horner_succ
  canonical_congr horner_canonical)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalMetric (qsub qsub_canonical)
open GaussianTranslatedNonconstant (recode)
open GaussianRationalMonicReduction (singleton singleton_length singleton_evaluation)
open GaussianRationalMonicRemainderUniqueness (sameDecomposition remainder_coefficients_unique_lengths)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length sequence_decode subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr subst_length)
open GaussianRationalSyntheticDivision (canonicalCoefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def difference (F E i : PTm n) :=
  qsub (entry E (succ i)) (qmul (entry E zero) (entry F (succ i)))

def body : PTm 2 := difference (fstT (var 1)) (sndT (var 1)) (var 0)
def tail (F E m : PTm n) := sequence body m (pairT F E)

ipra_subst difference
ipra_subst tail

theorem tail_length (F E m : PTm n) : Γ ⊢[PRAAx] length (tail F E m) ≐ m :=
  sequence_length _ _ _

theorem tail_at (F E m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (tail F E m) i ≐ difference F E i := by
  refine (sequence_decode body (x := pairT F E) hi).eqTrans ?_
  ipra_eval [inst2,body,subst_difference]

theorem tail_canonical (F E m : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (tail F E m) := by
  unfold canonicalCoefficients
  ipra_enter [hi]
  exact canonical_congr (tail_at _ _ _ _ (lt_congr (.eqRefl _) (tail_length _ _ _) hi))
    (qsub_canonical _ _)

def law (F E m z i : PTm n) :=
  entry F zero ≐ qone ⟶ le i m ⟶
  horner E z (succ i) ≐ qadd (qmul (horner F z (succ i)) (entry E zero))
    (horner (tail F E m) z i)

ipra_subst law

theorem start (F E m z : PTm n) : Γ ⊢[PRAAx] law F E m z zero := by
  unfold law
  ipra_enter [lead,bound]
  ipra_gauss_eq with [horner_succ E z zero,horner_zero E z,horner_succ F z zero,
    horner_zero F z,lead,horner_zero (tail F E m) z]

theorem step (F E m z i : PTm n) (ih : Γ ⊢[PRAAx] law F E m z i) :
    Γ ⊢[PRAAx] law F E m z (succ i) := by
  unfold law
  ipra_enter [lead,hi] with [ih]
  have prev := (ih.impE lead).impE (le_trans (le_succ_self _) hi)
  have e := tail_at F E m i hi
  unfold difference at e
  ipra_gauss_eq with [horner_succ E z (succ i),horner_succ F z (succ i),
    horner_succ (tail F E m) z i,prev,e]

theorem prefixes (F E m z i : PTm n) : Γ ⊢[PRAAx] law F E m z i := by
  ipra_induct i (⟨trivial,le_QF _ _,trivial⟩) using [subst_law]
  · exact start _ _ _ _
  · ipra_step [ih]
    exact step _ _ _ _ _ ih

#print axioms tail_length
#print axioms tail_at
#print axioms tail_canonical
#print axioms start
#print axioms step
#print axioms prefixes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerReduction
