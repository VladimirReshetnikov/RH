import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationResidues
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceSummand

/-! Read the evaluated source word as a natural residue, including the invalid digits of the padded word space. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open Primes (prime)
open Fermat (subst_prime)
open MinorAxis (setup subst_setup)
open MinorSource (family subst_family words subst_words width subst_width active subst_active)
open TerminalFillingPolynomialProduct (fillingHorizon subst_fillingHorizon)
open GaussianRationalHorner (qzero qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mask (Q B D w a : PTm n) := sel (eqb (firstRejected Q B D w) Q) a zero
ipra_subst mask [sel,subst_eqb,subst_firstRejected]

theorem retained (f : PTm 2) (x p k T D Q d J z w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] setup T D Q) (ok : Γ ⊢[PRAAx] MinorSite.valid D Q)
    (hw : Γ ⊢[PRAAx] lt w (words D Q))
    (fit : Γ ⊢[PRAAx] retainedFits Q (retainedBase D Q) D w)
    (wide : Γ ⊢[PRAAx] lt (fillingHorizon (entry (family T D Q) w) (succ d) (width D Q)) J)
    (terms : Γ ⊢[PRAAx] coefficients f x p k (entry (family T D Q) w) (width D Q) d J) :
    Γ ⊢[PRAAx] qAgrees p k
      (MinorSite.wordWeight (active T D Q (succ d) (visibleNat z)) D Q (retainedBase D Q) w)
      (visibleNat (VectorGrid.value f J x z)) :=
  q_agree_congr (MinorSource.word_polynomial T D Q w (succ d) (visibleNat z) h ok fit hw).eqSymm
    (.eqRefl _) (filling f x p k _ _ d J z hp wide terms)

theorem masked (f : PTm 2) (x p k T D Q d J z w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] setup T D Q) (ok : Γ ⊢[PRAAx] MinorSite.valid D Q)
    (hw : Γ ⊢[PRAAx] lt w (words D Q))
    (wide : Γ ⊢[PRAAx] lt (fillingHorizon (entry (family T D Q) w) (succ d) (width D Q)) J)
    (terms : Γ ⊢[PRAAx] coefficients f x p k (entry (family T D Q) w) (width D Q) d J) :
    Γ ⊢[PRAAx] qAgrees p k
      (MinorSite.wordWeight (active T D Q (succ d) (visibleNat z)) D Q (retainedBase D Q) w)
      (visibleNat (mask Q (retainedBase D Q) D w (VectorGrid.value f J x z))) := by
  ipra_cases (eq_or_ne (firstRejected Q (retainedBase D Q) D w) Q) as [yes,no]
    with [hp,h,ok,hw,wide,terms]
  · exact q_agree_congr (.eqRefl _) (visible_congr (sel_one (eqb_of_eq yes)).eqSymm)
      (retained f x p k T D Q d J z w hp h ok hw (retained_of_end _ _ _ _ yes) wide terms)
  · have bad : _ ⊢[PRAAx] neg (retainedFits Q (retainedBase D Q) D w) :=
      .impI (.impE no.wk (first_rejected_end _ _ _ _ Prf.hyp0))
    exact q_agree_congr (MinorSource.weight_bad _ _ _ _ _ bad).eqSymm
      ((visible_congr (sel_zero (eqb_of_ne no))).eqTrans RationalGaussianEmbedding.embed_zero).eqSymm
      (q_agree_self _ _ hp)

#print axioms retained
#print axioms masked

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
