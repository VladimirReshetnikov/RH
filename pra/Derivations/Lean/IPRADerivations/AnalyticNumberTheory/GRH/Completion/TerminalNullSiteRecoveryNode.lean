import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadEvaluate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationResidues
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridSeparation

/-! Compare a replay vector and a wider coefficient vector at one adaptive
sample. Masking the first vector outside its width avoids any assumption
about how sequence codes behave past the last entry. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Signum (sg)
open Totatives (sg_lt sg_le)
open Primes (prime)
open VectorGrid (depth node subst_node)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def maskedCoefficient : PTm 2 :=
  sg (monus (fstT (var 1)) (var 0)) * entry (sndT (var 1)) (var 0)

theorem masked_read (F A j : PTm n) :
    Γ ⊢[PRAAx] inst2 maskedCoefficient j (pairT F A) ≐ sg (monus F j) * entry A j := by
  ipra_eval [maskedCoefficient,sg,subst_entry]

theorem masked_inside (F A j : PTm n) (hj : Γ ⊢[PRAAx] lt j F) :
    Γ ⊢[PRAAx] inst2 maskedCoefficient j (pairT F A) ≐ entry A j :=
  (masked_read _ _ _).eqTrans ((congrMul (sg_lt hj) (.eqRefl _)).eqTrans (one_mul _))

theorem masked_value (F J A z : PTm n) (wide : Γ ⊢[PRAAx] le F J) :
    Γ ⊢[PRAAx] VectorGrid.value maskedCoefficient J (pairT F A) z ≐ value F A z := by
  refine (sum_cut_at _ wide ?_).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  · ipra_enter [] using [subst_pairT]
    refine (SourceEvaluation.monomial_at _ _ _ _).eqTrans (mul_eq_zero_of_left ?_)
    exact (masked_read _ _ _).eqTrans (mul_eq_zero_of_left (sg_le (le_add_right _ _)))
  · ipra_enter [hj] using [subst_pairT]
    exact (SourceEvaluation.monomial_at _ _ _ _).eqTrans
      ((congrMul (masked_inside _ _ _ hj) (.eqRefl _)).eqTrans (value_at _ _ _).eqSymm)

def siteNode (p k F J A B : PTm n) :=
  node maskedCoefficient coefficient p k J (pairT F A) B
ipra_subst siteNode

theorem recover (p k F J A B j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] lt j F) (wide : Γ ⊢[PRAAx] le F J)
    (e : Γ ⊢[PRAAx] qAgrees p (succ (depth k J zero))
      (visibleNat (value F A (siteNode p k F J A B)))
      (visibleNat (value J B (siteNode p k F J A B)))) :
    Γ ⊢[PRAAx] rem (entry A j) (pw p k) ≐ rem (entry B j) (pw p k) := by
  have h := SourceEvaluation.residues hp (q_agree_mono hp (le_succ_self _) e)
  have test := (congrAp2 remF (masked_value F J A _ wide) (.eqRefl _)).eqTrans h
  have cut := VectorGrid.separate maskedCoefficient coefficient p k J (pairT F A) B j
    (Common.pos_of_two_le hp.andE₁) (lt_of_lt_of_le hj wide) test
  refine (congrAp2 remF (masked_inside F A j hj).eqSymm (.eqRefl _)).eqTrans (cut.eqTrans ?_)
  simp only [coefficient,inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact .eqRefl _

#print axioms masked_read
#print axioms masked_inside
#print axioms masked_value
#print axioms recover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
