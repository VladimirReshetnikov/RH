import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totient
import IPRADerivations.Foundations.FilteredEnumerationCode
import IPRADerivations.Core.BinderTactics

/-! The literal increasing list of unit labels has length φ(P), with
its count computed by the original totient sum. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicPrimitiveLabels

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody inst2_tot)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB eqb_cases)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Signum (sg)

variable {n : ℕ} {Γ : List (Fm PTm n)}


def labels (P : PTm n) := Foundations.FilteredEnumerationCode.list totBody P P

def label (P i : PTm n) := entry (labels P) i

ipra_subst labels [Foundations.FilteredEnumerationCode.subst_list]
ipra_subst label [subst_labels,Foundations.MasterCertificate.subst_entry]

private theorem count (P : PTm n) : Γ ⊢[PRAAx] Foundations.FilteredEnumerationCode.count totBody P P ≐ phi P := by
  unfold Foundations.FilteredEnumerationCode.count Foundations.FilteredEnumeration.rank phi
  apply sum_congr_bounded
  ipra_enter [_hi]
  let a : PTm (n+1) := var 0
  let N := Syn.shift P
  rw [inst2_sgB,inst2_tot]
  refine .orE (eqb_cases (gcd a N) one) ?_ ?_
  · exact ((Common.congrSg Prf.hyp0).eqTrans Signum.sg_zero).eqTrans Prf.hyp0.eqSymm
  · exact ((Common.congrSg Prf.hyp0).eqTrans (Signum.sg_succ zero)).eqTrans Prf.hyp0.eqSymm

theorem count_exact (P : PTm n) : Γ ⊢[PRAAx] length (labels P) ≐ phi P :=
  (Foundations.FilteredEnumerationCode.list_length totBody P P).eqTrans (count P)

theorem below (P i : PTm n) (hi : Γ ⊢[PRAAx] lt i (phi P)) : Γ ⊢[PRAAx] lt (label P i) P :=
  Foundations.FilteredEnumerationCode.entry_bound totBody P P i (lt_congr (.eqRefl _) (count P).eqSymm hi)

theorem unit_label (P i : PTm n) (hP : Γ ⊢[PRAAx] le one P) (hi : Γ ⊢[PRAAx] lt i (phi P)) :
    Γ ⊢[PRAAx] gcd P (label P i) ≐ one := by
  let a := label P i
  have live : Γ ⊢[PRAAx] neg (eqb (gcd a P) one ≐ zero) := by
    have valid := Foundations.FilteredEnumerationCode.entry_valid totBody P P i (lt_congr (.eqRefl _) (count P).eqSymm hi)
    rw [inst2_tot] at valid
    exact valid
  have cop : Γ ⊢[PRAAx] gcd a P ≐ one :=
    .orE (eq_or_ne (gcd a P) one) Prf.hyp0 (.botE _ (live.wk.impE (eqb_of_ne Prf.hyp0)))
  exact gcd_comm_one (Common.pos_of_one_le hP) cop

theorem increasing (P i j : PTm n) (order : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j (phi P)) :
    Γ ⊢[PRAAx] lt (label P i) (label P j) :=
  Foundations.FilteredEnumerationCode.increasing totBody P P i j order (lt_congr (.eqRefl _) (count P).eqSymm hj)

#print axioms count_exact
#print axioms unit_label

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicPrimitiveLabels
