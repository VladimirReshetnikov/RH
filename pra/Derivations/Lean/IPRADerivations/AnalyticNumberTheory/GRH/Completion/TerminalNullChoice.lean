import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Foundations.MasterCertificate

/-! Congruences for one directed edge of the null-frame calculation.
A zero mark means an unmarked place. The flags a and b select the source
in the singleton and low-box comparisons, respectively, including ties. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

open_ipra

variable {k : ℕ} {Γ : List (Fm PTm k)}

def choose (x y : PTm k) := eqb (monus x y) zero
def minimum (x y : PTm k) := monus x (monus x y)
ipra_subst choose
ipra_subst minimum

theorem choose_minimum (x y : PTm k) :
    Γ ⊢[PRAAx] choose x y * x + monus one (choose x y) * y ≐ minimum x y := by
  unfold choose minimum
  ipra_by_cases e : monus x y ≐ zero
  · ipra_rw [eqb_of_eq e,monus_self,e,monus_zero]
    ipra_ring
  · ipra_rcases le_total x y as h | h with [e]
    · ipra_tauto with [h,e] using [le]
    · ipra_rw [eqb_of_ne e,monus_zero,Common.monus_monus_of_le h]
      ipra_ring

def low (h : PTm k) := monus one (eqb h one)
def singleton (M h : PTm k) := eqb h one * eqb M zero
def sourcePair (h : PTm k) := low h
def sourceEntry (a b M h : PTm k) := singleton M h * a + low h * b
def partnerPair (a M h : PTm k) := monus one a * (low h + singleton M h)
def partnerEntry (b h : PTm k) := low h * monus one b

ipra_subst low
ipra_subst singleton
ipra_subst sourcePair
ipra_subst sourceEntry
ipra_subst partnerPair
ipra_subst partnerEntry

def exempt (M M' h h' : PTm k) : Fm PTm k :=
  h ≐ one ⋏ (neg (M ≐ zero) ⋎ (h' ≐ one ⋏ neg (M' ≐ zero)))

def covers (a b M M' h h' : PTm k) : Fm PTm k :=
  ((partnerPair a M' h' ≐ one) ⋏ h ≐ one) ⋎ (partnerEntry b h' ≐ one) ⋎
  ((sourcePair h ≐ one) ⋏ h' ≐ one) ⋎ (sourceEntry a b M h ≐ one)

ipra_subst exempt
ipra_subst covers

private theorem active (M h : PTm k)
    (ok : Γ ⊢[PRAAx] neg (h ≐ one ⋏ neg (M ≐ zero))) :
    Γ ⊢[PRAAx] low h + singleton M h ≐ one := by
  unfold low singleton
  ipra_by_cases e : h ≐ one with *
  · ipra_by_cases f : M ≐ zero with *
    · ipra_rw [eqb_of_eq e,eqb_of_eq f,monus_self]
      ipra_ring
    · ipra_tauto with [ok,e,f]
  · ipra_rw [eqb_of_ne e,monus_zero]
    ipra_ring

/-- Every nonexempt pair is covered, independently of the sizes being compared. -/
theorem covers_of_bits (a b M M' h h' : PTm k)
    (ha : Γ ⊢[PRAAx] (a ≐ zero) ⋎ (a ≐ one))
    (hb : Γ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ one))
    (ok : Γ ⊢[PRAAx] neg (exempt M M' h h')) :
    Γ ⊢[PRAAx] covers a b M M' h h' := by
  unfold exempt at ok
  unfold covers
  ipra_by_cases e : h ≐ one with *
  · ipra_rcases ha as off | enabled with [e,ok]
    · refine .orI₁ (.andI ?_ e)
      unfold partnerPair
      ipra_rw [off,monus_zero,one_mul]
      exact active M' h' (by ipra_tauto with [ok,e])
    · refine .orI₂ (.orI₂ (.orI₂ ?_))
      unfold sourceEntry singleton low
      ipra_by_cases f : M ≐ zero with *
      · ipra_rw [eqb_of_eq e,eqb_of_eq f,monus_self,enabled]
        ipra_ring
      · ipra_tauto with [ok,e,f]
  · ipra_by_cases f : h' ≐ one with *
    · exact .orI₂ (.orI₂ (.orI₁ (.andI (Common.eqb_compl_one_of_ne e) f)))
    · ipra_rcases hb as off | enabled with [e,f]
      · refine .orI₂ (.orI₁ ?_)
        unfold partnerEntry low
        ipra_rw [Common.eqb_compl_one_of_ne f,off,monus_zero,one_mul]
      · refine .orI₂ (.orI₂ (.orI₂ ?_))
        unfold sourceEntry singleton low
        ipra_rw [eqb_of_ne e,monus_zero,enabled]
        ipra_ring

theorem covers_choice (x y u v M M' h h' : PTm k)
    (ok : Γ ⊢[PRAAx] neg (exempt M M' h h')) :
    Γ ⊢[PRAAx] covers (choose x y) (choose u v) M M' h h' :=
  covers_of_bits _ _ _ _ _ _ (Common.eqb_zero_or_one _ _) (Common.eqb_zero_or_one _ _) ok

#print axioms choose_minimum
#print axioms covers_of_bits
#print axioms covers_choice

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice
