import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentInput

/-! Pack the same coefficient list with the fixed twisted basis
vectors used by each monomial moment. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def outputData (p F S H A d X : PTm n) := pairT (pairT p S) (pairT (pairT H A) (source F d X))
ipra_subst outputData

def amount : PTm 2 := inst2 scaleBody (var 0) (sndT (sndT (var 1)))

def twisted : PTm 2 :=
  let y := sndT (sndT (var 1))
  let v := fstT (var 1)
  let z := fstT (sndT (var 1))
  liftMul (fstT v) (fstT y) (sndT v) (fstT z) (sndT z) (inst2 unitBody (var 0) y)

theorem amount_at (p F S H A d X i : PTm n) :
    Γ ⊢[PRAAx] inst2 amount i (outputData p F S H A d X) ≐ inst2 scaleBody i (source F d X) := by
  unfold inst2
  simp only [amount,subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 scaleBody (.eqRefl _) (snd_pair _ _).sndE

theorem twisted_at (p F S H A d X i : PTm n) :
    Γ ⊢[PRAAx] inst2 twisted i (outputData p F S H A d X) ≐
      liftMul p F S H A (inst2 unitBody i (source F d X)) := by
  unfold inst2
  simp only [twisted,subst_liftMul,subst_inst2,subst_sndT,subst_fstT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one]
  let v := pairT p S
  let z := pairT (pairT H A) (source F d X)
  have a := fst_pair (Γ := Γ) v z
  have b := snd_pair (Γ := Γ) v z
  have f := (congrFst b.sndE).eqTrans (fst_pair F (pairT d X))
  have r := congrInst2 unitBody (Prf.eqRefl (Γ := Γ) i) b.sndE
  change Γ ⊢[PRAAx] liftMul (fstT (fstT (pairT v z))) (fstT (sndT (sndT (pairT v z))))
    (sndT (fstT (pairT v z))) (fstT (fstT (sndT (pairT v z)))) (sndT (fstT (sndT (pairT v z))))
    (inst2 unitBody i (sndT (sndT (pairT v z)))) ≐ liftMul p F S H A (inst2 unitBody i (source F d X))
  ipra_congr (liftMul (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [a.fstE,f,a.sndE,b.fstE.fstE,b.fstE.sndE,r] using [subst_liftMul]

#print axioms amount_at
#print axioms twisted_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
