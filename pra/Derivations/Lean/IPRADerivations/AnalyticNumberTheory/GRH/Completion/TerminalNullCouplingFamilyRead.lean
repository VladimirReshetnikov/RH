import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFamilyList

/-! Read a single block of a sparse family and evaluate its selected
coordinate. There is no nonempty-block assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def familyWidth (f : PTm 2) (L W x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶ count (inst2 f (var 0) (Syn.shift x)) ≐ Syn.shift W)
ipra_subst familyWidth [Syn.subst_shift,Syn.shift_subst,subst_count,subst_inst2]

theorem family_width_at (f : PTm 2) (L W x a : PTm n)
    (h : Γ ⊢[PRAAx] familyWidth f L W x) (ha : Γ ⊢[PRAAx] lt a L) :
    Γ ⊢[PRAAx] count (inst2 f a x) ≐ W := by
  ipra_elim h at a with [ha] using [familyWidth,subst_count,subst_inst2]

def familyData (q F x z l : PTm n) := pairT (pairT q F) (pairT x (pairT z l))
ipra_subst familyData

def familyBody (f : PTm 2) : PTm 2 :=
  let q := fstT (fstT (var 1))
  let F := sndT (fstT (var 1))
  let x := fstT (sndT (var 1))
  let z := fstT (sndT (sndT (var 1)))
  let l := sndT (sndT (sndT (var 1)))
  entry (eval q F (inst2 f (var 0) x) z) l

theorem family_body_at (f : PTm 2) (q F x z l a : PTm n) :
    Γ ⊢[PRAAx] inst2 (familyBody f) a (familyData q F x z l) ≐ entry (eval q F (inst2 f a x) z) l := by
  rw [inst2]
  simp only [familyBody,familyData,subst_entry,subst_eval,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair]
    using [subst_entry,subst_eval,subst_inst2]

#print axioms family_width_at
#print axioms family_body_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
