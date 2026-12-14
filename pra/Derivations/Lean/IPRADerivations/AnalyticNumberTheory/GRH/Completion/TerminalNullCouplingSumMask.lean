import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSumScale

/-! Move the varying label test into a natural summand. Only the common degree test and the scalar remain outside the sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalArithmetic (multiply subst_multiply)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open TerminalJetExponential (multiply_zero_right)

def maskedCell (g h : PTm 2) : PTm 2 :=
  let u := sndT (var 1)
  eqb (inst2 g (var 0) (fstT u)) (fstT (var 1)) * inst2 h (var 0) (sndT u)

theorem masked_cell_at (g h : PTm 2) (t j y z : PTm n) :
    Γ ⊢[PRAAx] inst2 (maskedCell g h) t (pairT j (pairT y z)) ≐
      eqb (inst2 g t y) j * inst2 h t z := by
  ipra_eval [maskedCell,subst_eqb,subst_inst2]
  change Γ ⊢[PRAAx] eqb (inst2 g t (fstT (sndT (pairT j (pairT y z))))) j *
    inst2 h t (sndT (sndT (pairT j (pairT y z)))) ≐ _
  ipra_rw [snd_pair j (pairT y z),fst_pair y z,snd_pair y z] using [subst_eqb,subst_inst2]

theorem onTarget_bit (d k j i c a : PTm n) :
    Γ ⊢[PRAAx] onTarget d k j i (multiply c (natCode a)) ≐
      onTarget d k j j (multiply c (natCode (eqb i j * a))) := by
  ipra_by_cases e : i ≐ j with *
  · ipra_rw [eqb_of_eq e,one_mul,e] using [subst_onTarget,subst_multiply,subst_natCode]
  refine (onTarget_index_miss _ _ _ _ _ e).eqTrans ?_
  ipra_rw [onTarget_product,eqb_of_ne e,zero_mul] using [subst_multiply,subst_natCode]
  exact (multiply_zero_right _).eqSymm

theorem sum_masked_target (f g h : PTm 2) (x y z m d k j c : PTm n)
    (hyp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ onTarget (Syn.shift d) (Syn.shift k) (Syn.shift j)
        (inst2 g (var 0) (Syn.shift y))
        (multiply (Syn.shift c) (natCode (inst2 h (var 0) (Syn.shift z)))))) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum f m x ≐ onTarget d k j j
      (multiply c (natCode (ap2 (sumF (maskedCell g h)) m (pairT j (pairT y z))))) := by
  refine sum_scaled_target f (maskedCell g h) x (pairT j (pairT y z)) m d k j j c ?_
  ipra_enter [ht] using [subst_onTarget,subst_multiply,subst_natCode]
  refine (hyp.allOpen.wk.impE ht).eqTrans ?_
  ipra_rw [masked_cell_at] using [subst_onTarget,subst_multiply,subst_natCode]
  exact onTarget_bit _ _ _ _ _ _

#print axioms masked_cell_at
#print axioms onTarget_bit
#print axioms sum_masked_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
