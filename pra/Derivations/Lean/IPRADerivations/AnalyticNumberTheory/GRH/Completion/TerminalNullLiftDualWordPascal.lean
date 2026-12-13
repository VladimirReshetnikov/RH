import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualWordRatio

/-! Pascal recurrence for the multiplicity of a word at fixed radix, with inactive summands set to zero. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (substitutedExponent totalDegree)
open MinorSubst (degreeWord subst_degreeWord)
open ReplayLinear (multiplicity subst_multiplicity)
open private degreeBody degree_body_at exponentBody exponent_body_at from
  IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

def previousBody : PTm 2 :=
  previous (fstT (fstT (var 1))) (sndT (fstT (var 1))) (sndT (var 1)) (var 0)

theorem previous_at (d N a i : PTm n) :
    Γ ⊢[PRAAx] inst2 previousBody i (pairT (pairT d N) a) ≐ previous d N a i := by
  ipra_eval [previousBody,subst_previous]

private theorem sum_cross (f g : PTm 2) (x y N u v : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      Syn.shift u * inst2 f (var 0) (Syn.shift x) ≐
      Syn.shift v * inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] u * ap2 (sumF f) N x ≐ v * ap2 (sumF g) N y := by
  ipra_sum_lin on N [hi]
  exact h.allOpen.wk.impE hi

theorem pascal (d N a k : PTm n) (w : Γ ⊢[PRAAx] degreeWord d N a (succ k))
    (room : Γ ⊢[PRAAx] le (succ k) d) :
    Γ ⊢[PRAAx] ap2 (sumF previousBody) N (pairT (pairT d N) a) ≐ multiplicity d N a := by
  refine Common.mul_cancel_eq (Common.succ_pos k) ?_
  refine Prf.eqTrans ?_ ((congrMul (.eqRefl _) w.andE₂).eqTrans (mul_comm _ _))
  refine sum_cross _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [w,room] using [subst_degreeWord,subst_degreeCounts,subst_multiplicity]
  rw [degree_body_at]
  exact (congrMul (.eqRefl _) (previous_at _ _ _ _)).eqTrans (ratio _ _ _ _ _ w room hi)

#print axioms previous_at
#print axioms pascal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
