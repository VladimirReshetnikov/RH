import IPRADerivations.Foundations.ProductPowers
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualWordLower

/-! The multi-index factorial gains one factor at the selected coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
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
open Products (fact)
open TerminalJetDivisibility (multiFact subst_multiFact multiFact_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem factorial_at (d N a i k j : PTm n) (w : Γ ⊢[PRAAx] degreeWord d N a (succ k))
    (room : Γ ⊢[PRAAx] le (succ k) d) (hi : Γ ⊢[PRAAx] lt i N)
    (pos : Γ ⊢[PRAAx] le one (digitAt d N a i)) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] fact (digitAt d N a j) ≐
      fact (digitAt d N (lower d a i) j) * pw (digitAt d N a i) (eqb i j) := by
  ipra_cases (eq_or_ne j i) as [e,ne] with [w,room,hi,pos,hj]
  · ipra_rw [e,eqb_of_eq (.eqRefl i),pw_one,(digit_lower_same _ _ _ _ _ w room hi pos).eqSymm]
      using [subst_digitAt]
    exact fact_succ _ _
  · have nz : _ ⊢[PRAAx] eqb i j ≐ zero := eqb_of_ne (.impI (ne.wk.impE Prf.hyp0.eqSymm))
    ipra_rw [nz,pw_zero,Common.mul_one_right,digit_lower_other _ _ _ _ _ _ w room hi pos hj ne]

theorem delta_factor (i x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (pdB (var 1)) j (pairT i x) ≐ pw x (eqb i j) := by
  rw [inst2_pdB]
  simp only [inst2,Syn.subst_var,Matrix.cons_val_one]
  exact congrAp2 powF (Common.congrEqb (fst_pair _ _) (.eqRefl j)) (snd_pair _ _)

private theorem shuffle (a b c d : PTm n) :
    Γ ⊢[PRAAx] (a*b)*(c*d) ≐ (a*c)*(b*d) := by
  ipra_ring

theorem factorial_prefix (d N a i k t : PTm n) (w : Γ ⊢[PRAAx] degreeWord d N a (succ k))
    (room : Γ ⊢[PRAAx] le (succ k) d) (hi : Γ ⊢[PRAAx] lt i N)
    (pos : Γ ⊢[PRAAx] le one (digitAt d N a i)) (ht : Γ ⊢[PRAAx] le t N) :
    Γ ⊢[PRAAx] multiFact (degreeCounts (succ d) a N) t ≐
      multiFact (degreeCounts (succ d) (lower d a i) N) t *
        ap2 (prodF (pdB (var 1))) t (pairT i (digitAt d N a i)) := by
  ipra_induct_upto t using [subst_multiFact]
  · exact (prod_zero _ _).eqTrans
      ((congrMul (prod_zero _ _) (prod_zero _ _)).eqTrans (one_mul _)).eqSymm
  · ipra_step [ih,hj] with [ht,w,room,hi,pos] using [subst_degreeWord,subst_multiFact,
      subst_degreeCounts,subst_digitAt,subst_lower]
    have hit := factorial_at _ _ _ _ _ _ w room hi pos (lt_of_lt_of_le hj ht)
    refine (multiFact_succ _ _).eqTrans (Prf.eqTrans ?_ (congrMul (multiFact_succ _ _)
      ((prod_succ _ _ _).eqTrans (congrMul (.eqRefl _) (delta_factor _ _ _)))).eqSymm)
    exact (congrMul ih hit).eqTrans (shuffle _ _ _ _)

#print axioms factorial_at
#print axioms delta_factor
#print axioms factorial_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
