import IPRADerivations.Algebra.FiniteSeries.EntrySum
import IPRADerivations.Algebra.FiniteSeries.JetEvaluation
import IPRADerivations.Algebra.FiniteSeries.PowerPrefix

/-! # One more coefficient after a nonlinear substitution

If E has order at least two and A has positive order, then the
coefficient of E(A) at j+1 depends only on A through degree j.
Agreement through j already forces the other argument to have
the same constant term. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough subst_sameThrough)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem eval_term_entry (q F R S N A E m i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (inst2 (taylorBody jetEntry) m (taylorData q F R S N A E)) i ≐
      coeffMul q F R S (entry E m) (entry (jetPower q F R S N A m) i) := by
  refine (entry_congr (taylor_body_at _ _ _ _ _ _ _ _ _) (.eqRefl i)).eqTrans ?_
  exact (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans (mul_pair_congr _ _ _ _ (jet_entry _ _) (.eqRefl _))

theorem eval_jet_next (q F R S d N A B E j : PTm n)
    (hA : Γ ⊢[PRAAx] jetVanish q F N A one)
    (hE : Γ ⊢[PRAAx] jetVanish q F (succ d) E two)
    (hj : Γ ⊢[PRAAx] lt (succ j) N)
    (same : Γ ⊢[PRAAx] sameThrough A B j) :
    Γ ⊢[PRAAx] entry (evalJet q F R S d N A E) (succ j) ≐
      entry (evalJet q F R S d N B E) (succ j) := by
  apply entry_sum_congr (taylorBody jetEntry) (taylorBody jetEntry) q F N (succ d)
    (taylorData q F R S N A E) (taylorData q F R S N B E) (succ j) hj
  ipra_enter [hi] with [hA,hE,hj,same] using [subst_taylorData,subst_jetVanish,subst_sameThrough]
  ipra_scope m sh Δ shifting [q,F,R,S,N,A,B,E,j]
  refine (eval_term_entry q' F' R' S' N' A' E' m (succ j') hj).eqTrans ?_
  refine Prf.eqTrans ?_ (eval_term_entry q' F' R' S' N' B' E' m (succ j') hj).eqSymm
  ipra_cases (lt_or_le m two) as [early,high] with [hA,hE,hj,same,hi]
  · have z := jet_vanish_at _ _ _ _ _ _ hE hi early
    refine (mul_pair_congr _ _ _ _ z (.eqRefl _)).eqTrans ?_
    refine Prf.eqTrans ?_ (mul_pair_congr _ _ _ _ z (.eqRefl _)).eqSymm
    exact (empty_left_product _ _ _ _ _).eqTrans (empty_left_product _ _ _ _ _).eqSymm
  · exact mul_pair_congr _ _ _ _ (.eqRefl _) (jet_power_next q' F' R' S' N' A' B' j' m hA hj high same)

#print axioms eval_jet_next

end LeanProofs.IPRA.Algebra.FiniteSeries
