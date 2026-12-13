import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleLabel

/-! Find a suitable solver point for a chosen label on any
sufficiently fine mesh. No external matching or separation
test on the solver list is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalDistanceOrder (distance_symmetric)
open TerminalGeneratorProjection (query)
open TerminalGeneratorProduct (roots pick paired pairedAt all_paired)
open TerminalGeneratorSchedule (traces charge resolution paid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem choose_root (A Z m H Q D p S i : PTm n)
    (h : Γ ⊢[PRAAx] traces A m H Q D)
    (hd : Γ ⊢[PRAAx] le (charge m H Q p) D)
    (hs : Γ ⊢[PRAAx] le (TerminalGeneratorProduct.demand m H Q (resolution Q p)) S)
    (eq : Γ ⊢[PRAAx] roots A m S ≐ Z) (hi : Γ ⊢[PRAAx] lt i m) :
    let R := resolution Q p
    let j := pick A Z m R i
    Γ ⊢[PRAAx] lt j m ⋏ query A m H Q D i (entry Z j) R := by
  have a := paid A m H Q D p h hd
  dsimp only at a
  ipra_rcases a as ⟨g,d,_,_⟩
  have hr : Γ ⊢[PRAAx] le one (resolution Q p) := le_trans (Common.one_le_succ _) (le_add_right _ _)
  have v : Γ ⊢[PRAAx] paired A Z m (resolution Q p) := by
    ipra_rw [eq.eqSymm] using [TerminalGeneratorProduct.subst_paired]
    exact all_paired _ _ _ _ _ _ _ g (le_trans (Common.one_le_succ _) hi) hr d hs
  ipra_specialize v at i as u with [hi] using [paired]
  unfold TerminalGeneratorSide.generator at g
  ipra_rcases g as ⟨ha,hh,hq,im,sep,b,c,r⟩
  have e := distance_symmetric _ _ _ _ hr u.andE₂
  refine .andI u.andE₁ ?_
  unfold query
  ipra_split! <;> assumption

#print axioms choose_root

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
