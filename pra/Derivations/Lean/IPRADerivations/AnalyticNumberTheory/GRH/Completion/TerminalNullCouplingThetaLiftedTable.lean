import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaReducedProducts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaReducedInert
import IPRADerivations.Algebra.FiniteSeries.DescendHom
import IPRADerivations.Algebra.FiniteSeries.MapFrobenius
import IPRADerivations.Algebra.FiniteSeries.CoefficientChain

/-! # Lift a projected correction table coefficient by coefficient

The target reduction of the embedding must ignore the reduction
of its input. Then the lifted program reads the mapped table.
For the inert series this changes only the two scalars. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem ignores_at (f : PTm 2) (x p D A : PTm n)
    (h : Γ ⊢[PRAAx] ignoresProjection f projectBody x (pairT p D)) :
    Γ ⊢[PRAAx] inst2 f (inst2 projectBody A (pairT p D)) x ≐ inst2 f A x := by
  ipra_elim h at A using [ignoresProjection,subst_inst2]

theorem projected_table_chain (u f : PTm 2) (p D F d v x A : PTm n)
    (table : Γ ⊢[PRAAx] projectedTable u p D d v A)
    (fix : Γ ⊢[PRAAx] ignoresProjection (coeffChain f projectBody) projectBody
      (pairT x (pairT p F)) (pairT p D)) :
    Γ ⊢[PRAAx] projectedTable (coeffChain u f) p F d (pairT v x)
      (jetMap (coeffChain f projectBody) (succ d) (pairT x (pairT p F)) A) := by
  unfold projectedTable
  ipra_enter [hi] with [fix] using [subst_entry,subst_inst2,subst_scalarVector,subst_jetMap,
    subst_ignoresProjection]
  ipra_scope i sh Δ shifting [v,x,A,p,D,F]
  let g := coeffChain f projectBody
  let y := pairT x' (pairT p' F')
  let a := inst2 u i v'
  have same := ignores_at g y p' D' a fix
  refine (FiniteSeries.scalar_right_congr _ _ _ (coeff_chain_at u f _ _ _)).eqTrans ?_
  refine (project_body _ _ _).eqSymm.eqTrans ((coeff_chain_at f projectBody _ _ _).eqSymm.eqTrans ?_)
  refine same.eqSymm.eqTrans (Prf.eqTrans ?_ (jet_map_at g _ _ _ _ hi).eqSymm)
  exact congrInst2 g ((project_body _ _ _).eqTrans (table.allOpen.wk.impE hi)) (.eqRefl _)

theorem map_inert_series (f : PTm 2) (p D R S F r t x d C X : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f p D R S p F r t x) :
    Γ ⊢[PRAAx] jetMap f (succ d) x (inertSeries p D R S d C X) ≐
      inertSeries p F r t d (inst2 f C x) (inst2 f X x) := by
  unfold inertSeries
  refine (jet_map_act f _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine jet_act_congr _ _ _ _ _ (.eqRefl _) ?_
  refine (jet_map_power f _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  exact jet_power_congr _ _ _ _ _ (map_linear_frobenius f _ _ _ _ _ _ _ _ _ _ _ hom) (.eqRefl _)

#print axioms projected_table_chain
#print axioms map_inert_series

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
