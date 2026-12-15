import IPRADerivations.Algebra.FiniteSeries.DescendHom
import IPRADerivations.Algebra.FiniteSeries.CoefficientChain
import IPRADerivations.Algebra.FiniteSeries.ProjectCoordinates

/-! # Reducing coefficients of a program and lifting the table

If a map followed by projection ignores a preliminary projection,
applying the map to the program gives the mapped table. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def projectedTable (f : PTm 2) (p I d x A : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ d)) ⟶
    scalarVector (Syn.shift p) (Syn.shift I) one (inst2 f (var 0) (Syn.shift x)) ≐
      entry (Syn.shift A) (var 0))
ipra_subst projectedTable [Syn.subst_shift,Syn.shift_subst,subst_scalarVector,subst_inst2,subst_entry]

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
  refine (scalar_coordinate_congr _ _ _ (coeff_chain_at u f _ _ _)).eqTrans ?_
  refine (project_body _ _ _).eqSymm.eqTrans ((coeff_chain_at f projectBody _ _ _).eqSymm.eqTrans ?_)
  refine same.eqSymm.eqTrans (Prf.eqTrans ?_ (jet_map_at g _ _ _ _ hi).eqSymm)
  exact congrInst2 g ((project_body _ _ _).eqTrans (table.allOpen.wk.impE hi)) (.eqRefl _)

#print axioms subst_projectedTable
#print axioms projected_table_chain

end LeanProofs.IPRA.Algebra.FiniteSeries
