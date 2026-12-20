import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathTerms
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! Read the chosen coefficient directly from the word. Pointwise
row formulas at one point suffice, even for a nonstandard product. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_iff)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V}

def atomCoefficients (C : PTm 3) (L h : PTm 1) : PTm 2 :=
  pickProduct C (Syn.shift L) (Syn.shift h) (var 0) (var 1)

theorem atom_coefficients_at (C : PTm 3) (L h w : PTm 1) :
    inst2 (atomCoefficients C L h) w (var 0) = pickProduct C L h w (var 0) := by
  simp only [atomCoefficients,inst2,subst_pickProduct,sample_read_shift,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem atom_sums_at (f K : PTm 3) (d h L : PTm 1)
    (eval : ∀ q, lt q h ∈ theory M x → (inst3 f d q (var 0) ≐
      RationalFiniteFubini.row K q L (pairT d (var 0))) ∈ theory M x) :
    (pathBlock f (var 0) d h ≐ pickSum K L h (pairT d (var 0))) ∈ theory M x := by
  have sums : atomSums f K d (var 0) h L ∈ theory M x := by
    unfold atomSums
    refine (bounded_iff M x _ ?_ h).mpr ?_
    · exact trivial
    simp only [Fm.subst_eq,subst_inst3,RationalFiniteFubini.subst_row,
      subst_pairT,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    exact eval
  exact of_derivation (ipra_uses [sums]) (atom_sums_product _ _ _ _ _ _ Prf.hyp0)

#print axioms atom_coefficients_at
#print axioms atom_sums_at

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
