import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingProductAction
import IPRADerivations.Foundations.GeneratedModels.BoundedConnectives

/-! A column records its own height and dimension. Each selection can be
checked below that height, even when it varies from column to column. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.Fillings

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingMinorAction (selectionIn)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingProductAction (columnValid fillingValid)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (BoundedTest)

variable {n : ℕ}

theorem selection_bounded (P h b : PTm n) : BoundedTest (selectionIn P h b) :=
  .all h (.qf trivial)

theorem column_bounded (c : PTm n) : BoundedTest (columnValid c) :=
  .and (selection_bounded _ _ _) (selection_bounded _ _ _)

theorem filling_bounded (F d : PTm n) : BoundedTest (fillingValid F d) :=
  .all d (column_bounded _)

#print axioms selection_bounded
#print axioms column_bounded
#print axioms filling_bounded

end LeanProofs.IPRA.Analysis.Fillings
