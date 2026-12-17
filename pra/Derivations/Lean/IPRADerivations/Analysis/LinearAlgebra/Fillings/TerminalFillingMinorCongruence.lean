import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingMinorAction

/-! Transport a selected minor across equal matrix, index and dimension codes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet subst_scalarDet)
open TerminalFillingMinorAction (minorTable subst_minorTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem minor_congr {A B P R I J m k h l : PTm n}
    (a : Γ ⊢[PRAAx] A ≐ B) (p : Γ ⊢[PRAAx] P ≐ R) (q : Γ ⊢[PRAAx] I ≐ J)
    (u : Γ ⊢[PRAAx] m ≐ k) (v : Γ ⊢[PRAAx] h ≐ l) :
    Γ ⊢[PRAAx] scalarDet (minorTable A P I m h) h ≐ scalarDet (minorTable B R J k l) l := by
  ipra_congr (scalarDet (minorTable (var 0) (var 1) (var 2) (var 3) (var 4)) (var 4) : PTm 5)
    with [a,p,q,u,v] using [subst_minorTable,subst_scalarDet]

#print axioms minor_congr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
