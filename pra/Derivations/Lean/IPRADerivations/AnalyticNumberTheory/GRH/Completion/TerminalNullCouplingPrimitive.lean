import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingVectorDescent

/-! A primitive twist in a generated model has a single coordinate that
can be used for every residue equation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def primitiveVector (p F T : PTm n) :=
  neg (Fm.all (lt (var 0) (Syn.shift F) ⟶ dvd (Syn.shift p) (entry (Syn.shift T) (var 0))))
ipra_subst primitiveVector [neg,FactorVector.subst_dvd,subst_entry,Syn.subst_shift,Syn.shift_subst]

private theorem positive_coordinate {p z : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hz : Γ ⊢[PRAAx] neg (dvd p z)) :
    Γ ⊢[PRAAx] le one z := by
  refine OrderTactics.one_le_of_ne_zero (.impI (hz.wk.impE ?_))
  exact dvd_of_eq' (Common.pos_of_two_le hp.andE₁.wk) (Prf.hyp0.eqTrans (mul_zero _).eqSymm)

variable {M : PRAModel} {x : M.V}

theorem primitive_coordinate (g : Generated M x) (p F T : PTm 1)
    (hp : prime p ∈ theory M x) (prim : primitiveVector p F T ∈ theory M x) :
    ∃ l : PTm 1, lt l F ∈ theory M x ∧ le one (entry T l) ∈ theory M x ∧
      neg (dvd p (entry T l)) ∈ theory M x := by
  obtain ⟨l,hl,miss⟩ : ∃ l : PTm 1, lt l F ∈ theory M x ∧ dvd p (entry T l) ∉ theory M x := by
    by_contra! all
    change Fm.all (lt (var 0) (Syn.shift F) ⟶ dvd (Syn.shift p) (entry (Syn.shift T) (var 0)))
      ∉ theory M x at prim
    apply prim
    rw [all_iff g]
    simp only [Fm.subst_imp,subst_lt,FactorVector.subst_dvd,subst_entry,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    exact all
  have hn : neg (dvd p (entry T l)) ∈ theory M x := miss
  have ctx := prepend hp (prepend hn (by simp [Uses] : Uses (theory M x) []))
  exact ⟨l,hl,close (maximal M x) ctx (positive_coordinate (item ctx 0) (item ctx 1)),hn⟩

#print axioms subst_primitiveVector
#print axioms primitive_coordinate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
