import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFiniteSource

/-! A rational source plan produces a simultaneous bounded solution, so the finite criterion is exact. -/

set_option autoImplicit false
set_option maxHeartbeats 1730000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (volume degreeWord subst_degreeWord)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (multiply multiply_guard subst_multiply)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem row_of_plan (s : SourcePlan) (b D d j : PTm 1) (G : PTm 2)
    (hp : Γ ⊢[PRAAx] prime a.p) (hD : Γ ⊢[PRAAx] le one D)
    (ok : Γ ⊢[PRAAx] s.fits a b d)
    (src : Γ ⊢[PRAAx] (s.terms a b d).clearedRepresents a b D d (sourceWidth a b d) G)
    (w : Γ ⊢[PRAAx] degreeWord d (volume a.Q b a.m) j d) :
    Γ ⊢[PRAAx] residueEquation a.p d (clearedTarget a.p d G j)
      ((s.residues a.p d).rowSum a b D d j) := by
  have test := src.allE j
  simp only [Fm.subst_imp,subst_lt,subst_degreeWord,subst_inst1,subst_agreesAt,
    subst_multiply,subst_natCode,pw,subst_ap2,subst_inst2,Syn.subst_inst_shift,Syn.subst_var,
    Syn.inst_zero,slot_inst] at test
  have e := (test.impE (degree_word_index _ _ _ _ w)).impE w
  have r := cleared_of_agreement _ d _ _ hp (s.residues_agree a b D d j hp hD ok)
  have z := (s.residues a.p d).row_agreement a b D d j hp hD (s.residues_fit a b d hp ok)
  exact equation_of_agreement hp (multiply_guard _ _) (agree_chain hp e (agree_chain hp r z))

theorem finite_of_planned (b D d : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (h : plannedSource a (theory M x) b D d G) :
    finiteSource a (theory M x) b D d G := by
  obtain ⟨s,ok,src⟩ := h
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend hp (prepend ok (prepend hD (prepend src nil)))
  refine ⟨s.residues a.p d,close (maximal M x) ctx (s.residues_fit a b d (item ctx 0) (item ctx 1)),
    close (maximal M x) ctx (s.residues_small a d (item ctx 0)),?_⟩
  intro j w
  have rows := prepend w ctx
  exact close (maximal M x) rows (row_of_plan a s b D d j G
    (item rows 1) (item rows 3) (item rows 2) (item rows 4) (item rows 0))

theorem finite_iff_planned (b D d : PTm 1) (G : PTm 2) (g : Generated M x)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x) :
    finiteSource a (theory M x) b D d G ↔ plannedSource a (theory M x) b D d G :=
  ⟨planned_of_finite a b D d G g hp hD,finite_of_planned a b D d G hp hD⟩

#print axioms row_of_plan
#print axioms finite_of_planned
#print axioms finite_iff_planned

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
