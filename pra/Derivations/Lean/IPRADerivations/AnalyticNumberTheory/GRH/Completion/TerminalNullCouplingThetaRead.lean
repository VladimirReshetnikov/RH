import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaContribution

/-! Evaluate the actual matrix summand of the plan at a filtered position. -/

set_option autoImplicit false
set_option maxHeartbeats 2010000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingKronecker (labelRange subst_labelRange substitutedExponent)
open MinorSubst (degreeWord subst_degreeWord volume subst_volume)
open GaussianRationalFubini (rowBody row_entry)

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1)

def termBody (b D d F R S X V W Λ j l : PTm 1) : PTm 2 :=
  term (ReplayLinear.extend a) (Syn.shift b) (Syn.shift D) (Syn.shift d) (Syn.shift F)
    (Syn.shift R) (Syn.shift S) (Syn.shift X) (Syn.shift V) (Syn.shift W) (Syn.shift Λ)
    (Syn.shift j) (Syn.shift l) (var 0)

private theorem fix_shift (t : PTm 2) (x : PTm 1) :
    Syn.subst ![t,var 1] (Syn.shift x) = Syn.shift x := by
  rw [Syn.subst_shift]
  apply congrArg (fun σ : Fin 1 → PTm 2 => Syn.subst σ x)
  funext i
  fin_cases i
  rfl

theorem read_row {Δ : List (Fm PTm 2)} (b D d F R S X V W Λ j l : PTm 1) (t : PTm 2) :
    let s := plan a b d F R S V W Λ
    let Z := s.numerators a.p D d F R S X
    let v := ReplayLinear.extend a
    let i := selected v.p v.r (Syn.shift d) (Syn.shift (volume a.Q b a.m)) v.edges t
    Δ ⊢[PRAAx] inst2 (rowBody (s.rawMatrix a b d (SourcePlan.component Z l))) t
      (pairT (Syn.shift j) (var 1)) ≐ inst2 (termBody a b D d F R S X V W Λ j l) i (var 1) := by
  intro s Z v i
  refine (row_entry _ _ _ _).eqTrans ?_
  rw [SourcePlan.raw_matrix_at,frequencies_at]
  unfold SourcePlan.rawFactors SourcePlan.component SourcePlan.words
  simp only [Z,s,SourcePlan.numerators,plan,termBody,term,contribution,value,i,v,inst2,
    ReplayLinear.extend,subst_expWeight,subst_localNumerator,subst_entry,PTm.subst_mul,
    subst_wordFrequency,subst_sourceWords,subst_factor,pw,subst_ap2,PTm.subst_add,
    subst_blocks,subst_edgeList,subst_powerList,subst_letter,subst_selected,subst_volume,
    mapNetwork,fix_shift,Syn.subst_var,Matrix.cons_val_zero]
  simp only [Syn.shift,subst_ap2,PTm.subst_add,subst_volume]
  exact .eqRefl _

#print axioms read_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
