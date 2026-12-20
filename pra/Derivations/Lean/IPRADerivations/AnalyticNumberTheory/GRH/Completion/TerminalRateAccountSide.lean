import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountMultiplier
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelInstances
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalMaximalContext

/-! Read the determinant comparison at every term of a generated model. The size estimate uses the ambient number of columns, before the rank search. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open GaussianRootSchedule (binaryLength)
open RationalArgmin (transitive subst_rationalLE)
open TerminalGeneratorFilling (filling)
open TerminalGeneratorSide (subst_reference)
open TerminalLatticeSample (primaryCaps compile referenceRadius reference_radius admissible advanceGrid)
open TerminalRateBudget (scale raw)
open TerminalRateMargin (cap)
open TerminalRowGramPivotOrder (subst_determinantValue)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

def sizeAt (a : Data 1) (L K : PTm 1) :=
  gramSize (a.rows*a.classes) (referenceRadius a L K) a.columns

def expense (D H : PTm 1) := ZT.ofNat (D*binaryLength H)

theorem side (g : Generated M x) (a : Data 1) (L r K J V u D : PTm 1) (c : ZT 1)
    (uses : Uses (theory M x) Γ)
    (ha : Γ ⊢[PRAAx] admissible a) (hb : Γ ⊢[PRAAx] le one a.rows)
    (hx : Γ ⊢[PRAAx] le one a.support) (hr : Γ ⊢[PRAAx] le r a.columns)
    (hf : Γ ⊢[PRAAx] filling a.filling a.rows a.coordinates K)
    (hu : Γ ⊢[PRAAx] le (advanceGrid a L K J V) u) (hd : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] zle (expense D (sizeAt a L K)) c) :
    let d := compile a L r u
    primaryCaps a.filling d.original a.degree a.classes a.rows a.coordinates a.columns a.group
      a.support r (cap (scale D a.columns) (raw a.columns c)) ∈ theory M x := by
  intro d
  rw [primaryCaps,all_iff g]
  intro i
  simp only [Fm.subst_imp,subst_lt,subst_rationalLE,subst_determinantValue,subst_reference,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,PTm.subst_mul,PTm.subst_zero]
  apply close (maximal M x) uses
  ipra_enter [hi] with [ha,hb,hx,hr,hf,hu,hd,hc]
  have e := reference_radius a L r K J V u i ha hb hx hr hf hi hu
  exact transitive (gram_of_radius _ _ _ _ _ hr e)
    (cover D a.columns (sizeAt a L K) hd c hc)

#print axioms side

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
