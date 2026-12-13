import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullImageRejected
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceLayout

/-! One scalar congruence per accepted word controls all columns by integrality of the source entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianRationalSyntheticBounds (natCode)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open MinorSource (fixed weights context family width)
open MinorAxis (factors)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open TerminalJetChain (first)
open RationalFiniteFubini (column)
open MinorAxis (setup)
open MinorSource (shared sites targets)
open MinorSubst (slotImage volume)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem weight_column (g : Generated M x) (T Z P b l c d j : PTm 1)
    (hp : prime a.p ∈ theory M x)
    (live : ∀ v : PTm 1, lt v a.fullWords ∈ theory M x → a.fullFits v ∈ theory M x →
      weightAgreement a T Z P b l c v ∈ theory M x) :
    let A := inputs (family T a.records a.Q)
    let s := width a.records a.Q
    let R := scales weights (context T a.records Z a.Q)
    agreesAt a.p (succ P) (multiply (natCode c) (a.retainedCoefficient P b l A s d j))
      (column (first R (fillingMatrix A s d)) j a.fullWords (var 0)) ∈ theory M x := by
  intro A s R
  let L := a.retainedScalar P b l
  have h : Fm.all (lt (var 0) (Syn.shift a.fullWords) ⟶
      agreesAt (Syn.shift a.p) (Syn.shift (succ P))
        (inst2 (scaled L (natCode c)) (var 0) (Syn.shift (var 0 : PTm 1)))
        (inst2 R (var 0) (Syn.shift (var 0 : PTm 1)))) ∈ theory M x := by
    rw [all_iff g]
    simp only [Fm.subst_imp,subst_lt,subst_agreesAt,subst_inst2,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero]
    exact all_words a T Z P b l c hp live
  have ctx := prepend hp (prepend h (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) ctx (scaled_agreement L R (family T a.records a.Q) s d
    (natCode c) a.p (succ P) a.fullWords j (item ctx 0) (item ctx 1))

#print axioms weight_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout
