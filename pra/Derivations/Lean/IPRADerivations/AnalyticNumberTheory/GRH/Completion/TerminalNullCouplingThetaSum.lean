import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFilteredSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPlan

/-! Remove selection from any sum whose summand depends on the selected tag. -/

set_option autoImplicit false
set_option maxHeartbeats 1510000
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
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel_rank)
open GaussianRationalFubini (rowBody row_entry)
open private read_term from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRawProduct

variable {Γ : List (Fm PTm 1)}

/-- Weight every index by its test bit. The second input to the sum carries
the fixed output word and the common parameter, as in the matrix rows. -/
def allIndices (y : PTm 1) (Z : PTm 2) : PTm 2 :=
  inst2 (sg (inst2 keepBody (var 0) (Syn.shift y)) * Z) (var 0) (sndT (var 1))

theorem sum_selected (p r d U M j : PTm 1) (f Z : PTm 2)
    (h : ∀ {Δ : List (Fm PTm 2)} (t : PTm 2),
      Δ ⊢[PRAAx] inst2 f t (pairT (Syn.shift j) (var 1)) ≐
        inst2 Z (selected (Syn.shift p) (Syn.shift r) (Syn.shift d) (Syn.shift U)
          (Syn.shift M) t) (var 1)) :
    let y := inputs p r d U M
    Γ ⊢[PRAAx] ap2 (sumF f) (size p r d U M) (pairT j (var 0)) ≐
      ap2 (sumF (allIndices y Z)) (horizon r d U) (pairT j (var 0)) := by
  intro y
  refine filtered_sum keepBody f (allIndices y Z) (horizon r d U) y _ ?_
  ipra_enter [hi] using [subst_pairT]
  let k := inst2 keepBody (var 0 : PTm 2) (Syn.shift y)
  let t := rank keepBody (var 0 : PTm 2) (Syn.shift y)
  refine (read_term (sg k * Z) j).eqTrans (Prf.eqTrans ?_ (congrMul (.eqRefl _) (h t)).eqSymm)
  ipra_cases (eq_or_ne k zero) as [bad,good] with [hi]
  · ipra_rw [bad,sg_zero,zero_mul,zero_mul]
  · have e := sel_rank keepBody hi good
    have idx : inst2 Z (var 0 : PTm 2) (var 1) = Z := source_index Z
    refine congrMul (.eqRefl _) ?_
    simpa only [selected,t,y,Syn.shift,subst_inputs,subst_horizon,idx] using
      (congrInst2 Z e (.eqRefl (var 1))).eqSymm

#print axioms sum_selected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
