import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleDelta
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleIsolate

/-! Only tuples whose weight survives at the target precision require a family at each site. This pointwise hypothesis supplies the internal triangular statement. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open HeckeColengthResidueSums (weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthPackedMinor (width)
open Primes (prime)
open Valuation (val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero)
open TerminalSourceFamilyTable (horizon)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {Γ : List (Fm PTm 1)}

def tupleSupported (Ω : Set (Fm PTm 1)) (p F S H m J c U Y K A B E N r Q P T D W : PTm 1) : Prop :=
  let q := pw p (succ H)
  let v := lastResidue q W (pw D Q)
  ∀ w : PTm 1, lt w (pw D Q) ∈ Ω → (rem (entry W w) q ≐ zero) ∉ Ω →
    ∀ s : PTm 1, lt s Q ∈ Ω →
      tupleSite Ω p F S H m J c U Y K A B E N r P (entry T w) s (digit D w s) (digit D v s)

variable {M : PRAModel} {x : M.V}
variable (p F S H m J c U Y K A B E N r Q : PTm 1)
    (hp : prime p ∈ theory M x) (fit : le (pw p J * pw (pw p c) Q) F ∈ theory M x)
    (P T D W : PTm 1) (hD : le one D ∈ theory M x)
    (data : tupleSupported (theory M x) p F S H m J c U Y K A B E N r Q P T D W)

include hp fit hD data

theorem supported_triangle (g : Generated M x)
    (hv : lt (lastResidue (pw p (succ H)) W (pw D Q)) (pw D Q) ∈ theory M x) :
    tupleTriangle p F S H Q W T (pw D Q) (bandIndex p J c P Q) ∈ theory M x := by
  unfold tupleTriangle
  rw [all_iff g]
  simp only [Fm.subst_imp,subst_lt,subst_tupleAt,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  intro w hw
  change tupleAt p F S H Q W T (pw D Q) (bandIndex p J c P Q) w ∈ theory M x
  intro live early
  exact (tuple_delta p F S H m J c U Y K A B E N r Q hp fit P (entry T w) D w _
    (data w hw live) g hD hv early).2

theorem supported_read (g : Generated M x) (i : PTm 1) (hi : lt i (pw D Q) ∈ theory M x)
    (nz : (rem (entry W i) (pw p (succ H)) ≐ zero) ∉ theory M x) :
    let q := pw p (succ H)
    let v := lastResidue q W (pw D Q)
    let l := bandIndex p J c P Q
    lt l F ∈ theory M x ∧ (entry (tupleSum p F S H Q W T (pw D Q)) l ≐ rem (entry W v) q) ∈ theory M x ∧
      (rem (entry W v) q ≐ zero) ∉ theory M x := by
  intro q v l
  have nil : Uses (theory M x) [] := by simp [Uses]
  have live : neg (rem (entry W i) q ≐ zero) ∈ theory M x := nz
  have use := prepend hi (prepend live nil)
  have last := close (maximal M x) use (last_residue q W _ _ (item use 0) (item use 1))
  have hl := (replayed_product g p F S H m J c U Y K A B E N r Q P (entry T v) hp fit
    (fun s hs => tuple_site_realized (data v last.1 last.2.1 s hs))).1
  have tri := supported_triangle p F S H m J c U Y K A B E N r Q hp fit P T D W hD data g last.1
  have ctx := prepend hp (prepend hl (prepend tri use))
  exact ⟨hl,close (maximal M x) ctx (tuple_isolate p F S H Q W T _ l i
    (item ctx 0) (item ctx 1) (item ctx 3) (item ctx 4) (item ctx 2)),last.2.1⟩

#print axioms supported_triangle
#print axioms supported_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
