import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotEvaluation

/-! For the actual raw marking of a source family, a surviving input weight implies a surviving coordinate of its evaluation. Take the field degree to be the spaced length of the table. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weighted_coordinate_single)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open SourceCoefficientReductionCertificate (pivotIdentity subst_pivotIdentity)
open SourceCoefficientReductionTriangularIdentity (pivotsBelow)
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open SourceCoefficientReductionInvariant (sourceInputsValid)
open SourceCoefficientReductionInverseCap (markedHorizon markedTable)
open SourceCoefficientReductionPivotIdentity (pivotColumns raw_pivot_identity)
open TerminalBorderingColumns (columnCount)
open TerminalDiagramRadix (diagramRadix diagramDegree)
open TerminalSourceFamilyTable (familyAt profile)
open TerminalSourceRawFibreMarking (rawFibreMarking)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Family (n : ℕ) where
  diagram : PTm n
  fibres : PTm n
  shape : PTm n
  rows : PTm n
  level : PTm n
  rank : PTm n

namespace Family

variable (a : Family n)

def valid := sourceInputsValid a.diagram a.fibres a.shape a.rows a.level a.rank
def members := familyAt a.shape a.rank a.level
def size := length a.members
def count := columnCount (profile a.shape a.rows a.level)
def radix := diagramRadix a.diagram a.count
def marking := rawFibreMarking a.diagram a.fibres a.members a.count
def coefficients := markedTable a.diagram a.marking a.count a.size
def horizon := markedHorizon a.diagram a.marking a.count a.size
def extent := succ a.horizon
def pivots := pivotColumns a.shape a.radix a.rank a.level
def fieldDegree (p J : PTm n) := pw p J*a.extent
def pivotIndex (p J H A : PTm n) :=
  pw p J * entry a.pivots (lastResidue (pw p (succ H)) A a.size)
def evaluation (p S H J A : PTm n) :=
  evaluateRows p (a.fieldDegree p J) S H J a.radix a.extent A a.coefficients a.size a.extent

theorem table_identity (h : Γ ⊢[PRAAx] a.valid) :
    Γ ⊢[PRAAx] pivotIdentity a.coefficients a.pivots a.size a.extent :=
  raw_pivot_identity _ _ _ _ _ _ h

theorem extent_bound : Γ ⊢[PRAAx] le a.extent (pw a.radix a.extent) := by
  have h := pw_bernoulli_unit (Γ := Γ) one a.horizon
  have k := (Common.one_le_succ (diagramDegree a.diagram a.count) (Γ := Γ))
  refine le_trans ?_ (pw_le_pw a.extent (Order.succ_le_succ k))
  unfold extent
  ipra_rw [pw_base_one,pw_base_one] at h
  ipra_le sl h + sl (zero_le (one : PTm n) (Γ := Γ))

theorem field_positive (p J : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le one (a.fieldDegree p J) :=
  Common.one_le_mul _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) J) (Common.one_le_succ _)

theorem evaluation_live (p S H J A i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] a.valid)
    (hi : Γ ⊢[PRAAx] lt i a.size)
    (live : Γ ⊢[PRAAx] neg (rem (entry A i) (pw p (succ H)) ≐ zero)) :
    let e := a.pivotIndex p J H A
    Γ ⊢[PRAAx] lt e (a.fieldDegree p J) ⋏
      neg (rem (entry (a.evaluation p S H J A) e) (pw p (succ H)) ≐ zero) :=
  eval_pivot p _ S H J a.radix a.extent A _ _ _ _ i hp (Common.one_le_succ _)
    a.extent_bound (le_refl _) (a.table_identity h) hi live

end Family

#print axioms Family.table_identity
#print axioms Family.extent_bound
#print axioms Family.field_positive
#print axioms Family.evaluation_live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
