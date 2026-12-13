import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationAssembly
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationScale

/-! Read the evaluated source vector as a weighted sum of raw determinant products for the actual record layout. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)
open MinorAxis (setup)
open MinorSource (family words width active)
open GaussianRationalHorner (qzero qmul)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalFubini (rowSumBody row_sum_at)
open HeckeColengthResidueSums (coordinateBody coordinate_body_at)
open RationalGaussianRealPart (embedBody)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalFubini (columnFirst rowFirst fubini)
open HeckeColengthResidueSums (weightedVector weighted_vector_at)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {Δ : List (Fm PTm 1)} {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def determinantSum (P b l T N d z : PTm 1) :=
  rawSum T a.records a.Q (succ d) (visibleNat z) a.m N
    (MinorLift.transform a (succ P) b l) a.degree (succ (MinorLift.horizon a))

theorem record_expanded (P b l E V G C N d z : PTm 1)
    (h : Δ ⊢[PRAAx] setup (MinorSource.records a.records E V G C a.m a.Q N) a.records a.Q)
    (ok : Δ ⊢[PRAAx] MinorSite.valid a.records a.Q) :
    let T := MinorSource.records a.records E V G C a.m a.Q N
    Δ ⊢[PRAAx] expanded a P b l T d z ≐ determinantSum a P b l T N d z :=
  raw_sum _ a.records a.Q G C (succ d) (visibleNat z) a.m N (MinorLift.transform a (succ P) b l)
    a.degree (succ (MinorLift.horizon a)) h ok (MinorSource.records_addressed _ _ _ _ _ _ _ _)

theorem record_coordinate (g : Generated M x) (P b l E V G C N d c J z : PTm 1)
    (hp : prime a.p ∈ theory M x) (hl : lt l a.degree ∈ theory M x)
    (h : setup (MinorSource.records a.records E V G C a.m a.Q N) a.records a.Q ∈ theory M x)
    (ok : MinorSite.valid a.records a.Q ∈ theory M x)
    (wide : le (extent a (MinorSource.records a.records E V G C a.m a.Q N) d) J ∈ theory M x) :
    let T := MinorSource.records a.records E V G C a.m a.Q N
    qAgrees a.p (succ P)
      (visibleNat (entry (VectorGrid.sourceValue a P b (fillings T a.records a.Q)
        (width a.records a.Q) d c J z) l))
      (qmul (visibleNat c) (determinantSum a P b l T N d z)) ∈ theory M x := by
  intro T
  have base := scaled_coordinate a g P b l T d c J z hp hl h ok wide
  have use := prepend h (prepend ok (prepend base (by simp [Uses] : Uses (theory M x) [])))
  apply close (maximal M x) use
  exact q_agree_congr (.eqRefl _)
    (qmul_congr (.eqRefl _) (record_expanded a P b l E V G C N d z (item use 0) (item use 1)))
    (item use 2)

#print axioms record_expanded
#print axioms record_coordinate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
