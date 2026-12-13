import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTuplePaddingFit

/-! Use the sum of the local family sizes to bound the row digits independently of the diagram radix used for coefficient degrees. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tupleBase (X Q : PTm n) := succ (ap2 (sumF (tupleLocalSize (var 1) (var 0))) Q X)
ipra_subst tupleBase

theorem tuple_base_pos (X Q : PTm n) :
    Γ ⊢[PRAAx] le one (tupleBase X Q) := Common.one_le_succ _

theorem tuple_base_at (X Q s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] lt (tupleFamily X s).size (tupleBase X Q) := by
  have eq : Γ ⊢[PRAAx] inst2 (tupleLocalSize (var 1) (var 0)) s X ≐ tupleLocalSize X s := by
    ipra_eval [subst_tupleLocalSize]
  exact Order.lt_succ_of_le (le_congr eq (.eqRefl _) (sum_term_le _ (x := X) hs))

#print axioms tuple_base_pos
#print axioms tuple_base_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
