import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearIdentity

/-! Specialize the coefficient matrix to the directions and prime-power charges of the network. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (linearIndex subst_linearIndex linear_index_lt volume subst_volume)
open VectorGrid (read_row read_column)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LiftSubst (assignment subst_assignment)
open MinorSubst (slotSite slotHeight slotOrdinal subst_slotSite subst_slotHeight subst_slotOrdinal)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open Primes (prime)
open Fermat (subst_prime)
open HeckeColengthCarryCoefficientSum (dotBody dotData subst_dotData dot_body_at carryDotSum)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FamilyNetwork n)

def network (P W b X : PTm n) :=
  coefficients a.p a.degree a.S P (ReplaySource.replayTables a P) (ReplaySource.powers a.p W a.Q b)
    X a.Q b a.m

def inputs (P b X d z : PTm n) :=
  input (pw a.p (succ P)) a.degree X (volume a.Q b a.m) d z

theorem network_assignment (P W b X d z : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hF : Γ ⊢[PRAAx] le one a.degree) :
    Γ ⊢[PRAAx] assignment (pw a.p (succ P)) a.degree (network a P W b X) d
      (volume a.Q b a.m) z (slotCount a.Q b) ≐
      ReplaySource.slotValues a P W b (inputs a P b X d z) :=
  assignment_eq a.p a.degree a.S P (ReplaySource.replayTables a P) (ReplaySource.powers a.p W a.Q b)
    X a.Q b a.m d z hp hF

#print axioms network_assignment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
