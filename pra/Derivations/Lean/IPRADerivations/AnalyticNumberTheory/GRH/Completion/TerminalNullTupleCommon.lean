import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleSquares
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleCapacity

/-! The determinant exponent is zero or the leading square fits and survives. The common factor uses the full multiplicity list at the original rank. -/

set_option autoImplicit false
set_option maxHeartbeats 1780000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit lt_bit_one_iff lt_of_lt_bit_ne_zero subst_ltBit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FamilyNetwork n)

def squares (H : PTm n) := leadingSquares a.p a.degree a.S H a.directions a.records a.Q

def exponents (b : PTm n) := schurExponents a.records a.counts b a.Q

def commonFactor (H b : PTm n) :=
  twistProduct a.p a.degree a.S H (a.squares H) (a.exponents b) a.Q

theorem twist_site (H b s : PTm n) (hp : Γ ⊢[PRAAx] prime a.p)
    (hb : Γ ⊢[PRAAx] le b a.N) (hs : Γ ⊢[PRAAx] lt s a.Q)
    (hm : Γ ⊢[PRAAx] le (a.family s).rank a.m) :
    Γ ⊢[PRAAx] (entry (a.exponents b) s ≐ zero) ⋎
      neg (packResidueVector a.p a.degree (entry (a.squares H) s) ≐ zero) := by
  ipra_cases (lt_or_le (sourceRank a.records s) b) as [active,inactive] with [hp,hb,hs,hm]
  · refine .orI₂ ?_
    have fit := le_trans (le_of_lt active) hb
    unfold squares
    ipra_rw [leading_square_at _ _ _ _ _ _ _ _ hs] using [subst_packResidueVector]
    exact a.square_nonzero s hp hs hm fit H
  · exact .orI₁ (schur_exponent_inactive _ _ _ _ _ hs inactive)

#print axioms twist_site

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
