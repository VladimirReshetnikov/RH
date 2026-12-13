import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTwistKronecker

/-! The same ambient field degree admits the full leading square at any site whose rank fits in the available directions. -/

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

variable (a : FamilyNetwork n) (s : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hs : Γ ⊢[PRAAx] lt s a.Q)
    (hm : Γ ⊢[PRAAx] le (a.family s).rank a.m)
    (hn : Γ ⊢[PRAAx] le (a.family s).rank a.N)
include hp hs hm hn

theorem square_capacity :
    let h := (a.family s).rank
    Γ ⊢[PRAAx] le (siteWeight a.p a.J a.spacing s *
      pw (a.family s).radix (directionStride h h)) a.degree := by
  intro h
  let X := tupleExtents a.records a.Q
  let B := tupleRadices a.records a.Q
  have budget := le_trans (radix_budget_at X B a.Q s hs) (radix_budget_power a.p X B a.Q hp)
  have base := le_congr (tuple_radix_at a.records a.Q s hs) (.eqRefl _)
    (le_trans (le_add_left _ _) budget)
  have width : Γ ⊢[PRAAx] le (directionStride h h) (directionStride a.m a.N) :=
    Order.succ_le_succ (pairT_mono hm hn)
  have room := le_congr (.eqRefl _) (pw_pow a.p (radixBudget X B a.Q) (directionStride a.m a.N))
    (le_trans (pw_le_pw_exp (Common.one_le_succ _) width) (pw_le_pw _ base))
  exact site_capacity a.p a.J a.spacing a.Q a.degree s _ (le_trans Common.one_le_two hp.andE₁)
    hs (le_refl _) room

theorem square_nonzero (H : PTm n) :
    Γ ⊢[PRAAx] neg (packResidueVector a.p a.degree
      (liftDet a.p a.degree a.S H (entry a.directions s) (a.family s).rank) ≐ zero) := by
  unfold directions
  ipra_rw [radix_site a.p a.J a.spacing (tupleRadices a.records a.Q) a.degree a.m a.N a.Q s hs,
    tuple_radix_at a.records a.Q s hs] using [subst_packResidueVector,subst_liftDet,subst_kroneckerRows]
  exact twist_kronecker_nonzero _ _ _ _ _ _ _ _ _ hp (a.square_capacity s hp hs hm hn)
    (Order.succ_le_succ (Common.one_le_succ _)) hm hn

#print axioms square_capacity
#print axioms square_nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
