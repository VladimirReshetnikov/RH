import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedRepresentative

/-! For natural lifts, a read at the extra digit implies the signed
congruence required at the original precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at weighted_coordinate_single)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries product_fold_zero product_fold_succ)
open HeckeColengthMonicResidueRepack (product_vector_congr_residues)
open HeckeColengthPackedMinor (modulus width)
open TerminalJetResidueProducts (equalResidues subst_equalResidues rem_sum_factor)
open Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem natural_lift_difference (p H t z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] rem t (pw p (succ (succ H))) ≐ z) :
    Γ ⊢[PRAAx] dvd (pw p (succ H)) (zabs (ZT.ofNat z - ZT.ofNat t)) := by
  let q := pw p (succ (succ H))
  have e : Γ ⊢[PRAAx] t ≐ signedWeight q one (ZT.ofNat t) := by
    change Γ ⊢[PRAAx] t ≐ one*(t+monus q one*zero)
    ipra_ring
  have hd := extra_signed_difference p H one z (ZT.ofNat t) hp
    (h.eqSymm.eqTrans (congrAp2 remF e (.eqRefl _)))
  have eq : ZT.toZ Γ (ZT.ofNat z - ZT.ofNat one*ZT.ofNat t) =
      ZT.toZ Γ (ZT.ofNat z - ZT.ofNat t) := by
    simp only [ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_one,map_one,_root_.one_mul]
  exact dvd_congr (zabs_congr eq) hd

#print axioms natural_lift_difference

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
