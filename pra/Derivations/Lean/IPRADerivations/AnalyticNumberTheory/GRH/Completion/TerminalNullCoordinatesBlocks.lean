import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesLinear

/-! Group a modular sum into consecutive blocks of equal length.
Only the residue of each block is prescribed. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rem_block_sum (f g : PTm 2) (q N M x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      rem (ap2 (sumF (offB f)) (Syn.shift N) (pairT (Syn.shift N * var 0) (Syn.shift x)))
        (Syn.shift q) ≐ rem (inst2 g (var 0) (Syn.shift y)) (Syn.shift q))) :
    Γ ⊢[PRAAx] rem (ap2 (sumF f) (N*M) x) q ≐ rem (ap2 (sumF g) M y) q := by
  ipra_induct_upto M
  · ipra_rw [mul_zero,sum_zero,sum_zero]
  · ipra_step [ih,hi] with [hq]
    ipra_scope j sh Δ shifting [N,x,y,q]
    have eq := (congrAp2 (Γ := Δ) (sumF f) (mul_succ N' j) (.eqRefl x')).eqTrans (sum_split _ _ _ _)
    exact (congrAp2 remF eq (.eqRefl _)).eqTrans
      ((rem_add_congr (Common.pos_of_one_le hq) ih (h.allOpen.wk.wk.impE hi)).eqTrans
        (congrAp2 remF (sum_succ' g j y').eqSymm (.eqRefl _)))

#print axioms rem_block_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
