import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandJoin

/-! Reading a joined vector at W*j+i gives the product of the two residues. The lower digit can vary independently of the upper digit. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weighted_coordinate_single)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem join_at (w : PTm 2) (q F W L A x j i : PTm n)
    (fit : Γ ⊢[PRAAx] le (W*L) F) (hj : Γ ⊢[PRAAx] lt j L) (hi : Γ ⊢[PRAAx] lt i W) :
    Γ ⊢[PRAAx] entry (joinBands w q F W L A x) (W*j+i) ≐ rem (inst2 w j x * rem (entry A i) q) q := by
  have hl := lt_of_lt_of_le (band_lt W L j i hj hi) fit
  have hw := le_trans (Common.one_le_succ _) hi
  have div := (div_mod_unique_at (Common.pos_of_one_le hw) (.eqRefl (W*j+i)) hi).andE₁
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans ?_
  refine (weighted_coordinate_single _ _ _ _ _ _ j hj ?_).eqTrans ?_
  · ipra_enter [_hk,ne] with [hw,hl,div] using [subst_joinData]
    ipra_scope k sh Δ shifting [q,F,W,L,A,x,i,j]
    refine (entry_congr (join_band _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    exact band_miss _ _ _ _ _ _ hw hl (.impI (ne.wk.impE (Prf.hyp0.eqTrans div.wk)))
  · have read := (entry_congr (join_band q F W A x j) (.eqRefl _)).eqTrans (band_at _ _ _ _ _ i hi hl)
    exact congrAp2 remF (congrMul (join_weight _ _ _ _ _ _ _) read) (.eqRefl _)

#print axioms join_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
