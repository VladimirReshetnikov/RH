import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayFrame

/-! The reduction of a dot product is unchanged when the left row is replaced by one with the same field entries. Apply this to a rectangular matrix of directions. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicResidueRepack
  (packResidueVector subst_packResidueVector pack_residue_vector_lt pack_residue_vector_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthCarryPrefix (fixedCarryShearPrefix subst_fixedCarryShearPrefix)
open HeckeColengthPivotMatrix (pivotMatrix subst_pivotMatrix)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem same_dot (p F S g G U h i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (same : Γ ⊢[PRAAx] sameRow p F g G i h) :
    Γ ⊢[PRAAx] fieldDot p F S g U h i j ≐ fieldDot p F S G U h i j := by
  ipra_induct_upto h using [subst_fieldDot]
  · exact (field_dot_zero _ _ _ _ _ _ _ hp).eqTrans (field_dot_zero _ _ _ _ _ _ _ hp).eqSymm
  · ipra_step [ih,hk] with [hp,hF,same] using [Fermat.subst_prime,subst_sameRow,subst_fieldDot]
    ipra_scope k sh Δ shifting [p,F,S,g,G,U,h,i,j]
    have eq := same_row_at p' F' g' G' i' h' k same hk
    refine (field_dot_next p' F' S' g' U' k i' j' hp hF).eqTrans ?_
    exact (WordField.congr_plus p' F' ih (times_congr p' F' eq (.eqRefl (fieldCell p' F' U' k j')))).eqTrans
      (field_dot_next p' F' S' G' U' k i' j' hp hF).eqSymm

theorem replay_matrix (p F S H g G U h m i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hi : Γ ⊢[PRAAx] lt i h) (same : Γ ⊢[PRAAx] sameFrame p F g G h) :
    Γ ⊢[PRAAx] sameRow p F (liftMatrix p F S H g U h h m) (matrix p F S G U h h m) i m := by
  unfold sameRow
  ipra_enter [hj] with [hp,hF,hi,same] using [Fermat.subst_prime,subst_fieldCell,subst_liftMatrix,
    subst_matrix,subst_sameFrame]
  ipra_scope j sh Δ shifting [p,F,S,H,g,G,U,h,m,i]
  exact (field_lift_matrix p' F' S' H' g' U' h' h' m' i' j hp hF hi hj).eqTrans
    ((same_dot p' F' S' g' G' U' h' i' j hp hF (same_frame_row _ _ _ _ _ _ same hi)).eqTrans
      (field_matrix _ _ _ _ _ _ _ _ _ _ hp hi hj).eqSymm)

#print axioms same_dot
#print axioms replay_matrix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
