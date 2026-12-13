import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualTermOffset

/-! Aggregate the sparse product terms contributed by one linear variable. -/

set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)
open MinorSubst (degreeWord subst_degreeWord)
open LiftSubst

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem term_coordinate (p F S H P M d U i b j l : PTm n) :
    Γ ⊢[PRAAx] inst2 (coordinateBody termWeight termVector) j
      (pairT (termData p F S H P M d U i b) l) ≐
      active d U b j * entry (liftMul p F S H (cell M i j)
        (coeff (pw p (succ H)) F P (lower d b j))) l :=
  (coordinate_body_at _ _ _ _ _).eqTrans (congrMul (term_weight_at _ _ _ _ _ _ _ _ _ _ _)
    (entry_congr (term_vector_at _ _ _ _ _ _ _ _ _ _ _) (.eqRefl _)))

theorem selector_block (p F S H P M d U i b k j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] homogeneous d U P k) (w : Γ ⊢[PRAAx] degreeWord d U b (succ k))
    (room : Γ ⊢[PRAAx] le (succ k) d) (hj : Γ ⊢[PRAAx] lt j U)
    (hl : Γ ⊢[PRAAx] lt l F) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] rem (ap2 (sumF (offB (coordinateBody selector vectors))) (count P)
      (pairT (count P*j) (pairT (pairT (product p F S H P (linear M d U i)) b) l))) q ≐
      rem (inst2 (coordinateBody termWeight termVector) j
        (pairT (termData p F S H P M d U i b) l)) q := by
  intro q
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H)
  have e := (entry_congr (mul_coeff p F S H (cell M i j) P (lower d b j) hp hF) (.eqRefl l)).eqTrans
    (weighted_vector_at _ _ _ _ _ _ _ hl)
  refine Prf.eqTrans ?_ (congrAp2 remF (term_coordinate _ _ _ _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _))
  refine Prf.eqTrans ?_ (rem_mul_congr (Common.pos_of_one_le hq) (.eqRefl _)
    (rem_eq_of_eq_rem (Common.pos_of_one_le hq) e).eqSymm)
  refine rem_sum_factor _ _ _ _ _ _ _ hq ?_
  ipra_enter [ht] with [h,w,room,hj] using [subst_homogeneous,subst_degreeWord,
    subst_count,subst_product,subst_linear,subst_mulData,subst_cell,subst_lower,subst_active]
  exact congrAp2 remF (selector_offset _ _ _ _ _ _ _ _ _ _ _ _ _ _ h w room ht hj) (.eqRefl _)

#print axioms term_coordinate
#print axioms selector_block

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
