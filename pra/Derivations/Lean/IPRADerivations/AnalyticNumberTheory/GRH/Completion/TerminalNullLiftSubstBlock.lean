import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstMultiply

/-! The inner sum of a product list equals a monomial weight times a vector product. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at weighted_coordinate_single)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries product_fold_zero product_fold_succ)
open HeckeColengthPackedMinor (modulus width)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coordinate_mul (p F S H V P z i l : PTm n) :
    Γ ⊢[PRAAx] inst2 (coordinateBody monomialWeight mixedBody) i
        (pairT (mulData p F S H V P z) l) ≐
      pw z (exponent P i) * entry (liftMul p F S H V (vector P i)) l :=
  (coordinate_body_at _ _ _ _ _).eqTrans (congrMul (weight_mul_at _ _ _ _ _ _ _ _)
    (entry_congr (mixed_at _ _ _ _ _ _ _ _) (.eqRefl _)))

theorem at_offset (p F S H P Q z i j l : PTm n) (hi : Γ ⊢[PRAAx] lt i (count P))
    (hj : Γ ⊢[PRAAx] lt j (count Q)) :
    Γ ⊢[PRAAx] inst2 (offB (coordinateBody weights vectors)) i
      (pairT (count P*j) (pairT (pairT (product p F S H P Q) z) l)) ≐
      pw z (exponent Q j) * inst2 (coordinateBody monomialWeight mixedBody) i
        (pairT (mulData p F S H (vector Q j) P z) l) := by
  refine (inst2_offB_pair _ _ _ _).eqTrans ((coordinate_at _ _ _ _).eqTrans ?_)
  ipra_rw [product_exponent p F S H P Q i j hi hj,pw_add,
    product_vector p F S H P Q i j hi hj,coordinate_mul] using [subst_entry]
  ipra_ring

theorem inner_sum (p F S H P Q z j l : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] le one F) (hj : Γ ⊢[PRAAx] lt j (count Q))
    (hl : Γ ⊢[PRAAx] lt l F) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] rem (ap2 (sumF (offB (coordinateBody weights vectors))) (count P)
      (pairT (count P*j) (pairT (pairT (product p F S H P Q) z) l))) q ≐
      rem (pw z (exponent Q j) * entry (liftMul p F S H (vector Q j) (eval q F P z)) l) q := by
  intro q
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H)
  have e := (entry_congr (mul_eval p F S H (vector Q j) P z hp hF) (.eqRefl l)).eqTrans
    (weighted_vector_at _ _ _ _ _ _ _ hl)
  refine Prf.eqTrans ?_ (rem_mul_congr (Common.pos_of_one_le hq) (.eqRefl _)
    (rem_eq_of_eq_rem (Common.pos_of_one_le hq) e).eqSymm)
  refine rem_sum_factor _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hj] using [subst_count,subst_exponent,subst_vector,subst_product,subst_mulData]
  exact congrAp2 remF (at_offset _ _ _ _ _ _ _ _ _ _ hi hj) (.eqRefl _)

#print axioms coordinate_mul
#print axioms at_offset
#print axioms inner_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
