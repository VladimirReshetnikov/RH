import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstPowerBound

/-! A lifted linear form in the powers indexed by the Kronecker radix. -/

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

def linearBody : PTm 2 :=
  let t := sndT (var 1)
  pairT (pw (succ (fstT (var 1))) (var 0)) (cell (fstT t) (sndT t) (var 0))

def linear (M d U i : PTm n) := make linearBody U (pairT d (pairT M i))
ipra_subst linear [subst_make]

theorem linear_count (M d U i : PTm n) :
    Γ ⊢[PRAAx] count (linear M d U i) ≐ U := count_make _ _ _

theorem linear_term (M d U i a : PTm n) (ha : Γ ⊢[PRAAx] lt a U) :
    Γ ⊢[PRAAx] term (linear M d U i) a ≐ pairT (pw (succ d) a) (cell M i a) := by
  refine (term_make _ _ _ _ ha).eqTrans ?_
  ipra_eval [linearBody,subst_cell]

theorem linear_exponent (M d U i a : PTm n) (ha : Γ ⊢[PRAAx] lt a U) :
    Γ ⊢[PRAAx] exponent (linear M d U i) a ≐ pw (succ d) a :=
  (congrFst (linear_term M d U i a ha)).eqTrans (fst_pair _ _)

theorem linear_vector (M d U i a : PTm n) (ha : Γ ⊢[PRAAx] lt a U) :
    Γ ⊢[PRAAx] vector (linear M d U i) a ≐ cell M i a :=
  (congrSnd (linear_term M d U i a ha)).eqTrans (snd_pair _ _)

theorem linear_bound (M d U i : PTm n) :
    Γ ⊢[PRAAx] bounded (linear M d U i) (pw (succ d) U) := by
  refine bound_of _ _ ?_
  ipra_enter [ha] using [subst_linear,subst_exponent,subst_count]
  ipra_scope a sh Δ shifting [M,d,U,i]
  have h := lt_congr (.eqRefl _) (linear_count M' d' U' i') ha
  exact le_congr (linear_exponent M' d' U' i' a h).eqSymm (.eqRefl _)
    (pw_le_pw_exp (Common.one_le_succ _) (le_of_lt h))

#print axioms linear_count
#print axioms linear_term
#print axioms linear_exponent
#print axioms linear_vector
#print axioms linear_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
