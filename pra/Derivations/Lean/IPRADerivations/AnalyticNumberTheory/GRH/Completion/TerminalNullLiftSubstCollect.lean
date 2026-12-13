import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstReadout

/-! Any coefficient row read from the collected vectors evaluates to the lifted coordinate. -/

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

theorem grid_monomial (f : PTm 2) (x z j : PTm n) :
    Γ ⊢[PRAAx] inst2 (VectorGrid.monomial f) j (pairT z x) ≐ inst2 f j x * pw z j := by
  ipra_eval [VectorGrid.monomial]
  exact congrMul (congrInst2 f (.eqRefl j) (snd_pair _ _)) (.eqRefl _)

theorem collect (f : PTm 2) (q F P l z J R x : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hl : Γ ⊢[PRAAx] lt l F) (h : Γ ⊢[PRAAx] bounded P R) (hJ : Γ ⊢[PRAAx] lt R J)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      inst2 f (var 0) (Syn.shift x) ≐
        entry (coeff (Syn.shift q) (Syn.shift F) (Syn.shift P) (var 0)) (Syn.shift l))) :
    Γ ⊢[PRAAx] rem (VectorGrid.value f J x z) q ≐ entry (eval q F P z) l := by
  refine Prf.eqTrans ?_ (read_eval q F P l z J R hl h hJ)
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_one_le hq) ?_
  ipra_enter [hj] with [hq,hl] using [subst_count]
  ipra_scope j sh Δ shifting [P,l,q,F]
  have e := row.allOpen.wk.impE hj
  have a := coeff_at q' F' P' j l' hl
  refine (congrAp2 remF (grid_monomial _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (congrAp2 remF (combined_at _ _ _ _ _).eqSymm (.eqRefl _))
  exact rem_mul_congr (Common.pos_of_one_le hq)
    (rem_eq_of_eq_rem (Common.pos_of_one_le hq) (e.eqTrans a)) (.eqRefl _)

#print axioms grid_monomial
#print axioms collect

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
