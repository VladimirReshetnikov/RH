import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstLinear

/-! The lifted assignment computed from the original linear coefficient matrix. -/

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

def pointBody : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  eval (fstT (fstT u)) (sndT (fstT u))
    (linear (fstT (sndT u)) (sndT (sndT u)) (fstT v) (var 0)) (sndT v)

def assignment (q F M d U z N : PTm n) :=
  sequence pointBody N (params q F M d U z)
ipra_subst assignment [subst_params,subst_sequence]

theorem point_at (q F M d U z N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (assignment q F M d U z N) i ≐ eval q F (linear M d U i) z := by
  refine (sequence_decode pointBody hi).eqTrans ?_
  ipra_eval [pointBody,params,subst_eval,subst_linear]

def pointTerm : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  pw (sndT (fstT u)) (pw (succ (fstT (fstT u))) (var 0)) *
    entry (cell (fstT (sndT u)) (sndT (sndT u)) (var 0)) v

theorem point_term (M d i z l a : PTm n) :
    Γ ⊢[PRAAx] inst2 pointTerm a (pairT (pairT (pairT d z) (pairT M i)) l) ≐
      pw z (pw (succ d) a) * entry (cell M i a) l := by
  ipra_eval [pointTerm,subst_entry,subst_cell]

theorem assignment_coordinate (q F M d U z N i l : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (entry (assignment q F M d U z N) i) l ≐
      rem (ap2 (sumF pointTerm) U (pairT (pairT (pairT d z) (pairT M i)) l)) q := by
  refine (entry_congr (point_at q F M d U z N i hi) (.eqRefl _)).eqTrans ?_
  unfold eval
  ipra_rw [linear_count] using [subst_weightedVector]
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans (congrAp2 remF ?_ (.eqRefl _))
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ha] using [subst_linear]
  ipra_scope a sh Δ shifting [M,d,i]
  refine (coordinate_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (point_term _ _ _ _ _ _).eqSymm)
  exact congrMul (congrAp2 powF (linear_exponent M' d' _ i' a ha) (.eqRefl _))
    (entry_congr (linear_vector M' d' _ i' a ha) (.eqRefl _))

#print axioms point_at
#print axioms point_term
#print axioms assignment_coordinate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
