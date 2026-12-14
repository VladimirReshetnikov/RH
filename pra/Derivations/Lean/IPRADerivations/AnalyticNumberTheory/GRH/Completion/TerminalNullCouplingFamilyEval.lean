import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFamilyRead

/-! Evaluation of a concatenation is the sum of the family evaluations
at the original precision, including the empty family and width zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weighted_vector_at weightedCoordinate coordinateBody)

theorem flatten_coordinate (f : PTm 2) (L W x z l a j : PTm n)
    (ha : Γ ⊢[PRAAx] lt a L) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx] inst2 (offB (coordinateBody weights vectors)) j
        (pairT (W*a) (pairT (pairT (flatten f L W x) z) l)) ≐
      inst2 (coordinateBody weights vectors) j (pairT (pairT (inst2 f a x) z) l) := by
  refine (inst2_offB_pair _ _ _ _).eqTrans ?_
  refine (congrInst2 _ (congrAdd (mul_comm _ _) (.eqRefl _)) (.eqRefl _)).eqTrans ?_
  refine (coordinate_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (coordinate_at _ _ _ _).eqSymm)
  exact congrMul (congrAp2 powF (flatten_exponent _ _ _ _ _ _ ha hj) (.eqRefl _))
    (entry_congr (flatten_vector _ _ _ _ _ _ ha hj) (.eqRefl _))

theorem flatten_block (f : PTm 2) (q F L W x z l a : PTm n)
    (ha : Γ ⊢[PRAAx] lt a L) (hl : Γ ⊢[PRAAx] lt l F)
    (size : Γ ⊢[PRAAx] count (inst2 f a x) ≐ W) :
    Γ ⊢[PRAAx] rem (ap2 (sumF (offB (coordinateBody weights vectors))) W
        (pairT (W*a) (pairT (pairT (flatten f L W x) z) l))) q ≐
      entry (eval q F (inst2 f a x) z) l := by
  refine Prf.eqTrans ?_ (weighted_vector_at _ _ _ _ _ _ _ hl).eqSymm
  unfold weightedCoordinate
  ipra_rw [size]
  refine congrAp2 remF ?_ (.eqRefl _)
  apply sum_congr_bounded
  ipra_enter [hj] with [ha] using [subst_flatten,subst_inst2]
  exact flatten_coordinate _ _ _ _ _ _ _ _ ha hj

theorem eval_flatten_at (f : PTm 2) (q F L W x z l : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l F)
    (h : Γ ⊢[PRAAx] familyWidth f L W x) :
    Γ ⊢[PRAAx] entry (eval q F (flatten f L W x) z) l ≐
      rem (ap2 (sumF (familyBody f)) L (familyData q F x z l)) q := by
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans ?_
  unfold weightedCoordinate
  ipra_rw [flatten_count]
  refine rem_block_sum _ _ _ _ _ _ _ hq ?_
  ipra_enter [ha] with [h,hq,hl] using [subst_familyWidth,subst_familyData,subst_flatten]
  refine (rem_eq_of_eq_rem (Common.pos_of_one_le hq) ?_).eqSymm
  exact (family_body_at _ _ _ _ _ _ _).eqTrans
    (flatten_block _ _ _ _ _ _ _ _ _ ha hl (family_width_at _ _ _ _ _ h ha)).eqSymm

#print axioms flatten_coordinate
#print axioms flatten_block
#print axioms eval_flatten_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
