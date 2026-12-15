import IPRADerivations.Algebra.DividedPowers.SignedLinearRows

/-! # The two product equations for the signed derivative history -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.PTm (num)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable [Coefficients] [ModularCoefficients]

theorem integer_diff_t (b : ℕ) (q F R S d C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let v := integerColumn b readV q F R S d C
    let t := integerColumn b readT q F R S d C
    Γ ⊢[PRAAx] tableDiff d t ≐ jetScale q F d (pred q) (tableMul q F R S d v t) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using
    [subst_tableDiff,subst_integerColumn,subst_jetScale,subst_tableMul,pw]
  ipra_scope i sh Δ shifting [q,F,R,S,C,d]
  have rows := integer_history_prefix b C' d' i (le_of_lt hi)
  refine (table_diff_at _ _ _ hi).eqTrans ((integer_column_at b readT _ _ _ _ _ _ _ hi).eqTrans ?_)
  refine (pair_image_congr _ _ _ _ (readT_row (integer_history_step b _ _ _ hi))).eqTrans ?_
  refine (pair_image_flip _ _ _ _ _ hq hF hR).eqTrans (Prf.eqTrans ?_ (jet_scale_at _ _ _ _ _ _ hi).eqSymm)
  refine scalar_right_congr _ _ _ (Prf.eqTrans ?_ (table_mul_at _ _ _ _ _ _ _ _ hi).eqSymm)
  exact pair_convolution_image _ _ _ _ _ _ _ _ _ _ _ hq hF hR
    (integer_column_matches b _ _ _ _ _ _ _ _ (le_of_lt hi) (readV_through rows))
    (integer_column_matches b _ _ _ _ _ _ _ _ (le_of_lt hi) (readT_through rows))

theorem integer_diff_u (b : ℕ) (q F R S d C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let x := integerColumn b readX q F R S d C
    let u := integerColumn b readY q F R S d C
    Γ ⊢[PRAAx] tableDiff d u ≐ jetAdd q F d
      (jetAdd q F d (jetScale q F d (num b) (jetUnit q F R S d))
        (jetScale q F d (num 6) (tableMul q F R S d x x)))
      (jetAct q F R S d (pairImage q F R S C) x) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using
    [subst_tableDiff,subst_integerColumn,subst_jetScale,subst_tableMul,subst_jetAdd,
      subst_jetAct,subst_jetUnit,subst_pairImage,PTm.subst_num,num,pw]
  ipra_scope i sh Δ shifting [q,F,R,S,C,d]
  have rows := integer_history_prefix b C' d' i (le_of_lt hi)
  have x := integer_column_matches b readX q' F' R' S' d' C' i (le_of_lt hi) (readX_through rows)
  refine (table_diff_at _ _ _ hi).eqTrans ((integer_column_at b readY _ _ _ _ _ _ _ hi).eqTrans ?_)
  refine (pair_image_congr _ _ _ _ (readY_row (integer_history_step b _ _ _ hi))).eqTrans ?_
  refine (pair_image_plus _ _ _ _ _ _ hq hF hR).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm)
  refine sum_congr _ _ ?_ ?_
  · refine (pair_image_plus _ _ _ _ _ _ hq hF hR).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm)
    refine sum_congr _ _ ?_ ?_
    · refine (pair_image_scale _ _ _ _ _ _ hq hF hR).eqTrans (Prf.eqTrans ?_ (jet_scale_at _ _ _ _ _ _ hi).eqSymm)
      exact scalar_right_congr _ _ _
        ((pair_image_delta _ _ _ _ _ hq hF hR).eqTrans (sequence_decode constantBody hi).eqSymm)
    · refine (pair_image_scale _ _ _ _ _ _ hq hF hR).eqTrans (Prf.eqTrans ?_ (jet_scale_at _ _ _ _ _ _ hi).eqSymm)
      exact scalar_right_congr _ _ _
        ((pair_convolution_image _ _ _ _ _ _ _ _ _ _ _ hq hF hR x x).eqTrans
          (table_mul_at _ _ _ _ _ _ _ _ hi).eqSymm)
  · refine (pair_image_times _ _ _ _ _ _ hq hF hR).eqTrans (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm)
    exact mul_pair_congr _ _ _ _ (.eqRefl _) (pair_matches_at x (le_refl i))

#print axioms integer_diff_t
#print axioms integer_diff_u

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
