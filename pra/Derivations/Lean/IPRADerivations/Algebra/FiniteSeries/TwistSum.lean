import IPRADerivations.Algebra.FiniteSeries.LinearTwist
import IPRADerivations.Algebra.FiniteSeries.GeometricCoefficients
import IPRADerivations.Algebra.FiniteSeries.TableSums
import IPRADerivations.Algebra.FiniteSeries.Folds

/-! # Sum a finite orbit of linear twists coefficient by coefficient -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def linearTwistBody : PTm 2 :=
  let x := fstT (var 1)
  let a := fstT (fstT x)
  let b := sndT (fstT x)
  let c := fstT (sndT x)
  let u := sndT (sndT x)
  linearTwist (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (fstT u) (sndT u)
    (sndT (var 1)) (var 0)

theorem linear_twist_body_at (q F R S d L Z s A i : PTm n) :
    Γ ⊢[PRAAx] inst2 linearTwistBody i (pairT (tripleData q F R S d L Z s) A) ≐
      linearTwist q F R S d L Z s A i := by
  ipra_eval [linearTwistBody,tripleData,subst_linearTwist]

def twistSum (q F R S d L Z s A m : PTm n) :=
  jetSum linearTwistBody q F (wordLength d L) m (pairT (tripleData q F R S d L Z s) A)
omit [Coefficients] in
ipra_subst twistSum [subst_jetSum,subst_wordLength,subst_tripleData]

theorem twist_sum_at (q F R S d L Z s A m i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    Γ ⊢[PRAAx] entry (twistSum q F R S d L Z s A m) i ≐
      coeffMul q F R S (coeffSum geomBody q F m
        (geomArgs q F R S (coeffMul q F R S (coeffPower q F R S Z (quo i (wordBlock d L)))
          (coeffScalar q F R S s)))) (entry A i) := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_sum_at _ _ _ _ _ _ _ hi).eqTrans (Prf.eqSymm ?_)
  refine (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans (fold_product _ _ _ _ _ _ _ _ _ _ pos ?_)
  ipra_enter [_hj] with [hq,hF,hR,hi,pos] using [subst_coeffMul,subst_entry,subst_inst2,
    subst_geomArgs,subst_coeffPower,subst_coeffScalar,subst_wordBlock,subst_tripleData,subst_wordLength,pw,quo]
  refine (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (geom_at _ _ _ _ _ _) (.eqRefl _)).eqTrans (Prf.eqSymm ?_)
  refine (jet_slice_at _ _ _ _).eqTrans ?_
  exact (entry_congr (linear_twist_body_at _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (linear_twist_at _ _ _ _ _ _ _ _ _ _ _ hq hF hR hi)

#print axioms linear_twist_body_at
#print axioms twist_sum_at

end LeanProofs.IPRA.Algebra.FiniteSeries
