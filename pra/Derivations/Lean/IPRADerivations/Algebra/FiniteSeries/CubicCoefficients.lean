import IPRADerivations.Algebra.FiniteSeries.CubicIteration
import IPRADerivations.Foundations.SequenceEntries

/-! # Coefficients of the cubic step

Read both coordinates from the same table. Decode the intermediate
square as a single product program before taking the third factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_mul_read (f g : PTm 2) (q F R S N A B i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N (sequence f N A) (sequence g N B)) i ≐
      cauchy f g q F R S A B i :=
  (jet_mul_at _ _ _ _ _ _ _ _ hi).eqTrans (cauchy_congr _ _ _ _ _ _ _ _ _ _ _ _ _
    (jet_read f _ _ _ hi) (jet_read g _ _ _ hi))

theorem jet_mul_sequence (f g : PTm 2) (q F R S N A B : PTm n) :
    Γ ⊢[PRAAx] jetMul q F R S N (sequence f N A) (sequence g N B) ≐
      sequence (productBody f g) N (productData q F R S A B) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_jetMul,subst_sequence,subst_productData]
  exact (jet_mul_read f g _ _ _ _ _ _ _ _ hi).eqTrans
    ((sequence_decode _ hi).eqTrans (product_at f g _ _ _ _ _ _ _)).eqSymm

theorem cubic_step_at (q F R S N a H i : PTm n) (f g : PTm 2) (hi : Γ ⊢[PRAAx] lt i N) :
    let x := sequence f N H
    let y := sequence g N H
    Γ ⊢[PRAAx] entry (cubicStep q F R S N a y x) i ≐
      coeffAdd q F (coeffAdd q F (cauchy g g q F R S H H i)
        (coeffMul q F R S a (cauchy f g q F R S H H i)))
        (coeffScale q F (pred q) (cauchy (productBody f f) f q F R S (productData q F R S H H) H i)) := by
  refine (jet_add_at _ _ _ _ _ _ hi).eqTrans (sum_congr _ _ ?_ ?_)
  · refine (jet_add_at _ _ _ _ _ _ hi).eqTrans (sum_congr _ _ (jet_mul_read g g _ _ _ _ _ _ _ _ hi) ?_)
    exact (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans
      (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_mul_read f g _ _ _ _ _ _ _ _ hi))
  · refine (jet_scale_at _ _ _ _ _ _ hi).eqTrans (scalar_right_congr _ _ _ ?_)
    refine (entry_congr (jet_mul_congr _ _ _ _ _ (jet_mul_sequence f f _ _ _ _ _ _ _) (.eqRefl _))
      (.eqRefl i)).eqTrans ?_
    exact jet_mul_read (productBody f f) f _ _ _ _ _ _ _ _ hi

#print axioms jet_mul_read
#print axioms jet_mul_sequence
#print axioms cubic_step_at

end LeanProofs.IPRA.Algebra.FiniteSeries
