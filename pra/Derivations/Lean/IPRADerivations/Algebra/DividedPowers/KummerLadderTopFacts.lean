import IPRADerivations.Algebra.FiniteSeries.TopVanishing
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar
import IPRADerivations.Algebra.DividedPowers.KummerLadderConstant
import IPRADerivations.Algebra.DividedPowers.SepticZeta

/-! # Top terms of the lowered square and of `(−1)²`

* `entry_past`: an entry of a sequence past its length reads the last entry.
* `lower_vanish_above`: `lowerJet` of a jet vanishing above `d + 1` vanishes above
  `d`, when `d + 2` is in range.
* `neg_unit_square`: `(−1)·(−1) = 1` in the coefficients, from `(q−1)² ≡ 1`. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence drop subst_drop)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] in
/-- Past its length, a sequence reads its last entry. -/
theorem entry_past (values : PTm 2) (N x i : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hi : Γ ⊢[PRAAx] le N i) :
    Γ ⊢[PRAAx] entry (sequence values N x) i ≐ entry (sequence values N x) (pred N) := by
  have fN : Γ ⊢[PRAAx] fstT (sequence values N x) ≐ N := fst_pair _ _
  have e1 : Γ ⊢[PRAAx] monus (fstT (sequence values N x)) (succ i) ≐ zero :=
    (congrMonus fN (eq_add_of_le (le_trans hi (le_succ_self i)))).eqTrans (monus_add _ _)
  have e2 : Γ ⊢[PRAAx] monus (fstT (sequence values N x)) (succ (pred N)) ≐ zero :=
    (congrMonus fN (Common.pos_of_one_le hN).eqSymm).eqTrans (monus_self N)
  unfold entry
  ipra_rw [e1,e2] using [subst_drop]

theorem lower_vanish_above (q F N x d : PTm n) (values : PTm 2)
    (hZ : Γ ⊢[PRAAx] jetVanishAbove q F N (sequence values N x) (succ d))
    (range : Γ ⊢[PRAAx] lt (succ (succ d)) N) :
    Γ ⊢[PRAAx] jetVanishAbove q F N (lowerJet N (sequence values N x)) d := by
  unfold jetVanishAbove
  ipra_enter [hi,hd] with [hZ,range] using [subst_jetVanishAbove,subst_lowerJet,subst_sequence,subst_entry,
    subst_coeffZero]
  ipra_scope i sh Δ shifting [q,F,N,x,d]
  refine (lower_jet_at _ _ _ hi).eqTrans ?_
  ipra_cases (lt_or_eq_of_le hi) as [inside,edge] with [hZ,range,hi,hd]
  · exact jet_vanish_above_at _ _ _ _ _ _ hZ inside (Order.succ_le_succ hd)
  · have N1 : _ ⊢[PRAAx] le one N' := le_congr (.eqRefl _) edge (Common.one_le_succ _)
    have past := entry_past values N' x' (succ i) N1 (le_congr edge (.eqRefl _) (le_refl _))
    have back : _ ⊢[PRAAx] pred N' ≐ i := (congrPred edge.eqSymm).eqTrans (pred_succ i)
    have far : _ ⊢[PRAAx] lt (succ d') i :=
      Common.le_of_lt_succ (lt_congr (.eqRefl _) edge.eqSymm range)
    exact past.eqTrans ((entry_congr (.eqRefl _) back).eqTrans (jet_vanish_above_at _ _ _ _ _ _ hZ hi far))

/-- `(−1)·(−1) = 1`. -/
theorem neg_unit_square [ModularCoefficients] (q F R S : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffScale q F (pred q) (coeffUnit q F R S))
      (coeffScale q F (pred q) (coeffUnit q F R S)) ≐ coeffUnit q F R S := by
  have q1 := le_trans Common.one_le_two hq
  let u := coeffUnit q F R S
  have e : Γ ⊢[PRAAx] coeffScale q F (rem (pred q * pred q) q) (coeffMul q F R S u u) ≐
      coeffScale q F one (coeffMul q F R S u u) := by
    ipra_rw [Cleared.pred_square_rem q hq] using [subst_coeffScale]
  exact (coeff_scalar_left _ _ _ _ _ _ _ q1).eqTrans
    ((scalar_right_congr _ _ _ (coeff_scalar_right _ _ _ _ _ _ _ q1 hF)).eqTrans
      ((scale_mul _ _ _ _ _ q1).eqTrans ((coeff_scale_rem _ _ _ _ q1).eqTrans
        (e.eqTrans ((one_product _ _ _ _ _ _ q1).eqTrans (unit_square _ _ _ _ hq hF hR))))))

#print axioms entry_past
#print axioms lower_vanish_above
#print axioms neg_unit_square

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
