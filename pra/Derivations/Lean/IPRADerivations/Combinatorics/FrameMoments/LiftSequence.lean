import IPRADerivations.Combinatorics.FrameMoments.LiftWeights
import IPRADerivations.Combinatorics.UniformBlocks

/-! # Constructing the kernel height from lift multiplicities

Start with a kernel of size Q^b. Each further stage contributes one
to the height exactly when the representative coset is occupied.
Thus no logarithm or separate height oracle is required. -/

set_option autoImplicit false
set_option maxHeartbeats 170000

namespace LeanProofs.IPRA.Combinatorics.FrameMoments

open_ipra exports
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.Foundations.BoundedFormulas (sg_of_zero)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q b j y i r s u L : PTm n}

def liftBody (g : PTm 2) : PTm 2 := inst2 g (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

def liftHeight (g : PTm 2) : PTm 2 :=
  fstT (sndT (var 1)) + ap2 (sumF (sgB (liftBody g))) (fstT (var 1))
    (pairT (var 0) (sndT (sndT (var 1))))

theorem liftBody_at (g : PTm 2) (i j y : PTm n) :
    Γ ⊢[PRAAx] inst2 (liftBody g) j (pairT i y) ≐ height g j y i := by
  ipra_eval [liftBody,subst_inst2]
  exact congrInst2 _ (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))

theorem liftHeight_at (g : PTm 2) (b j y i : PTm n) :
    Γ ⊢[PRAAx] height (liftHeight g) j (pairT b y) i ≐
      b + ap2 (sumF (sgB (liftBody g))) j (pairT i y) := by
  unfold height
  ipra_eval [liftHeight]

theorem liftHeight_positive (g : PTm 2) (j y i : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le one (height (liftHeight g) j (pairT b y) i) :=
  le_trans hb (le_of_eq_add (liftHeight_at _ _ _ _ _))

theorem liftHeight_zero (g : PTm 2) (b y i : PTm n) :
    Γ ⊢[PRAAx] height (liftHeight g) zero (pairT b y) i ≐ b :=
  (liftHeight_at _ _ _ _ _).eqTrans ((congrAdd (.eqRefl _) (sum_zero _ _)).eqTrans (add_zero _))

theorem liftHeight_succ (g : PTm 2) (b j y i : PTm n) :
    Γ ⊢[PRAAx] height (liftHeight g) (succ j) (pairT b y) i ≐
      height (liftHeight g) j (pairT b y) i + sg (height g j y i) := by
  refine (liftHeight_at _ _ _ _ _).eqTrans ((congrAdd (.eqRefl _) (sum_succ' _ _ _)).eqTrans ?_)
  rw [inst2_sgB]
  exact (add_assoc _ _ _).eqSymm.eqTrans (congrAdd (liftHeight_at _ _ _ _ _).eqSymm
    (congrMonus (.eqRefl _) (congrMonus (.eqRefl _) (liftBody_at g i j y))))

def increase (Q r s L : PTm n) :=
  ((L ≐ zero) ⋎ (L ≐ r)) ⋏ s ≐ r + monus Q one * L

ipra_subst increase

theorem increase_power (hq : Γ ⊢[PRAAx] le one Q) (hr : Γ ⊢[PRAAx] pw Q u ≐ r)
    (h : Γ ⊢[PRAAx] increase Q r s L) :
    Γ ⊢[PRAAx] pw Q (u + sg L) ≐ s := by
  refine Prf.eqTrans ?_ h.andE₂.eqSymm
  ipra_cases h.andE₁ as [off,on] with [hq,hr]
  · refine (congrAp2 powF ((congrAdd (.eqRefl _) (sg_of_zero off)).eqTrans (add_zero _))
      (.eqRefl _)).eqTrans (hr.eqTrans ?_)
    exact ((congrAdd (.eqRefl _) (mul_eq_zero_of_right off)).eqTrans (add_zero _)).eqSymm
  have hl := le_congr (.eqRefl _) (hr.eqTrans on.eqSymm) (pw_one_le hq u)
  exact (congrAp2 powF ((congrAdd (.eqRefl _) (Common.sg_of_one_le hl)).eqTrans
    (succ_eq_add_one u).eqSymm) (.eqRefl _)).eqTrans ((lift_full u hq).eqTrans
      (congrAdd hr (congrMul (.eqRefl _) (hr.eqTrans on.eqSymm))))

theorem increase_le (h : Γ ⊢[PRAAx] increase Q r s L) : Γ ⊢[PRAAx] le L r := by
  ipra_cases h.andE₁ as [off,on]
  · exact le_congr off.eqSymm (.eqRefl _) (zero_le _)
  exact le_congr on.eqSymm (.eqRefl _) (le_refl _)

#print axioms liftHeight_succ
#print axioms increase_power

end LeanProofs.IPRA.Combinatorics.FrameMoments
