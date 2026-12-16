import IPRADerivations.Combinatorics.WeightedTests.SpreadMeetNorm
import IPRADerivations.Combinatorics.WeightedTests.SpreadFixerSplit

/-! # Replace a full stabilizer by the norm threshold in a nonnegative sum -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (total restrict restrict_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerAbsorption (remainder)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B : PTm 2} {q r d M L f s z x : PTm n}

def normData (q r d L R f z w t : PTm n) := pairT (state q d L z) (pairT (state r f R w) t)

def threshold (A B C D : PTm 2) : PTm 2 :=
  let x := fstT (var 1)
  let y := fstT (sndT (var 1))
  let t := sndT (sndT (var 1))
  let a := meetNorm A B C D (fstT x) (fstT y) (fstT (sndT x))
    (fstT (sndT (sndT x))) (fstT (sndT (sndT y))) (fstT (sndT y))
    (var 0) (sndT (sndT (sndT x))) (sndT (sndT (sndT y)))
  eqb (monus t a) zero

ipra_subst normData

theorem threshold_at (A B C D : PTm 2) (q r d L R f s z w t : PTm n) :
    Γ ⊢[PRAAx] inst2 (threshold A B C D) s (normData q r d L R f z w t) ≐
      eqb (monus t (meetNorm A B C D q r d L R f s z w)) zero := by
  ipra_eval [threshold,normData,state,subst_eqb,subst_meetNorm]

theorem threshold_of_full (C D : PTm 2) (R w : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] le one r)
    (hM : Γ ⊢[PRAAx] le one M) (cover : Γ ⊢[PRAAx] le M L)
    (full : Γ ⊢[PRAAx] size (radix M) f x ≐ f)
    (fix : Γ ⊢[PRAAx] inst2 (fixer (table A B)) s (pairT x (params (radix M) f (state q d M z))) ≐ one) :
    Γ ⊢[PRAAx] inst2 (threshold A B C D) s (normData q r d L R f z w (pw q f)) ≐ one :=
  (threshold_at _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
    (eqb_of_eq (norm_of_full C D R w hq hr hM cover full fix))

theorem portion_le_threshold (A B C D W h : PTm 2) (d N y u z R w : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] le one r)
    (hM : Γ ⊢[PRAAx] le one M) (cover : Γ ⊢[PRAAx] le M L)
    (full : Γ ⊢[PRAAx] size (radix M) f x ≐ f) :
    Γ ⊢[PRAAx] le (portion W (fixer (table A B)) (remainder h) N y
      (pairT x (params (radix M) f (state q d M z))) u)
      (total W (threshold A B C D) N y (normData q r d L R f z w (pw q f))) := by
  unfold portion total
  ipra_sum_lin on N [_hs] with [hq,hr,hM,cover,full] using
    [subst_state,subst_params,subst_radix,subst_size,subst_normData]
  ipra_rw [restrict_at (restrict W (fixer (table A B))) (remainder h),
    restrict_at W (fixer (table A B)),restrict_at W (threshold A B C D)]
  ipra_rcases bit (table A B) (var 0)
    (pairT (Syn.shift x) (params (radix (Syn.shift M)) (Syn.shift f)
      (state (Syn.shift q) (Syn.shift d) (Syn.shift M) (Syn.shift z)))) as off | on
    with [hq,hr,hM,cover,full]
  · ipra_rw [off,zero_mul,mul_zero]
    exact zero_le _
  · have e := threshold_of_full C D (Syn.shift R) (Syn.shift w) hq hr hM cover full on
    ipra_rw [on,e,one_mul]
    refine le_congr (.eqRefl _) (one_mul _) (mul_le_mul_right _ ?_)
    rw [show ∀ (i u : PTm (n+1)), inst2 (remainder h) i u = monus one (inst2 h i u) by
      simp [inst2,remainder]]
    exact Common.monus_le_self _ _

#print axioms threshold_of_full
#print axioms portion_le_threshold

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
