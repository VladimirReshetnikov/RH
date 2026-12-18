import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularBuild

/-! # Independence of an initial segment of residue-matrix columns

The vectors with coordinates supported below i are exactly the
words below p^i. Restrict the kernel test to those inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N A l i u v : PTm n}

def independent (p N A l i : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift p) (Syn.shift i)) ⟶
    vanishes (Syn.shift p) (Syn.shift N) (Syn.shift A) (Syn.shift l) (var 0) ≐ one ⟶
    var 0 ≐ zero)

ipra_subst independent [Syn.subst_shift,Syn.shift_subst,subst_vanishes]

theorem independent_at (h : Γ ⊢[PRAAx] independent p N A l i)
    (hu : Γ ⊢[PRAAx] lt u (pw p i)) (z : Γ ⊢[PRAAx] vanishes p N A l u ≐ one) :
    Γ ⊢[PRAAx] u ≐ zero := by
  ipra_elim h at u with [hu,z] using [independent,subst_vanishes]

theorem empty (p N A l : PTm n) : Γ ⊢[PRAAx] independent p N A l zero := by
  unfold independent
  ipra_enter [hu,_z] using [subst_vanishes]
  exact le_antisymm (Order.le_of_lt_succ (lt_congr (.eqRefl _) (pw_zero _) hu)) (zero_le _)

theorem drop_last (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] independent p N A l (succ i)) :
    Γ ⊢[PRAAx] independent p N A l i := by
  have bound := pw_le_pw_exp (le_trans Common.one_le_two hp) (le_succ_self i)
  unfold independent
  ipra_enter [hu,z] with [h,bound] using [subst_independent,subst_vanishes]
  exact independent_at h (lt_of_lt_of_le hu bound) z

theorem diff_lt (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le i N)
    (hu : Γ ⊢[PRAAx] lt u (pw p i)) (hv : Γ ⊢[PRAAx] lt v (pw p i)) :
    Γ ⊢[PRAAx] lt (diff p N u v) (pw p i) :=
  let h := le_trans Common.one_le_two hp
  padd_low h hu (pneg_low h hv hi) hi

theorem image_injective (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le i N)
    (h : Γ ⊢[PRAAx] independent p N A l i)
    (hu : Γ ⊢[PRAAx] lt u (pw p i)) (hv : Γ ⊢[PRAAx] lt v (pw p i))
    (eq : Γ ⊢[PRAAx] act p N A l u ≐ act p N A l v) :
    Γ ⊢[PRAAx] u ≐ v :=
  let b := pw_le_pw_exp (le_trans Common.one_le_two hp) hi
  diff_zero _ _ _ _ hp (lt_of_lt_of_le hu b) (lt_of_lt_of_le hv b)
    (independent_at h (diff_lt hp hi hu hv) (diff_kernel _ _ _ _ _ _ hp eq))

theorem unit_short (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (unitVector p N i) (pw p (succ i)) := by
  have h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift i) (var 0) ⟶
      digit (Syn.shift p) (Syn.shift (unitVector p N i)) (var 0) ≐ zero) := by
    ipra_enter [hj,ij] with [hp] using [subst_digit,subst_unitVector]
    exact (unit_digit _ _ _ _ hp hj).eqTrans (eqb_zero_of_lt ij)
  exact lt_of_high (le_trans Common.one_le_two hp) (unit_lt _ _ _ hp) hi
    ((h.allOpen.wk.impE .hyp0).wk.impE .hyp0)

theorem outside (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] independent p N A l (succ i)) (hu : Γ ⊢[PRAAx] lt u (pw p i))
    (eq : Γ ⊢[PRAAx] act p N A l u ≐ column p N A l i) : Γ ⊢[PRAAx] Fm.bot := by
  have pos := le_trans Common.one_le_two hp
  have b := lt_of_lt_of_le hu (pw_le_pw_exp pos (le_succ_self _))
  have e := image_injective hp hi h b (unit_short hp hi) (eq.eqTrans (act_unit _ _ _ _ _ hp hi).eqSymm)
  have small := lt_congr e (.eqRefl _) hu
  have top := (unit_digit p N i i hp hi).eqTrans (eqb_of_eq (.eqRefl _))
  exact one_ne_zero _ (top.eqSymm.eqTrans (coef_high_zero pos small (le_refl _)))

#print axioms outside
#print axioms image_injective

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
