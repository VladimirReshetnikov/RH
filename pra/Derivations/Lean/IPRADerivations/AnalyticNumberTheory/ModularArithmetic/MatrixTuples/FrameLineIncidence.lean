import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameLineRetraction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameChoices
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontalProduct

/-! # Forms taking value one on two vectors

Count the rows U with U eᵢ = U Z = 1. The sum of products of the
two indicators can be interchanged with a sum over Z. Off the
coordinate line a two-column retraction determines this count. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.FiniteLargestFiber (classBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t i j Z m l d L R A B : PTm n}

def lineTarget (p : PTm n) := horizontal p one one (unit p one) (unit p one)

def lineIncidence (p t i Z : PTm n) :=
  frameFiberCount p one t two (lineFrame p t i Z) (lineTarget p)

def lineIncidenceArgs (p t i : PTm n) := pairT p (pairT t i)

def lineIncidenceTerm : PTm 2 :=
  let Z := fstT (var 1)
  let a := sndT (var 1)
  let p := fstT a
  let t := fstT (sndT a)
  let i := sndT (sndT a)
  eqb (mul p one t one (var 0) (basisColumn p t i one)) (unit p one) *
    eqb (mul p one t one (var 0) Z) (unit p one)

ipra_subst lineTarget [subst_horizontal,subst_unit]
ipra_subst lineIncidence [subst_frameFiberCount,subst_lineFrame,subst_lineTarget]
ipra_subst lineIncidenceArgs

theorem lineTarget_lt (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (lineTarget p) (pw p two) :=
  lt_congr (.eqRefl _) (row_size p two)
    (horizontal_lt (succ_eq_add_one one) (unit_lt one hp) (unit_lt one hp))

theorem eqb_horizontal (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt L (size p m l)) (hr : Γ ⊢[PRAAx] lt R (size p m d))
    (ha : Γ ⊢[PRAAx] lt A (size p m l)) (hb : Γ ⊢[PRAAx] lt B (size p m d)) :
    Γ ⊢[PRAAx] eqb (horizontal p m l L R) (horizontal p m l A B) ≐ eqb L A * eqb R B := by
  ipra_cases (eq_or_ne L A) as [e,ne] with [hp,hl,hr,ha,hb]
  · refine Prf.eqTrans ?_ ((congrMul (eqb_of_eq e) (.eqRefl _)).eqTrans (IPRA.one_mul _)).eqSymm
    refine Permutation.eqb_swap (.impI (.impI ?_)) (.impI ?_)
    · exact Prf.hyp1.impE (horizontal_eq _ _ _ e.wk.wk .hyp0)
    exact (horizontal_components hp.wk hl.wk hr.wk ha.wk hb.wk .hyp0).andE₂
  refine (eqb_of_ne (.impI ?_)).eqTrans (mul_eq_zero_of_left (eqb_of_ne ne)).eqSymm
  exact ne.wk.impE (horizontal_components hp.wk hl.wk hr.wk ha.wk hb.wk .hyp0).andE₁

theorem lineIncidence_bit (i U : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hz : Γ ⊢[PRAAx] lt Z (size p t one)) :
    Γ ⊢[PRAAx] eqb (mul p one t two U (lineFrame p t i Z)) (lineTarget p) ≐
      eqb (mul p one t one U (basisColumn p t i one)) (unit p one) *
        eqb (mul p one t one U Z) (unit p one) := by
  have h := le_trans Common.one_le_two hp
  have a := mul_horizontal one U hp (succ_eq_add_one one) (basisColumn_lt t i one h) hz
  exact (Common.congrEqb a (.eqRefl _)).eqTrans
    (eqb_horizontal hp (mul_lt _ _ _ _ _ h) (mul_lt _ _ _ _ _ h) (unit_lt one h) (unit_lt one h))

theorem lineIncidenceTerm_at (p t i Z U : PTm n) :
    Γ ⊢[PRAAx] inst2 lineIncidenceTerm U (pairT Z (lineIncidenceArgs p t i)) ≐
      eqb (mul p one t one U (basisColumn p t i one)) (unit p one) *
        eqb (mul p one t one U Z) (unit p one) := by
  ipra_eval [lineIncidenceTerm,lineIncidenceArgs,subst_eqb,subst_mul,subst_basisColumn,subst_unit]

theorem lineIncidence_sum (i : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hz : Γ ⊢[PRAAx] lt Z (size p t one)) :
    Γ ⊢[PRAAx] lineIncidence p t i Z ≐
      ap2 (sumF lineIncidenceTerm) (pw p t) (pairT Z (lineIncidenceArgs p t i)) := by
  refine (frameFiberCount_sum p one t two (lineFrame p t i Z) (lineTarget p)).eqTrans ?_
  refine (congrAp2 (sumF (classBody frameValue)) (row_size p t) (.eqRefl _)).eqTrans
    (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [_hu] with [hp,hz] using
    [subst_dims,subst_lineFrame,subst_lineTarget,subst_lineIncidenceArgs,subst_size]
  exact (frameFiberBit_at _ _ _ _ _ _ _).eqTrans ((lineIncidence_bit _ _ hp hz).eqTrans
    (lineIncidenceTerm_at _ _ _ _ _).eqSymm)

theorem lineIncidence_zero (t i : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lineIncidence p t i zero ≐ zero := by
  refine (lineIncidence_sum i hp (zero_lt t one (le_trans Common.one_le_two hp))).eqTrans
    (sum_zero_of_bounded _ _ _ ?_)
  ipra_enter [_hu] with [hp] using [subst_lineIncidenceArgs]
  refine (lineIncidenceTerm_at _ _ _ _ _).eqTrans (mul_eq_zero_of_right (eqb_of_ne (.impI ?_)))
  exact (unit_ne_zero hp.wk (le_refl one)).impE
    (Prf.hyp0.eqSymm.eqTrans (mul_zero _ _ _ _ (le_trans Common.one_le_two hp.wk)))

theorem lineIncidence_off (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le two t)
    (hi : Γ ⊢[PRAAx] lt i t) (hj : Γ ⊢[PRAAx] lt j t) (ne : Γ ⊢[PRAAx] neg (j ≐ i))
    (hz : Γ ⊢[PRAAx] lt Z (size p t one)) (nz : Γ ⊢[PRAAx] le one (entry p t Z j zero)) :
    Γ ⊢[PRAAx] lineIncidence p t i Z ≐ pw p (monus t two) :=
  pair_value_count hp.andE₁ ht (lineRetraction_prime hp hi hj ne hz nz)
    (lineTarget_lt (le_trans Common.one_le_two hp.andE₁))

#print axioms lineTarget_lt
#print axioms eqb_horizontal
#print axioms lineIncidence_bit
#print axioms lineIncidenceTerm_at
#print axioms lineIncidence_sum
#print axioms lineIncidence_zero
#print axioms lineIncidence_off

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
