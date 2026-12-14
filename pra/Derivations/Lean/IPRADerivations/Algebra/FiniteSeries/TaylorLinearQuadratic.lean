import IPRADerivations.Algebra.FiniteSeries.TaylorShift
import IPRADerivations.Algebra.FiniteSeries.TaylorSingle
import IPRADerivations.Algebra.FiniteSeries.TaylorAdd

/-! # The coefficients of cZ f(Z) + H Z²

Both terms are evaluated at the same cutoff. The order bound on Z
also covers cutoffs below degree two.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def linearQuadraticData (q F x c H : PTm n) :=
  pairT (pairT q F) (pairT (pairT x c) H)
omit [Coefficients] in
ipra_subst linearQuadraticData

private def linearPart (f : PTm 2) : PTm 2 :=
  let p := fstT (var 1)
  let y := fstT (sndT (var 1))
  select (eqb (var 0) zero)
    (coeffScale (fstT p) (sndT p) (sndT y) (inst2 f (pred (var 0)) (fstT y)))
    (coeffZero (fstT p) (sndT p))

private def quadraticPart : PTm 2 :=
  let p := fstT (var 1)
  select (eqb (var 0) two) (coeffZero (fstT p) (sndT p)) (sndT (sndT (var 1)))

private def sumParts (f g : PTm 2) : PTm 2 :=
  let p := fstT (var 1)
  coeffAdd (fstT p) (sndT p) f g

def linearQuadraticBody (f : PTm 2) : PTm 2 := sumParts (linearPart f) quadraticPart

private theorem linear_part_at (f : PTm 2) (q F x c H i : PTm n) :
    Γ ⊢[PRAAx] inst2 (linearPart f) i (linearQuadraticData q F x c H) ≐
      select (eqb i zero) (coeffScale q F c (inst2 f (pred i) x)) (coeffZero q F) := by
  ipra_eval [linearPart,linearQuadraticData,subst_select,subst_eqb,
    subst_coeffScale,subst_coeffZero,subst_inst2,pred]
  have data := snd_pair (Γ := Γ) (pairT q F) (pairT (pairT x c) H)
  ipra_rw [congrInst2 f (.eqRefl (pred i)) data.fstE.fstE] using [subst_select,subst_coeffScale]

private theorem quadratic_part_at (q F x c H i : PTm n) :
    Γ ⊢[PRAAx] inst2 quadraticPart i (linearQuadraticData q F x c H) ≐
      select (eqb i two) (coeffZero q F) H := by
  ipra_eval [quadraticPart,linearQuadraticData,subst_select,subst_eqb,subst_coeffZero,two]

private theorem sum_parts_at (f g : PTm 2) (q F x c H i : PTm n) :
    let y := linearQuadraticData q F x c H
    Γ ⊢[PRAAx] inst2 (sumParts f g) i y ≐ coeffAdd q F (inst2 f i y) (inst2 g i y) := by
  dsimp only
  ipra_eval [sumParts,linearQuadraticData,subst_coeffAdd]

theorem linear_quadratic_at (f : PTm 2) (q F x c H i : PTm n) :
    Γ ⊢[PRAAx] inst2 (linearQuadraticBody f) i (linearQuadraticData q F x c H) ≐
      coeffAdd q F (select (eqb i zero) (coeffScale q F c (inst2 f (pred i) x)) (coeffZero q F))
        (select (eqb i two) (coeffZero q F) H) :=
  (sum_parts_at _ _ _ _ _ _ _ _).eqTrans
    (sum_congr _ _ (linear_part_at _ _ _ _ _ _ _) (quadratic_part_at _ _ _ _ _ _))

theorem taylor_linear_quadratic (f : PTm 2) (q F R S N d Z x a c H : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N Z a) (cut : Γ ⊢[PRAAx] le N (a * succ d)) :
    Γ ⊢[PRAAx] jetAdd q F N
      (jetMul q F R S N (taylorAt f q F R S N (succ d) Z x) (jetScale q F N c Z))
      (jetAct q F R S N H (jetPower q F R S N Z two)) ≐
        taylorAt (linearQuadraticBody f) q F R S N (succ d) Z (linearQuadraticData q F x c H) := by
  let y := linearQuadraticData q F x c H
  refine (jet_add_congr _ _ _
    (taylor_shift f (linearPart f) _ _ _ _ _ _ _ _ y _ _ hq hF hR low cut ?_ ?_)
    (taylor_single quadraticPart _ _ _ _ _ _ _ y _ _ _ hq hF hR low cut ?_).eqSymm).eqTrans ?_
  · exact (linear_part_at _ _ _ _ _ _ _).eqTrans (select_one _ _ _ (eqb_of_eq (.eqRefl _)))
  · unfold y
    ipra_enter [_hi] using [subst_linearQuadraticData]
    refine (linear_part_at _ _ _ _ _ _ _).eqTrans ?_
    refine (select_zero _ _ _ (eqb_of_ne (.impI (succ_ne_zero .hyp0)))).eqTrans ?_
    exact scalar_right_congr _ _ _ (congrInst2 f (pred_succ _) (.eqRefl _))
  · unfold y
    ipra_enter [_hi] using [subst_linearQuadraticData]
    exact quadratic_part_at _ _ _ _ _ _
  · refine taylor_at_add _ _ _ _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
    unfold y
    ipra_enter [_hi] using [subst_linearQuadraticData]
    exact sum_parts_at _ _ _ _ _ _ _ _

#print axioms subst_linearQuadraticData
#print axioms linear_quadratic_at
#print axioms taylor_linear_quadratic

end LeanProofs.IPRA.Algebra.FiniteSeries
