import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedDifference
import IPRADerivations.Analysis.Inequalities.Weighted.WeightedCauchySchwarz
import IPRADerivations.Foundations.GapDecision

/-! A lower frame bound for the adjacent differences. On a fibre
of length Z the inverse is prefix summation, of squared norm at
most Z². All sums are literal finite sums of signed coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedDifference

open_ipra
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Analysis.WeightedCauchySchwarz (cs_alg)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_tri zabs_congr)
open LeanProofs.IPRA.SumTactics (sum_split_of_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def square (a : ZB) : PTm 2 :=
  let u := zabs (⟨a.pos,a.neg⟩ : ZT 2)
  u*u

def energy (a : ZB) (j x : PTm n) := ap2 (sumF (square a)) j x
def mass (a : ZB) (j x : PTm n) := zabs (a.sum j x)

ipra_subst energy
ipra_subst mass [ZB.sum,zabs,ad]

theorem square_at (a : ZB) (j x : PTm n) :
    inst2 (square a) j x = zabs (a.val j x)*zabs (a.val j x) := by
  simp only [square,inst2,zabs,ad,ZB.val,PTm.subst_mul,PTm.subst_add,PTm.subst_monus]

private theorem step (a : ZB) (j x : PTm n)
    (ih : Γ ⊢[PRAAx] le (mass a j x*mass a j x) (j*energy a j x)) :
    Γ ⊢[PRAAx] le (mass a (succ j) x*mass a (succ j) x) (succ j*energy a (succ j) x) := by
  let u := zabs (a.val j x)
  have tri : Γ ⊢[PRAAx] le (mass a (succ j) x) (mass a j x+u) := zabs_tri (ZB.toZ_sum_succ _ _ _)
  have sq : Γ ⊢[PRAAx] le (u*u) (one*inst2 (square a) j x) := by
    rw [square_at]
    exact le_congr (.eqRefl _) (one_mul _).eqSymm (le_refl _)
  have bound := cs_alg (α := one) ih sq
  unfold energy at bound ⊢
  ipra_rw [sum_succ']
  exact le_trans (Common.mul_le_mul tri tri) (le_congr (by ipra_ring) (by ipra_ring) bound)

theorem cauchy (a : ZB) (j x : PTm n) :
    Γ ⊢[PRAAx] le (mass a j x*mass a j x) (j*energy a j x) := by
  ipra_induct j using [subst_mass,subst_energy]
  · have h : Γ ⊢[PRAAx] mass a zero x ≐ zero :=
      (zabs_congr (u := a.sum zero x) (v := ZT.ofNat zero)
        (by simp [ZB.toZ_sum_zero])).eqTrans (Foundations.GapDecision.zabs_ofNat zero)
    ipra_rw [h]
    ipra_le!
  · ipra_step [ih] using [subst_mass,subst_energy]
    exact step a _ _ ih

theorem frame (a : ZB) (Z x : PTm n) (ends : Γ ⊢[PRAAx] endpoints a Z x) :
    Γ ⊢[PRAAx] le (energy a Z x) (Z*(Z*energy (diff a) Z x)) := by
  unfold energy
  apply sum_le_uniform_bound
  ipra_enter [hj] with [ends] using [endpoints,ZB.val,ZT.eq]
  ipra_scope j sh Δ shifting [Z,x]
  have point := ZT.toZ_eq (recover a Z' j x' ends)
  rw [primitive_at] at point
  have abs := zabs_congr point
  have room := le_of_lt hj
  have sub : Δ ⊢[PRAAx] le (energy (diff a) j x') (energy (diff a) Z' x') :=
    le_congr (.eqRefl _) (sum_split_of_le _ room).eqSymm (le_add_right _ _)
  rw [square_at]
  exact le_trans (le_congr (congrMul abs abs) (.eqRefl _) (cauchy (diff a) j x'))
    (Common.mul_le_mul room sub)

#print axioms cauchy
#print axioms frame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedDifference
