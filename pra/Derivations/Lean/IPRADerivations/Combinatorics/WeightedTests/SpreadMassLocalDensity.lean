import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Combinatorics.WeightedTests.SpreadBesselLift

/-! Uniform lower bound for the product of the local factors over
one rational prime p. Each of the f slots may be unused, have a
factor at least one, or lose at most one in a denominator ≥ p^n.
For f ≤ 2^(n−2) the whole product loses at most 1/p². -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassLocalDensity

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factor (U V A : PTm n) := le one V ⋏ (le V U ⋎ (le A V ⋏ le V (succ U)))

def list (u v : PTm 2) (f A x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    factor (inst2 u (var 0) (Syn.shift x)) (inst2 v (var 0) (Syn.shift x)) (Syn.shift A))

ipra_subst factor
ipra_subst list [Syn.subst_shift,Syn.shift_subst]

theorem compare (U V A : PTm n) (ha : Γ ⊢[PRAAx] le one A)
    (h : Γ ⊢[PRAAx] factor U V A) :
    Γ ⊢[PRAAx] le (V*pred A) (U*A) := by
  have e := Common.pos_of_one_le ha
  ipra_rcases h.andE₂ as gain | loss with [e]
  · exact Common.mul_le_mul gain (le_congr (.eqRefl _) e.eqSymm (le_succ_self _))
  · ipra_rw [e,pred_succ]
    have v := le_congr e (.eqRefl _) loss.andE₁
    ipra_le 𝔞 (succ (pred A))*sl loss.andE₂+sl v

theorem accumulated (u v : PTm 2) (f A x : PTm n)
    (ha : Γ ⊢[PRAAx] le one A) (h : Γ ⊢[PRAAx] list u v f A x) :
    Γ ⊢[PRAAx] le (ap2 (prodF v) f x*pw (pred A) f) (ap2 (prodF u) f x*pw A f) := by
  ipra_binduct_upto f
  · ipra_rw* [prod_zero,pw_zero]
    exact le_refl _
  · ipra_step [ih,hi] with [ha]
    ipra_rw [prod_succ v,prod_succ u]
    have cmp := compare _ _ _ ha (h.allOpen.wk2.impE hi)
    exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) (Common.mul_le_mul ih cmp)

theorem loss (A f i : PTm n)
    (ha : Γ ⊢[PRAAx] le one A)
    (room : Γ ⊢[PRAAx] le (f*(i+two)*(i+two)) A) :
    Γ ⊢[PRAAx] le ((i+one)*(i+num 3)*pw A f) ((i+two)*(i+two)*pw (pred A) f) := by
  have e : Γ ⊢[PRAAx] pred A+one ≐ A := (show Γ ⊢[PRAAx] pred A+one ≐ succ (pred A)
    by ipra_ring).eqTrans (Common.pos_of_one_le ha).eqSymm
  have h := SpreadBesselLift.boundary (Γ := Γ) (pred A) one f
  ipra_rw* [e] at h
  apply Common.mul_cancel_le ha
  ipra_le 𝔞 (i+two)*𝔞 (i+two)*sl h + sl room*𝔞 (pw A f)

theorem local_bound (u v : PTm 2) (f i d x : PTm n)
    (hf : Γ ⊢[PRAAx] le f (pw two d))
    (h : Γ ⊢[PRAAx] list u v f (pw (i+two) (d+two)) x) :
    Γ ⊢[PRAAx] le one (ap2 (prodF v) f x) ⋏
      le ((i+one)*(i+num 3)*ap2 (prodF v) f x) ((i+two)*(i+two)*ap2 (prodF u) f x) := by
  have hp : Γ ⊢[PRAAx] le two (i+two) := le_add_left _ _
  have ha := pw_one_le (le_trans Common.one_le_two hp) (d+two)
  have room := le_congr (.eqRefl _) (by ipra_pow_eq :
      Γ ⊢[PRAAx] pw (i+two) d*(i+two)*(i+two) ≐ pw (i+two) (d+two))
    (mul_le_mul_right _ (mul_le_mul_right _ (le_trans hf (pw_le_pw _ hp))))
  refine .andI (prod_one_le_bounded v x f ?_) ?_
  · ipra_enter [hj]
    exact (h.allOpen.wk.impE hj).andE₁
  · apply Common.mul_cancel_le (pw_one_le ha f)
    refine le_trans (le_congr (by ipra_ring) (.eqRefl _)
      (mul_le_mul_right (ap2 (prodF v) f x) (loss _ _ _ ha room))) ?_
    exact le_congr (by ipra_ring) (by ipra_ring)
      (mul_le_mul_left ((i+two)*(i+two)) (accumulated u v f _ x ha h))

#print axioms local_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassLocalDensity
