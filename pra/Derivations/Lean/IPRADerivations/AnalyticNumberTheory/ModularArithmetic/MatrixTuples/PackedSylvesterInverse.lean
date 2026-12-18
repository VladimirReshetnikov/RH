import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSylvester
import IPRADerivations.Foundations.FilteredInverse

/-! # Bounded solution of the Sylvester equation

If there are no nonzero intertwiners, every rectangular right hand
side occurs. The unique solution is obtained by bounded search. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (boundedKeys distinctKeys distinctFrom preimage subst_preimage full_preimage)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d W T Y : PTm n}

def sylvesterBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  sylvester (fstT a) (fstT (sndT a)) (sndT (sndT a)) (fstT b) (sndT b) (var 0)

def solveSylvester (p m d W T Y : PTm n) :=
  preimage one sylvesterBody (size p m d) (homData p m d W T) (homData p m d W T) Y

ipra_subst solveSylvester [subst_preimage,subst_homData,subst_size]

theorem sylvesterBody_at (p m d W T X : PTm n) :
    Γ ⊢[PRAAx] inst2 sylvesterBody X (homData p m d W T) ≐ sylvester p m d W T X := by
  unfold homData shape
  ipra_eval [sylvesterBody,subst_sylvester]

theorem solveSylvester_spec (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] homCount p m d W T ≐ one) (hy : Γ ⊢[PRAAx] lt Y (size p m d)) :
    let X := solveSylvester p m d W T Y
    Γ ⊢[PRAAx] lt X (size p m d) ⋏ sylvester p m d W T X ≐ Y := by
  have a : Γ ⊢[PRAAx] boundedKeys one sylvesterBody (size p m d) (size p m d) (homData p m d W T) := by
    unfold boundedKeys
    ipra_enter [_hx,_k] with [hp] using [subst_size,subst_homData]
    exact lt_congr (sylvesterBody_at _ _ _ _ _ _).eqSymm (.eqRefl _) (sylvester_lt _ _ _ _ _ hp)
  have b : Γ ⊢[PRAAx] distinctKeys one sylvesterBody (size p m d) (homData p m d W T) := by
    unfold distinctKeys distinctFrom
    ipra_enter [hx,_a,hz,_b,e] with [hp,h] using [subst_size,subst_homData,subst_homCount]
    exact sylvester_injective hp h hx hz
      ((sylvesterBody_at _ _ _ _ _ _).eqSymm.eqTrans (e.eqTrans (sylvesterBody_at _ _ _ _ _ _)))
  have r := full_preimage a b hy
  exact .andI r.andE₁ ((sylvesterBody_at _ _ _ _ _ _).eqSymm.eqTrans r.andE₂)

theorem solveSylvester_equation (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] homCount p m d W T ≐ one) (hy : Γ ⊢[PRAAx] lt Y (size p m d)) :
    let X := solveSylvester p m d W T Y
    Γ ⊢[PRAAx] add p m d (mul p m m d W X) Y ≐ mul p m d d X T :=
  (add_eq _ _ _ (.eqRefl _) (solveSylvester_spec hp h hy).andE₂.eqSymm).eqTrans
    (sylvester_equation _ _ _ _ _ hp)

#print axioms solveSylvester_spec

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
