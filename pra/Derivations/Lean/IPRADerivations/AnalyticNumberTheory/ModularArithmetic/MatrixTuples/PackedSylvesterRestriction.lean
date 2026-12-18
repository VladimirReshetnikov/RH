import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSylvesterInverse

/-! # Restricting the Sylvester equation to a split invariant subspace

Suppose U intertwines C and T and has left inverse L as an ordinary
matrix. If there were no nonzero maps from T to C, the equation
C X + Z L = X T would be solvable for every Z. Right multiplication
by U would then make the commutator with C surjective, contradicting
its equal values at the identity and zero. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (retractsVia reverse_via injective_via one_kept)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d t C T U L X Z : PTm n}

theorem sylvester_restrict (hp : Γ ⊢[PRAAx] le two p)
    (ht : Γ ⊢[PRAAx] mul p t t d T U ≐ mul p t d d U C)
    (hl : Γ ⊢[PRAAx] mul p d t d L U ≐ unit p d)
    (hz : Γ ⊢[PRAAx] lt Z (size p d d))
    (e : Γ ⊢[PRAAx] add p d t (mul p d d t C X) (mul p d d t Z L) ≐ mul p d t t X T) :
    Γ ⊢[PRAAx] sylvester p d d C C (mul p d t d X U) ≐ Z := by
  have h := le_trans Common.one_le_two hp
  have a := (mul_assoc d d t d Z L U h).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) hl).eqTrans (mul_unit hp hz))
  refine sylvester_of_equation h hz ?_
  refine (add_eq _ _ _ (mul_assoc _ _ _ _ _ _ _ h).eqSymm a.eqSymm).eqTrans ?_
  refine (add_mul _ _ _ _ _ _ h).eqSymm.eqTrans ((mul_eq _ _ _ _ e (.eqRefl _)).eqTrans ?_)
  exact (mul_assoc _ _ _ _ _ _ _ h).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) ht).eqTrans (mul_assoc _ _ _ _ _ _ _ h).eqSymm)

private def liftSolution : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let p := fstT a
  let d := fstT (sndT a)
  let t := sndT (sndT a)
  let U := fstT (sndT (var 1))
  let L := sndT (sndT (var 1))
  mul p d t d (solveSylvester p d t (fstT b) (sndT b) (mul p d d t (var 0) L)) U

private theorem liftSolution_at (p d t C T U L Z : PTm n) :
    Γ ⊢[PRAAx] inst2 liftSolution Z (pairT (homData p d t C T) (pairT U L)) ≐
      mul p d t d (solveSylvester p d t C T (mul p d d t Z L)) U := by
  unfold homData shape
  ipra_eval [liftSolution,subst_mul,subst_solveSylvester]

theorem split_intertwiner_return (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hc : Γ ⊢[PRAAx] lt C (size p d d))
    (ht : Γ ⊢[PRAAx] mul p t t d T U ≐ mul p t d d U C)
    (hl : Γ ⊢[PRAAx] mul p d t d L U ≐ unit p d) :
    Γ ⊢[PRAAx] neg (homCount p d t C T ≐ one) := by
  ipra_enter [h] with [hp,hd,hc,ht,hl]
  have a := le_trans Common.one_le_two hp
  have b : (homCount p d t C T ≐ one) :: Γ ⊢[PRAAx] retractsVia one one liftSolution sylvesterBody (size p d d) (size p d d)
      zero zero (pairT (homData p d t C T) (pairT U L)) (homData p d d C C) := by
    unfold retractsVia
    ipra_enter [hz,_ok] with [hp,a,h,ht,hl] using [subst_size,subst_homData,subst_homCount,subst_mul,subst_unit]
    refine .andI (lt_congr (liftSolution_at _ _ _ _ _ _ _ _).eqSymm (.eqRefl _) (mul_lt _ _ _ _ _ a))
      (.andI (one_kept _ _) ?_)
    refine (sylvesterBody_at _ _ _ _ _ _).eqTrans ?_
    ipra_rw [liftSolution_at] using [subst_sylvester]
    exact sylvester_restrict hp ht hl hz (solveSylvester_equation a h (mul_lt _ _ _ _ _ a))
  refine (unit_ne_zero hp hd).impE (injective_via (reverse_via b (.eqRefl _)) (unit_lt _ a)
    (one_kept _ _) (zero_lt _ _ a) (one_kept _ _) ?_)
  have x := sylvester_zero a ((mul_unit hp hc).eqTrans (unit_mul hp hc).eqSymm)
  have y := sylvester_zero a (zero_intertwines d d C C a)
  exact (sylvesterBody_at _ _ _ _ _ _).eqTrans
    (x.eqTrans (y.eqSymm.eqTrans (sylvesterBody_at _ _ _ _ _ _).eqSymm))

#print axioms split_intertwiner_return

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
