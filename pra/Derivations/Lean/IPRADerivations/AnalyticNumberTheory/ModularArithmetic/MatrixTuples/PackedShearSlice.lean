import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearCompanion

/-! # The line radical gives an injective family at the prescribed companion coefficient -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteImageIndicators (separates)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N t A K J X Y : PTm n}

def shearFamily : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let p := fstT a
  let N := sndT a
  let c := sndT (var 1)
  conjugate p N (fstT c) (sndT c) (mul p N N N (sndT b) (shear p N (fstT b) (var 0)))

def shearData (p N t A K J : PTm n) := dims p N t A (pairT K J)

ipra_subst shearData [subst_dims]

theorem shearFamily_at (p N t A K J X : PTm n) :
    Γ ⊢[PRAAx] inst2 shearFamily X (shearData p N t A K J) ≐
      conjugate p N K J (mul p N N N A (shear p N t X)) := by
  ipra_eval [shearFamily,shearData,dims,subst_conjugate,subst_mul,subst_shear]

theorem shearFamily_injective (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ one+t) (g : Γ ⊢[PRAAx] frameTest p N N A ≐ one)
    (b : Γ ⊢[PRAAx] basisChange p N K J)
    (hx : Γ ⊢[PRAAx] lt X (size p one t)) (hy : Γ ⊢[PRAAx] lt Y (size p one t))
    (e : Γ ⊢[PRAAx] inst2 shearFamily X (shearData p N t A K J) ≐
      inst2 shearFamily Y (shearData p N t A K J)) : Γ ⊢[PRAAx] X ≐ Y := by
  have u := le_trans Common.one_le_two hp
  have r := (frameInverse_spec g).andE₂
  have w := conjugate_injective hp b (mul_lt _ _ _ _ _ u) (mul_lt _ _ _ _ _ u)
    ((shearFamily_at _ _ _ _ _ _ _).eqSymm.eqTrans (e.eqTrans (shearFamily_at _ _ _ _ _ _ _)))
  exact shear_injective hp hn hx hy ((frame_recovers hp r (shear_lt _ u hn)).eqSymm.eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) w).eqTrans (frame_recovers hp r (shear_lt _ u hn))))

theorem shear_slice (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ one+t)
    (g : Γ ⊢[PRAAx] frameTest p N N A ≐ one) (h : Γ ⊢[PRAAx] cyclicLineBasis p N A K J) :
    Γ ⊢[PRAAx] companionSlice shearFamily p N (size p one t) (shearData p N t A K J)
      (coefficient p N (conjugate p N K J A)) := by
  refine .andI ?_ ?_
  · change Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p one t)) ⟶
      separates shearFamily (Syn.shift (size p one t)) (Syn.shift (shearData p N t A K J)) (var 0))
    unfold separates
    ipra_enter [hx,hy,e] with [hp,hn,g,h] using
      [subst_size,subst_frameTest,subst_shearData,subst_cyclicLineBasis,subst_inst2]
    exact shearFamily_injective hp hn g h.andE₁ hx hy e
  ipra_enter [_hx] with [hp,hn,h] using
    [subst_size,subst_shearData,subst_cyclicLineBasis,subst_inst2,subst_inSlice,subst_coefficient,subst_conjugate]
  ipra_rw [shearFamily_at] using [subst_inSlice]
  exact shear_slice_entry _ hp hn h

theorem shear_count (p : PTm n) (hn : Γ ⊢[PRAAx] N ≐ one+t) :
    Γ ⊢[PRAAx] size p one t ≐ pw p (pred N) := by
  have a := hn.eqTrans ((IPRA.add_comm _ _).eqTrans (succ_eq_add_one _).eqSymm)
  unfold size
  ipra_rw [a,pred_succ,Common.pw_one]

#print axioms shear_slice
#print axioms shear_count

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
