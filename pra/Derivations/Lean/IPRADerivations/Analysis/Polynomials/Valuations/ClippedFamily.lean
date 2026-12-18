import IPRADerivations.Analysis.Polynomials.Valuations.ClippedValue
import IPRADerivations.Core.SpecializeTactic

/-!
# Simultaneous estimates from clipped rows of an array

Transposing a bound on row sums gives one column of small total
cost. If each clipped entry has a fixed row floor and the total
excess is less than the clipping width, no selected entry reaches
the upper cut. Thus the original scores satisfy the same bounds.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.ClippedFamily

open_ipra
open private valSwapOuterR_eval from
  IPRADerivations.Analysis.Polynomials.Valuations.ExtendedRationalValuation

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {F : PTm 3} {T A : PTm 2} {x z K D b C c j s w : PTm n}

def select (F : PTm 3) (K D x : PTm n) :=
  valArgmin (valSwapOuterR F) D (pairT K x)
ipra_subst select [subst_valArgmin]

theorem select_le (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] valLE (valSum (valSwapOuterL F) K (pairT D x)) (valNatMul D b)) :
    let i := select F K D x
    Γ ⊢[PRAAx] lt i D ⋏ valLE (valSum (valSwapInnerC F) K (pairT i x)) b := by
  have g := valLE_trans (valSum_swap F K D x).andE₂ h
  exact .andI (valArgmin_lt _ _ hd)
    (valLE_trans (valEq_of_eq (valSwapOuterR_eval _ _ _ _)).andE₂ (valArgmin_avg_le _ _ _ hd g))

theorem row_le (f : Γ ⊢[PRAAx] valIsFin (valSum T K z))
    (a : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      valLE (inst2 T (var 0) (Syn.shift z)) (inst2 A (var 0) (Syn.shift x))))
    (h : Γ ⊢[PRAAx] valLE (valSum A K x) (valAdd (valSum T K z) c))
    (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] valLE (inst2 A j x) (valAdd (inst2 T j z) c) := by
  have all : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      valIsFin (inst2 T (var 0) (Syn.shift z))) := by
    ipra_enter [hi] with [f] using [subst_valIsFin,subst_inst2,subst_valSum]
    exact valIsFin_of_valLE_fin (valSum_le_of_mem _ _ hi) f
  ipra_specialize valSum_le_add_split _ _ _ _ _ _ a all h at j as e with [hj] using
    [subst_valLE,subst_inst2,subst_valAdd]
  exact e

theorem recover (hC : Γ ⊢[PRAAx] le two C) (f : Γ ⊢[PRAAx] valIsFin b)
    (h : Γ ⊢[PRAAx] valLE w (valAdd b (valFin one C)))
    (e : Γ ⊢[PRAAx] w ≐ valClip b (valFin one one) s) : Γ ⊢[PRAAx] valLE s w := by
  have d := valLT_valFin (Γ := Γ) one C one one (le_trans Common.one_le_two hC) (le_refl _)
    (by ipra_le sl hC)
  exact valLE_of_valClip (valEq_of_eq e).andE₂ (valLT_of_le_of_lt h (valAdd_lt_right _ f d))

#print axioms select_le
#print axioms row_le
#print axioms recover

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.ClippedFamily
