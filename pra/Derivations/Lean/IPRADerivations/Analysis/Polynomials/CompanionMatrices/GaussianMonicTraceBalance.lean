import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicTraceSums
import IPRADerivations.Core.InductTactics

/-! # Telescoping the monic multiplication trace

After j terms the remaining weight on the most recent diagonal
entry is m−j. It vanishes at the full dimension, leaving exactly
the top row of multiplication by G paired with the first column
of multiplication by the reduced Euler derivative. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMonicTrace

open_ipra


open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalNaturalScale (natScale natScale_congr)
open GaussianRationalHorner (qadd)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalMatrixTrace (trace)
open GaussianRationalFiniteSum (sum_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def balance (F G m j : PTm n) :=
  qadd (trace (shifted F G m) j) (natScale (monus m j) (lastDiag F G m j)) ≐ dot F G m j

ipra_subst balance

theorem balance_zero (F G m : PTm n) :
    Γ ⊢[PRAAx] balance F G m zero :=
  GaussianRationalAbelStep.start _ (GaussianRationalFiniteSum.sum_zero _ _) (prev_zero _ _ _ _ _ _) (GaussianRationalFiniteSum.sum_zero _ _)

theorem balance_succ (F G m j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hj : Γ ⊢[PRAAx] lt j m) (ih : Γ ⊢[PRAAx] balance F G m j) :
    Γ ⊢[PRAAx] balance F G m (succ j) := by
  have d := last_step F G m j hm hj
  have t := (trace_step F G m j hm hF hG hj).eqTrans (qadd_congr (.eqRefl _) d)
  exact (qadd_congr t (natScale_congr (.eqRefl _) d)).eqTrans
    ((GaussianRationalAbelStep.advance m j _ _ _ _ _ hj ih).eqTrans
      (dot_step F G m j hm len hF hG hj).eqSymm)

theorem balance_prefix (F G m j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero) :
    Γ ⊢[PRAAx] le j m ⟶ balance F G m j := by
  ipra_induct j using [subst_balance]
  · exact .impI (balance_zero F G m)
  · ipra_step [ih] with [hm,len,hF,hG] using [subst_balance,subst_length,subst_rowShape]
    refine .impI ?_
    ipra_branch hj
    exact balance_succ _ _ _ _ hm.wk len.wk hF.wk hG.wk hj (ih.wk.impE (le_of_lt hj))

theorem trace_dot (F G m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero) :
    Γ ⊢[PRAAx] trace (shifted F G m) m ≐ dot F G m m :=
  GaussianRationalAbelStep.finish m (lastDiag F G m m) (sum_canonical _ _ _)
    ((balance_prefix F G m m hm len hF hG).impE (le_refl m))

#print axioms balance_zero
#print axioms balance_succ
#print axioms balance_prefix
#print axioms trace_dot

end LeanProofs.IPRA.Analysis.GaussianMonicTrace
