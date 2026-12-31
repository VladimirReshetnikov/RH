import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianJacobiPhase
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwoColumnSum

/-! # Selecting the larger component of a Gaussian pivot

Retain the original columns on ties. When the imaginary component is
larger, apply the quarter turn before the real Jacobi rotation. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.GaussianJacobi

open_ipra
open GaussianMatrixEnergy (column)
open GaussianRationalMetric (qnormSq)
open RationalAlgebra (add_congr multiply_congr)
open RationalArgmin (left rationalLE transitive reflexive rationalLE_congr)
open RationalArithmetic (add)
open RationalJacobi (twice choose choose_first choose_second subst_choose subst_sq)
open RationalOrderLaws (rationalLE_add_nonneg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T m k i j x t : PTm n}

def pairing (T m i j : PTm n) := pairT (cross T m i j) (imagCross T m i j)

def orient (T m k i j : PTm n) :=
  choose (RationalJacobi.sq (imagCross T m i j)) (RationalJacobi.sq (cross T m i j))
    T (phase T m k i)

def pivotValue (T m k i j : PTm n) := cross (orient T m k i j) m i j

def rotate (T m k i j : PTm n) := update (orient T m k i j) m k i j

ipra_subst pairing [subst_cross,subst_imagCross]
ipra_subst orient [subst_choose,subst_sq,subst_cross,subst_imagCross,subst_phase]
ipra_subst pivotValue [subst_cross,subst_orient]
ipra_subst rotate [subst_update,subst_orient]

theorem pairing_norm (T m i j : PTm n) :
    Γ ⊢[PRAAx] qnormSq (pairing T m i j) ≐
      add (RationalJacobi.sq (cross T m i j)) (RationalJacobi.sq (imagCross T m i j)) :=
  add_congr (multiply_congr (fst_pair _ _) (fst_pair _ _)) (multiply_congr (snd_pair _ _) (snd_pair _ _))

theorem orient_cases (T m k i j : PTm n) :
    let a := RationalJacobi.sq (cross T m i j)
    let b := RationalJacobi.sq (imagCross T m i j)
    Γ ⊢[PRAAx] (rationalLE b a ⋏ (orient T m k i j ≐ T)) ⋎
      (rationalLE a b ⋏ (orient T m k i j ≐ phase T m k i)) := by
  intro a b
  ipra_cases (lt_or_le (left a b) (left b a)) as [im,re]
  · exact .orI₂ (.andI (le_of_lt im) (choose_second _ _ im))
  · exact .orI₁ (.andI re (choose_first _ _ re))

theorem orient_column (T m i j : PTm n) (hx : Γ ⊢[PRAAx] lt x k) :
    Γ ⊢[PRAAx] column (orient T m k i j) m x ≐ column T m x := by
  ipra_cases (orient_cases T m k i j) as [re,im] with [hx]
  · exact RationalSumSegments.sum_congr _ (.eqRefl m) (congrPairT re.andE₂ (.eqRefl x))
  · exact (RationalSumSegments.sum_congr _ (.eqRefl m) (congrPairT im.andE₂ (.eqRefl x))).eqTrans
      (phase_column _ _ _ hx)

theorem pivot_bounds (T m : PTm n) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k)
    (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    let u := RationalJacobi.sq (pivotValue T m k i j)
    Γ ⊢[PRAAx] rationalLE (RationalJacobi.sq (cross T m i j)) u ⋏
      rationalLE (RationalJacobi.sq (imagCross T m i j)) u := by
  dsimp only
  ipra_cases (orient_cases T m k i j) as [re,im] with [hi,hj,hne]
  · have e := RationalSumSegments.sum_congr crossBody (.eqRefl m)
      (congrPairT re.andE₂ (.eqRefl (pairT i j)))
    have z := multiply_congr e.eqSymm e.eqSymm
    exact .andI (rationalLE_congr (.eqRefl _) z (reflexive _)) (rationalLE_congr (.eqRefl _) z re.andE₁)
  · have e := (RationalSumSegments.sum_congr crossBody (.eqRefl m)
      (congrPairT im.andE₂ (.eqRefl (pairT i j)))).eqTrans (phase_cross _ _ hi hj hne)
    have z := multiply_congr e.eqSymm e.eqSymm
    exact .andI (rationalLE_congr (.eqRefl _) z im.andE₁) (rationalLE_congr (.eqRefl _) z (reflexive _))

theorem pivot_large (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k)
    (hne : Γ ⊢[PRAAx] neg (i ≐ j))
    (large : Γ ⊢[PRAAx] neg (rationalLE (qnormSq (pairing T m i j)) (twice t))) :
    Γ ⊢[PRAAx] neg (rationalLE (RationalJacobi.sq (pivotValue T m k i j)) t) := by
  have h := pivot_bounds T m hi hj hne
  have cap := rationalLE_congr (pairing_norm T m i j).eqSymm (.eqRefl _)
    (rationalLE_add_nonneg h.andE₁ h.andE₂)
  exact .impI (large.wk.impE (transitive cap.wk (rationalLE_add_nonneg Prf.hyp0 Prf.hyp0)))

#print axioms subst_pairing
#print axioms subst_orient
#print axioms subst_pivotValue
#print axioms subst_rotate
#print axioms pairing_norm
#print axioms orient_cases
#print axioms orient_column
#print axioms pivot_bounds
#print axioms pivot_large

end LeanProofs.IPRA.Analysis.GaussianJacobi
