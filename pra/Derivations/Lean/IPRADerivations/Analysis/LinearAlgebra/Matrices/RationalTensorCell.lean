import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorPower
import IPRADerivations.Foundations.RuntimePermutationWords

/-! # Comparing entries of a tensor power one digit at a time

Read the most significant digits first. At each stage the unused
low digits are removed by a quotient. Appending one more factor
then uses the low digit of the new prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalTensorPower

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_multiply_congr rationalEq_of_eq)
open RationalKroneckerProduct (matKron_at)
open RationalMatrixAlgebra (cell_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m f x y u v i k : PTm n}

def sameFactors (A m f x y u v : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶ rationalEq
    (cell (Syn.shift A) (digit (Syn.shift m) (Syn.shift x) (var 0))
      (digit (Syn.shift m) (Syn.shift y) (var 0)))
    (cell (Syn.shift A) (digit (Syn.shift m) (Syn.shift u) (var 0))
      (digit (Syn.shift m) (Syn.shift v) (var 0))))

ipra_subst sameFactors [Syn.subst_shift,Syn.shift_subst,subst_rationalEq,subst_cell,subst_digit]

theorem sameFactors_at (h : Γ ⊢[PRAAx] sameFactors A m f x y u v) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] rationalEq (cell A (digit m x i) (digit m y i))
      (cell A (digit m u i) (digit m v i)) := by
  ipra_elim h at i with [hi] using [sameFactors,subst_rationalEq,subst_cell,subst_digit]

private def prefixCell (A m f x y k : PTm n) :=
  cell (power A m k) (quo x (pw m (monus f k))) (quo y (pw m (monus f k)))

ipra_subst prefixCell [subst_cell,subst_power,quo,pw,subst_ap2]

private theorem prefix_zero (A : PTm n) (hx : Γ ⊢[PRAAx] lt x (pw m f))
    (hy : Γ ⊢[PRAAx] lt y (pw m f)) :
    Γ ⊢[PRAAx] prefixCell A m f x y zero ≐ cell (power A m zero) zero zero := by
  have e := congrAp2 powF (monus_zero (Γ := Γ) f) (.eqRefl m)
  have pos := Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) hx)
  exact cell_congr (.eqRefl _)
    ((congrAp2 quoF (.eqRefl x) e).eqTrans (Division.div_mod_of_lt pos hx).andE₁)
    ((congrAp2 quoF (.eqRefl y) e).eqTrans (Division.div_mod_of_lt pos hy).andE₁)

private theorem prefix_succ (A : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hx : Γ ⊢[PRAAx] lt x (pw m f)) (hy : Γ ⊢[PRAAx] lt y (pw m f))
    (hk : Γ ⊢[PRAAx] lt k f) :
    let j := monus f (succ k)
    Γ ⊢[PRAAx] prefixCell A m f x y (succ k) ≐
      multiply (prefixCell A m f x y k) (cell A (digit m x j) (digit m y j)) := by
  intro j
  have pos := Common.pos_of_one_le (pw_one_le hm j)
  have split : Γ ⊢[PRAAx] pw m f ≐ pw m j * (pw m k * m) :=
    (congrAp2 powF ((eq_add_of_le hk).eqTrans (add_comm _ _)) (.eqRefl m)).eqTrans
      ((pw_add m j (succ k)).eqTrans (congrMul (.eqRefl _) (pw_succ m k)))
  have r := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) split hx)
  have c := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) split hy)
  have scale : Γ ⊢[PRAAx] pw m (monus f k) ≐ pw m j * m :=
    (congrAp2 powF (Common.monus_succ_of_lt hk) (.eqRefl m)).eqTrans (pw_succ m j)
  have nextIndex (z : PTm n) : Γ ⊢[PRAAx] quo (quo z (pw m j)) m ≐ quo z (pw m (monus f k)) :=
    (Division.div_mod_mul (x := z) pos (Common.pos_of_one_le hm)).andE₁.eqSymm.eqTrans
      (congrAp2 quoF (.eqRefl z) scale.eqSymm)
  refine (cell_congr (power_succ A m k) (.eqRefl _) (.eqRefl _)).eqTrans ?_
  refine (matKron_at (power A m k) A (pw m k) (pw m k) m m _ _ r c).eqTrans ?_
  exact multiply_congr (cell_congr (.eqRefl _) (nextIndex x) (nextIndex y)) (.eqRefl _)

private theorem prefix_full (A m f x y : PTm n) :
    Γ ⊢[PRAAx] prefixCell A m f x y f ≐ cell (power A m f) x y := by
  have e : Γ ⊢[PRAAx] pw m (monus f f) ≐ one :=
    (congrAp2 powF (monus_self f) (.eqRefl m)).eqTrans (pw_zero m)
  have full (z : PTm n) : Γ ⊢[PRAAx] quo z (pw m (monus f f)) ≐ z :=
    (congrAp2 quoF (.eqRefl z) e).eqTrans
      (Division.quo_eq_mul (c := zero) (.eqRefl one) (one_mul z).eqSymm)
  exact cell_congr (.eqRefl _) (full x) (full y)

private theorem prefix_congr (hm : Γ ⊢[PRAAx] le one m)
    (hx : Γ ⊢[PRAAx] lt x (pw m f)) (hy : Γ ⊢[PRAAx] lt y (pw m f))
    (hu : Γ ⊢[PRAAx] lt u (pw m f)) (hv : Γ ⊢[PRAAx] lt v (pw m f))
    (h : Γ ⊢[PRAAx] sameFactors A m f x y u v) (hk : Γ ⊢[PRAAx] le k f) :
    Γ ⊢[PRAAx] rationalEq (prefixCell A m f x y k) (prefixCell A m f u v k) := by
  ipra_induct_upto k using [subst_rationalEq,subst_prefixCell]
  · exact rationalEq_of_eq ((prefix_zero A hx hy).eqTrans (prefix_zero A hu hv).eqSymm)
  · ipra_step [ih,hi] with [hm,hx,hy,hu,hv,h,hk] using
      [subst_rationalEq,subst_prefixCell,subst_sameFactors,pw,subst_ap2]
    have bound := lt_of_lt_of_le hi hk
    exact rationalEq_congr (prefix_succ _ hm hx hy bound).eqSymm (prefix_succ _ hm hu hv bound).eqSymm
      (rationalEq_multiply_congr ih (sameFactors_at h (Common.monus_succ_lt _ _ bound)))

theorem power_cell_congr (hm : Γ ⊢[PRAAx] le one m)
    (hx : Γ ⊢[PRAAx] lt x (pw m f)) (hy : Γ ⊢[PRAAx] lt y (pw m f))
    (hu : Γ ⊢[PRAAx] lt u (pw m f)) (hv : Γ ⊢[PRAAx] lt v (pw m f))
    (h : Γ ⊢[PRAAx] sameFactors A m f x y u v) :
    Γ ⊢[PRAAx] rationalEq (cell (power A m f) x y) (cell (power A m f) u v) :=
  rationalEq_congr (prefix_full A m f x y) (prefix_full A m f u v)
    (prefix_congr hm hx hy hu hv h (le_refl f))

#print axioms power_cell_congr

end LeanProofs.IPRA.Analysis.RationalTensorPower
