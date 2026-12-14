import IPRADerivations.Algebra.FiniteSeries.LacunaryOdd
import IPRADerivations.Algebra.FiniteSeries.LacunaryDiagonal

/-! # Sum the diagonal and doubled off-diagonal terms of a lacunary square -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def diagonalRowsBody : PTm 2 :=
  let d := var 1
  let u := fstT (fstT d)
  let v := sndT (fstT d)
  let w := fstT (sndT d)
  let z := sndT (sndT d)
  diagonalRow (fstT u) (sndT u) (fstT v) (sndT v) (fstT w) (sndT w) (fstT z) (sndT (sndT z)) (var 0)

theorem diagonal_rows_at (q F R S N A p T j : PTm n) :
    Γ ⊢[PRAAx] inst2 diagonalRowsBody j (lacunaryData q F R S N A p one T) ≐
      diagonalRow q F R S N A p T j := by
  ipra_eval [diagonalRowsBody,lacunaryData,subst_diagonalRow]

def diagonalRows (q F R S N A p T : PTm n) :=
  jetSum diagonalRowsBody q F N T (lacunaryData q F R S N A p one T)
omit [Coefficients] in
ipra_subst diagonalRows [subst_jetSum,subst_lacunaryData]

def squareTailBody : PTm 2 :=
  let d := var 1
  let u := fstT (fstT d)
  let v := sndT (fstT d)
  let w := fstT (sndT d)
  let z := sndT (sndT d)
  let Y := lacunary (fstT u) (sndT u) (fstT v) (sndT v) (fstT w) (sndT w) (fstT z) (fstT (sndT z)) (sndT (sndT z)) (var 0)
  jetMul (fstT u) (sndT u) (fstT v) (sndT v) (fstT w) Y Y

theorem square_tail_at (q F R S N A p T j : PTm n) :
    let Y := lacunary q F R S N A p one T j
    Γ ⊢[PRAAx] inst2 squareTailBody j (lacunaryData q F R S N A p one T) ≐
      jetMul q F R S N Y Y := by
  intro Y
  ipra_eval [squareTailBody,lacunaryData,subst_jetMul,subst_lacunary]

theorem lacunary_square (q F R S N A p T a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hp : Γ ⊢[PRAAx] le one p) (hA : Γ ⊢[PRAAx] jetVanish q F N A a)
    (endAt : Γ ⊢[PRAAx] le N (a*pw p T)) :
    let Y := lacunary q F R S N A p one T zero
    Γ ⊢[PRAAx] jetMul q F R S N Y Y ≐ diagonalRows q F R S N A p T := by
  intro Y
  let d := lacunaryData q F R S N A p one T
  have pos := le_trans Common.one_le_two hq
  refine jet_sum_of_tails diagonalRowsBody squareTailBody q F R S N T d d _ _ pos
    (square_tail_at _ _ _ _ _ _ _ _ _) ?_ ?_
  · have z := lacunary_out q F R S N A p one T a T hq hF hR hp hA endAt (le_refl _)
    exact (square_tail_at _ _ _ _ _ _ _ _ _).eqTrans
      ((jet_mul_congr _ _ _ _ _ (.eqRefl _) z).eqTrans (jet_mul_zero _ _ _ _ _ _))
  · unfold d
    ipra_enter [_hi] with [hq,hF,hR,hp,hA,endAt] using [subst_jetVanish,subst_lacunaryData]
    refine (square_tail_at _ _ _ _ _ _ _ _ _).eqTrans ?_
    refine Prf.eqTrans ?_ (jet_add_congr _ _ _ (diagonal_rows_at _ _ _ _ _ _ _ _ _).eqSymm
      (square_tail_at _ _ _ _ _ _ _ _ _).eqSymm)
    exact diagonal_step _ _ _ _ _ _ _ _ _ _ hq hF hR hp hA endAt

#print axioms diagonal_rows_at
#print axioms square_tail_at
#print axioms lacunary_square

end LeanProofs.IPRA.Algebra.FiniteSeries
