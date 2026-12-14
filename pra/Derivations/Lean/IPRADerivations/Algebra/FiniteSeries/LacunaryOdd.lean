import IPRADerivations.Algebra.FiniteSeries.LacunaryGaps
import IPRADerivations.Algebra.FiniteSeries.Telescoping

/-! # Pair the even and odd subsequences of iterated powers -/

set_option autoImplicit false
set_option maxHeartbeats 2030000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def gapRowsBody : PTm 2 :=
  let d := var 1
  let u := fstT (fstT d)
  let v := sndT (fstT d)
  let w := fstT (sndT d)
  let z := sndT (sndT d)
  gapRow (fstT u) (sndT u) (fstT v) (sndT v) (fstT w) (sndT w) (fstT z) (fstT (sndT z)) (sndT (sndT z)) (var 0)

theorem gap_rows_at (q F R S N A p k T j : PTm n) :
    Γ ⊢[PRAAx] inst2 gapRowsBody j (lacunaryData q F R S N A p k T) ≐
      gapRow q F R S N A p k T j := by
  ipra_eval [gapRowsBody,lacunaryData,subst_gapRow]

def gapRows (q F R S N A p k T : PTm n) :=
  jetSum gapRowsBody q F N T (lacunaryData q F R S N A p k T)
omit [Coefficients] in
ipra_subst gapRows [subst_jetSum,subst_lacunaryData]

def adjacentBody : PTm 2 :=
  let d := var 1
  let u := fstT (fstT d)
  let v := sndT (fstT d)
  let w := fstT (sndT d)
  let z := sndT (sndT d)
  let L := lacunary (fstT u) (sndT u) (fstT v) (sndT v) (fstT w) (sndT w) (fstT z) (fstT (sndT z)) (sndT (sndT z))
  jetMul (fstT u) (sndT u) (fstT v) (sndT v) (fstT w) (L (var 0)) (L (succ (var 0)))

theorem adjacent_at (q F R S N A p k T j : PTm n) :
    let L := lacunary q F R S N A p k T
    Γ ⊢[PRAAx] inst2 adjacentBody j (lacunaryData q F R S N A p k T) ≐
      jetMul q F R S N (L j) (L (succ j)) := by
  intro L
  ipra_eval [adjacentBody,lacunaryData,subst_jetMul,subst_lacunary]

/-- Remove the smaller index, then interchange the two remaining tails. -/
theorem adjacent_step (q F R S N A p T a j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hp : Γ ⊢[PRAAx] le one p) (hA : Γ ⊢[PRAAx] jetVanish q F N A a)
    (endAt : Γ ⊢[PRAAx] le N (a*pw p T)) :
    let L := lacunary q F R S N A p two T
    let mul := jetMul q F R S N
    Γ ⊢[PRAAx] mul (L j) (L (succ j)) ≐
      jetAdd q F N (gapRow q F R S N A p two T j) (mul (L (succ j)) (L (succ (succ j)))) := by
  intro L mul
  have pos := le_trans Common.one_le_two hq
  have split := lacunary_step q F R S N A p two T a j hq hF hR hp hA endAt Common.one_le_two
  refine (jet_mul_congr _ _ _ _ _ split (.eqRefl _)).eqTrans ((jet_add_mul _ _ _ _ _ _ _ _ pos).eqTrans ?_)
  refine jet_add_congr _ _ _ (gap_row _ _ _ _ _ _ _ _ _ _ hq hF hR) ?_
  refine (jet_mul_comm _ _ _ _ _ _ _ pos hF).eqTrans ?_
  exact jet_mul_congr _ _ _ _ _ (.eqRefl _) (lacunary_congr _ _ _ _ _ _ _ _ _ (by ipra_ring))

/-- Each odd gap occurs once, regardless of the parity of the smaller
index. All terms beyond the displayed square vanish at this precision. -/
theorem lacunary_odd_even (q F R S N A p T a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hp : Γ ⊢[PRAAx] le one p) (hA : Γ ⊢[PRAAx] jetVanish q F N A a)
    (endAt : Γ ⊢[PRAAx] le N (a*pw p T)) :
    let L := lacunary q F R S N A p two T
    Γ ⊢[PRAAx] jetMul q F R S N (L one) (L zero) ≐ gapRows q F R S N A p two T := by
  intro L
  let d := lacunaryData q F R S N A p two T
  have pos := le_trans Common.one_le_two hq
  refine (jet_mul_comm _ _ _ _ _ _ _ pos hF).eqTrans ?_
  refine jet_sum_of_tails gapRowsBody adjacentBody q F R S N T d d _ _ pos
    (adjacent_at _ _ _ _ _ _ _ _ _ _) ?_ ?_
  · have z := lacunary_out q F R S N A p two T a (succ T) hq hF hR hp hA endAt (le_succ_self _)
    exact (adjacent_at _ _ _ _ _ _ _ _ _ _).eqTrans
      ((jet_mul_congr _ _ _ _ _ (.eqRefl _) z).eqTrans (jet_mul_zero _ _ _ _ _ _))
  · unfold d
    ipra_enter [_hi] with [hq,hF,hR,hp,hA,endAt] using [subst_jetVanish,subst_lacunaryData]
    refine (adjacent_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
    refine Prf.eqTrans ?_ (jet_add_congr _ _ _ (gap_rows_at _ _ _ _ _ _ _ _ _ _).eqSymm
      (adjacent_at _ _ _ _ _ _ _ _ _ _).eqSymm)
    exact adjacent_step _ _ _ _ _ _ _ _ _ _ hq hF hR hp hA endAt

#print axioms gap_rows_at
#print axioms adjacent_at
#print axioms adjacent_step
#print axioms lacunary_odd_even

end LeanProofs.IPRA.Algebra.FiniteSeries
