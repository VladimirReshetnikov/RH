import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRepeatedPairing

/-! Replicate a reference frame and a left dual at arbitrary rank.
The identity on a tiled block uses equality of both the quotient
and the remainder, including the case of a single column. -/

set_option autoImplicit false
set_option maxHeartbeats 120000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRepeatedColumns

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalSyntheticDivision (qzero_canonical)
open GaussianTranslatedNonconstant (recode_eq recode_congr subst_recode)
open SpreadOrthogonalProjector (adjoint gram)
open SpreadInducedAction (identity_of_same identity_at)
open SpreadMatrixTrace (same subst_same chain flip)
open SpreadNeighborRepeatedTrace (tiles subst_tiles)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m i j C A H U b : PTm n}

theorem equivalent (r : PTm n) (hm : Γ ⊢[PRAAx] le one m) (e : Γ ⊢[PRAAx] same C A m m) :
    Γ ⊢[PRAAx] same (tiles C m (m*r)) (tiles A m (m*r)) (m*r) (m*r) := by
  ipra_enter [hi,hj] with [hm,e] using [subst_same,subst_cell,subst_tiles]
  refine (SpreadNeighborRepeatedTrace.read _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ (SpreadNeighborRepeatedTrace.read _ _ hi hj).eqSymm)
  unfold SpreadNeighborRepeatedTrace.tile
  have d := Common.pos_of_one_le hm
  have a := SpreadMatrixTrace.read e (div_mod_at (x := var 1) d).andE₂ (div_mod_at (x := var 0) d).andE₂
  ipra_rw [a] using [sel]

theorem delta_inside (hm : Γ ⊢[PRAAx] le one m) (e : Γ ⊢[PRAAx] quo i m ≐ quo j m) :
    Γ ⊢[PRAAx] delta (rem i m) (rem j m) ≐ delta i j := by
  ipra_rcases eq_or_ne i j as h | h with [hm,e]
  · ipra_rw [h] using [subst_delta]
    exact (delta_equal _ _ (.eqRefl _)).eqTrans (delta_equal _ _ (.eqRefl _)).eqSymm
  · refine Prf.eqTrans ?_ (delta_unequal _ _ h).eqSymm
    apply delta_unequal
    apply Prf.impI
    have d := Common.pos_of_one_le hm
    exact h.wk.impE ((div_mod_at d.wk).andE₁.eqTrans
      ((congrAdd (congrMul (.eqRefl _) e.wk) Prf.hyp0).eqTrans (div_mod_at d.wk).andE₁.eqSymm))

theorem unit (r : PTm n) (hm : Γ ⊢[PRAAx] le one m) (v : Γ ⊢[PRAAx] identityCells A m) :
    Γ ⊢[PRAAx] identityCells (tiles A m (m*r)) (m*r) := by
  ipra_enter [hi,hj] with [hm,v] using [subst_recode,subst_cell,subst_tiles,subst_identityCells,subst_delta]
  refine (recode_congr (SpreadNeighborRepeatedTrace.read _ _ hi hj)).eqTrans ?_
  let m' := Syn.shift (Syn.shift m)
  ipra_rcases eq_or_ne (quo (var 1) m') (quo (var 0) m') as e | e with [hm,v]
  · have d := Common.pos_of_one_le hm
    exact (recode_congr (sel_one (eqb_of_eq e))).eqTrans
      ((identity_at _ _ _ _ v (div_mod_at d).andE₂ (div_mod_at d).andE₂).eqTrans (delta_inside hm e))
  · refine (recode_congr (sel_zero (eqb_of_ne e))).eqTrans ((recode_eq _ qzero_canonical).eqTrans ?_)
    apply Prf.eqSymm
    apply delta_unequal
    apply Prf.impI
    exact e.wk.impE (congrAp2 quoF Prf.hyp0 (.eqRefl _))

theorem primal (r : PTm n) (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] same C (gram H b m) m m) :
    Γ ⊢[PRAAx] same (tiles C m (m*r)) (gram (copies H b m r) (b*r) (m*r)) (m*r) (m*r) :=
  chain (equivalent r hm h) (flip (pairing H H b r hm))

theorem dual (r : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (v : Γ ⊢[PRAAx] identityCells (rightMap (adjoint U b m) H m b m) m) :
    Γ ⊢[PRAAx] identityCells (rightMap (adjoint (copies U b m r) (b*r) (m*r))
      (copies H b m r) (m*r) (b*r) (m*r)) (m*r) :=
  identity_of_same (pairing U H b r hm) (unit r hm v)

#print axioms primal
#print axioms dual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRepeatedColumns
