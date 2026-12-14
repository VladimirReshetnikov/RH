import IPRADerivations.Algebra.FiniteSeries.LacunaryGaps

/-! # Separate the diagonal and the two equal cross terms of a lacunary square -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_square_split (q F R S N X Y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    let add := jetAdd q F N
    let mul := jetMul q F R S N
    Γ ⊢[PRAAx] mul (add X Y) (add X Y) ≐
      add (add (mul X X) (add (mul X Y) (mul X Y))) (mul Y Y) := by
  intro add mul
  refine (jet_add_mul _ _ _ _ _ _ _ _ hq).eqTrans ?_
  have r := (jet_mul_add q F R S N Y X Y hq).eqTrans
    (jet_add_congr _ _ _ (jet_mul_comm _ _ _ _ _ _ _ hq hF) (.eqRefl _))
  refine (jet_add_congr _ _ _ (jet_mul_add _ _ _ _ _ _ _ _ hq) r).eqTrans ?_
  refine (jet_add_assoc _ _ _ _ _ _ hq).eqSymm.eqTrans ?_
  exact jet_add_congr _ _ _ (jet_add_assoc _ _ _ _ _ _ hq) (.eqRefl _)

theorem gap_diagonal (q F R S N A p j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let H := jetPower q F R S N A (pw p j)
    Γ ⊢[PRAAx] jetMul q F R S N H H ≐ gapPower q F R S N A p zero j := by
  intro H
  have e := jet_power_gap q F R S N A p zero j hq hF hR
  ipra_rw [add_zero] at e using [subst_jetMul,subst_jetPower]
  exact e

def diagonalRow (q F R S N A p T j : PTm n) :=
  let G := gapRow q F R S N A p one T j
  jetAdd q F N (gapPower q F R S N A p zero j) (jetAdd q F N G G)
omit [Coefficients] in
ipra_subst diagonalRow [subst_gapRow,subst_gapPower,subst_jetAdd]

theorem diagonal_step (q F R S N A p T a j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hp : Γ ⊢[PRAAx] le one p) (hA : Γ ⊢[PRAAx] jetVanish q F N A a)
    (endAt : Γ ⊢[PRAAx] le N (a*pw p T)) :
    let L := lacunary q F R S N A p one T
    let mul := jetMul q F R S N
    Γ ⊢[PRAAx] mul (L j) (L j) ≐
      jetAdd q F N (diagonalRow q F R S N A p T j) (mul (L (succ j)) (L (succ j))) := by
  intro L mul
  have cut := lacunary_step q F R S N A p one T a j hq hF hR hp hA endAt (le_refl _)
  have e : Γ ⊢[PRAAx] j + one ≐ succ j := by ipra_ring
  have split := cut.eqTrans (jet_add_congr _ _ _ (.eqRefl _) (lacunary_congr _ _ _ _ _ _ _ _ _ e))
  have g := gap_row q F R S N A p one T j hq hF hR
  refine (jet_mul_congr _ _ _ _ _ split split).eqTrans ?_
  refine (jet_square_split _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans ?_
  exact jet_add_congr _ _ _ (jet_add_congr _ _ _ (gap_diagonal _ _ _ _ _ _ _ _ hq hF hR)
    (jet_add_congr _ _ _ g g)) (.eqRefl _)

#print axioms jet_square_split
#print axioms gap_diagonal
#print axioms diagonal_step

end LeanProofs.IPRA.Algebra.FiniteSeries
