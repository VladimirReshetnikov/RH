import IPRADerivations.Algebra.FiniteFields.Words.UnitPowerMatrix

/-! # Reading a selected output block at full precision

Orbit representatives are computed with p². Evaluate at their
powers over the coefficient ring modulo q. In particular q can
be any positive power of p. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 9400

namespace LeanProofs.IPRA.Algebra.FiniteFields.UnitPowers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (coef coef_congr)
open ModularArithmetic.PackedRectangle
open ReducedResidues.UnitOrbit (leader cycleCount)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q d J B D x j i X : PTm n} {f : PTm 2}

theorem matrixOver_block_at (J Z B k X : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] le one d) (hj : Γ ⊢[PRAAx] lt j (cycleCount f D (p*p) x)) :
    let r := cycleCount f D (p*p) x
    Γ ⊢[PRAAx] rowBlock q d r k (mul q (d*r) (two * phi D) k
      (matrixOver f p q d J Z B D x) X) j ≐ mul q d (two * phi D) k (block f p q d J Z B D x j) X := by
  intro r
  have fit := signed_matrix_lt_of_pos d J (point q d J Z D (leader f D (p*p) x j)) B (phi D) hq
  exact stack_product_at k X hq hd hj fit (block_at f p q d J Z B D x j)

theorem matrixOver_action_at (Z A C : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hd : Γ ⊢[PRAAx] le one d) (hJ : Γ ⊢[PRAAx] lt J (pw q d))
    (hB : Γ ⊢[PRAAx] lt B (pw q d)) (hj : Γ ⊢[PRAAx] lt j (cycleCount f D (p*p) x)) :
    let r := cycleCount f D (p*p) x
    let L := phi D
    let y := point q d J Z D (leader f D (p*p) x j)
    Γ ⊢[PRAAx] rowBlock q d r one (mul q (d*r) (two*L) one (matrixOver f p q d J Z B D x)
      (vertical q L L one A C)) j ≐ GRH.WordField.signedValue q d J y B A C L := by
  intro r L y
  have hy : Γ ⊢[PRAAx] lt y (pw q d) := monic_power_lt _ _ hq hd hJ
  exact (matrixOver_block_at J Z B one _ (le_trans Common.one_le_two hq) hd hj).eqTrans
    (signed_matrix_action_of_bounds hq hd hJ hy hB L A C)

theorem matrixOver_column_at (Z : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hd : Γ ⊢[PRAAx] le one d) (hJ : Γ ⊢[PRAAx] lt J (pw q d))
    (hB : Γ ⊢[PRAAx] lt B (pw q d)) (hj : Γ ⊢[PRAAx] lt j (cycleCount f D (p*p) x))
    (hX : Γ ⊢[PRAAx] lt X (size q (two * phi D) one)) :
    let r := cycleCount f D (p*p) x
    let L := phi D
    let y := point q d J Z D (leader f D (p*p) x j)
    Γ ⊢[PRAAx] rowBlock q d r one (mul q (d*r) (two*L) one (matrixOver f p q d J Z B D x) X) j ≐
      GRH.WordField.signedValue q d J y B (upperPart q L L one X) (lowerPart q L L one X) L := by
  intro r L y
  have hy : Γ ⊢[PRAAx] lt y (pw q d) := monic_power_lt _ _ hq hd hJ
  exact (matrixOver_block_at J Z B one X (le_trans Common.one_le_two hq) hd hj).eqTrans
    (signed_matrix_column_of_bounds hq hd hJ hy hB hX)

theorem matrixOver_digit_at (Z : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hd : Γ ⊢[PRAAx] le one d) (hJ : Γ ⊢[PRAAx] lt J (pw q d))
    (hB : Γ ⊢[PRAAx] lt B (pw q d)) (hj : Γ ⊢[PRAAx] lt j (cycleCount f D (p*p) x))
    (hX : Γ ⊢[PRAAx] lt X (size q (two * phi D) one)) (hi : Γ ⊢[PRAAx] lt i d) :
    let r := cycleCount f D (p*p) x
    let L := phi D
    let y := point q d J Z D (leader f D (p*p) x j)
    Γ ⊢[PRAAx] coef q (mul q (d*r) (two*L) one (matrixOver f p q d J Z B D x) X) (j*d+i) ≐
      coef q (GRH.WordField.signedValue q d J y B (upperPart q L L one X) (lowerPart q L L one X) L) i := by
  intro r L y
  exact (rowBlock_column_coef _ (le_trans Common.one_le_two hq) hj hi).eqTrans
    (coef_congr (.eqRefl _) (matrixOver_column_at Z hq hd hJ hB hj hX) (.eqRefl _))

#print axioms matrixOver_block_at
#print axioms matrixOver_action_at
#print axioms matrixOver_column_at
#print axioms matrixOver_digit_at

end LeanProofs.IPRA.Algebra.FiniteFields.UnitPowers
