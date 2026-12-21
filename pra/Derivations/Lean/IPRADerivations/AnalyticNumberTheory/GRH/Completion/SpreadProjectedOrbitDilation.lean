import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitAverage
import IPRADerivations.Analysis.LinearAlgebra.Gram.Frobenius.GaussianPairingPositive

/-! Clear the common denominator of the normalized discrepancy. The raw table can come from any arithmetic presentation with the right entries. Only the rectangular sum of its squared magnitudes is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalConjugation (point point_congr point_mul)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_mul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalRightMapRank (right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData scalarDot)
open SpreadOrthogonalProjector (adjoint_at subst_adjoint)
open SpreadMatrixTrace (tr diagonal_at)
open SpreadGramError (real_natural)
open SpreadMatrixCompression (energy)
open SpreadProjectionPairing (pairing)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaled_row (A B N k i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    cell (Syn.shift A) (Syn.shift i) (var 0) ≐
      qmul (naturalPoint (Syn.shift k)) (cell (Syn.shift B) (Syn.shift i) (var 0)))
ipra_subst scaled_row [Syn.subst_shift,Syn.shift_subst]

def dilation (A B M N k : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift M) ⟶
  scaled_row (Syn.shift A) (Syn.shift B) (Syn.shift N) (Syn.shift k) (var 0))
ipra_subst dilation [Syn.subst_shift,Syn.shift_subst]

private theorem dilation_at {A B M N k i j : PTm n} (h : Γ ⊢[PRAAx] dilation A B M N k)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell A i j ≐ qmul (naturalPoint k) (cell B i j) := by
  have u : Γ ⊢[PRAAx] scaled_row A B N k i := by ipra_elim h at i with [hi] using [dilation]
  ipra_elim u at j with [hj] using [scaled_row,subst_qmul,subst_cell,subst_naturalPoint]

private theorem scale_square (k z : PTm n) :
    Γ ⊢[PRAAx] qmul (point (qmul (naturalPoint k) z)) (qmul (naturalPoint k) z) ≐
      qmul (naturalPoint (k*k)) (qmul (point z) z) := by
  have e := (point_mul (Γ := Γ) (naturalPoint k) z).eqTrans
    (qmul_congr (real_natural k) (.eqRefl _))
  refine (qmul_congr e (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (qmul_congr (natural_point_mul k k) (.eqRefl _)))
  ipra_gauss_eq

theorem dilation_energy (A B M N k : PTm n) (h : Γ ⊢[PRAAx] dilation A B M N k) :
    Γ ⊢[PRAAx] energy A M N ≐ qmul (naturalPoint (k*k)) (energy B M N) := by
  unfold energy pairing tr
  ipra_qsum_congr [hj] with [h] using [subst_rightMap,subst_adjoint,subst_naturalPoint,subst_dilation]
  simp only [diagonal_at]
  refine (right_map_cell _ _ _ _ _ _ _ hj hj).eqTrans (Prf.eqTrans ?_
    (qmul_congr (.eqRefl _) (right_map_cell _ _ _ _ _ _ _ hj hj).eqSymm))
  unfold scalarDot
  ipra_qsum_congr [hi] with [hj,h] using [subst_scalarData,subst_adjoint,subst_naturalPoint,subst_dilation]
  have e := dilation_at h hi hj
  have a := (adjoint_at _ _ _ _ _ hi hj).eqTrans (point_congr e)
  have b := (adjoint_at (Syn.shift (Syn.shift B)) _ _ _ _ hi hj)
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr a e).eqTrans
    ((scale_square _ _).eqTrans (qmul_congr (.eqRefl _) ((qmul_congr b.eqSymm (.eqRefl _)).eqTrans
      (scalar_body_at _ _ _ _ _).eqSymm))))

#print axioms dilation_energy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit
