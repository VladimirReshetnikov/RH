import IPRADerivations.Analysis.LinearAlgebra.Gram.Frobenius.GaussianPairingPositive
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianRealPoints
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics

/-! # Scaling the squared Frobenius norm

It suffices to know how the squared magnitude of each entry changes.
This covers both dilation and multiplication by phases, including on
an empty rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalConjugation (point point_congr point_mul subst_point)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_mul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalRightMapRank (right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData scalarDot)
open SpreadOrthogonalProjector (adjoint_at subst_adjoint)
open SpreadMatrixTrace (tr diagonal_at)
open GaussianRealPoints (point_naturalPoint)
open GaussianRationalPowerAlgebra (qmul_shuffle)
open SpreadMatrixCompression (energy)
open SpreadProjectionPairing (pairing)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def squareRow (A B N c i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    qmul (point (cell (Syn.shift A) (Syn.shift i) (var 0))) (cell (Syn.shift A) (Syn.shift i) (var 0)) ≐
      qmul (Syn.shift c) (qmul (point (cell (Syn.shift B) (Syn.shift i) (var 0)))
        (cell (Syn.shift B) (Syn.shift i) (var 0))))
ipra_subst squareRow [Syn.subst_shift,Syn.shift_subst]

def squareScaling (A B M N c : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift M) ⟶
  squareRow (Syn.shift A) (Syn.shift B) (Syn.shift N) (Syn.shift c) (var 0))
ipra_subst squareScaling [Syn.subst_shift,Syn.shift_subst]

theorem square_of_multiple {x y t c : PTm n}
    (hx : Γ ⊢[PRAAx] x ≐ qmul t y) (ht : Γ ⊢[PRAAx] qmul (point t) t ≐ c) :
    Γ ⊢[PRAAx] qmul (point x) x ≐ qmul c (qmul (point y) y) :=
  (qmul_congr ((point_congr hx).eqTrans (point_mul _ _)) hx).eqTrans
    ((qmul_shuffle _ _ _ _).eqTrans (qmul_congr ht (.eqRefl _)))

private theorem square_at {A B M N c i j : PTm n} (h : Γ ⊢[PRAAx] squareScaling A B M N c)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] qmul (point (cell A i j)) (cell A i j) ≐
      qmul c (qmul (point (cell B i j)) (cell B i j)) := by
  ipra_elim h at i with [hi] using [squareScaling] at j with [hj] using [squareRow,subst_qmul,subst_cell,subst_point]

theorem energy_scale_of (A B M N c : PTm n) (h : Γ ⊢[PRAAx] squareScaling A B M N c) :
    Γ ⊢[PRAAx] energy A M N ≐ qmul c (energy B M N) := by
  unfold energy pairing tr
  ipra_qsum_congr [hj] with [h] using [subst_rightMap,subst_adjoint,subst_squareScaling]
  simp only [diagonal_at]
  refine (right_map_cell _ _ _ _ _ _ _ hj hj).eqTrans (Prf.eqTrans ?_
    (qmul_congr (.eqRefl _) (right_map_cell _ _ _ _ _ _ _ hj hj).eqSymm))
  unfold scalarDot
  ipra_qsum_congr [hi] with [hj,h] using [subst_scalarData,subst_adjoint,subst_squareScaling]
  ipra_scope [j,i] sh Δ shifting [A,B]
  have a := adjoint_at A' _ _ i j hi hj
  have b := adjoint_at B' _ _ i j hi hj
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr a (.eqRefl _)).eqTrans
    ((square_at h hi hj).eqTrans (qmul_congr (.eqRefl _)
      ((qmul_congr b.eqSymm (.eqRefl _)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm))))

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

theorem dilation_energy (A B M N k : PTm n) (h : Γ ⊢[PRAAx] dilation A B M N k) :
    Γ ⊢[PRAAx] energy A M N ≐ qmul (naturalPoint (k*k)) (energy B M N) := by
  apply energy_scale_of
  unfold squareScaling squareRow
  ipra_enter [hi,hj] with [h] using [subst_dilation,subst_naturalPoint,subst_cell,subst_qmul,subst_point]
  exact square_of_multiple (dilation_at h hi hj)
    ((qmul_congr (point_naturalPoint _) (.eqRefl _)).eqTrans (natural_point_mul _ _))

#print axioms square_of_multiple
#print axioms energy_scale_of
#print axioms dilation_energy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table_lookup subst_table)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open SpreadMatrixCompression (energy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaledEntry : PTm 3 :=
  qmul (naturalPoint (fstT (var 2))) (cell (sndT (var 2)) (var 0) (var 1))

def dilate (A d s : PTm n) := GaussianRationalFiberVandermonde.table scaledEntry d d (pairT s A)

ipra_subst dilate

theorem dilate_at (A d s i j : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (dilate A d s) i j ≐ qmul (naturalPoint s) (cell A i j) := by
  refine (table_lookup scaledEntry _ _ _ _ _ hi hj).eqTrans ?_
  ipra_eval! [scaledEntry,subst_qmul,subst_naturalPoint,subst_cell]

theorem dilation_energy (A d k : PTm n) :
    Γ ⊢[PRAAx] energy (dilate A d k) d d ≐ qmul (naturalPoint (k*k)) (energy A d d) := by
  apply SpreadProjectedOrbit.dilation_energy
  unfold SpreadProjectedOrbit.dilation SpreadProjectedOrbit.scaled_row
  ipra_enter [hi,hj] using [subst_dilate,subst_naturalPoint,subst_cell,subst_qmul]
  exact dilate_at _ _ _ _ _ hi hj

#print axioms dilate_at
#print axioms dilation_energy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
