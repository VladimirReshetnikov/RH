import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicProductMatrixOrbit
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini

/-! Swapping the two arguments of the companion orbit sum. A pair
of entries with reversed power indices i,k contributes to the same
orbit entry in either order. Finite Fubini exchanges the sums. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.Analysis.GaussianMonicOrbitExchange

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianMonicCompanionAction (column)
open GaussianMonicConvolutionOrbit (datum shiftedSum shiftedRowBody shifted_term_at subst_datum)
open GaussianMonicCyclicBasis (orbit subst_orbit)
open GaussianMonicShiftedOrbit (orbitTable weighted weighted_cell weighted_term_at subst_orbitTable subst_column)
open GaussianPolynomialMultiplicationMatrix (slot subst_slot)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini (rowFirst columnFirst fubini row rowBody columnBody
  row_entry column_entry row_sum_at column_sum_at)
open GaussianRationalHorner (qmul)
open GaussianRationalMatrixFiniteSums (scalarData scalarBody scalarDot subst_scalarData)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pack (F m c x j r P Q N : PTm n) :=
  pairT (pairT (pairT F m) (pairT c x)) (pairT (pairT j r) (pairT (pairT P Q) N))

def term (F m c x j r P Q N i k : PTm n) :=
  qmul (entry P i) (qmul (entry (orbit F m c x (j+slot (succ N) i+slot (succ N) k)) r) (entry Q k))

def grid : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  term (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (fstT (fstT b)) (sndT (fstT b)) (fstT (fstT (sndT b))) (sndT (fstT (sndT b)))
    (sndT (sndT b)) (var 0) (var 1)

ipra_subst pack
ipra_subst term [subst_entry,subst_orbit,subst_slot]

theorem at_grid (F m c x j r P Q N i k : PTm n) :
    Γ ⊢[PRAAx] inst3 grid i k (pack F m c x j r P Q N) ≐ term F m c x j r P Q N i k := by
  ipra_eval [grid,pack]

private theorem mirror (F m c x j r P Q N i k : PTm n) :
    Γ ⊢[PRAAx] term F m c x j r P Q N i k ≐ term F m c x j r Q P N k i := by
  have swap : Γ ⊢[PRAAx] j+slot (succ N) i+slot (succ N) k ≐ j+slot (succ N) k+slot (succ N) i := by
    ipra_ring
  unfold term
  ipra_rw [swap]
  exact (qmul_commutative _ _).eqTrans ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans
    (qmul_associative _ _ _))

theorem one_row (F m c x j r P Q N i : PTm n) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] row grid i (succ N) (pack F m c x j r P Q N) ≐
      inst2 shiftedRowBody i (datum F m c x j N r P Q N) := by
  let X := pack F m c x j r P Q N
  let t := j+slot (succ N) i
  let Y := scalarData (orbitTable F m c x (succ N) t) (column Q (succ N)) r zero
  refine Prf.eqTrans ?_ (shifted_term_at F m c x j N r P Q N i).eqSymm
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (weighted_cell F m c x (succ N) t Q r hr).eqSymm)
  refine (GaussianRationalFiniteSum.sum_congr_bounded (rowBody grid) (multiplyBody scalarBody) (succ N) (pairT i X)
    (pairT (entry P i) Y) ?_).eqTrans (sum_multiply scalarBody (entry P i) (succ N) Y)
  ipra_enter [hk] with [hr] using [X,Y,t,subst_pack,subst_scalarData,subst_orbitTable,subst_column,subst_slot]
  rw [← GaussianRationalFubini.row_body_at]
  exact (row_entry grid _ _ _).eqTrans ((at_grid _ _ _ _ _ _ _ _ _ _ _).eqTrans
    ((multiply_body_at scalarBody _ _ _).eqTrans
      (qmul_congr (.eqRefl _) (weighted_term_at _ _ _ _ _ _ _ _ _ hr hk))).eqSymm)

theorem swap_axes (F m c x j r P Q N : PTm n) :
    Γ ⊢[PRAAx] columnFirst grid (succ N) (succ N) (pack F m c x j r P Q N) ≐
      rowFirst grid (succ N) (succ N) (pack F m c x j r Q P N) := by
  unfold columnFirst rowFirst
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_hi]
  rw [← GaussianRationalFubini.column_sum_body_at,← GaussianRationalFubini.row_sum_body_at]
  refine (column_sum_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (row_sum_at _ _ _ _).eqSymm)
  unfold GaussianRationalFubini.column row
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_hi]
  rw [← GaussianRationalFubini.column_body_at,← GaussianRationalFubini.row_body_at]
  exact (column_entry _ _ _ _).eqTrans ((at_grid _ _ _ _ _ _ _ _ _ _ _).eqTrans
    ((mirror _ _ _ _ _ _ _ _ _ _ _).eqTrans
      ((row_entry _ _ _ _).eqTrans (at_grid _ _ _ _ _ _ _ _ _ _ _)).eqSymm))

theorem row_sum (F m c x j r P Q N : PTm n) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] rowFirst grid (succ N) (succ N) (pack F m c x j r P Q N) ≐
      shiftedSum F m c x j r P Q N N := by
  unfold rowFirst shiftedSum
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_hi] with [hr] using [subst_pack,subst_datum]
  rw [← GaussianRationalFubini.row_sum_body_at]
  exact (row_sum_at _ _ _ _).eqTrans (one_row _ _ _ _ _ _ _ _ _ _ hr)

theorem exchange (F m c x j r P Q N : PTm n) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] shiftedSum F m c x j r P Q N N ≐ shiftedSum F m c x j r Q P N N := by
  refine (row_sum F m c x j r P Q N hr).eqSymm.eqTrans ?_
  exact (GaussianRationalFubini.fubini grid (succ N) (succ N) (pack F m c x j r P Q N)).eqTrans
    ((swap_axes _ _ _ _ _ _ _ _ _).eqTrans (row_sum _ _ _ _ _ _ _ _ _ hr))

#print axioms exchange

end LeanProofs.IPRA.Analysis.GaussianMonicOrbitExchange
