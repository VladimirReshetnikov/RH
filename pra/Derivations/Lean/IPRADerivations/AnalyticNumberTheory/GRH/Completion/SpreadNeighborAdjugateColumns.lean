import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCramerClearing
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantTranspose
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantRepeatedRows

/-! Columns for the adjugate identity. Replacing column t by
column k leaves the determinant unchanged for k=t and makes
it zero otherwise. Replacing it by a basis vector instead gives
an integral cofactor whenever the original matrix is integral. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAdjugate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta delta_canonical)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalHorner (qmul qzero)
open GaussianScalarDeterminant (scalarDet scalar_det_congr scalar_det_canonical subst_scalarDet)
open GaussianScalarDeterminantTranspose (scalar_det_transpose)
open GaussianScalarDeterminantRepeatedRows (scalar_det_zero_of_equal_rows)
open GaussianRationalRowIndependence (transpose_lookup subst_transpose)
open GaussianRationalValueEquality (value_equal_of_code subst_valueEqual)
open GaussianScalarIdentityDeterminant (identityTable subst_identityTable identity_lookup)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open SpreadNeighborPartMatrix (table subst_table at_cell)
open SpreadNeighborIntegral (integral subst_integral subst_integer)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A N i j k t : PTm n}

def body : PTm 2 :=
  let i := fstT (var 1)
  let y := sndT (var 1)
  let z := sndT (sndT y)
  sel (eqb (var 0) (fstT z)) (cell (fstT (sndT y)) i (sndT z)) (cell (fstT y) i (var 0))

def mix (A B N t j : PTm n) := table body N (pairT A (pairT B (pairT t j)))

def basis (A N t j : PTm n) := mix A (identityTable N) N t j

ipra_subst mix [subst_table]
ipra_subst basis [subst_mix,subst_identityTable]

theorem lookup (A B t j : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] cell (mix A B N t j) i k ≐ sel (eqb k t) (cell B i j) (cell A i k) := by
  refine (at_cell body _ hi hk).eqTrans ?_
  ipra_eval [body,sel,subst_cell]

theorem hit (A B j : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] cell (mix A B N t j) i t ≐ cell B i j :=
  (lookup _ _ _ _ hi ht).eqTrans (sel_one (eqb_of_eq (.eqRefl _)))

theorem miss (A B j : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hk : Γ ⊢[PRAAx] lt k N)
    (h : Γ ⊢[PRAAx] neg (k ≐ t)) :
    Γ ⊢[PRAAx] cell (mix A B N t j) i k ≐ cell A i k :=
  (lookup _ _ _ _ hi hk).eqTrans (sel_zero (eqb_of_ne h))

theorem basis_hit (A : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (ht : Γ ⊢[PRAAx] lt t N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (basis A N t j) i t ≐ delta i j :=
  (hit _ _ _ hi ht).eqTrans (identity_lookup _ _ _ hi hj)

theorem basis_integral (h : Γ ⊢[PRAAx] integral A N)
    (ht : Γ ⊢[PRAAx] lt t N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] integral (basis A N t j) N := by
  ipra_enter [hi,hk] with [h,ht,hj] using [subst_basis,subst_integral,subst_integer,subst_cell]
  ipra_rcases eq_or_ne (var 0) (Syn.shift (Syn.shift t)) as e | e with [h,ht,hj,hi,hk]
  · ipra_rw [e] using [subst_cell,subst_integer]
    exact SpreadNeighborIdentity.integral_entry ((GaussianTranslatedNonconstant.recode_congr
      (basis_hit _ hi ht hj)).eqTrans (GaussianTranslatedNonconstant.recode_eq _ (delta_canonical _ _)))
  exact SpreadNeighborCoprimeClearing.replace (miss _ _ _ hi hk e).eqSymm
    (SpreadNeighborResidueMatrix.entry h hi hk)

theorem original (A N t : PTm n) :
    Γ ⊢[PRAAx] scalarDet (mix A A N t t) N ≐ scalarDet A N := by
  apply scalar_det_congr
  ipra_enter [hi,hk] using [subst_mix,subst_valueEqual,subst_cell]
  apply value_equal_of_code
  exact (lookup _ _ _ _ hi hk).eqTrans (by
    ipra_rcases eq_or_ne (var 0) (Syn.shift (Syn.shift t)) as h | h
    · refine (sel_one (eqb_of_eq h)).eqTrans ?_
      ipra_rw [h] using [subst_cell]
    exact sel_zero (eqb_of_ne h))

theorem repeated (A : PTm n) (ht : Γ ⊢[PRAAx] lt t N) (hk : Γ ⊢[PRAAx] lt k N)
    (h : Γ ⊢[PRAAx] neg (k ≐ t)) :
    Γ ⊢[PRAAx] scalarDet (mix A A N t k) N ≐ qzero := by
  refine (scalar_det_transpose _ _).eqSymm.eqTrans (scalar_det_zero_of_equal_rows _ _ _ _ hk ht h ?_)
  ipra_enter [hi] with [ht,hk,h] using [subst_cell,subst_mix,subst_transpose,subst_valueEqual]
  exact value_equal_of_code (((transpose_lookup _ _ _ _ _ hk hi).eqTrans (miss _ _ _ hi hk h)).eqTrans
    ((transpose_lookup _ _ _ _ _ ht hi).eqTrans (hit _ _ _ hi ht)).eqSymm)

theorem column_det (A : PTm n) (ht : Γ ⊢[PRAAx] lt t N) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] scalarDet (mix A A N t k) N ≐ qmul (scalarDet A N) (delta t k) := by
  ipra_rcases eq_or_ne k t as e | e with [ht,hk]
  · ipra_rw [e,original,delta_equal _ _ (.eqRefl t)] using [subst_scalarDet,subst_mix,
      GaussianRationalFiberVandermonde.subst_delta]
    exact (GaussianReciprocalHorner.qmul_one_right _ (scalar_det_canonical _ _)).eqSymm
  exact (repeated _ ht hk e).eqTrans ((qmul_congr (.eqRefl _) (delta_unequal _ _
    (Order.ne_symm e))).eqTrans (qmul_zero_right _)).eqSymm

#print axioms basis_integral
#print axioms column_det

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAdjugate
