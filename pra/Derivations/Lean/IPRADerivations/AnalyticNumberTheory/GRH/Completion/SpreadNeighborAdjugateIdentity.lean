import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborAdjugateSpike

/-! The primitive recursive adjugate is made of determinants with
one column replaced by a unit vector. Exchanging the cofactor
and permutation sums gives adj(A) A = det(A) I, without any
rank or nonsingularity hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 185000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAdjugate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (multiply_body_at sum_multiply)
open GaussianScalarDeterminant (scalarDet subst_scalarDet signedBody signed_body_at scalar_leibniz)
open GaussianRationalFubini (row row_entry row_sum_at column_sum_at fubini)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadNeighborPartMatrix (table subst_table at_cell)
open SpreadNeighborIntegral (integral subst_integral subst_integer)
open SpreadNeighborDiscriminantMatrix (diagonal diagonal_at subst_diagonal)
open SpreadMatrixTrace (same)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A N t i k : PTm n}

def cofactor : PTm 2 :=
  let z := sndT (var 1)
  let N := sndT z
  scalarDet (basis (fstT z) N (fstT (var 1)) (var 0)) N

def adjugate (A N : PTm n) := table cofactor N (pairT A N)

ipra_subst adjugate [subst_table]

theorem read (A : PTm n) (ht : Γ ⊢[PRAAx] lt t N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] cell (adjugate A N) t i ≐ scalarDet (basis A N t i) N := by
  refine (at_cell cofactor _ ht hi).eqTrans ?_
  ipra_eval [cofactor,subst_scalarDet,subst_basis]

theorem integral_adjugate (h : Γ ⊢[PRAAx] integral A N) :
    Γ ⊢[PRAAx] integral (adjugate A N) N := by
  ipra_enter [ht,hi] with [h] using [subst_integral,subst_integer,subst_adjugate,subst_cell]
  exact SpreadNeighborCoprimeClearing.replace (read _ ht hi).eqSymm
    (SpreadNeighborIntegralDeterminant.determinant (basis_integral h ht hi))

theorem expanded (A k : PTm n) (ht : Γ ⊢[PRAAx] lt t N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] row terms i (count N) (data A N t k) ≐
      qmul (cell (adjugate A N) t i) (cell A i k) := by
  have e := (read A ht hi).eqTrans (scalar_leibniz _ _)
  refine Prf.eqTrans ?_ ((sum_multiply signedBody (cell A i k) (count N)
    (pairT (basis A N t i) N)).eqTrans ((qmul_congr (.eqRefl _) e.eqSymm).eqTrans
      (qmul_commutative _ _)))
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_hr] using [subst_count,subst_cell,subst_data,subst_basis]
  exact ((congrInst3 terms (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans (terms_at _ _ _ _ _ _)).eqTrans
    ((multiply_body_at _ _ _ _).eqTrans (qmul_congr (.eqRefl _) (signed_body_at _ _ _))).eqSymm

theorem multiply (A : PTm n) (ht : Γ ⊢[PRAAx] lt t N) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] cell (rightMap (adjugate A N) A N N N) t k ≐ scalarDet (mix A A N t k) N := by
  refine (right_map_cell _ _ _ _ _ _ _ ht hk).eqTrans
    (Prf.eqTrans ?_ ((GaussianRationalFubini.fubini terms N (count N) (data A N t k)).eqTrans
      (Prf.eqTrans ?_ (scalar_leibniz _ _).eqSymm)))
  · apply GaussianRationalFiniteSum.sum_congr_bounded
    ipra_enter [hi] with [ht] using [subst_scalarData,subst_adjugate,subst_count,subst_data]
    exact (scalar_body_at _ _ _ _ _).eqTrans
      ((GaussianRationalFiniteSum.sum_index_congr (GaussianRationalFubini.rowBody terms) (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))).eqTrans (expanded _ _ ht hi)).eqSymm
  · apply GaussianRationalFiniteSum.sum_congr_bounded
    ipra_enter [_hr] with [ht] using [subst_count,subst_data,subst_mix]
    exact ((GaussianRationalFiniteSum.sum_index_congr (GaussianRationalFubini.columnBody terms) (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))).eqTrans (collapsed _ _ _ ht)).eqTrans
      (signed_body_at _ _ _).eqSymm

theorem identity (A N : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (adjugate A N) A N N N) (diagonal (scalarDet A N) N) N N := by
  ipra_enter [ht,hk] using [subst_rightMap,subst_adjugate,subst_diagonal,subst_scalarDet,subst_cell]
  exact ((multiply _ ht hk).eqTrans (column_det _ ht hk)).eqTrans (diagonal_at _ ht hk).eqSymm

#print axioms integral_adjugate
#print axioms identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAdjugate
