import IPRADerivations.Core.Chain
import IPRADerivations.Core.Conjunction
import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianIsometryDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianLatticeGeometry
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarTriangularDeterminant
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianRealPoints
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! # Determinant of a split diagonal matrix

The diagonal has two blocks of length `k` and a constant tail. Pair the
first two block products to obtain the `k`th power of the product of their
entries. Reciprocal blocks with a tail of ones preserve determinants under
pullback, including when either block or the tail is empty. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPositiveRealArithmetic (positive positive_congr)
open GaussianRationalConjugation (point point_congr point_one)
open GaussianRationalFiniteProduct (qprod offset_at product_congr_bounded product_index_congr product_split)
open GaussianRationalHorner (qzero qmul ofGaussian)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalPowerAlgebra (power_product)
open GaussianRationalReciprocal (power powerF)
open GaussianRationalRoundedPower (qone_power)
open GaussianRationalSyntheticDivision (qone qone_canonical qzero_canonical qmul_congr)
open GaussianRealPoints (qmul_naturalPoint_ofGaussian_oneCode)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarTriangularDeterminant
  (belowZeros belowRow subst_belowRow diagonalBody diagonal_body_at upper_triangular_det)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open SpreadCodedKroneckerDeterminant (detDisc)
open SpreadCodedLatticeGeometry
  (diagSplit diagSplit_at subst_diagSplit splitDiagEntry_eq splitDiagEntry_ne splitDiagVal_lt
   splitDiagVal_mid splitDiagVal_tail splitNeighborForm)
open SpreadCodedMatrixAlgebra (same_refl)
open SpreadCodedPAdicIntegrality (matIntegral)
open SpreadMatrixTrace (same)
open SpreadNeighborPullAdjoint (self_adjoint_pull)
open SpreadNeighborTraceForm (pull)
open SpreadOrthogonalProjector (adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace SpreadCodedSplitNeighborDeterminant

private theorem off_diagonal_body_at (k i D : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB diagonalBody) i (pairT k D) ≐ cell D (k + i) (k + i) := by
  have h := offset_at (Γ := Γ) diagonalBody k i D
  rw [diagonal_body_at] at h
  exact h

theorem diagSplit_belowZeros (a b d k N : PTm n) :
    Γ ⊢[PRAAx] belowZeros (diagSplit a b d k N) N := by
  unfold belowZeros
  ipra_enter [hr] using [subst_belowRow, subst_diagSplit]
  unfold belowRow
  ipra_enter [hc, hlt] with [hr]
    using [GaussianPolynomialDeterminantTerms.subst_cell, subst_diagSplit,
      GaussianTranslatedNonconstant.subst_recode, GaussianRationalHorner.subst_qzero]
  exact (recode_congr ((diagSplit_at _ _ _ _ _ (var 1) (var 0) hr hc).eqTrans
    (splitDiagEntry_ne _ _ _ _ (var 1) (var 0)
      (.impI (lt_irrefl _ _ (lt_congr (.eqRefl _) Prf.hyp0 hlt.wk)))))).eqTrans
    (recode_eq qzero qzero_canonical)

/-- All three constants are arbitrary Gaussian rationals. -/
theorem scalarDet_diagSplit (a b d k N : PTm n) (hk : Γ ⊢[PRAAx] le (k + k) N) :
    Γ ⊢[PRAAx] scalarDet (diagSplit a b d k N) N ≐
      qmul (power (qmul a b) k) (power d (monus N (k + k))) := by
  let D := diagSplit a b d k N
  have first : Γ ⊢[PRAAx] qprod diagonalBody k D ≐ power a k := by
    refine (product_congr_bounded diagonalBody (var 1) k D a ?_).eqTrans
      (GaussianConstantProduct.constant_product_power a k)
    unfold GaussianRationalFiniteSum.termsEqual
    ipra_enter [hi] with [hk] using [D, PTm.subst_add, subst_diagSplit]
    have bound := lt_of_lt_of_le (Order.lt_add_right (Syn.shift k) hi) hk
    exact ipra_chain [diagSplit_at _ _ _ _ _ _ _ bound bound,
      splitDiagEntry_eq _ _ _ _ _ _ (.eqRefl _), splitDiagVal_lt _ _ _ _ _ hi]
  have second : Γ ⊢[PRAAx] qprod (offB diagonalBody) k (pairT k D) ≐ power b k := by
    refine (product_congr_bounded (offB diagonalBody) (var 1) k (pairT k D) b ?_).eqTrans
      (GaussianConstantProduct.constant_product_power b k)
    unfold GaussianRationalFiniteSum.termsEqual
    ipra_enter [hi] with [hk] using [D, PTm.subst_add, subst_pairT, subst_diagSplit]
    have mid := Order.add_lt_add_left (Syn.shift k) hi
    have bound := lt_of_lt_of_le mid hk
    exact ipra_chain [off_diagonal_body_at (Syn.shift k) (var 0) _,
      diagSplit_at _ _ _ _ _ _ _ bound bound, splitDiagEntry_eq _ _ _ _ _ _ (.eqRefl _),
      splitDiagVal_mid _ _ _ _ _ (le_add_right _ _) mid]
  have tail : Γ ⊢[PRAAx] qprod (offB diagonalBody) (monus N (k + k)) (pairT (k + k) D) ≐
      power d (monus N (k + k)) := by
    refine (product_congr_bounded (offB diagonalBody) (var 1) _ (pairT (k + k) D) d ?_).eqTrans
      (GaussianConstantProduct.constant_product_power _ _)
    unfold GaussianRationalFiniteSum.termsEqual
    ipra_enter [hi] with [hk]
      using [D, PTm.subst_monus, PTm.subst_add, subst_pairT, subst_diagSplit]
    have bound := lt_congr (.eqRefl _) (eq_add_of_le hk).eqSymm (Order.add_lt_add_left _ hi)
    exact ipra_chain [off_diagonal_body_at (Syn.shift k + Syn.shift k) (var 0) _,
      diagSplit_at _ _ _ _ _ _ _ bound bound, splitDiagEntry_eq _ _ _ _ _ _ (.eqRefl _),
      splitDiagVal_tail _ _ _ _ _ (le_add_right _ _)]
  have blocks : Γ ⊢[PRAAx] qprod diagonalBody (k+k) D ≐ power (qmul a b) k :=
    ipra_chain [product_split diagonalBody k k D, qmul_congr first second, (power_product a b k).eqSymm]
  exact ipra_chain [upper_triangular_det D N (diagSplit_belowZeros a b d k N),
    product_index_congr diagonalBody (eq_add_of_le hk) (.eqRefl D),
    product_split diagonalBody (k+k) (monus N (k+k)) D, qmul_congr blocks tail]

theorem scalarDet_diagSplit_unit (a b k N : PTm n)
    (hab : Γ ⊢[PRAAx] qmul a b ≐ qone)
    (hk : Γ ⊢[PRAAx] le (k + k) N) :
    Γ ⊢[PRAAx] scalarDet (diagSplit a b qone k N) N ≐ qone :=
  ipra_chain [scalarDet_diagSplit a b qone k N hk,
    qmul_congr ((congrAp2 powerF (.eqRefl k) hab).eqTrans (qone_power k))
      (qone_power (monus N (k + k))), qmul_one_right qone qone_canonical]

theorem scalarDet_diagSplit_prime (p k N : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le (k + k) N) :
    Γ ⊢[PRAAx]
      scalarDet (diagSplit (naturalPoint p) (ofGaussian ComplexLogarithmRemainder.oneCode p) qone k N) N ≐
        qone :=
  scalarDet_diagSplit_unit (naturalPoint p) (ofGaussian ComplexLogarithmRemainder.oneCode p) k N
    (qmul_naturalPoint_ofGaussian_oneCode hp) hk

theorem coded_split_neighbor_det (p k G N : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le (k + k) N) :
    Γ ⊢[PRAAx]
      scalarDet
        (pull G (diagSplit (naturalPoint p) (ofGaussian ComplexLogarithmRemainder.oneCode p) qone k N) N) N ≐
        scalarDet G N := by
  have hDet := scalarDet_diagSplit_prime p k N hp hk
  exact coded_isometry_det_eq_of_unit_norm G _ _ N (same_refl _ N N)
    ((qmul_congr ((point_congr hDet).eqTrans point_one) hDet).eqTrans (qmul_one_right qone qone_canonical))

theorem coded_split_neighbor_detDisc (p k G N : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le (k + k) N) :
    Γ ⊢[PRAAx]
      detDisc
        (pull G (diagSplit (naturalPoint p) (ofGaussian ComplexLogarithmRemainder.oneCode p) qone k N) N) N ≐
        detDisc G N :=
  detDisc_of_scalarDet_eq _ G N (coded_split_neighbor_det p k G N hp hk)

end SpreadCodedSplitNeighborDeterminant

namespace SpreadNeighborSplitWeak

open SpreadCodedSplitNeighborDeterminant

/-- The weak split hypothesis suffices in the same package as the determinant laws. -/
theorem package {p k G N : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le (k+k) N)
    (h : Γ ⊢[PRAAx] adapted p k G N)
    (hs : Γ ⊢[PRAAx] same (adjoint G N N) G N N) :
    let G' := scaled p k G N
    Γ ⊢[PRAAx] matIntegral p G' N N ⋏ same (adjoint G' N N) G' N N ⋏
      scalarDet G' N ≐ scalarDet G N ⋏ detDisc G' N ≐ detDisc G N := by
  have h1 := le_trans (le_succ_self one) hp.andE₁
  exact ipra_and [integral hp h, self_adjoint_pull _ hs,
    coded_split_neighbor_det p k G N h1 hk, coded_split_neighbor_detDisc p k G N h1 hk]

theorem determinant {p k K U N : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le (k+k) N)
    (hu : Γ ⊢[PRAAx] qmul (point (scalarDet U N)) (scalarDet U N) ≐ qone) :
    let G' := scaled p k (pull K U N) N
    Γ ⊢[PRAAx] scalarDet G' N ≐ scalarDet K N ⋏ detDisc G' N ≐ detDisc K N := by
  have h1 := le_trans (le_succ_self one) hp.andE₁
  have hd := ipra_chain [coded_split_neighbor_det p k (pull K U N) N h1 hk,
    coded_isometry_det_eq_of_unit_norm K _ U N (same_refl _ _ _) hu]
  exact .andI hd (detDisc_of_scalarDet_eq _ _ N hd)

#print axioms package
#print axioms determinant

end SpreadNeighborSplitWeak

namespace SpreadCodedSplitNeighborDeterminant

theorem coded_split_neighbor_package (p k G N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le (k + k) N)
    (hForm : Γ ⊢[PRAAx] splitNeighborForm p k G N)
    (hSA : Γ ⊢[PRAAx] same (adjoint G N N) G N N) :
    let X := diagSplit (naturalPoint p) (ofGaussian ComplexLogarithmRemainder.oneCode p) qone k N
    let G' := pull G X N
    Γ ⊢[PRAAx]
      matIntegral p G' N N ⋏
      (same (adjoint G' N N) G' N N ⋏
       (scalarDet G' N ≐ scalarDet G N ⋏
        detDisc G' N ≐ detDisc G N)) :=
  SpreadNeighborSplitWeak.package hp hk (SpreadNeighborSplitWeak.of_split_neighbor hForm) hSA

theorem coded_split_neighbor_det_positive (p k G N : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le (k + k) N)
    (hPos : Γ ⊢[PRAAx] positive (scalarDet G N)) :
    Γ ⊢[PRAAx]
      positive
        (scalarDet
          (pull G (diagSplit (naturalPoint p) (ofGaussian ComplexLogarithmRemainder.oneCode p) qone k N) N) N) :=
  positive_congr (coded_split_neighbor_det p k G N hp hk).eqSymm hPos

theorem coded_split_neighbor_discriminant_coprime (p k G N r : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le (k + k) N)
    (hCop : Γ ⊢[PRAAx] neg (rem (detDisc G N) r ≐ zero)) :
    Γ ⊢[PRAAx]
      neg
        (rem
          (detDisc
            (pull G (diagSplit (naturalPoint p) (ofGaussian ComplexLogarithmRemainder.oneCode p) qone k N) N) N)
          r ≐ zero) := by
  have hDisc := coded_split_neighbor_detDisc p k G N hp hk
  exact .impI (.impE hCop.wk ((congrAp2 remF hDisc.wk (.eqRefl r)).eqSymm.eqTrans Prf.hyp0))

#print axioms scalarDet_diagSplit
#print axioms scalarDet_diagSplit_unit
#print axioms scalarDet_diagSplit_prime
#print axioms coded_split_neighbor_package
#print axioms coded_split_neighbor_det_positive

end SpreadCodedSplitNeighborDeterminant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
