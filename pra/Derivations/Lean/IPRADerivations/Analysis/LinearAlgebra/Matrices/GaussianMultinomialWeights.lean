import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianNaturalDiagonal
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalNaturalPoint
import IPRADerivations.Combinatorics.Multinomial.KernelWeights

/-! # Two complementary diagonal weights for homogeneous coefficients

On the degree-t part, the multinomial coefficient times the product
of digit factorials is t!. Off that part both matrices vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.Analysis.GaussianMultinomialWeights

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.Multinomial (kernelWeight fockWeight subst_kernelWeight
  subst_fockWeight kernel_fock)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word)
open LeanProofs.IPRA.Probability.SortingBound (fact_pos)
open GaussianIntegerCell (isIntCell_natural isIntCell_point)
open GaussianIntegerCells (integerRect subst_integerRect adjoint_at_integerRect)
open GaussianNaturalDiagonal (matrix subst_matrix left_at integer self_adjoint)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point)
open GaussianRationalHorner (qzero qmul subst_qzero subst_qmul)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_mul natural_point_ne_zero)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianReciprocalHorner (qmul_associative)
open Products (fact)
open SpreadCodedMatrixAlgebra (matScale matScale_at subst_matScale)
open SpreadMatrixTrace (same row)
open SpreadOrthogonalProjector (adjoint subst_adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j T N t m r B : PTm n}

private def kBody : PTm 2 :=
  kernelWeight (fstT (var 1)) (fstT (sndT (var 1))) (var 0) (sndT (sndT (var 1)))

private def dBody : PTm 2 :=
  fockWeight (fstT (var 1)) (fstT (sndT (var 1))) (var 0) (sndT (sndT (var 1)))

def kernel (T N t m : PTm n) := matrix kBody m (pairT T (pairT N t))
def fock (T N t m : PTm n) := matrix dBody m (pairT T (pairT N t))

ipra_subst [kernel,fock]

theorem kernel_self (T N t m : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (kernel T N t m) m m) (kernel T N t m) m m :=
  self_adjoint _ _ _

theorem fock_self (T N t m : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (fock T N t m) m m) (fock T N t m) m m :=
  self_adjoint _ _ _

theorem fock_integer (T N t m : PTm n) :
    Γ ⊢[PRAAx] integerRect (fock T N t m) m m :=
  integer _ _ _

theorem factorial_real (t : PTm n) :
    Γ ⊢[PRAAx] point (naturalPoint (fact t)) ≐ naturalPoint (fact t) :=
  isIntCell_point (isIntCell_natural _)

theorem factorial_ne_zero (t : PTm n) :
    Γ ⊢[PRAAx] neg (naturalPoint (fact t) ≐ qzero) :=
  natural_point_ne_zero (fact_pos _)

theorem kernel_left (T N t X : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (rightMap (kernel T N t m) X m m r) i j ≐
      qmul (naturalPoint (kernelWeight T N i t)) (cell X i j) := by
  refine (left_at kBody (pairT T (pairT N t)) X hi hj).eqTrans ?_
  have h : Γ ⊢[PRAAx] inst2 kBody i (pairT T (pairT N t)) ≐ kernelWeight T N i t := by
    ipra_eval [kBody,subst_kernelWeight]
  ipra_rw [h] using [subst_qmul,subst_naturalPoint]

theorem fock_left (T N t X : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (rightMap (fock T N t m) X m m r) i j ≐
      qmul (naturalPoint (fockWeight T N i t)) (cell X i j) := by
  refine (left_at dBody (pairT T (pairT N t)) X hi hj).eqTrans ?_
  have h : Γ ⊢[PRAAx] inst2 dBody i (pairT T (pairT N t)) ≐ fockWeight T N i t := by
    ipra_eval [dBody,subst_fockWeight]
  ipra_rw [h] using [subst_qmul,subst_naturalPoint]

theorem paired (x : PTm n) (h : Γ ⊢[PRAAx] word T N i t) :
    Γ ⊢[PRAAx] qmul (naturalPoint (kernelWeight T N i t))
      (qmul (naturalPoint (fockWeight T N i t)) x) ≐ qmul (naturalPoint (fact t)) x := by
  refine (qmul_associative _ _ _).eqSymm.eqTrans
    ((qmul_congr (natural_point_mul _ _) (.eqRefl _)).eqTrans ?_)
  ipra_rw [kernel_fock h] using [subst_qmul,subst_naturalPoint]

private theorem on_support {x : PTm n}
    (live : Γ ⊢[PRAAx] neg (x ≐ qzero) ⟶ word T N i t) :
    Γ ⊢[PRAAx] qmul (naturalPoint (kernelWeight T N i t))
      (qmul (naturalPoint (fockWeight T N i t)) x) ≐ qmul (naturalPoint (fact t)) x := by
  ipra_cases (eq_or_ne x qzero) as [e,ne] with [live]
  · ipra_rw [e] using [subst_qmul]
    exact (qmul_congr (.eqRefl _) (qmul_zero_right _)).eqTrans
      ((qmul_zero_right _).eqTrans (qmul_zero_right _).eqSymm)
  · exact paired x (live.impE ne)

theorem paired_at (T N t : PTm n) (hb : Γ ⊢[PRAAx] integerRect B r m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j r)
    (live : Γ ⊢[PRAAx] neg (cell B j i ≐ qzero) ⟶ word T N i t) :
    let X := adjoint B r m
    let Y := rightMap (fock T N t m) X m m r
    Γ ⊢[PRAAx] cell (rightMap (kernel T N t m) Y m m r) i j ≐
      cell (matScale (naturalPoint (fact t)) X m r) i j := by
  intro X Y
  refine (kernel_left T N t Y hi hj).eqTrans ((qmul_congr (.eqRefl _)
    (fock_left T N t X hi hj)).eqTrans
    (Prf.eqTrans ?_ (matScale_at (naturalPoint (fact t)) X m r i j hi hj).eqSymm))
  have hit := adjoint_at_integerRect hb hj hi
  exact (qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) hit)).eqTrans
    ((on_support live).eqTrans (qmul_congr (.eqRefl _) hit.eqSymm))

#print axioms subst_kernel
#print axioms subst_fock
#print axioms kernel_self
#print axioms fock_self
#print axioms fock_integer
#print axioms factorial_real
#print axioms factorial_ne_zero
#print axioms kernel_left
#print axioms fock_left
#print axioms paired
#print axioms paired_at

end LeanProofs.IPRA.Analysis.GaussianMultinomialWeights
