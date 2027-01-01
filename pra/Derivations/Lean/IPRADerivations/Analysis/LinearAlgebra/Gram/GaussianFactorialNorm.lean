import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianReproducingKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMultinomialWeights
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianIntegerMagnitude
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalNaturalSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! # A factorial Gram diagonal as a sum of natural squares

Only addresses representing words of the designated degree have
positive weight. On this support, each nonzero integer coefficient
contributes at least one to the sum. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.GaussianFactorialNorm

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.Multinomial (fockWeight subst_fockWeight fock_positive)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)
open GaussianIntegerCell (mag subst_mag mag_square_weighted mag_positive isIntCell)
open GaussianIntegerCells (integerRect integerRect_at subst_integerRect)
open GaussianMultinomialWeights (fock subst_fock fock_left)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarData scalar_body_at)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalRightMapRank (right_map_cell subst_rightMap)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReproducingKernel (rowGram)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T N t B j r m e : PTm n}

def data (T N t B j : PTm n) := pairT (pairT T (pairT N t)) (pairT B j)

def body : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  let a := mag (cell (fstT y) (sndT y) (var 0))
  fockWeight (fstT x) (fstT (sndT x)) (var 0) (sndT (sndT x)) * (a * a)

def norm (T N t B j m : PTm n) := ap2 (sumF body) m (data T N t B j)

ipra_subst [data,norm]

theorem body_at (T N t B j e : PTm n) :
    let a := mag (cell B j e)
    Γ ⊢[PRAAx] inst2 body e (data T N t B j) ≐ fockWeight T N e t * (a * a) := by
  ipra_eval! [body,data,subst_fockWeight,subst_mag,subst_cell]

theorem gram_at (T N t : PTm n) (hb : Γ ⊢[PRAAx] integerRect B r m)
    (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (rowGram B (fock T N t m) r m) j j ≐ naturalPoint (norm T N t B j m) := by
  refine (right_map_cell _ _ _ _ _ _ _ hj hj).eqTrans
    (Prf.eqTrans ?_ (GaussianRationalNaturalSum.count body m (data T N t B j)))
  ipra_qsum_congr [he] with [hj,hb] using [scalarDot,subst_scalarData,subst_rightMap,subst_data,
    subst_fock,subst_adjoint,subst_integerRect]
  rw [GaussianRationalNaturalSum.lift_at]
  exact ipra_chain [scalar_body_at _ _ _ _ _,qmul_congr (.eqRefl _) (fock_left _ _ _ _ he hj),
    qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) (adjoint_at _ _ _ _ _ hj he)),
    mag_square_weighted _ (integerRect_at hb hj he),
    ← GaussianRationalNaturalSum.point_congr (body_at _ _ _ _ _ _)]

theorem term_positive (he : Γ ⊢[PRAAx] lt e m)
    (hq : Γ ⊢[PRAAx] isIntCell (cell B j e)) (live : Γ ⊢[PRAAx] neg (cell B j e ≐ qzero))
    (w : Γ ⊢[PRAAx] word T N e t) :
    Γ ⊢[PRAAx] le one (norm T N t B j m) := by
  have p := mag_positive hq live
  refine le_trans ?_ (sum_term_le body he)
  exact le_congr (.eqRefl _) (body_at _ _ _ _ _ _).eqSymm
    (Common.one_le_mul _ _ (fock_positive w) (Common.one_le_mul _ _ p p))

#print axioms subst_data
#print axioms subst_norm
#print axioms body_at
#print axioms gram_at
#print axioms term_positive

end LeanProofs.IPRA.Analysis.GaussianFactorialNorm
