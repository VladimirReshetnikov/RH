import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryAlign
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryScalar

/-! The rank-one neighbor supplies a point on the conic, before clearing denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd qzero canonical ofGaussian subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natural_point_add natural_point_one subst_naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit splitDiagVal splitDiagVal_lt splitDiagVal_mid
  splitDiagVal_tail subst_splitDiagVal rightMap_diagSplit_right_at)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}
variable {C P F G W E Z M t m d r : PTm n}
open GaussianRationalNaturalScale (natural_point_zero)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone qone_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalFiberVandermonde (delta subst_delta)
open Denominator (prime_pos first_place second_place)
open SpreadCodedTraceFamily (codedRealify integerCells_codedRealify omegaBlock integerCells_omegaBlock
  unrealify0 unrealify1 unrealify0_canonical unrealify1_canonical unrealify1_integer
  subst_codedRealify okMul0 okMul1 matZero)
open GaussianRationalSyntheticDivision (qmul_zero_right qmul_zero_left)
variable {Q : PTm n}

open SpreadCodedTraceFamily (subst_unrealify0 subst_unrealify1)
open Slim (basis subst_basis)
variable {l : PTm n}

def real (s e p k q l X : PTm n) := unrealify0 (raw s e p k q l X) (halfRank s e)
def imag (s e p k q l X : PTm n) := unrealify1 (raw s e p k q l X) (halfRank s e)
ipra_subst real [subst_unrealify0,subst_raw,subst_halfRank]
ipra_subst imag [subst_unrealify1,subst_raw,subst_halfRank]

theorem real_form (s e p k : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
    (h : Γ ⊢[PRAAx] maps s e p k q l X) :
    Γ ⊢[PRAAx] same (raw s e p k q l X)
      (codedRealify (real s e p k q l X) (imag s e p k q l X) (halfRank s e)) (width s e) (width s e) :=
  cleared_real s e one (rightMap_canonical _ _ _ _ _) (between_first s e p k hq hl h.andE₂.andE₁)
    (between_second s e p k hq hl h.andE₂.andE₂)

def direct (s e U : PTm n) := rightMap U (basis s e) (halfRank s e) (halfRank s e) (halfRank s e)
def inverse (s e U : PTm n) := rightMap (dual s e) U (halfRank s e) (halfRank s e) (halfRank s e)

ipra_subst direct [subst_rightMap,subst_basis,subst_halfRank]
ipra_subst inverse [subst_rightMap,subst_dual,subst_halfRank]

def coordinate (s e U V : PTm n) :=
  let W := halfRank s e
  cell (rightMap (inverse s e U) (direct s e V) W W W) zero zero
ipra_subst coordinate [subst_cell,subst_rightMap,subst_inverse,subst_direct,subst_halfRank]

open SpreadCodedTowerHenselSeed (subst_generalLattice)
open SpreadCodedAdaptedNeighbor (subst_adaptedSplitForm subst_adaptedTracePartner)
open SpreadNeighborTraceForm (subst_pull)
open SpreadCodedCyclotomicGramInverse (towerLattice ordinaryLattice ordinaryCycForm subst_iterForm)
open SpreadNeighborSplitWeak (modulus)
ipra_subst maps [subst_integerCells,subst_same,subst_pull,form,partner,subst_adaptedSplitForm,
  subst_adaptedTracePartner,subst_halfRank,subst_width,towerChart,program,subst_chart,subst_frame,
  subst_shear,subst_invRoot,modulus,pw,subst_ap2,subst_L,subst_R,towerLattice,ordinaryLattice,ordinaryCycForm,subst_iterForm,subst_generalLattice]

theorem supported (s e p : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] maps s e p zero q one X) :
    Γ ⊢[PRAAx] single (direct s e (imag s e p zero q one X)) (halfRank s e) := by
  unfold single only
  ipra_enter [hi,hj,ht] with [hq,h] using [subst_maps,subst_direct,subst_imag,subst_halfRank,subst_cell,subst_qzero]
  exact (Slim.vanish_at _ _ _ hq h ht hi hj).andE₁

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q)
  (hu : Γ ⊢[PRAAx] le one (halfRank s e)) (h : Γ ⊢[PRAAx] isometry s e p zero q one X Y)
include hp hq hu h

theorem inverse_blocks : Γ ⊢[PRAAx] inverses
    (direct s e (real s e p zero q one X)) (direct s e (imag s e p zero q one X))
    (inverse s e (real s e q one p zero Y)) (inverse s e (imag s e q one p zero Y)) (halfRank s e) :=
  align_pair s e (reverse_raw s e hp hq hu h) (real_form s e _ _ hq hu h.andE₁)
    (real_form s e _ _ hp (zero_le _) h.andE₂.andE₁)

theorem point :
    let B := imag s e p zero q one X
    Γ ⊢[PRAAx] conic (coordinate s e (real s e q one p zero Y) B)
      (coordinate s e (imag s e q one p zero Y) B) :=
  first_conic (inverse_blocks s e hp hq hu h) (rightMap_canonical _ _ _ _ _) (supported s e p hq h.andE₁) hu

#print axioms real_form
#print axioms supported
#print axioms inverse_blocks
#print axioms point

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
