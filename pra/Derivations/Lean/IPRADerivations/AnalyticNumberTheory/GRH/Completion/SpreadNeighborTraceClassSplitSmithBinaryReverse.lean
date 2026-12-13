import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryEquations

/-! The rational maps between two neighbor charts are inverses in ambient coordinates. -/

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

open Denominator (cancel_front)
theorem composite (ac : Γ ⊢[PRAAx] canonicalCells A N N)
    (h : Γ ⊢[PRAAx] same (rightMap B V N N N) (matId N) N N)
    (g : Γ ⊢[PRAAx] same (rightMap A U N N N) (matId N) N N) :
    Γ ⊢[PRAAx] same (rightMap (rightMap A B N N N) (rightMap V U N N N) N N N) (matId N) N N := by
  have e := chain (assoc A B V N N N N) (chain (pre A N h) (rightMap_id_right _ _ _ ac))
  exact chain (flip (assoc (rightMap A B N N N) V U N N N N)) (chain (post U N e) g)

theorem reverse_transport
    (a : Γ ⊢[PRAAx] canonicalCells A N N) (x : Γ ⊢[PRAAx] integerCells X N)
    (b : Γ ⊢[PRAAx] same (rightMap B V N N N) (matId N) N N)
    (g : Γ ⊢[PRAAx] same (rightMap A U N N N) (matId N) N N)
    (t : Γ ⊢[PRAAx] same (rightMap X Y N N N) (matId N) N N) :
    Γ ⊢[PRAAx] same (rightMap (transport A X B N) (transport V Y U N) N N N) (matId N) N N := by
  have v := composite (integer_canonical x) b t
  exact chain (pre (transport A X B N) N (flip (assoc V Y U N N N N))) (composite a v g)

def raw (s e p k q l X : PTm n) := clearMap (between s e p k q l X) one (width s e)
ipra_subst raw [subst_clearMap,subst_between,subst_width]

theorem raw_same (s e p k q l X : PTm n) :
    Γ ⊢[PRAAx] same (raw s e p k q l X) (between s e p k q l X) (width s e) (width s e) :=
  chain (matScale_congr natural_point_one (same_refl _ _ _))
    (matScale_one _ _ _ (rightMap_canonical _ _ _ _ _))

theorem reverse_raw (s e : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (h : Γ ⊢[PRAAx] isometry s e p zero q k X Y) :
    Γ ⊢[PRAAx] inversePair (raw s e p zero q k X) (raw s e q k p zero Y) (width s e) := by
  have a := inverse_transition s e hp (zero_le _)
  have b := inverse_transition s e hq hk
  exact inverse_transport (raw_same _ _ _ _ _ _ _) (raw_same _ _ _ _ _ _ _)
    (.andI (reverse_transport (rightMap_canonical _ _ _ _ _) h.andE₁.andE₁ b.andE₂ a.andE₁ h.andE₂.andE₂.andE₁)
      (reverse_transport (rightMap_canonical _ _ _ _ _) h.andE₂.andE₁.andE₁ a.andE₂ b.andE₁ h.andE₂.andE₂.andE₂))

#print axioms composite
#print axioms reverse_transport
#print axioms raw_same
#print axioms reverse_raw

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
