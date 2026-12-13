import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryReverse

/-! Write both CM maps in the first Smith basis on the modified side. -/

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

open SpreadCodedTraceFamily (kron_same_of_same rightMap_kron omegaBlock_canonical kron_matId)
open Slim (basis lift_cm)
open Denominator (reverse_integer)

theorem lift_left (A L u : PTm n) (g : Γ ⊢[PRAAx] canonicalCells X two two) :
    let N := two*u
    Γ ⊢[PRAAx] same (rightMap (doubled L u) (kron X A two two u u) N N N)
      (kron X (rightMap L A u u u) two two u u) N N :=
  chain (rightMap_kron _ _ _ _ _ _)
    (kron_same_of_same (rightMap_id_left _ _ _ g) (same_refl _ _ _))

theorem output_cm (L : PTm n)
    (h : Γ ⊢[PRAAx] same X (codedRealify A B u) (two*u) (two*u)) :
    let N := two*u
    Γ ⊢[PRAAx] same (rightMap (doubled L u) X N N N)
      (codedRealify (rightMap L A u u u) (rightMap L B u u u) u) N N :=
  chain (pre _ _ h) (chain (rightMap_add_right _ _ _ _ _ _)
    (matAdd_congr (lift_left A L u (matId_canonical _)) (lift_left B L u omegaBlock_canonical)))

def dual (s e : PTm n) := (towerBases s e).H
ipra_subst dual [subst_H]

theorem dual_pair (s e : PTm n) :
    let W := halfRank s e
    Γ ⊢[PRAAx] integerCells (dual s e) W ⋏ same (rightMap (dual s e) (basis s e) W W W) (matId W) W W := by
  have t := valid_tower (Γ := Γ) s e
  unfold valid compatible at t
  exact .andI t.andE₂.andE₂.andE₁ t.andE₂.andE₂.andE₂.andE₂.andE₁

theorem lift_inverse (h : Γ ⊢[PRAAx] same (rightMap X Y u u u) (matId u) u u) :
    let N := two*u
    Γ ⊢[PRAAx] same (rightMap (doubled X u) (doubled Y u) N N N) (matId N) N N :=
  chain (lift_left _ _ _ (matId_canonical _))
    (chain (kron_same_of_same (same_refl _ _ _) h) (kron_matId two u))

theorem align_pair (s e : PTm n)
    (h : Γ ⊢[PRAAx] inversePair X Y (width s e))
    (f : Γ ⊢[PRAAx] same X (codedRealify A B (halfRank s e)) (width s e) (width s e))
    (g : Γ ⊢[PRAAx] same Y (codedRealify G H (halfRank s e)) (width s e) (width s e)) :
    let u := halfRank s e
    let L := basis s e
    let K := dual s e
    Γ ⊢[PRAAx] inverses (rightMap A L u u u) (rightMap B L u u u)
      (rightMap K G u u u) (rightMap K H u u u) u := by
  let u := halfRank s e
  let L := basis s e
  let K := dual s e
  have d := dual_pair (Γ := Γ) s e
  have c := composite (SpreadCodedTraceFamily.codedRealify_canonical A B u)
    (lift_inverse (reverse_integer d.andE₁ d.andE₂))
    (inverse_transport (flip f) (flip g) h).andE₁
  have v := composite (SpreadCodedShellBounds.kron_canonical _ _ _ _ _ _)
    (inverse_transport (flip f) (flip g) h).andE₂ (lift_inverse d.andE₂)
  exact inverse_transport (flip (lift_cm L (same_refl _ _ _)))
    (flip (output_cm K (same_refl _ _ _))) (.andI c v)

#print axioms lift_left
#print axioms output_cm
#print axioms dual_pair
#print axioms lift_inverse
#print axioms align_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
