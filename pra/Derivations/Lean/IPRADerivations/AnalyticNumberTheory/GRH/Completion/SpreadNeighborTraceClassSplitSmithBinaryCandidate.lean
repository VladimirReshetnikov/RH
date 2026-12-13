import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryReduce
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryWitness

/-! Any rank-one coincidence forces a bounded primitive value of x²+9239y² dividing 4q². -/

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

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_quotients gauss eq_of_dvd' dvd_of_eq'
  dvd_mul' dvd_sub' dvd_self' gcd_dvd' coprime_dvd_left coprime_mul gcd_comm_one eq_one_of_coprime_dvd
  pos_of_eq_mul square_of_coprime dvd_le')

def candidate (q x y : PTm n) :=
  le x (two*q) ⋏ le (num 48*y) q ⋏ le one y ⋏ gcd y x ≐ one ⋏ dvd (norm x y) (num 4*(q*q))

theorem subst_gcd {r : ℕ} (σ : Fin n → PTm r) (a b : PTm n) :
    Syn.subst σ (gcd a b) = gcd (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [gcd,subst_ex2,ConciseIPRA.PTm.subst_succ]

theorem subst_candidate {r : ℕ} (σ : Fin n → PTm r) (q x y : PTm n) :
    (candidate q x y).subst σ = candidate (Syn.subst σ q) (Syn.subst σ x) (Syn.subst σ y) := by
  simp only [candidate,Fm.subst_and,Fm.subst_eq,subst_le,subst_gcd,subst_norm,dvd,rem,subst_ap2,
    PTm.subst_mul,PTm.subst_num,two,one,PTm.subst_succ,PTm.subst_zero]

theorem box (hq : Γ ⊢[PRAAx] le one q) (hy : Γ ⊢[PRAAx] le one y)
    (h : Γ ⊢[PRAAx] dvd (norm x y) (num 4*(q*q))) :
    Γ ⊢[PRAAx] le x (two*q) ⋏ le (num 48*y) q := by
  have a := Common.one_le_mul (num 4) _ (by ipra_pos : Γ ⊢[PRAAx] le one (num 4)) (Common.one_le_mul _ _ hq hq)
  have t := dvd_le' (norm_positive x hy) h (Common.pos_of_one_le a)
  unfold norm at t
  refine .andI (Common.le_of_sq_le ?_) (Common.le_of_sq_le ?_)
  · ipra_le! with [t]
  · have z : Γ ⊢[PRAAx] le (num 4*(num 48*y*(num 48*y))) (num 4*(q*q)) := by ipra_le! with [t]
    exact Common.mul_cancel_le (show Γ ⊢[PRAAx] le one (num 4) by ipra_pos) z

theorem norm_candidate (hq : Γ ⊢[PRAAx] le one q)
    (hy : Γ ⊢[PRAAx] le one y) (h : Γ ⊢[PRAAx] normEq (q*q) x y) :
    Γ ⊢[PRAAx] candidate q (top x y) (bottom x y) := by
  have t := reduced_norm hy h
  have z := box hq t.andE₁ t.andE₂.andE₂
  exact .andI z.andE₁ (.andI z.andE₂ t)

def left (s e p q X Y : PTm n) := top (xCoord s e p q X Y) (yCoord s e p q X Y)
def right (s e p q X Y : PTm n) := bottom (xCoord s e p q X Y) (yCoord s e p q X Y)

theorem necessary (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] prime q)
    (h : Γ ⊢[PRAAx] isometry s e p zero q one X Y) :
    Γ ⊢[PRAAx] candidate q (left s e p q X Y) (right s e p q X Y) := by
  have t := witness s e hp hq h
  exact norm_candidate (prime_pos hq) t.andE₁ t.andE₂

#print axioms box
#print axioms norm_candidate
#print axioms necessary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
