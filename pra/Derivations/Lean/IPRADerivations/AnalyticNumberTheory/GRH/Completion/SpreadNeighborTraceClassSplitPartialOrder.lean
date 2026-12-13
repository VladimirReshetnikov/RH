import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeUnimodular

/-! For rank k at most u, place the first k pairs at the front of
the chart. The remaining u−k pairs are left in the unscaled tail. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports
open LeanProofs.IPRA.Algebra.CubeRootTwo (sg)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedPAdicIntegrality
open SpreadCodedMatrixAlgebra
open SpreadCodedKroneckerDeterminant
open SpreadCodedLatticeGeometry (splitDiagVal splitDiagVal_lt splitDiagVal_mid splitDiagVal_tail subst_splitDiagVal)
open SpreadNeighborSplitWeak (fixed middle model modelRow supported subst_supported)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same read chain pre post flip subst_same)
open RationalArithmetic (select select_zero select_one)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarColumnSelection (cell_congr)
variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k u x y a b r m : PTm n}
variable {A B C D X Y : PTm n}

def side (u k i : PTm n) :=
  splitDiagVal zero one (select (sg (monus (u+k) i)) one zero) k i

def digit (u k i : PTm n) :=
  select (sg (monus k i)) (select (sg (monus (u+k) i)) (monus i u) (monus i k)) i

def place (u k a x : PTm n) :=
  select (sg (monus k x)) (select a (k+x) (u+x)) (select a x (k+x))

ipra_subst side [subst_splitDiagVal]
ipra_subst digit
ipra_subst place

theorem place_left (u : PTm n) (h : Γ ⊢[PRAAx] lt x k) :
    Γ ⊢[PRAAx] place u k zero x ≐ x ⋏ place u k one x ≐ k+x := by
  exact .andI ((select_one _ _ _ (sg_lt h)).eqTrans (select_zero _ _ _ (.eqRefl _)))
    ((select_one _ _ _ (sg_lt h)).eqTrans (select_one _ _ _ (.eqRefl _)))

theorem place_right (u : PTm n) (h : Γ ⊢[PRAAx] le k x) :
    Γ ⊢[PRAAx] place u k zero x ≐ k+x ⋏ place u k one x ≐ u+x := by
  exact .andI ((select_zero _ _ _ (sg_le h)).eqTrans (select_zero _ _ _ (.eqRefl _)))
    ((select_zero _ _ _ (sg_le h)).eqTrans (select_one _ _ _ (.eqRefl _)))

theorem place_congr (u k : PTm n) (h : Γ ⊢[PRAAx] a ≐ b) (e : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] place u k a x ≐ place u k b y := by
  ipra_rw [h,e]

theorem unpack (hk : Γ ⊢[PRAAx] le k u) (hi : Γ ⊢[PRAAx] lt i (two*u)) :
    Γ ⊢[PRAAx] lt (side u k i) two ⋏ lt (digit u k i) u ⋏
      place u k (side u k i) (digit u k i) ≐ i := by
  ipra_cases (lt_or_le i k) as [l,h] with [hk,hi]
  · unfold side digit
    ipra_rw [splitDiagVal_lt _ _ _ _ _ l,select_one _ _ _ (sg_lt l)]
    exact .andI lo (.andI (lt_of_lt_of_le l hk) (place_left u l).andE₁)
  ipra_cases (lt_or_le i (u+k)) as [v,w] with [hk,hi,h]
  · have t := eq_add_of_le h
    have d : lt i (u+k) :: le k i :: Γ ⊢[PRAAx] lt (monus i k) u := by ipra_le! with [t,v]
    have w : lt i (u+k) :: le k i :: Γ ⊢[PRAAx] digit u k i ≐ monus i k :=
      (select_zero _ _ _ (sg_le h)).eqTrans (select_one _ _ _ (sg_lt v))
    ipra_rw [w]
    ipra_cases (lt_or_le i (k+k)) as [l,r] with [d,h,t,v]
    · have z : lt i (k+k) :: lt i (u+k) :: le k i :: Γ ⊢[PRAAx] lt (monus i k) k := by ipra_le! with [t,l]
      unfold side
      ipra_rw [splitDiagVal_mid _ _ _ _ _ h l]
      exact .andI SpreadNeighborSplitChart.hi (.andI d ((place_left u z).andE₂.eqTrans t.eqSymm))
    · have z : le (k+k) i :: lt i (u+k) :: le k i :: Γ ⊢[PRAAx] le k (monus i k) := by ipra_le! with [t,r]
      unfold side
      ipra_rw [splitDiagVal_tail _ _ _ _ _ r,select_one _ _ _ (sg_lt v)]
      exact .andI lo (.andI d ((place_right u z).andE₁.eqTrans t.eqSymm))
  · have r : le (u+k) i :: le k i :: Γ ⊢[PRAAx] le (k+k) i := by ipra_le! with [hk,w]
    have t := eq_add_of_le (le_trans (le_add_right _ _) w)
    have d : le (u+k) i :: le k i :: Γ ⊢[PRAAx] lt (monus i u) u := by ipra_le! with [t,hi]
    have z : le (u+k) i :: le k i :: Γ ⊢[PRAAx] le k (monus i u) := by ipra_le! with [t,w]
    have q : le (u+k) i :: le k i :: Γ ⊢[PRAAx] digit u k i ≐ monus i u :=
      (select_zero _ _ _ (sg_le h)).eqTrans (select_zero _ _ _ (sg_le w))
    unfold side
    ipra_rw [q,splitDiagVal_tail _ _ _ _ _ r,select_zero _ _ _ (sg_le w)]
    exact .andI SpreadNeighborSplitChart.hi (.andI d ((place_right u z).andE₂.eqTrans t.eqSymm))

#print axioms place_left
#print axioms place_right
#print axioms place_congr
#print axioms unpack

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
