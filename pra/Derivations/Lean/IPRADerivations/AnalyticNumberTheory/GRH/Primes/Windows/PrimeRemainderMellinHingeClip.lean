import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinPrimeRows
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinHingeFold
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums

/-! Exact clipping of a switched prime column to its active interval
on the same original finite dyadic grid. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinHingeClip

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (sum sum_index_congr sum_canonical)
open GaussianRationalHorner (positive_product qzero)
open GaussianRationalMatrixFiniteSums (sum_zero_of_terms)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qzero_add)
open PrimeRemainderMellinHinge (hingePanel)
open PrimeRemainderMellinHingeFold (hingeFold hingeBody hinge_body_at)
open PrimeRemainderMellinPrimeRows (zero_radius)
open PrimeRemainderMellinPowerSum (data subst_data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem hinge_panel_zero (p z B m a b : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (cut : Γ ⊢[PRAAx] le a (b*m)) :
    Γ ⊢[PRAAx] hingePanel p z B m a b ≐ qzero :=
  (qmul_congr ((radius_congr cut (.eqRefl _)).eqTrans
    (zero_radius _ (positive_product _ _ (positive_product _ _ ha hm) hb))) (.eqRefl _)).eqTrans (qmul_zero_left _)

theorem hinge_fold_before_activation (p z B m a b N : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (cut : Γ ⊢[PRAAx] le (a+N) (b*m)) :
    Γ ⊢[PRAAx] hingeFold p z B m a b N ≐ qzero := by
  apply sum_zero_of_terms
  refine .allI (.impI ?_)
  let i : PTm (n+1) := var 0
  let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
  let A := Syn.shift a
  let D := Syn.shift b
  let M := Syn.shift m
  have hi : Δ ⊢[PRAAx] le (A+i) (A+Syn.shift N) := add_le_add_left A (le_of_lt Prf.hyp0)
  have shiftedCut : Δ ⊢[PRAAx] le (A+Syn.shift N) (D*M) := by
    simpa only [Δ,A,D,M,Fm.shift,Syn.shift,subst_le,PTm.subst_add,PTm.subst_mul] using cut.shift.wk
  have hA : Δ ⊢[PRAAx] le one (A+i) := le_trans (Order.shift_one_le ha).wk (le_add_right _ _)
  simpa only [Δ,i,A,D,M,Syn.shift,subst_data,subst_pairT] using
    (hinge_body_at (Γ := Δ) (Syn.shift p) (Syn.shift z) (Syn.shift B) M A D i).eqTrans
      (hinge_panel_zero _ _ _ _ _ _ (Order.shift_one_le hm).wk hA (Order.shift_one_le hb).wk
        (le_trans hi shiftedCut))

private theorem hinge_time_congr (p z B m b : PTm n) {a c : PTm n} (h : Γ ⊢[PRAAx] a ≐ c) :
    Γ ⊢[PRAAx] hingePanel p z B m a b ≐ hingePanel p z B m c b := by
  ipra_congr (hingePanel (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6) with
    [.eqRefl p,.eqRefl z,.eqRefl B,.eqRefl m,h,.eqRefl b] using [hingePanel,GaussianEulerPowerIncrement.point]

private theorem suffix_read (p z B m a b L N : PTm n) :
    Γ ⊢[PRAAx] sum (offB hingeBody) N (pairT L (pairT m (data p z B a b))) ≐
      hingeFold p z B m (a+L) b N := by
  apply GaussianRationalFiniteSum.sum_congr_bounded
  refine .allI (.impI ?_)
  let i : PTm (n+1) := var 0
  let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
  let P := Syn.shift p
  let Z := Syn.shift z
  let C := Syn.shift B
  let M := Syn.shift m
  let A := Syn.shift a
  let D := Syn.shift b
  let T := Syn.shift L
  let X := pairT M (data P Z C A D)
  have move : Δ ⊢[PRAAx] A+(T+i) ≐ A+T+i := by ipra_ring
  have read := (offset_at (Γ := Δ) hingeBody T i X).eqTrans
    ((hinge_body_at P Z C M A D (T+i)).eqTrans
      ((hinge_time_congr P Z C M D move).eqTrans (hinge_body_at P Z C M (A+T) D i).eqSymm))
  simpa only [Δ,i,P,Z,C,M,A,D,T,X,Syn.shift,subst_pairT,subst_data,PTm.subst_add] using read

/-- If a starting point is before the prime activates, discard the
zero prefix and use exactly the remaining number of panels. -/
theorem hinge_fold_at_activation (p z B m a b N : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (cut : Γ ⊢[PRAAx] le a (b*m))
    (hL : Γ ⊢[PRAAx] le (monus (b*m) a) N) :
    Γ ⊢[PRAAx] hingeFold p z B m a b N ≐ hingeFold p z B m (b*m) b (monus N (monus (b*m) a)) := by
  let L := monus (b*m) a
  let K := monus N L
  let X := pairT m (data p z B a b)
  have start : Γ ⊢[PRAAx] b*m ≐ a+L := eq_add_of_le cut
  have before : Γ ⊢[PRAAx] le (a+L) (b*m) := le_congr start (.eqRefl _) (le_refl _)
  have head := hinge_fold_before_activation p z B m a b L hm ha hb before
  have whole := (sum_index_congr hingeBody (eq_add_of_le hL) (.eqRefl X)).eqTrans
    (GaussianRationalMatrixFiniteSums.sum_split hingeBody L K X)
  have reduced := whole.eqTrans
    ((qadd_congr head (suffix_read p z B m a b L K)).eqTrans (qzero_add _ (sum_canonical _ _ _)))
  have align : Γ ⊢[PRAAx] hingeFold p z B m (a+L) b K ≐ hingeFold p z B m (b*m) b K := by
    ipra_congr (hingeFold (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7) with
      [.eqRefl p,.eqRefl z,.eqRefl B,.eqRefl m,start.eqSymm,.eqRefl b,.eqRefl K] using [hingeFold]
  exact reduced.eqTrans align

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinHingeClip
