import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGauge
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSchurMixture

/-! # The minor estimate for signed quadrature at the ordinary query

The coordinate bound uses the same supply estimate as the open-cell
comparison, with zero additional exponent. The two families of slices
retain their separate bounds and their separate index factors. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur (sliceBounds)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrincipalLevelModulus (progressionModulus)
open SpreadBesselScale (sourceRank)
open SpreadLinkPrincipal (first second)
open SpreadLinkRatio (scale)
open PairedDiscriminants (PairRow Cut)
open RationalIndependentColumns (isometries selectedRank)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixAverages (weighted)
open RationalMetricTraceInequalities (orthProjector)
open RationalSymmetricFactorization (symmetric positivePivots)

theorem minor_mixture_of_supply (r : Request) (t : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (row : PairRow 1) (cut : Cut 1) (samples : SchurSum.Samples)
    (F A B W S U V : PTm 2)
    (T d C m H L Q Z n w y h l u z D R E K I J c g : PTm 1) :
    let s := r.movingInputs
    let x := cutoffCoordinate
    let j := movingOrder t
    let f := fullCount s.leftModulus x
    let b := cofinalBase s x j
    let M := progressionModulus s.leftModulus s.twist x
    let width := windowWidth s x j
    let q := first s.twist M b width
    let p := second s.twist M b width
    let k := sourceRank x
    let N := fieldPrime s j
    let a := {row with M := q*p, N := N, k := k, f := f}
    let v := pw (pw b (k*f)) (num 4)
    [r.supplyGuard t] ⊢[PRAAx] le C (pw (k+x*b) (k*f)) ⟶
      symmetric H m ⟶ positivePivots H m ⟶ orthProjector H L m ⟶ orthProjector H Q m ⟶
      le one D ⟶ le one E ⟶ isometries F H n m y ⟶ samples.rows A B W S n w h l u z D R E K ⟶
      matEq (matMul (matMul L (weighted samples.code F n w y m) m m m) Q m m m) Z m m ⟶
      le one (T*d) ⟶ le one cut.minor ⟶ le one cut.rank ⟶ le cut.term (pw N f*cut.minor) ⟶
      cut.index ≐ I*J ⟶
      le (ap2 (sumF U) h c*ap2 (sumF V) l g*(R*selectedRank H Q m m)) (pw b (num 3*(k*f))*D) ⟶
      sliceBounds A U n h u c (q*p) b cut.rank k f cut.minor C I ⟶
      sliceBounds B V n l z g (q*p) b cut.rank k f cut.minor C J ⟶
      a.localSize cut H Z m (T*d) v (pw b (k*f)) (pw N (k*f)*(T*d*C)) := by
  intro s x j f b M width q p k N a v
  have par := gauge_parameters_of_supply r t hN
  have hb := le_trans Common.one_le_two par.andE₁
  have hn := le_trans Common.one_le_two
    (clocks_of_supply r t hN).andE₁.andE₁.andE₂.andE₂.andE₂.andE₂.andE₁
  have even := SpreadPairCofinal.even_rank
    (le_trans (by ipra_le!) (SpreadPairCofinal.floor_square s x j (r.supply_large t)))
  have hv : [r.supplyGuard t] ⊢[PRAAx] le one v := pw_one_le (pw_one_le hb _) _
  have low : [r.supplyGuard t] ⊢[PRAAx] le v (pw b (num 4*(k*f))) := by
    unfold v
    ipra_pow_le
  have price := coordinate_price_of_supply r t C zero
  have relaxed : [r.supplyGuard t] ⊢[PRAAx] le C (scale k f C * pw b zero) := by
    unfold scale
    ipra_rw [pw_zero,Common.mul_one_right]
    exact le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left _ (pw_one_le (Common.one_le_of_pos (fact_pos _)) _))
  ipra_enter [coord,sh,ph,left,right,pos,he,iso,rows,eq,hp,hx,hj,small,index,budget,direct,inverse]
    with [par,hn,even,hv,low,price,relaxed]
  have dim := le_trans relaxed ((price.impE coord).impE (by ipra_le!))
  exact a.minor_mixture cut samples sh ph left right pos he iso rows eq hp hn hx hv par hj
    even small index dim low budget direct inverse

#print axioms minor_mixture_of_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
