import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexOrbitRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisSimultaneous

/-! # Short columns at the chosen prime level

Use only the shape of the occupied cell and the numerical guards.
Neither the target action nor a lift of a source vector is used here. -/

set_option autoImplicit false
set_option maxHeartbeats 2550000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open GaussianRationalSyntheticBounds (natCode)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open RationalCyclicAction (fraction_loss joint bound)
open RationalFullRankSolver (fullColumns)
open RationalIndependentColumns (columnCap)
open SpreadColumnBasis (sourceConditions shortBasis shortRank short_basis short_simultaneous
  simultaneous scalarMoves sumMetric sourceBound)
open SpreadRamifiedOrbit (numerical_bounds)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (base)
open TerminalRateSelected (limit)

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D : PTm 1)

def sourcePlaces := (data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)).placeCount

def sourcePivots :=
  let a := w.src
  shortBasis a.shape a.rows a.cell a.size (w.sourcePlaces S t D)
    (interior S cutoffCoordinate t D) a.classes w.maps.width

def sourceRank :=
  let a := w.src
  shortRank a.shape a.rows a.cell a.size (w.sourcePlaces S t D)
    (interior S cutoffCoordinate t D) a.classes w.maps.width

theorem conditions_of_shape
    (hf : Γ ⊢[PRAAx] le one (w.sourcePlaces S t D))
    (shape : Γ ⊢[PRAAx] w.sourceShape S t D) :
    let a := w.src
    Γ ⊢[PRAAx] sourceConditions a.shape a.rows a.cell a.size (w.sourcePlaces S t D)
      a.height a.box (interior S cutoffCoordinate t D) a.classes w.maps.width := by
  dsimp only [sourceShape] at shape
  ipra_rcases shape as ⟨cell,occupied,hk,hh,dim,rows,boxes⟩
  exact .andI cell (.andI occupied (.andI hk (.andI hf (.andI hh (.andI rows (.andI boxes dim))))))

theorem source_basis
    (left : S.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (limit S cutoffCoordinate))
    (hM : Γ ⊢[PRAAx] le one w.M) (width : Γ ⊢[PRAAx] le one w.maps.width)
    (shape : Γ ⊢[PRAAx] w.sourceShape S t D) :
    let a := w.src
    let b := base S cutoffCoordinate t
    let f := w.sourcePlaces S t D
    let z := interior S cutoffCoordinate t D
    let s := w.maps.width
    let V := w.sourcePivots S t D
    let r := w.sourceRank S t D
    let G := sumMetric a.shape a.rows a.cell (pw (succ z) f * a.classes)
    Γ ⊢[PRAAx] le one r ⋏ le s (two*r) ⋏ le (pw b (num 8)*s) (pw b (num 8)*r+s) ⋏
      fullColumns V s r ⋏ joint (scalarMoves a.shape a.rows a.cell z f a.classes) s (succ z) f V r ⋏
      columnCap G V s r (bound (natCode (sourceBound a.size f a.height a.box)) f) ⋏
      simultaneous a.shape a.rows a.cell a.size f z a.classes s V r := by
  intro a b f z s V r G
  have orig : Γ ⊢[PRAAx] dvd (num 18480) S.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have sel := selected_parameters S cutoffCoordinate t w.M D s sources.andE₁ sources.andE₂
    large orig div hM bounds
  ipra_rcases sel as ⟨_,period,hf,fit,_⟩
  have cond := w.conditions_of_shape S t D hf shape
  have basis := short_basis cond
  ipra_rcases basis as ⟨ind,sub,cap,trace⟩
  have hi := Common.one_le_succ (Γ := Γ) z
  have big := (numerical_bounds S cutoffCoordinate t sources.andE₁ sources.andE₂ places).andE₁
  have wide : Γ ⊢[PRAAx] le (pw b (num 8)*f) (succ z) :=
    le_trans (le_congr (.eqRefl _) (pw_succ b (num 8)).eqSymm (mul_le_mul_left _ fit)) period
  have hb : Γ ⊢[PRAAx] le two (pw b (num 8)) :=
    le_trans (le_trans (by ipra_le!) big) (le_base_pw (Common.one_le_succ (num 7)))
  have loss := fraction_loss hi wide trace
  have half := fraction_loss hi (le_trans (mul_le_mul_right f hb) wide) trace
  change Γ ⊢[PRAAx] le (two*s) (two*r+s) at half
  have fit' : Γ ⊢[PRAAx] le s (two*r) := by ipra_le sl half
  have pos := OrderTactics.one_le_of_mul_right (le_trans width fit')
  exact .andI pos (.andI fit' (.andI loss (.andI ind (.andI sub (.andI cap (short_simultaneous cond))))))

#print axioms conditions_of_shape
#print axioms source_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
