import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimPrefix

/-! Pack the two CM matrices at scale q, independently of the source
prime, whenever the source has rank zero. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianMatrixTransport (clearMap subst_clearMap)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (subst_rightMap)
open GaussianRationalHorner (subst_qmul subst_qadd)
open GaussianRationalMetric (subst_qsub)
open GaussianRationalNaturalScale (subst_naturalPoint)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same chain flip subst_same)
open SpreadCodedMatrixAlgebra
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (subst_diagSplit subst_splitDiagVal)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}
variable {C P F G W E Z M t m d r : PTm n}
open LeanProofs.IPRA.Foundations.GapDecision (subst_zabs)
open SourceCoefficientReductionSignedScalar (subst_signed)
open RationalSupMetric (subst_numeratorOf)
open Ternary (subst_numOf)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone)
open GaussianRationalFiberVandermonde (subst_delta)

open SpreadCodedTraceFamily (codedRealify unrealify0 unrealify1 unrealify1_integer)

open SpreadCodedTraceFamily (subst_unrealify0 subst_unrealify1 unrealify0_integer codedRealify_congr)
open Denominator (imag base_clear)

def smallWord (s e p q k X : PTm n) :=
  let W := halfRank s e
  let U := clearMap (between s e p zero q k X) q (width s e)
  packPair q W (unrealify0 U W) (unrealify1 U W)

ipra_subst smallWord [subst_packPair,subst_halfRank,subst_unrealify0,subst_unrealify1,subst_clearMap,
  subst_between,subst_width]

def pairOf (q W w : PTm n) := codedRealify (readA q W w) (readB q W w) W
ipra_subst pairOf [SpreadCodedTraceFamily.subst_codedRealify,subst_readA,subst_readB]

theorem small_word_lt (s e p q k X : PTm n) :
    Γ ⊢[PRAAx] lt (smallWord s e p q k X) (volume q (halfRank s e)) :=
  pack_pair_lt _ _ _ _

theorem small_decode (s e p : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (h : Γ ⊢[PRAAx] maps s e p zero q k X) :
    let W := halfRank s e
    let N := width s e
    let w := smallWord s e p q k X
    Γ ⊢[PRAAx] same (clearMap (between s e p zero q k X) q N) (pairOf q W w) N N ⋏
      same (readB q W w) (imag s e p zero q k X q) W W ⋏
      similitude s e q (readA q W w) (readB q W w) := by
  have a := between_first s e p zero hq hk h.andE₂.andE₁
  have b := between_second s e p zero hq hk h.andE₂.andE₂
  have g := cleared_real s e q (rightMap_canonical _ _ _ _ _) a b
  have d := base_clear s e p hq hk h
  have t := unpack_pair s e hq (unrealify0_integer d) (unrealify1_integer d)
    (trace_similitude s e q _ _ g a)
  have r := chain g (flip (codedRealify_congr t.andE₁ t.andE₂))
  exact .andI r (.andI t.andE₂ (trace_similitude s e q _ _ r a))

#print axioms small_word_lt
#print axioms small_decode

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
