import IPRADerivations.Combinatorics.BinomialTheorem
import IPRADerivations.Analysis.Integration.Gaussian.Fillings.GaussianFillingWeightedGrid
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingCoordinateCount
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRowFactorStable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftGridPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftGridRoom
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramProfile

/-! # The quoted bound for a weighted matrix on the signed grid

The target rank bounds all matrix coordinates. Column heights stop
at the source rank, so its row profiles still give both the factorial
product and the power in the estimate. The remaining
numerical estimates concern the conjugating scalar and the
coefficient of the translated vacuum. -/

set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq)
open GaussianEuclideanDistanceName (fraction)
open GaussianFillingAction (assignedDimensions dimensions dimensions_of_assignment coordinateCount
  coordinateCount_le rowFactor_stable)
open GaussianFillingNode (matrixBody parameters weighted_grid)
open GaussianGridMatrix (grid weights)
open GaussianMatrixEnergy (scaledBody squaredGain)
open GaussianRadialSplit (scale)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Products (fact)
open RationalLogarithmRate (under under_congr)
open SpreadMassFibers (covers)
open SpreadColumnBasis.Short (heights)
open TerminalFillingProductAction (fillingValid retainedFillingCount)
open TerminalGainArchRowReserve (finalRank)
open TerminalGainCofinalSource (data geometry)
open TerminalGramProducer (ratio)
open TerminalLiftKernel.Program (quoteNum quoteDen)
open TerminalLiftPayload (packed rates squaredGain_quote)
open TerminalRateDiagramRows (edgeDegree edgeFactor edgeProfiles edge_of_profiles)
open TerminalRateDirection (periodAt)

variable {Γ : List (Fm PTm 1)}

theorem quoted_grid (s : Inputs) (x t B I M L j J k T U P Q : PTm 1)
    (G g σ τ : PTm 2) (D F d y v b extra p xπ z e : PTm 1)
    (hJ : Γ ⊢[PRAAx] le one J) (hb : Γ ⊢[PRAAx] le one b)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M)
    (fit : Γ ⊢[PRAAx] le (M*succ (fact (pw (data s x t B zero).base two))) L)
    (hj : Γ ⊢[PRAAx] lt j (adjusted s x t B I M L).k) :
    let a := adjusted s x t B I M L
    let N := finalRank (data s x t B zero).rank j (auxiliaryRank x)
    let R := a.E*a.F
    let r := pw x (num 6)
    let count := coordinateCount F a.f
    let m := retainedFillingCount D d
    let q := grid (scale r) count k extra xπ
    let args := parameters D F d a.f y v b q.denominator r p q.mesh q.span
    let inputs := pairT (pairT z args) (pairT m m)
    let O := q.sample (scaledBody (matrixBody g σ) G) count inputs m m
    let u := packed x J R a.y e
    (Γ ⊢[PRAAx] fillingValid D d) →
    (Γ ⊢[PRAAx] dimensions F a.f (finalRank (data s x t B zero).rank (succ j) (auxiliaryRank x))) →
    (Γ ⊢[PRAAx] covers g d a.f y) →
    (Γ ⊢[PRAAx] assignedDimensions g D F d y) →
    (Γ ⊢[PRAAx] heights D d N) →
    (Γ ⊢[PRAAx] edgeProfiles s x t j g D d y) →
    (Γ ⊢[PRAAx] Permutation.invAll σ τ count v) →
    (Γ ⊢[PRAAx] le (normSq (fstT v) * U) (T * (b*b))) →
    (Γ ⊢[PRAAx] under T U R (ZT.ofNat (available (periodAt s x t I M L) r a.E a.F))) →
    (Γ ⊢[PRAAx] weights G (q.size count) z (fraction P Q)) →
    (Γ ⊢[PRAAx] under P Q R (ZT.ofNat (R*pw x (num 50)))) →
    (Γ ⊢[PRAAx] squaredGain O m m (ratio (quoteNum rates j J u) (quoteDen rates j J u))) := by
  intro a N R r count m q args inputs O u hd hf c h hn profile inv scalar base values weight
  have hx := (geometry s x t B zero srcF srcG large hB).andE₁
  have hr := pw_one_le (le_trans (Common.one_le_succ (num 3)) hx) (num 6)
  have hR := price_positive s x t B I M L srcF
  have gain := weighted_grid G k extra p xπ z P Q weight.andE₁.andE₂ hd
    (dimensions_of_assignment hf c h) hf c h base.andE₁.andE₁ base.andE₁.andE₂ hr hb inv scalar values
  let target := finalRank (data s x t B zero).rank (succ j) (auxiliaryRank x)
  let N' := finalRank (data s x t B zero).rank a.k (auxiliaryRank x)
  have grow : Γ ⊢[PRAAx] le N target :=
    add_le_add₂ (le_refl _) (mul_le_mul_right _ (le_succ_self j))
  have step : Γ ⊢[PRAAx] le target N' :=
    add_le_add₂ (le_refl _) (mul_le_mul_right _ hj)
  have count_le : Γ ⊢[PRAAx] le count (a.f*N'*N') :=
    le_trans (coordinateCount_le hf) (Common.mul_le_mul (mul_le_mul_left _ step) step)
  have room := TerminalLiftGridRoom.cofinal s x t B I M L count srcF large count_le
  have cost := grid_price s x t B I M L j count k T U P Q srcF srcG six large hB hM fit hj
    base weight room
  have eq := edge_of_profiles s x t j large srcF.andE₁ six hn c profile
  have rows := (rowFactor_stable g a.f y hn grow).eqTrans eq.andE₁
  refine squaredGain_quote j a.y e hJ hR gain (under_congr hR ?_ ?_ (.eqRefl _) (by ipra_ring) cost)
  · exact congrMul (congrMul (.eqRefl _)
      (congrMul rows.eqSymm (congrPw (.eqRefl _) eq.andE₂.eqSymm))) (.eqRefl _)
  · exact congrMul (congrMul (.eqRefl _) (congrPw (.eqRefl _) eq.andE₂.eqSymm)) (.eqRefl _)

#print axioms quoted_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
