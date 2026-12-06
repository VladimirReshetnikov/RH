import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowNearOneHarmonicPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowNearOneRowBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.RetainedNonprincipalRawFiniteCap

/-! A logarithmic bound for the literal generated-character raw head. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneRawHead

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelPrimePrefix (prefixData source_row subst_prefixData)
open CorrectedCharacterWeightedTail (body)
open GaussianCoefficientNameBounds (bounded_radius_mono unit subst_unit unit_positive)
open GaussianDominantPairAlgebra (subst_radiusPoint)
open GaussianRationalHorner (subst_ofGaussian subst_qadd positive_product)
open GaussianRationalMetric (bounded subst_bounded subst_qsub)
open GaussianRationalNaturalScale (subst_naturalPoint)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GeneratedExponentTables (count subst_count)
open LocalEulerScheduledUnit (sample_unit_reserve)
open PrimeWindowNearOneHarmonicPrefix (rowBounds prefix_bound)
open PrimeWindowNearOneRowBound (raw_weight_bound)
open RawCharacterNamedRationalPower (weightCoordinate)
open RawCharacterPrunedSampling (shortPrefix)
open RawCharacterRealWeightAgreement (rawClock)
open RawCharacterWeightedPhaseAgreement (coordinate displacement ordinate rowCost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_displacement {m : ℕ} (σ : Fin n → PTm m) (A a b u v D : PTm n) :
    Syn.subst σ (displacement A a b u v D) =
      displacement (Syn.subst σ A) (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ u) (Syn.subst σ v) (Syn.subst σ D) := by
  simp only [displacement,coordinate,ordinate,weightCoordinate,subst_qsub,subst_qadd,subst_ofGaussian,
    ComplexPhase.subst_numerator,subst_radiusPoint,subst_naturalPoint]

/-- One finite precision requirement for the literal row comparison
throughout the head. -/
def rowsPaid (N p a b u v D : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (rowCost (succ (var 0)) (Syn.shift a) (Syn.shift b) (Syn.shift u) (Syn.shift v) (Syn.shift D)*succ (var 0))
      (unit (Syn.shift p)))

/-- The finite prefix of the actual generated-character raw evaluator
is bounded by (7(1+L)) when its cutoff is at most (2^L) and the
physical query is within (1/L) of one. -/
theorem head_bound (N q o c K p a b u v D L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hc : Γ ⊢[PRAAx] le (num 552) c)
    (hL : Γ ⊢[PRAAx] le one L) (hN : Γ ⊢[PRAAx] le N (unit L))
    (hz : Γ ⊢[PRAAx] bounded (displacement one a b u v D) one L)
    (hb : Γ ⊢[PRAAx] le one b) (hK : Γ ⊢[PRAAx] le (rawClock p b) K)
    (pay : Γ ⊢[PRAAx] rowsPaid N p a b u v D) :
    Γ ⊢[PRAAx] bounded (shortPrefix N q o c K p a b u v D) (num 7*(one+L)) one := by
  let G := prefixData q o c K p a b u v D
  have rows : Γ ⊢[PRAAx] rowBounds body N G (num 7) := by
    unfold rowBounds
    ipra_enter [hi] with [hq,ho,hc,hL,hN,hz,hb,hK] using
      [G,subst_prefixData,subst_count,subst_unit,subst_displacement,subst_bounded,
        rawClock,RawCharacterRealWeightAgreement.comparisonBit,GaussianFastValueCut.subst_exponent,
        PTm.subst_mul,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]
    let j : PTm (n+1) := var 0
    let Δ := lt j (Syn.shift N)::Γ.map Fm.shift
    let R := succ j
    have hR : Δ ⊢[PRAAx] le one R := Common.one_le_succ j
    have paid : Δ ⊢[PRAAx] le (rowCost R (Syn.shift a) (Syn.shift b) (Syn.shift u) (Syn.shift v) (Syn.shift D)*R)
        (unit (Syn.shift p)) := pay.allOpen.wk.impE hi
    have hq' := Common.pos_of_one_le hq
    have value := sample_unit_reserve (Syn.shift q) (Syn.shift o) (Syn.shift c) R hq' ho hc
    have weight := raw_weight_bound (Syn.shift p) (Syn.shift K) R (Syn.shift a) (Syn.shift b)
      (Syn.shift u) (Syn.shift v) (Syn.shift D) (Syn.shift L) hR hL (le_trans hi hN) hz hb hK paid
    have sixtyFour : Δ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
    have point := bounded_product _ _ _ _ _ _ sixtyFour hR value weight
    have hDen := positive_product (num 64) R sixtyFour hR
    have fit : Δ ⊢[PRAAx] le ((num 65*num 6)*R) (num 7*(num 64*R)) :=
      le_of_eq_add (d := num 58*R) (by ipra_ring)
    have cap := bounded_radius_mono _ _ _ _ _ hDen hR fit point
    exact bound_congr (source_row (Syn.shift q) (Syn.shift o) (Syn.shift c) (Syn.shift K) (Syn.shift p)
      (Syn.shift a) (Syn.shift b) (Syn.shift u) (Syn.shift v) (Syn.shift D) j hq').eqSymm (.eqRefl _) (.eqRefl _) cap
  exact prefix_bound body N G (num 7) L rows hN

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneRawHead
