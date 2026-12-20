import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginalTruncation
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianWeightedNormVariation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaMarkedEnvelope
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalHalfNinthProductLower
import IPRADerivations.Analysis.Gamma.EulerProducts.LogGamma.Convergence.Intervals.GaussianLogGammaEulerResidualIntervalMajorant

/-! At one detector node, paying the coefficient truncation radius
and the rational square-root bracket controls every longer finite norm. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaTruncationAtNode

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq)
open GaussianEuclideanDistanceName (fraction)
open GaussianLogGammaEulerResidualIntervalMajorant (fraction_add)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalAlgebra (add_associative add_commutative add_congr)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add negative)
open RationalHalfNinthProductLower (add_negative_cancel)
open RationalNormalForm (normalize_well_formed)
open RationalSquareRootBounds (square fraction_square)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaMarkedEnvelope (lowerBody sampleData row_bracket upperAt)
open TwistThetaOriginalCoefficients (originalBody originalData)
open TwistThetaOriginalTruncation (thetaSum cutoff_distance_at_scale)
open GaussianWeightedNormVariation (weightedNorm weighted_norm_upper scalar_le_of_square_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lowerSample (f : PTm 2) (N i U V j p x z H : PTm n) : PTm n :=
  inst2 (lowerBody (originalBody f)) i (sampleData N U V (originalData U V j p x z) H)

def nodeError (T N H : PTm n) : PTm n := add (fraction (num 4*(T*T)) N) (fraction one H)

/-- At any time in `[1/T,16]`, a rational witness for the weighted
longer sum is at most the literal lower sample plus `4T²/N+1/H`. -/
theorem original_node_truncation (f : PTm 2) (N L i U V T j p x z H r : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V) (hH : Γ ⊢[PRAAx] le one H)
    (floor : Γ ⊢[PRAAx] le V (T*U)) (ceiling : Γ ⊢[PRAAx] le U (num 16*V))
    (hj : Γ ⊢[PRAAx] le j one) (coef : Γ ⊢[PRAAx] unitAmplitudes f (N+L) x)
    (witness : Γ ⊢[PRAAx] rationalLE (square r) (weightedNorm (thetaSum f (N+L) (succ i) U V j p x z) U V)) :
    Γ ⊢[PRAAx] rationalLE r (add (lowerSample f N i U V j p x z H) (nodeError T N H)) := by
  let f₀ := originalBody f
  let data := originalData U V j p x z
  let old := thetaSum f N (succ i) U V j p x z
  let new := thetaSum f (N+L) (succ i) U V j p x z
  let l := lowerSample f N i U V j p x z H
  let u := upperAt f₀ N U V i data H
  let A := U*normSq (rawGaussian old)
  let B := V*(rawDen old*rawDen old)
  let R := succ (RationalSquareRootBounds.root A B H)
  let D := B*H
  let C := num 4*(T*T)
  let e := fraction C N
  let δ := fraction one H
  have hU := Common.one_le_of_pos (DiophantineNumberTheory.Coprime.pos_of_eq_mul
    (Common.pos_of_one_le (le_trans hV floor)) (.eqRefl (T*U)))
  have hOld := raw_den_positive (Γ := Γ) old
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hV, hH, hOld] using [D, B]
  have hDN : Γ ⊢[PRAAx] le one (D*N) := by ipra_pos with [hD, hN]
  have read : Γ ⊢[PRAAx] u ≐ fraction R D := .eqRefl _
  have br := row_bracket f₀ N U V i data H hV hH
  have upperSquare : Γ ⊢[PRAAx] rationalLE (weightedNorm old U V) (square u) := by
    ipra_cases (RationalArgmin.total (weightedNorm old U V) (square u)) as [inside, above] with [br]
    · exact inside
    · exact .botE _ (br.andE₂.andE₂.andE₁.impE above)
  have upperFraction := rationalLE_congr (.eqRefl _)
    ((RationalAlgebra.multiply_congr read read).eqTrans (fraction_square R D hD)) upperSquare
  have near := cutoff_distance_at_scale f N L (succ i) U V T j p x z hN hV floor hj coef
  have cap : Γ ⊢[PRAAx] le U (num 4*num 4*V) := le_congr (.eqRefl _) (by ipra_ring) ceiling
  have capped := weighted_norm_upper new old U V (num 4) (T*T) N R D hU hV hN hD cap
    (sum_canonical _ _ _) near upperFraction
  have scalar := scalar_le_of_square_bound r (R*N+num 4*(T*T)*D) (D*N) hDN (transitive witness capped)
  have exactSum := (add_congr read (.eqRefl e)).eqTrans (fraction_add R D C N hD hN)
  have before := rationalLE_congr (.eqRefl _) exactSum.eqSymm scalar
  have pay := add_monotone l l _ _ (reflexive l) br.andE₂.andE₂.andE₂
  have cancel := (add_associative l u (negative l)).eqSymm.eqTrans
    ((add_congr (add_commutative l u) (.eqRefl _)).eqTrans
      (add_negative_cancel u l (normalize_well_formed _ _ hD)))
  have widened := add_monotone u (add l δ) e e (rationalLE_congr cancel (.eqRefl _) pay) (reflexive e)
  exact rationalLE_congr (.eqRefl _) ((add_associative l δ e).eqTrans
    (add_congr (.eqRefl l) (add_commutative δ e))) (transitive before widened)

#print axioms original_node_truncation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaTruncationAtNode
