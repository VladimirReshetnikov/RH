import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianAbelBounds
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCoefficientPhaseTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativePrefixRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryAbelRows

/-! Cancellation for the stored inducing-character coefficients. The
shrinkage of each sample costs at most one dyadic unit, so the whole
prefix costs at most one when the detector covers its length. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedAbelRows

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianAbelBounds (prefixRadius)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianInverseBinomialRows (leftBody left_sum inst2_leftBody)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono norm_from_distance_same)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GaussianRationalSyntheticDivision (qmul_congr)
open GeneratedExponentTables (count subst_count)
open QSumTactics (qsum_distance_bounded)
open RetainedCharacterDyadicRadius (phaseClock)
open RetainedPrimitivePacket (conductor primitiveOrdinal selected_induces induces)
open TwistThetaCandidateReadback (primeThetaBody prime_body_at primeCharacter)
open TwistThetaCharacterAmplitudes (characterBody character_distance character_at)
open TwistThetaCoefficientPhaseTransfer (subst_phaseClock subst_data)
open TwistThetaEvenGaussianMass (evenData)
open TwistThetaNativePrefixRadius (cap subst_cap prefix_bound)
open TwistThetaNativeProgression (body body_at)
open TwistThetaOriginalTruncation (character_unit)
open TwistThetaRetainedPrimitiveData (data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev coefficient : PTm 2 := primeThetaBody characterBody
abbrev cBody : PTm 2 := leftBody coefficient

theorem c_at (d x U V p z i : PTm n) :
    Γ ⊢[PRAAx] inst2 cBody i (TwistThetaOrdinaryAbelRows.data (pairT d x) U V p z) ≐
      qmul (primeCharacter d (succ i)) (inst2 characterBody i x) := by
  rw [inst2_leftBody]
  exact (congrInst2 coefficient (.eqRefl i) (fst_pair (pairT d x) (evenData U V p z))).eqTrans
    ((prime_body_at characterBody d x i).eqTrans (qmul_commutative _ _))

theorem stored_prefix (Q o d s N : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (cop : Γ ⊢[PRAAx] gcd (conductor Q o) d ≐ one) (paid : Γ ⊢[PRAAx] le N (unit s)) :
    Γ ⊢[PRAAx] bounded (sum coefficient N (pairT d (data Q o s))) (one+cap (conductor Q o) d) one := by
  let q := conductor Q o
  let b := primitiveOrdinal Q o
  let c := phaseClock (succ s)
  have selected := selected_induces Q o (Common.pos_of_one_le hQ) ho
  unfold induces at selected
  ipra_rcases selected as ⟨hq, _, index, _⟩
  have late : Γ ⊢[PRAAx] le (phaseClock zero) c := by
    unfold c phaseClock CharacterRootPhaseCutoffs.phasePrecisionFloor
    ipra_le!
  have raw := prefix_bound q b d c N hq index hd odd cop late
  have near : Γ ⊢[PRAAx] distanceBounded (sum coefficient N (pairT d (data Q o s)))
      (sum body N (TwistThetaNativeProgression.data q b d c)) (N*one) (unit s) := by
    apply qsum_distance_bounded _ _ _ _ _ _ _ (unit_positive s)
    ipra_enter [_hi] with [hq, index] using [q, b, c, subst_data, subst_phaseClock,
      TwistThetaNativeProgression.subst_data, subst_count, subst_unit]
    ipra_scope i sh Δ shifting [Q, o, d, s]
    let m := conductor Q' o'
    let a := primitiveOrdinal Q' o'
    let l := phaseClock (succ s')
    have read := (prime_body_at (Γ := Δ) characterBody d' (data Q' o' s') i).eqTrans
      ((qmul_commutative _ _).eqTrans (qmul_congr (.eqRefl _) (character_at m a l s' i)))
    exact distance_congr read.eqSymm (body_at m a d' l i).eqSymm (.eqRefl _) (.eqRefl _)
      (multiply_distance_bound _ _ _ _ _ (unit_positive s') (character_unit d' (succ i))
        (character_distance m a l s' (succ i) (Common.pos_of_one_le hq) index (le_refl _)))
  have cost : Γ ⊢[PRAAx] le (N*one*one) (one*unit s) := by ipra_le! with [paid]
  exact norm_from_distance_same (le_refl one)
    (distance_radius_mono _ _ _ _ _ _ (unit_positive s) (le_refl _) cost near) raw

theorem c_prefixes (Q o d s N U V p z : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (cop : Γ ⊢[PRAAx] gcd (conductor Q o) d ≐ one) (paid : Γ ⊢[PRAAx] le N (unit s)) :
    Γ ⊢[PRAAx] prefixRadius cBody N (TwistThetaOrdinaryAbelRows.data (pairT d (data Q o s)) U V p z)
      (one+cap (conductor Q o) d) one := by
  unfold prefixRadius
  ipra_enter [hi] with [hQ, ho, hd, odd, paid] using [subst_unit, subst_cap, subst_count,
    TwistThetaOrdinaryAbelRows.subst_data, subst_data, AnalyticNumberTheory.Fermat.subst_prime, par]
  ipra_scope i sh Δ shifting [Q, o, d, s, U, V, p, z]
  have shifted : Δ ⊢[PRAAx] gcd (conductor Q' o') d' ≐ one := by
    simpa only [Q', o', d', sh, Fm.shift, Syn.shift, Fm.subst_eq, AnalyticNumberTheory.SievePairSum.subst_gcd',
      RetainedPrimitivePacket.subst_conductor, one, PTm.subst_succ, PTm.subst_zero] using
      (cop.shift.wk : Δ ⊢[PRAAx] Fm.shift (gcd (conductor Q o) d ≐ one))
  let x := pairT d' (data Q' o' s')
  let y := TwistThetaOrdinaryAbelRows.data x U' V' p' z'
  have read := (left_sum (Γ := Δ) coefficient (succ i) y).eqTrans
    (sum_index_congr coefficient (.eqRefl _) (fst_pair x (evenData U' V' p' z')))
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
    (stored_prefix Q' o' d' s' (succ i) hQ ho hd odd shifted (le_trans hi paid))

#print axioms stored_prefix
#print axioms c_prefixes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedAbelRows
