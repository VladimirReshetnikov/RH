import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaEvenGaussianOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPrimePrefixRadius
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianAbelLinearBound

/-! The ordinary character and even Gaussian row supply the literal
inputs of the finite linear Abel theorem. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryAbelRows

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianAbelBounds (prefixRadius)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianPositiveRealArithmetic (positive positive_congr)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianInverseBinomialRows (leftBody rightBody inst2_leftBody inst2_rightBody left_sum right_sum)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (canonical canonical_congr qmul_canonical)
open GaussianRationalMetric (qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianAbelLinearBound (sortedDrops)
open TwistThetaEvenGaussianMass (evenBody evenData evenValue even_at subst_evenData)
open TwistThetaEvenGaussianOrder (even_representation even_drop_positive)
open TwistThetaPrimePrefixRadius (characterBody character_at radius prime_prefixes)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev cBody : PTm 2 := leftBody characterBody
abbrev fBody : PTm 2 := rightBody evenBody
def data (P U V p z : PTm n) : PTm n := pairT P (evenData U V p z)

ipra_subst data [subst_evenData]

theorem c_at (P U V p z i : PTm n) :
    Γ ⊢[PRAAx] inst2 cBody i (data P U V p z) ≐ TwistThetaCandidateReadback.primeCharacter P (succ i) := by
  rw [inst2_leftBody]
  exact (congrInst2 characterBody (.eqRefl i) (fst_pair P (evenData U V p z))).eqTrans
    (by rw [character_at]; exact .eqRefl _)

theorem f_at (P U V p z i : PTm n) :
    Γ ⊢[PRAAx] inst2 fBody i (data P U V p z) ≐ evenValue (succ i*U) V p z := by
  rw [inst2_rightBody]
  exact (congrInst2 evenBody (.eqRefl i) (snd_pair P (evenData U V p z))).eqTrans (even_at i U V p z)

theorem c_sum (N P U V p z : PTm n) :
    Γ ⊢[PRAAx] sum cBody N (data P U V p z) ≐ sum characterBody N P :=
  (left_sum characterBody N (data P U V p z)).eqTrans
    (GaussianRationalFiniteSum.sum_index_congr characterBody (.eqRefl N) (fst_pair P (evenData U V p z)))

theorem f_sum (N P U V p z : PTm n) :
    Γ ⊢[PRAAx] sum fBody N (data P U V p z) ≐ sum evenBody N (evenData U V p z) :=
  (right_sum evenBody N (data P U V p z)).eqTrans
    (GaussianRationalFiniteSum.sum_index_congr evenBody (.eqRefl N) (snd_pair P (evenData U V p z)))

/-- The original character prefix radius is valid for the packed
Gaussian Abel inputs. -/
theorem c_prefixes (N P U V p z : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime P) (odd : Γ ⊢[PRAAx] par P ≐ one) :
    Γ ⊢[PRAAx] prefixRadius cBody N (data P U V p z) (radius P) one := by
  have prepared := prime_prefixes N P hp odd
  unfold prefixRadius
  ipra_enter [hi] with [prepared]
    using [subst_data, TwistThetaPrimePrefixRadius.radius, TwistCharacterPowerBound.dyadicExponent, isqrt,
      GaussianAbelBounds.subst_prefixRadius, subst_ap2]
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  have cap := GaussianAbelBounds.prefix_at characterBody (sh N) (sh P) (radius (sh P)) one i prepared hi
  exact bound_congr (c_sum (succ i) (sh P) (sh U) (sh V) (sh p) (sh z)).eqSymm (.eqRefl _) (.eqRefl _) cap

theorem f_canonical (N P U V p z : PTm n) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ canonical (inst2 fBody (var 0) (Syn.shift (data P U V p z)))) := by
  ipra_enter [_hi] using [subst_data]
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh N) :: Γ.map Fm.shift
  have actual : Δ ⊢[PRAAx] canonical (inst2 fBody i (data (sh P) (sh U) (sh V) (sh p) (sh z))) :=
    canonical_congr (f_at (sh P) (sh U) (sh V) (sh p) (sh z) i) (qmul_canonical _ _)
  simpa only [inst2_rightBody, Δ, sh, Syn.shift, i] using actual

theorem f_sorted (N P U V p z : PTm n) (hV : Γ ⊢[PRAAx] le one V) (late : Γ ⊢[PRAAx] le N (unit p)) :
    Γ ⊢[PRAAx] sortedDrops fBody N (data P U V p z) := by
  unfold sortedDrops
  ipra_enter [hi] with [hV, late] using [subst_data, subst_unit]
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh N) :: Γ.map Fm.shift
  let b := (succ (succ i))*sh U
  have e := f_at (Γ := Δ) (sh P) (sh U) (sh V) (sh p) (sh z) i
  have next := f_at (Γ := Δ) (sh P) (sh U) (sh V) (sh p) (sh z) (succ i)
  have repr := even_representation b (sh V) (sh p) (sh z) hV
  have front : _ ⊢[PRAAx] positive (evenValue b (sh V) (sh p) (sh z)) :=
    positive_congr repr.andE₂.eqSymm (actual_positive_fraction _ _ repr.andE₁)
  have drop := even_drop_positive (succ i) (sh U) (sh V) (sh p) (sh z) hV (le_trans hi late)
  let y := data (sh P) (sh U) (sh V) (sh p) (sh z)
  have actual : Δ ⊢[PRAAx] positive (inst2 fBody (succ i) y) ⋏
      (canonical (inst2 fBody (succ i) y) ⋏ positive (qsub (inst2 fBody i y) (inst2 fBody (succ i) y))) :=
    .andI (positive_congr next.eqSymm front)
      (.andI (canonical_congr next (qmul_canonical _ _)) (positive_congr (qsub_congr e next).eqSymm drop))
  simpa only [inst2_rightBody, Δ, sh, Syn.shift, i, y] using actual

#print axioms c_prefixes
#print axioms f_sorted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryAbelRows
