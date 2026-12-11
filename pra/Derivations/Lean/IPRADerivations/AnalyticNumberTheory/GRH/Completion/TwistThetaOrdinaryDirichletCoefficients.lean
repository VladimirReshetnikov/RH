import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeDirichletUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeSignedPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightReciprocalPowerBound

/-! The ordinary Legendre twist uses exact principal and Möbius bodies.
The only multiplication error comes from the sampled reciprocal power. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryDirichletCoefficients

open_ipra
open LeanProofs.IPRA (shiftBody)
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianRationalReciprocal (qone)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right qmul_associative)
open TwistThetaCandidateReadback (primeCharacter subst_primeCharacter)
open TwistThetaNativeCharacterProduct (prime_character_mul)
open TwistThetaNativeDirichletUnit (coefficient_at_zero native_prime_at_one)
open TwistThetaNativeSignedPrefix (pred_reader)
open TwistThetaOrdinaryAmplitudes (plainBody mobiusBody mobiusValue plain_at mobius_at)
open TwistThetaOriginalTruncation (character_unit)
open TwistThetaRightDilatedCommonClock (coefficient)
open TwistThetaRightDirichletPrefix (prefixBody prefixData term term_at dirichletPrefix subst_coefficient subst_prefixData)
open TwistThetaRightReciprocalProduct (reciprocal_power_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def value (d a r w B : PTm n) : PTm n :=
  qmul (primeCharacter d a) (coefficient (pred a) r w B)

ipra_subst value [subst_primeCharacter, subst_coefficient]

def positiveBody : PTm 2 := inst2 (prefixBody plainBody) (pred (var 0)) (var 1)
def signedBody : PTm 2 := inst2 (prefixBody mobiusBody) (pred (var 0)) (var 1)

abbrev data (d r w B : PTm n) : PTm n := prefixData d zero r w B

theorem positive_at (d a r w B : PTm n) (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) :
    Γ ⊢[PRAAx] inst2 positiveBody a (data d r w B) ≐ value d a r w B := by
  let x := data d r w B
  let chi := primeCharacter d (succ (pred a))
  have read := (congrInst2 positiveBody ha (.eqRefl x)).eqTrans
    ((pred_reader (prefixBody plainBody) (pred a) x).eqTrans (term_at plainBody (pred a) d zero r w B))
  unfold term at read
  rw [plain_at] at read
  have index : Γ ⊢[PRAAx] chi ≐ primeCharacter d a := by
    ipra_congr (primeCharacter (var 0) (var 1)) with [Prf.eqRefl d, ha.eqSymm] using [subst_primeCharacter]
  exact read.eqTrans (qmul_congr ((qmul_one_right chi (RationalGaussianEmbedding.embed_canonical _)).eqTrans index)
    (.eqRefl (coefficient (pred a) r w B)))

theorem signed_at (d i r w B : PTm n) :
    Γ ⊢[PRAAx] inst2 signedBody (succ i) (data d r w B) ≐
      qmul (mobiusValue (succ i)) (inst2 positiveBody (succ i) (data d r w B)) := by
  let x := data d r w B
  let a := primeCharacter d (succ i)
  let m := mobiusValue (succ i)
  let v := coefficient i r w B
  have signed := (pred_reader (Γ := Γ) (prefixBody mobiusBody) i x).eqTrans (term_at mobiusBody i d zero r w B)
  have unsigned := (pred_reader (Γ := Γ) (prefixBody plainBody) i x).eqTrans (term_at plainBody i d zero r w B)
  unfold term at signed unsigned
  rw [mobius_at] at signed
  rw [plain_at] at unsigned
  have read := unsigned.eqTrans (qmul_congr (qmul_one_right a (RationalGaussianEmbedding.embed_canonical _)) (.eqRefl v))
  exact signed.eqTrans ((qmul_congr (qmul_commutative a m) (.eqRefl v)).eqTrans
    ((qmul_associative m a v).eqTrans (qmul_congr (.eqRefl m) read.eqSymm)))

/-- The Legendre factor is multiplicative exactly, so the bound is that
of the two reciprocal-power samples alone. -/
theorem value_product (d a b r w B : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] distanceBounded (qmul (value d a r w B) (value d b r w B))
      (value d (a*b) r w B) (num 62) (unit r) := by
  let va := coefficient (pred a) r w B
  let vb := coefficient (pred b) r w B
  have index : Γ ⊢[PRAAx] coefficient (pred (succ (pred a)*succ (pred b))) r w B ≐ coefficient (pred (a*b)) r w B := by
    ipra_congr (coefficient (var 0) (var 1) (var 2) (var 3))
      with [congrPred (congrMul ha.eqSymm hb.eqSymm), Prf.eqRefl r, Prf.eqRefl w, Prf.eqRefl B]
      using [subst_coefficient]
  have powers := distance_congr (.eqRefl _) index (.eqRefl _) (.eqRefl _)
    (reciprocal_power_product (pred a) (pred b) r w B hB hw)
  have read := (qmul_shuffle (Γ := Γ) (primeCharacter d a) va (primeCharacter d b) vb).eqTrans
    (qmul_congr (prime_character_mul d a b hd odd) (.eqRefl (qmul va vb)))
  exact distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (multiply_distance_bound _ _ _ _ _ (unit_positive r) (character_unit d (a*b)) powers)

theorem unit_row (d r w B : PTm n) (hd : Γ ⊢[PRAAx] Primes.prime d) :
    Γ ⊢[PRAAx] inst2 positiveBody one (data d r w B) ≐ qone := by
  have index : Γ ⊢[PRAAx] coefficient (pred one) r w B ≐ coefficient zero r w B := by
    ipra_congr (coefficient (var 0) (var 1) (var 2) (var 3))
      with [pred_succ zero, Prf.eqRefl r, Prf.eqRefl w, Prf.eqRefl B] using [subst_coefficient]
  exact (positive_at d one r w B (Common.succ_pos zero)).eqTrans
    ((qmul_congr (native_prime_at_one d hd) (index.eqTrans (coefficient_at_zero r w B))).eqTrans
      (qmul_one_right qone GaussianRationalSyntheticDivision.qone_canonical))

#print axioms positive_at
#print axioms signed_at
#print axioms value_product
#print axioms unit_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryDirichletCoefficients
