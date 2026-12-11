import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryGaussCorrelation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeParitySign
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeCharacterProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaSignedPeriodizedRows
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierOddPeriodization
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierFrequencyCancellation

/-! Exact negative residues and spatial denominator rescaling for the
original odd quadratic twist. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryOddReflection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq)
open GaussianCompactRiemannName (fraction_congr)
open GaussianCompactRiemannSplit (fraction_cancel)
open GaussianFourierFrequencyCancellation (weight_cancel)
open GaussianFourierOddPeriodization (firstWeight paired pairedBody paired_at period rowData subst_rowData)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMatrixFiniteSums (negative_as_minusOne)
open GaussianRationalMetric (qnegative)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open TwistThetaCandidateReadback (primeCharacter subst_primeCharacter)
open TwistThetaClassReflection (reflect_multiply)
open TwistThetaNativeCharacterProduct (prime_character_mul)
open TwistThetaNativeParitySign (quadratic_minus_one)
open TwistThetaOrdinaryGaussCorrelation (prime_character_mod)
open TwistThetaSignedPeriodizedRows (reflectedIndex)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

private theorem same_residue (P a b : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (eq : Γ ⊢[PRAAx] rem a P ≐ rem b P) :
    Γ ⊢[PRAAx] primeCharacter P a ≐ primeCharacter P b := by
  have read : Γ ⊢[PRAAx] primeCharacter P (rem a P) ≐ primeCharacter P (rem b P) := by
    ipra_congr (primeCharacter (var 0) (var 1) : PTm 2) with [.eqRefl P, eq] using [subst_primeCharacter]
  exact (prime_character_mod P a hP).eqSymm.eqTrans (read.eqTrans (prime_character_mod P b hP))

theorem prime_reflected (P a : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime P)
    (odd : Γ ⊢[PRAAx] par P ≐ one) (class7 : Γ ⊢[PRAAx] rem P (num 8) ≐ num 7) (ha : Γ ⊢[PRAAx] le a P) :
    Γ ⊢[PRAAx] primeCharacter P (monus P a) ≐ qnegative (primeCharacter P a) := by
  let m := monus P one
  have hP := Common.one_le_of_pos (Common.pos_of_two_le hp.andE₁)
  have residue := reflect_multiply P a (Common.pos_of_one_le hP) ha
  have product := (prime_character_mul P m a hp odd).eqSymm.eqTrans
    (qmul_congr (quadratic_minus_one P hp class7) (.eqRefl _))
  exact ((same_residue P (m*a) (monus P a) hP residue).eqSymm.eqTrans product).eqTrans (negative_as_minusOne _).eqSymm

/-- In a reflected spatial cell, the literal quadratic sign is the
negative of the sign at the original nonnegative cell index. -/
theorem prime_reflected_cell (P t : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime P)
    (odd : Γ ⊢[PRAAx] par P ≐ one) (class7 : Γ ⊢[PRAAx] rem P (num 8) ≐ num 7) :
    Γ ⊢[PRAAx] primeCharacter P (reflectedIndex P t) ≐ qnegative (primeCharacter P (rem t P)) := by
  let k := quo t P
  let r := rem t P
  let a := reflectedIndex P t
  let b := monus P r
  have pos := Common.pos_of_two_le hp.andE₁
  have hP := Common.one_le_of_pos pos
  have hr := le_of_lt (div_mod_at (x := t) pos).andE₂
  have step : Γ ⊢[PRAAx] le P (succ k*P) :=
    le_congr (one_mul P) (.eqRefl _) (mul_le_mul_right P (Common.one_le_succ k))
  have split := eq_add_of_le (le_trans hr step)
  have last := eq_add_of_le hr
  have index : Γ ⊢[PRAAx] a+P*zero ≐ b+P*k := by
    dsimp only [a, reflectedIndex, k, r, b] at split last ⊢
    ipra_lc -natEq split+natEq last
  exact (same_residue P a b hP (rem_eq_of_eq pos index)).eqTrans (prime_reflected P r hp odd class7 hr)

private theorem weight_rescale (p c d P F : PTm n) {a b : PTm n}
    (eq : Γ ⊢[PRAAx] a ≐ b*F) (hP : Γ ⊢[PRAAx] le one P) (hF : Γ ⊢[PRAAx] le one F)
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] firstWeight p a (P*F) c d ≐ firstWeight p b P c d := by
  have read : Γ ⊢[PRAAx] firstWeight p a (P*F) c d ≐ firstWeight p (b*F) (P*F) c d := by
    ipra_congr (firstWeight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl p, eq, .eqRefl _, .eqRefl c, .eqRefl d] using [GaussianFourierOddPeriodization.subst_firstWeight]
  have fract : Γ ⊢[PRAAx] fraction (b*F) (P*F) ≐ fraction b P :=
    (fraction_congr _ (F*b) _ (F*P) (mul_comm b F) (mul_comm P F)).eqTrans (fraction_cancel F b P hF hP)
  exact read.eqTrans (qmul_congr fract (weight_cancel p b P c d F hP hd hF))

private theorem paired_rescale (p c d P K r F : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d)
    (hr : Γ ⊢[PRAAx] le r P) :
    Γ ⊢[PRAAx] paired p c d (P*F) K (r*F) ≐ paired p c d P K r := by
  let B := succ K*P
  have wide : Γ ⊢[PRAAx] le P B := le_congr (one_mul P) (.eqRefl _) (mul_le_mul_right P (Common.one_le_succ K))
  have lo := le_trans hr wide
  have larger : Γ ⊢[PRAAx] le (r*F) (succ K*(P*F)) :=
    le_congr (.eqRefl _) (by unfold B; ipra_ring) (mul_le_mul_right F lo)
  have old := eq_add_of_le lo
  have new := eq_add_of_le larger
  have a : Γ ⊢[PRAAx] K*(P*F)+r*F ≐ (K*P+r)*F := by ipra_ring
  have b : Γ ⊢[PRAAx] monus (succ K*(P*F)) (r*F) ≐ monus B r*F := by
    dsimp only [B] at old ⊢
    ipra_lc -natEq new+𝔞 F*natEq old
  exact qsub_congr (weight_rescale p c d P F a hP hF hd) (weight_rescale p c d P F b hP hF hd)

/-- An exact conductor residue embedded on a finer cyclic grid
observes the same physical odd-periodized point. -/
theorem period_rescale (p c d P K r F : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d)
    (hr : Γ ⊢[PRAAx] le r P) :
    Γ ⊢[PRAAx] period p c d (P*F) K (r*F) ≐ period p c d P K r := by
  unfold period
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_live] with [hP, hF, hd, hr] using [Syn.shift, subst_rowData, PTm.subst_mul]
  ipra_scope i sh Δ
  have left := paired_at (Γ := Δ) (sh p) (sh c) (sh d) (sh P*sh F) i (sh r*sh F)
  have right := paired_at (Γ := Δ) (sh p) (sh c) (sh d) (sh P) i (sh r)
  exact left.eqTrans ((paired_rescale (sh p) (sh c) (sh d) (sh P) i (sh r) (sh F) hP hF hd hr).eqTrans right.eqSymm)

#print axioms prime_reflected_cell
#print axioms period_rescale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryOddReflection
