import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiCorrelationComposition
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower
import IPRADerivations.Foundations.TwoClassObstruction
import IPRADerivations.Core.OrderTactics

/-!
# Peeling a prime from a squarefree Jacobi denominator

The squarefree condition uses the existing bounded count of prime valuations
at least two. Peeling the least prime of an odd positive squarefree denominator
leaves a smaller odd squarefree denominator coprime to that prime. The complete
literal Jacobi correlation consequently has the local factor `p * [a ≡ b] − 1`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiSquarefreePeel

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (sq sqB inst2_sq rem_par)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (lpf)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le' dvd_mul' dvd_trans' eq_of_dvd' pos_of_eq_mul)
open LeanProofs.IPRA.Signum (sg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Squarefreeness expressed by the bounded count of repeated prime factors. -/
abbrev squarefree (m : PTm n) : Fm PTm n := sq (succ m) m ≐ zero

/-- The cofactor after removing the least prime. -/
abbrev cofactor (m : PTm n) : PTm n := quo m (lpf m)

/-- The hypotheses for the next iteration of squarefree factorization. -/
structure Peel (Γ : List (Fm PTm n)) (m : PTm n) where
  factor : Γ ⊢[PRAAx] m ≐ lpf m * cofactor m
  prime : Γ ⊢[PRAAx] Primes.prime (lpf m)
  primeOdd : Γ ⊢[PRAAx] par (lpf m) ≐ one
  cofactorOdd : Γ ⊢[PRAAx] par (cofactor m) ≐ one
  cofactorPositive : Γ ⊢[PRAAx] cofactor m ≐ succ (pred (cofactor m))
  cofactorLower : Γ ⊢[PRAAx] lt (cofactor m) m
  cofactorSquarefree : Γ ⊢[PRAAx] squarefree (cofactor m)
  coprime : Γ ⊢[PRAAx] gcd (lpf m) (cofactor m) ≐ one

/-- A prime divisor of a positive squarefree denominator has valuation one. -/
theorem valuation_one (m p : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hp : Γ ⊢[PRAAx] Primes.prime p) (divides : Γ ⊢[PRAAx] dvd p m)
    (free : Γ ⊢[PRAAx] squarefree m) : Γ ⊢[PRAAx] val p m ≐ one := by
  have hp2 := hp.andE₁
  have posP : Γ ⊢[PRAAx] p ≐ succ (pred p) := by ipra_pos [hp2]
  have index := Order.lt_succ_of_le (dvd_le' posP divides hm)
  have termZero := sum_zero_elim sqB free index
  rw [inst2_sq] at termZero
  have bit := (congrMul (Valuation.isP_of_prime hp) (.eqRefl (sg (monus (val p m) one)))).eqTrans (one_mul _)
  have atMost : Γ ⊢[PRAAx] le (val p m) one :=
    Foundations.TwoClassObstruction.zero_of_sg (bit.eqSymm.eqTrans termZero)
  have atLeast := Common.one_le_of_pos (Valuation.val_eq_succ_pred_of_dvd hp2 hm divides)
  exact le_antisymm atMost atLeast

/-- Any factorization of a positive squarefree denominator has coprime factors. -/
theorem coprime_of_product (m A B : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hA : Γ ⊢[PRAAx] A ≐ succ (pred A)) (hB : Γ ⊢[PRAAx] B ≐ succ (pred B))
    (factor : Γ ⊢[PRAAx] m ≐ A*B) (free : Γ ⊢[PRAAx] squarefree m) :
    Γ ⊢[PRAAx] gcd A B ≐ one := by
  let g := gcd A B
  have posG := Foundations.ChineseRemainder.gcd_pos (B := B) hA
  refine .orE (lt_or_eq_of_le (Common.one_le_of_pos posG)) ?_ Prf.hyp0.eqSymm
  ipra_branch large with [hm, hA, hB, factor, free, posG]
  let Δ := lt one g :: Γ
  let p := lpf g
  have hp := FactorVector.lpf_prime' large
  have hpg := FactorVector.lpf_dvd' large
  have hp2 := hp.andE₁
  have posP : Δ ⊢[PRAAx] p ≐ succ (pred p) := by ipra_pos [hp2]
  have factors := gcd_dvd_at posG
  have dvdA := dvd_trans' posP posG hpg factors.andE₁
  have dvdB := dvd_trans' posP posG hpg factors.andE₂
  have dvdM := dvd_congr factor.eqSymm (dvd_mul' posP B dvdA)
  have valA := Common.one_le_of_pos (Valuation.val_eq_succ_pred_of_dvd hp2 hA dvdA)
  have valB := Common.one_le_of_pos (Valuation.val_eq_succ_pred_of_dvd hp2 hB dvdB)
  have value := (Mobius.congrVal (.eqRefl p) factor).eqTrans (ValuationMul.val_mul hp hA hB)
  have oneValue := valuation_one m p hm hp dvdM free
  have impossible : Δ ⊢[PRAAx] le two one := by
    ipra_le! with [value, oneValue, valA, valB]
  exact .botE _ (lt_irrefl one _ impossible)

/-- The least prime and its cofactor satisfy the coprime CRT hypotheses. -/
theorem peel (m : PTm n) (hm2 : Γ ⊢[PRAAx] le two m) (odd : Γ ⊢[PRAAx] par m ≐ one)
    (free : Γ ⊢[PRAAx] squarefree m) : Peel Γ m := by
  let p := lpf m
  let r := cofactor m
  have hp := FactorVector.lpf_prime' hm2
  have divides := FactorVector.lpf_dvd' hm2
  have hm : Γ ⊢[PRAAx] m ≐ succ (pred m) := by ipra_pos [hm2]
  have hp2 := hp.andE₁
  have posP : Γ ⊢[PRAAx] p ≐ succ (pred p) := by ipra_pos [hp2]
  have factor : Γ ⊢[PRAAx] m ≐ p*r := eq_of_dvd' posP divides
  have posR := pos_of_eq_mul hm factor
  have power := (congrAp2 powF (valuation_one m p hm hp divides free) (.eqRefl p)).eqTrans (pw_one p)
  have quot := congrAp2 quoF (.eqRefl m) power
  have noRepeat : Γ ⊢[PRAAx] neg (dvd p r) :=
    .impI (.impE (Valuation.cof_not_dvd hp2 hm).wk (dvd_congr quot.wk.eqSymm Prf.hyp0))
  have coprime := gcd_prime hp noRepeat
  have lower := lt_congr quot (.eqRefl m) (Valuation.cof_lt_of_dvd hp2 hm divides)
  have oddM := (rem_par m).eqTrans odd
  have oddP := (rem_par p).eqSymm.eqTrans
    (PhiLower.odd_right_factor (factor.eqTrans (mul_comm p r)) oddM)
  have oddR := (rem_par r).eqSymm.eqTrans (PhiLower.odd_right_factor factor oddM)
  have sameCutoff := (congrAp2 (sumF sqB) (.eqRefl (succ m)) factor.eqSymm).eqTrans free
  have noSquares := Common.add_eq_zero_right ((MobiusMult.sq_cop posP posR coprime (succ m)).eqSymm.eqTrans sameCutoff)
  have cutoff : Γ ⊢[PRAAx] le (succ r) (succ m) := by ipra_le! with [lower]
  have bounded := MobiusBounds.sum_ext sqB (fun Δ _ hs hl =>
    MobiusBounds.sq_tail ((Common.pos_shift posR).weaken hs) hl) cutoff
  exact ⟨factor, hp, oddP, oddR, posR, lower, bounded.eqSymm.eqTrans noSquares, coprime⟩

/-- Removing the least prime multiplies the signed cofactor correlation by its prime local factor. -/
theorem correlation_peel (m a b : PTm n) (hm2 : Γ ⊢[PRAAx] le two m)
    (odd : Γ ⊢[PRAAx] par m ≐ one) (free : Γ ⊢[PRAAx] squarefree m) :
    let p := lpf m
    let r := cofactor m
    let d := p * eqb (rem a p) (rem b p)
    let P := JacobiCorrelationComposition.positive r a b
    let N := JacobiCorrelationComposition.negative r a b
    Γ ⊢[PRAAx] JacobiCorrelationComposition.positive m a b+(N*d+P) ≐
      JacobiCorrelationComposition.negative m a b+(P*d+N) := by
  intro p r d P N
  have fields := peel m hm2 odd free
  have hp2 := fields.prime.andE₁
  have posP : Γ ⊢[PRAAx] p ≐ succ (pred p) := by ipra_pos [hp2]
  have factored := JacobiCorrelationComposition.correlation_coprime p r a b posP
    fields.cofactorPositive fields.coprime
  have prime := JacobiCorrelationComposition.correlation_prime p a b fields.prime fields.primeOdd
  have factorPositive : Γ ⊢[PRAAx] JacobiCorrelationComposition.positive m a b ≐
      JacobiCorrelationComposition.positive (p*r) a b := by
    unfold JacobiCorrelationComposition.positive
    exact congrAp2 _ fields.factor (congrPairT fields.factor (.eqRefl _))
  have factorNegative : Γ ⊢[PRAAx] JacobiCorrelationComposition.negative m a b ≐
      JacobiCorrelationComposition.negative (p*r) a b := by
    unfold JacobiCorrelationComposition.negative
    exact congrAp2 _ fields.factor (congrPairT fields.factor (.eqRefl _))
  have pe := factorPositive.eqTrans factored.andE₁
  have ne := factorNegative.eqTrans factored.andE₂
  have timesP := congrMul prime (.eqRefl P)
  have timesN := congrMul prime (.eqRefl N)
  dsimp only [d, P, N] at timesP timesN ⊢
  ipra_lc natEq pe - natEq ne + natEq timesP - natEq timesN

#print axioms valuation_one
#print axioms coprime_of_product
#print axioms peel
#print axioms correlation_peel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiSquarefreePeel
