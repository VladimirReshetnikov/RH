import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowReductionFiber
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedRealCharacterSample

/-! Read the signed character on its fixed conductor (M^2). -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowPeriodicCharacter

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Smooth (pw_dvd_exp)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open LeanProofs.IPRA.Foundations.CrtCoprime (remdvd)
open GeneratedExponentTables (count)
open GeneratedRealCharacterDigits (squarePrincipal)
open GeneratedRealCharacterSample (signedPoint)
open GeneratedRealCharacterTable (digit positiveBody negativeBody positive_at negative_at)
open GeneratedRealSignBits (positive_congr negative_congr)
open GaussianRationalMetric (qsub subst_qsub)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open PrimeWindowReductionFiber (fiber_digit)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev four : PTm n := two*two

theorem quotient_divides (M k : PTm n) (hM : Γ ⊢[PRAAx] le one M) (hk : Γ ⊢[PRAAx] le two k) :
    Γ ⊢[PRAAx] dvd (M*M) (pw M k) :=
  dvd_congr_left (Common.pw_two M) (pw_dvd_exp (Common.pos_of_one_le hM) hk)

theorem quotient_le (M k : PTm n) (hM : Γ ⊢[PRAAx] le one M) (hk : Γ ⊢[PRAAx] le two k) :
    Γ ⊢[PRAAx] le (M*M) (pw M k) :=
  dvd_le' (Common.pos_of_one_le (Common.one_le_mul M M hM hM)) (quotient_divides M k hM hk)
    (Common.pos_of_one_le (pw_one_le hM k))

/-- The literal generated character digit on an arbitrary natural input
reads at the same residue using the fixed level. -/
theorem periodic_digit (M k o x : PTm n) (hM : Γ ⊢[PRAAx] le one M) (h4 : Γ ⊢[PRAAx] dvd four M)
    (hk : Γ ⊢[PRAAx] le two k) (ho : Γ ⊢[PRAAx] lt o (count (pw M k)))
    (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o) :
    let P := pw M k
    let Q := M*M
    Γ ⊢[PRAAx] digit P o (rem x P) ≐ digit P o (rem x Q) := by
  let P := pw M k
  let Q := M*M
  have hP := Common.pos_of_one_le (pw_one_le hM k)
  have hQ := Common.pos_of_one_le (Common.one_le_mul M M hM hM)
  have hdiv := quotient_divides M k hM hk
  have rP := (div_mod_at (x := x) hP).andE₂
  have rQ := (div_mod_at (x := x) hQ).andE₂
  have eq : Γ ⊢[PRAAx] rem (rem x P) Q ≐ rem (rem x Q) Q :=
    (remdvd hQ hP hdiv).eqTrans (Division.rem_idempotent hQ).eqSymm
  exact fiber_digit M k o (rem x P) (rem x Q) hM h4 hk ho h rP
    (lt_of_lt_of_le rQ (quotient_le M k hM hk)) eq

/-- Both signed coefficient bodies transport exactly to modulus (M^2),
with their original generated-character parameter. -/
theorem signed_rows (M k o x : PTm n) (hM : Γ ⊢[PRAAx] le one M) (h4 : Γ ⊢[PRAAx] dvd four M)
    (hk : Γ ⊢[PRAAx] le two k) (ho : Γ ⊢[PRAAx] lt o (count (pw M k)))
    (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o) :
    let P := pw M k
    let Q := M*M
    let t := pairT P o
    Γ ⊢[PRAAx] (inst2 positiveBody (rem x P) t ≐ inst2 positiveBody (rem x Q) t) ⋏
      (inst2 negativeBody (rem x P) t ≐ inst2 negativeBody (rem x Q) t) := by
  let P := pw M k
  let Q := M*M
  have e := periodic_digit M k o x hM h4 hk ho h
  exact .andI ((positive_at P o (rem x P)).eqTrans
      ((positive_congr e).eqTrans (positive_at P o (rem x Q)).eqSymm))
    ((negative_at P o (rem x P)).eqTrans
      ((negative_congr e).eqTrans (negative_at P o (rem x Q)).eqSymm))

/-- The two exact signed rational values agree on every original sample. -/
theorem signed_point (M k o x : PTm n) (hM : Γ ⊢[PRAAx] le one M) (h4 : Γ ⊢[PRAAx] dvd four M)
    (hk : Γ ⊢[PRAAx] le two k) (ho : Γ ⊢[PRAAx] lt o (count (pw M k)))
    (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o) :
    let P := pw M k
    let Q := M*M
    Γ ⊢[PRAAx] signedPoint P o (rem x P) ≐ signedPoint P o (rem x Q) := by
  unfold signedPoint
  have e := periodic_digit M k o x hM h4 hk ho h
  ipra_congr (qsub (naturalPoint (var 0)) (naturalPoint (var 1)) : PTm 2)
    with [positive_congr e, negative_congr e] using [subst_qsub, subst_naturalPoint]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowPeriodicCharacter
