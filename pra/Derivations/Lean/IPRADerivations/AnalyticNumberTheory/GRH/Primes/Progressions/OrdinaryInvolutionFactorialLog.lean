import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.PrincipalFactorialEulerAccuracy
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskSquaredNormLogVariation

/-! The logarithmic form of the actual factorial Euler correction for
retained Dirichlet values and the principal Dirichlet head. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionFactorialLog

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalReciprocal (qone bound_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalFiniteLowerProduct (factorsLower)
open GaussianNameArithmetic (multiplyModulus)
open GaussianEulerCorrection (correction correctionRows)
open FactorialLevelEulerProduct (modulus literal_product_near_one)
open ChangedLevelNamedEulerQuotient (sourceData correctionData correctionF)
open ChangedLevelNamedEulerStep (rawF)
open CountedDiskMercatorRadialTelescope (logSample)
open CountedDiskProductLogFold (logSum)
open CountedDiskSquaredNormLogVariation (log_sum_near_unit)
open PrincipalFactorialEulerAccuracy (minimum length stage product_near_at)
open PrincipalPrimeFactorTable (clocks)
open PrincipalTaylorCommonRowError (rawHead)
open RawCharacterDyadicRate (gap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorLogSum (p Q Z : PTm n) : PTm n :=
  logSum correctionRows (succ Q) p (pairT Q Z)

def factorMargins (Q Z B : PTm n) : Fm PTm n :=
  factorsLower correctionRows (succ Q) (pairT Q Z) B

private theorem correction_log (p z Q Z A B C D : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (lowerZ : Γ ⊢[PRAAx] lower z one A) (factors : Γ ⊢[PRAAx] factorMargins Q Z B)
    (hD : Γ ⊢[PRAAx] le one D) (hC : Γ ⊢[PRAAx] le (two*C) D)
    (product : Γ ⊢[PRAAx] distanceBounded (qmul z (correction Q Z)) qone C D) :
    Γ ⊢[PRAAx] bounded (qadd (logSample p z) (factorLogSum p Q Z))
      (num 12*C*unit p+(num 72+num 5*succ Q)*D) (D*unit p) :=
  log_sum_near_unit correctionRows p z (succ Q) (pairT Q Z) A B C D hA hB lowerZ factors hD hC product

/-- Apply the logarithmic comparison at the exact original retained
value clock and original table clock of the factorial Euler product. -/
theorem retained_log (r p M q o a b u v den R stride A B : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterStridedName.source q o a b u v den R stride)
    (hStrict : Γ ⊢[PRAAx] lt b a)
    (hM : Γ ⊢[PRAAx]
      le (RawCharacterFractionalLogTail.stage (RawCharacterFractionalLogName.tailIndex r zero b) zero b) M)
    (hr : Γ ⊢[PRAAx] le (num 3) r)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B) :
    let Q := modulus q M
    let m := quo Q q
    let x := sourceData q o a b u v den R stride
    let f := correctionData q Q o a b u v den
    let t := GaussianFastValueCut.exponent (multiplyModulus rawF correctionF x f) r
    let c := ChangedLevelCorrectionName.clock t q m
    let Z := ChangedLevelNamedFactorTable.table c q m o a b u v den
    let L := ap2 rawF t x
    (Γ ⊢[PRAAx] lower L one A) →
      (Γ ⊢[PRAAx] factorMargins (q*m) Z B) →
      (Γ ⊢[PRAAx] bounded (qadd (logSample p L) (factorLogSum p (q*m) Z))
        (num 48*unit p+(num 72+num 5*succ (q*m))*unit r) (unit r*unit p)) := by
  intro Q m x f t c Z L low margins
  have pay : Γ ⊢[PRAAx] le (two*num 4) (unit r) :=
    le_congr ((show Γ ⊢[PRAAx] unit (num 3) ≐ num 8 from pw_numeral 2 3).eqTrans
      (by ipra_ring)) (.eqRefl _) (unit_monotone hr)
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (correction_log p L (q*m) Z A B (num 4) (unit r) hA hB low margins (unit_positive r) pay
      (literal_product_near_one r M q o a b u v den R stride hs hStrict hM))

/-- Apply the same comparison to the original principal raw head and
its exact principal table, at the common comparison length. -/
theorem principal_log (r p q M L K c a b u v den R A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] le one R) (hg : Γ ⊢[PRAAx] gap R a b)
    (hM : Γ ⊢[PRAAx] le (minimum r R) M) (hL : Γ ⊢[PRAAx] le (length r M R) L)
    (hc : Γ ⊢[PRAAx] le (stage r M R+GaussianRootSchedule.binaryLength (L*num 316)+num 7) c)
    (hK : Γ ⊢[PRAAx] le (clocks (modulus q M) L c a b u v den) K)
    (hr : Γ ⊢[PRAAx] le two r) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B) :
    let Q := modulus q M
    let Z := PrincipalPrimeFactorTable.table q (fact M) K c a b u v den
    let z := rawHead L q K c a b u v den
    (Γ ⊢[PRAAx] lower z one A) →
      (Γ ⊢[PRAAx] factorMargins Q Z B) →
      (Γ ⊢[PRAAx] bounded (qadd (logSample p z) (factorLogSum p Q Z))
        (num 24*unit p+(num 72+num 5*succ Q)*unit r) (unit r*unit p)) := by
  intro Q Z z low margins
  have pay : Γ ⊢[PRAAx] le (two*two) (unit r) :=
    le_congr ((show Γ ⊢[PRAAx] unit two ≐ num 4 from pw_numeral 2 2).eqTrans (by ipra_ring))
      (.eqRefl _) (unit_monotone hr)
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (correction_log p z Q Z A B two (unit r) hA hB low margins (unit_positive r) pay
      (product_near_at r q M L K c a b u v den R hq hb hn hR hg hM hL hc hK))

#print axioms retained_log
#print axioms principal_log

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionFactorialLog
