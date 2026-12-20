import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedGridResolutionTerm
import IPRADerivations.AnalyticNumberTheory.Riemann.ProductBounds

/-! Bit bounds for the original retained report clock, independent of
the analytic source of the norm margin. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportRadiusBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open GaussianCoefficientNameBounds (unit)
open CountedGridResolutionTerm (precisionExponentT majorantT)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original report stage requirement for a raw norm denominator. -/
def precisionPays (q J L B : PTm n) : Fm PTm n :=
  le (binaryLength (num 8*B)+num 539) (precisionExponentT q L (J+num 8))

/-- The length function is the least admissible exponent for the given
dyadic upper bound. -/
theorem binary_length_le_of_unit (x i : PTm n) (h : Γ ⊢[PRAAx] le x (unit i)) :
    Γ ⊢[PRAAx] le (binaryLength x) i := by
  refine .orE (lt_or_le i (binaryLength x)) ?_ Prf.hyp0
  exact .botE _ ((binary_length_minimal x i Prf.hyp0).impE h.wk)

/-- A dyadic lower bound gives the corresponding lower bound for the
original bounded binary search. -/
theorem binary_length_ge_of_unit (x i : PTm n) (h : Γ ⊢[PRAAx] le (unit i) x) :
    Γ ⊢[PRAAx] le i (binaryLength x) :=
  le_of_pw_two_le (le_trans h (binary_length_correct x).andE₁)

/-- A sufficient threshold on the literal report length for any
specified denominator, with no dependence on the observation clock
that proves the norm floor. -/
theorem precision_pays_of_length (q J L B : PTm n)
    (h : Γ ⊢[PRAAx] le (unit (binaryLength (num 8*B)+num 539)) (num 128*L)) :
    Γ ⊢[PRAAx] precisionPays q J L B := by
  let H := J+num 8
  let U := two*majorantT q H
  let v := binaryLength (num 128*L)
  have hm : Γ ⊢[PRAAx] le one (majorantT q H) := by ipra_pos using [majorantT]
  have hp1 : Γ ⊢[PRAAx] unit one ≐ two := pw_one two
  have hu : Γ ⊢[PRAAx] le (unit one) U := by ipra_le! with [hm, hp1] using [U]
  have vMin := binary_length_ge_of_unit _ _ h
  have uMin : Γ ⊢[PRAAx] le one (binaryLength U) := binary_length_ge_of_unit _ _ hu
  ipra_le! with [vMin, uMin] using [H, U, v, precisionPays, precisionExponentT]

/-- Every positive original report length pays at least 90 times
the bit length of the report's doubled magnitude bound. -/
theorem precision_exponent_lower (q J L : PTm n) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] le (num 90*binaryLength (two*majorantT q (J+num 8)))
      (precisionExponentT q L (J+num 8)) := by
  have hpn : Γ ⊢[PRAAx] unit (num 7) ≐ num 128 := pw_numeral 2 7
  have pay : Γ ⊢[PRAAx] le (unit (num 7)) (num 128*L) := by ipra_le! with [hL, hpn]
  have hgb := binary_length_ge_of_unit _ _ pay
  ipra_le! with [hgb] using [precisionExponentT]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportRadiusBudget
