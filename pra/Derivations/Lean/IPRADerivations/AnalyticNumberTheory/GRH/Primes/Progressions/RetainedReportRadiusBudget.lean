import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedGridResolutionTerm

/-! Bit bounds for the original retained report clock, independent of
the analytic source of the norm margin. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportRadiusBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open GaussianCoefficientNameBounds (unit unit_positive)
open CountedGridResolutionTerm (precisionExponentT majorantT)
open GaussianRationalHorner (positive_product)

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
    Γ ⊢[PRAAx] le i (binaryLength x) := by
  refine .orE (lt_or_le (binaryLength x) i) ?_ Prf.hyp0
  let Δ := lt (binaryLength x) i :: Γ
  let U := unit (binaryLength x)
  have rise : Δ ⊢[PRAAx] lt (U*one) (U*two) :=
    Order.mul_lt_mul_left (unit_positive _) (le_refl _)
  have strict : Δ ⊢[PRAAx] lt U (unit (succ (binaryLength x))) :=
    lt_congr (Common.mul_one_right U) (pw_succ two _).eqSymm rise
  exact le_lt_absurd _ (le_trans h.wk (binary_length_correct x).andE₁)
    (lt_of_lt_of_le strict (pw_le_pw_exp Common.one_le_two Prf.hyp0))

/-- A sufficient threshold on the literal report length for any
specified denominator, with no dependence on the observation clock
that proves the norm floor. -/
theorem precision_pays_of_length (q J L B : PTm n)
    (h : Γ ⊢[PRAAx] le (unit (binaryLength (num 8*B)+num 539)) (num 128*L)) :
    Γ ⊢[PRAAx] precisionPays q J L B := by
  let H := J+num 8
  let U := two*majorantT q H
  let v := binaryLength (num 128*L)
  have hm : Γ ⊢[PRAAx] le one (majorantT q H) := by
    unfold majorantT
    exact positive_product _ _
      (positive_product _ _ (Common.one_le_succ (num 255)) (Common.one_le_succ _))
      (pw_one_le (le_trans (Common.one_le_succ (num 7)) (le_add_left _ H)) _)
  have hu : Γ ⊢[PRAAx] le (unit one) U :=
    le_congr (pw_one two).eqSymm (.eqRefl _)
      (le_congr (Common.mul_one_right two) (.eqRefl _) (mul_le_mul_left _ hm))
  have vMin := binary_length_ge_of_unit _ _ h
  have uMin : Γ ⊢[PRAAx] le one (binaryLength U) := binary_length_ge_of_unit _ _ hu
  have growth : Γ ⊢[PRAAx] le v (num 13+num 11*v) :=
    le_trans (le_congr (one_mul v) (.eqRefl _)
      (mul_le_mul_right v (Common.one_le_succ (num 10)))) (le_add_left _ _)
  have factor : Γ ⊢[PRAAx] le (num 13+num 11*v) (precisionExponentT q L H) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (num 13+num 11*v) uMin)
  exact le_trans vMin (le_trans growth factor)

/-- Every positive original report length pays at least 90 times
the bit length of the report's doubled magnitude bound. -/
theorem precision_exponent_lower (q J L : PTm n) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] le (num 90*binaryLength (two*majorantT q (J+num 8)))
      (precisionExponentT q L (J+num 8)) := by
  let v := binaryLength (two*majorantT q (J+num 8))
  let b := binaryLength (num 128*L)
  have pay : Γ ⊢[PRAAx] le (unit (num 7)) (num 128*L) :=
    le_congr ((pw_numeral 2 7).eqTrans (Common.mul_one_right _).eqSymm).eqSymm (.eqRefl _)
      (mul_le_mul_left (num 128) hL)
  have rise : Γ ⊢[PRAAx] le (num 13+num 11*num 7) (num 13+num 11*b) :=
    add_le_add_left _ (mul_le_mul_left _ (binary_length_ge_of_unit _ _ pay))
  exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left v rise)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportRadiusBudget
