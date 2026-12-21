import IPRADerivations.Analysis.Polynomials.Representation.GaussianEmbedding.RationalPolynomialGaussianEmbedding

/-!
# Original signed rational powers on the Gaussian real axis

The original rational multiplication recursor runs for an arbitrary
numerical exponent. An atomic object induction identifies its output
with the original Gaussian power of the embedded base.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding

open_ipra
open RationalGaussianEmbedding (embed scalarOne)
open GaussianRationalHorner (scalar_congr)
open RationalArithmetic (represents)
open RationalRepresentations (represents_multiply)
open RationalSupMetric (denominatorOf)
open RationalPolynomialGaussianEmbedding (embed_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def step : PTm 3 := RationalArithmetic.multiply (var 1) (var 2)
def powerF : PR 2 := rec2 (scalarOne : PTm 1) step
def power (z k : PTm n) : PTm n := ap2 powerF k z

ipra_subst power

theorem power_zero (z : PTm n) : Γ ⊢[PRAAx] power z zero ≐ scalarOne := by
  simpa only [power,powerF,RationalGaussianEmbedding.subst_scalarOne] using
    rec2_zero (Γ := Γ) (scalarOne : PTm 1) step z

theorem power_succ (z k : PTm n) : Γ ⊢[PRAAx] power z (succ k) ≐ RationalArithmetic.multiply (power z k) z := by
  simpa only [power,powerF,step,RationalArithmetic.subst_multiply,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using
    rec2_succ (Γ := Γ) (scalarOne : PTm 1) step k z

theorem power_canonical (z k : PTm n) : Γ ⊢[PRAAx] RationalNormalForm.wellFormed (power z k) := by
  refine .orE (zero_or_succ k) ?_ ?_
  · exact RationalArithmetic.guard_congr
      ((congrAp2 powerF Prf.hyp0 (.eqRefl z)).eqTrans (power_zero z))
      (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
  · exact RationalArithmetic.guard_congr
      ((congrAp2 powerF Prf.hyp0 (.eqRefl z)).eqTrans (power_succ z _))
      (RationalArithmetic.multiply_guard _ _)

private def powerRepresentation (q A B k : PTm n) : Fm PTm n :=
  represents (power q k) (ZT.ofNat (pw A k)) (pw B k)

ipra_subst powerRepresentation [ZT.subst_ofNat, pw]

private theorem power_representation_step (q A B k : PTm n)
    (hq : Γ ⊢[PRAAx] represents q (ZT.ofNat A) B) (ih : Γ ⊢[PRAAx] powerRepresentation q A B k) :
    Γ ⊢[PRAAx] powerRepresentation q A B (succ k) := by
  have rep := represents_multiply _ _ _ _ _ _ ih hq
  apply scalar_congr (power_succ q k).eqSymm (h := rep)
  · apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul, natEq (pw_succ (Γ := Γ) A k)]
  · exact (pw_succ B k).eqSymm

/-- A natural raw fraction supplies the exact numerator and denominator
powers of the original rational power program. -/
theorem rational_power_representation (q A B k : PTm n)
    (hq : Γ ⊢[PRAAx] represents q (ZT.ofNat A) B) :
    Γ ⊢[PRAAx] represents (power q k) (ZT.ofNat (pw A k)) (pw B k) := by
  change Γ ⊢[PRAAx] powerRepresentation q A B k
  ipra_qfind_at k with (powerRepresentation (Syn.shift q) (Syn.shift A) (Syn.shift B) (var 0))
    [subst_powerRepresentation]
  · have unit : Γ ⊢[PRAAx] represents (scalarOne : PTm n) (ZT.ofNat one) one :=
      RationalIntegerNormalization.normalize_preserves_value _ _ (le_refl one)
    apply scalar_congr (power_zero q).eqSymm (h := unit)
    · apply ZT.derive
      simp only [ZT.toZ_ofNat, natEq (pw_zero (Γ := Γ) A)]
    · exact (pw_zero B).eqSymm
  · ipra_step [ih] with [hq] using [subst_powerRepresentation, RationalArithmetic.subst_represents, ZT.subst_ofNat]
    exact power_representation_step _ _ _ _ hq ih

/-- The reduced denominator divides the corresponding power of any
denominator in a natural numerator representation of the base. -/
theorem power_denominator_dvd (q A B k : PTm n)
    (hq : Γ ⊢[PRAAx] represents q (ZT.ofNat A) B) :
    Γ ⊢[PRAAx] dvd (denominatorOf (power q k)) (pw B k) :=
  RationalNormalForm.denominator_dvd (power q k) (pw B k) (ZT.ofNat (pw A k)) (power_canonical q k)
    (rational_power_representation q A B k hq)

#print axioms rational_power_representation
#print axioms power_denominator_dvd

def law (z k : PTm n) : Fm PTm n := embed (power z k) ≐ GaussianRationalReciprocal.power (embed z) k

ipra_subst law

theorem power_embedding (z k : PTm n) : Γ ⊢[PRAAx] law z k := by
  ipra_qfind_at k with (law (Syn.shift z) (var 0)) [subst_law]
  · exact (embed_congr (power_zero z)).eqTrans
      (RationalGaussianEmbedding.embed_one.eqTrans (GaussianRationalReciprocal.power_zero _).eqSymm)
  · ipra_step [ih] using [subst_law]
    exact (embed_congr (power_succ _ _)).eqTrans ((RationalGaussianEmbedding.embed_multiply _ _).eqTrans
      ((GaussianRationalSyntheticDivision.qmul_congr ih (.eqRefl _)).eqTrans
        (GaussianRationalReciprocal.power_succ _ _).eqSymm))

theorem power_equality (z k v : PTm n) : Γ ⊢[PRAAx] Fm.iff
    (RationalArgmin.rationalEq (power z k) v) (GaussianRationalReciprocal.power (embed z) k ≐ embed v) := by
  refine .andI (.impI ?_) (.impI ?_)
  · exact (power_embedding z k).eqSymm.eqTrans
      ((RationalGaussianEmbedding.embed_eq_iff (power z k) v).iffMpr Prf.hyp0)
  · exact (RationalGaussianEmbedding.embed_eq_iff (power z k) v).iffMp ((power_embedding z k).eqTrans Prf.hyp0)

theorem actual_rational_power_embedding_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (embed (ap2 powerF (var 1) (var 0)) ≐ GaussianRationalReciprocal.power (embed (var 0)) (var 1)) :=
  closeUniv 2 (power_embedding _ _)
theorem actual_rational_power_equality_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (Fm.iff (RationalArgmin.rationalEq (power (var 0) (var 1)) (var 2))
      (GaussianRationalReciprocal.power (embed (var 0)) (var 1) ≐ embed (var 2))) :=
  closeUniv 3 (power_equality _ _ _)

end LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding
