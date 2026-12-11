import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianCoefficientUniformNorm
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalHornerGeometricBound
import IPRADerivations.Analysis.RationalArithmetic.Translations.GaussianRationalTranslation

/-! Uniform bounds for the actual translated coefficients on a disk. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalTranslationMassBound

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientL1 (coefficientNorm qL1_congr)
open GaussianCoefficientNormOrder (coefficientNorm_congr)
open GaussianCoefficientUniformNorm (entryBounds coefficient_uniform)
open GaussianRationalHornerGeometricBound (growth growth_positive growth_mono prefix_bound)
open GaussianRationalL1 (qL1)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_order natCode_multiply)
open GaussianRationalSyntheticDivision (quotient quotient_length quotient_lookup)
open GaussianRationalTranslation (translated translated_length translated_lookup)
open GaussianRationalTranslationStages (stage remaining stage_zero stage_succ stage_length)
open RationalArgmin (rationalLE rationalLE_congr transitive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def divisionGrowth (N Z : PTm n) : PTm n := succ N*growth Z (succ N)
def stageCap (A N Z j : PTm n) : PTm n := A*pw (divisionGrowth N Z) j
def translatedCap (A N Z : PTm n) : PTm n := succ N*(stageCap A N Z N*growth Z (succ N))

ipra_subst divisionGrowth
ipra_subst stageCap
ipra_subst translatedCap

theorem division_growth_positive (N Z : PTm n) : Γ ⊢[PRAAx] le one (divisionGrowth N Z) := by
  unfold divisionGrowth; ipra_pos with [growth_positive Z (succ N)]

/-- One actual quotient costs at most a fixed factor depending on the original degree. -/
theorem quotient_mass_bound (C z m N A Z : PTm n) (hLen : Γ ⊢[PRAAx] length C ≐ succ m)
    (hm : Γ ⊢[PRAAx] le m N) (hC : Γ ⊢[PRAAx] rationalLE (coefficientNorm C) (natCode A))
    (hz : Γ ⊢[PRAAx] rationalLE (qL1 z) (natCode Z)) :
    Γ ⊢[PRAAx] rationalLE (coefficientNorm (quotient C z m)) (natCode (A*divisionGrowth N Z)) := by
  have rows : Γ ⊢[PRAAx] entryBounds (quotient C z m) m (natCode (A*growth Z (succ N))) := by
    ipra_enter [hi] with [hLen, hm, hC, hz] using [Syn.shift]
    exact rationalLE_congr (qL1_congr (quotient_lookup _ _ _ (var 0) hi)).eqSymm (.eqRefl _)
      (transitive (prefix_bound _ _ _ _ _ (le_congr (.eqRefl _) hLen.eqSymm (le_trans hi (le_succ_self _))) hC hz)
        (natCode_order _ _ (mul_le_mul_left _ (growth_mono _ _ _ (le_trans hi (le_trans hm (le_succ_self _)))))))
  exact transitive (rationalLE_congr (.eqRefl _) (natCode_multiply _ _)
      (coefficient_uniform _ _ _ (quotient_length C z m) rows))
    (natCode_order _ _ (by unfold divisionGrowth; ipra_le! with [hm]))

private def stageLaw (C N z A Z j : PTm n) : Fm PTm n :=
  rationalLE (coefficientNorm (stage C N z j)) (natCode (stageCap A N Z j))
ipra_subst stageLaw

/-- The actual synthetic-division stages satisfy the uniform geometric budget. -/
theorem stage_mass_bound (C N z A Z j : PTm n) (hj : Γ ⊢[PRAAx] le j N)
    (hLen : Γ ⊢[PRAAx] length C ≐ succ N) (hC : Γ ⊢[PRAAx] rationalLE (coefficientNorm C) (natCode A))
    (hz : Γ ⊢[PRAAx] rationalLE (qL1 z) (natCode Z)) : Γ ⊢[PRAAx] stageLaw C N z A Z j := by
  let sh (t : PTm n) := Syn.shift t
  let I := stageLaw (sh C) (sh N) (sh z) (sh A) (sh Z) (var 0)
  have lengthShift : Γ.map Fm.shift ⊢[PRAAx] length (sh C) ≐ succ (sh N) := by
    simpa [sh, Fm.shift, Syn.shift] using hLen.shift
  have queryShift : Γ.map Fm.shift ⊢[PRAAx] rationalLE (qL1 (sh z)) (natCode (sh Z)) := by
    simpa [sh, Fm.shift, Syn.shift] using hz.shift
  suffices h : Γ ⊢[PRAAx] I.subst (Syn.inst j) by
    simpa [I, sh, Syn.subst_inst_shift] using h
  refine qfIndAtMost hj (le_QF _ _) ?_ ?_
  · simp only [I, sh, subst_stageLaw, Syn.subst_inst_shift, Syn.inst_zero, Syn.subst_var]
    exact rationalLE_congr (coefficientNorm_congr (stage_zero _ _ _)).eqSymm
      (natCode_congr (by unfold stageCap; ipra_pow_eq)) hC
  · simp only [I, subst_stageLaw, sh, subst_repl_shift, Syn.repl_zero, Syn.subst_var]
    ipra_enter [hi]
    exact rationalLE_congr (coefficientNorm_congr (stage_succ _ _ _ _)).eqSymm
      (natCode_congr (by unfold stageCap; exact (mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) (pw_succ _ _).eqSymm)))
      (quotient_mass_bound _ (sh z) (remaining (sh N) (var 0)) (sh N) (stageCap (sh A) (sh N) (sh Z) (var 0)) (sh Z)
        (stage_length (sh C) (sh N) (sh z) (var 0) lengthShift.wk.wk (le_of_lt hi))
        (Common.monus_le_self _ _) .hyp1 queryShift.wk.wk)

/-- The original translated list receives a single coefficient-mass upper bound. -/
theorem translated_mass_bound (C N z A Z : PTm n) (hLen : Γ ⊢[PRAAx] length C ≐ succ N)
    (hC : Γ ⊢[PRAAx] rationalLE (coefficientNorm C) (natCode A))
    (hz : Γ ⊢[PRAAx] rationalLE (qL1 z) (natCode Z)) :
    Γ ⊢[PRAAx] rationalLE (coefficientNorm (translated C N z)) (natCode (translatedCap A N Z)) := by
  refine rationalLE_congr (.eqRefl _) (natCode_multiply _ _)
    (coefficient_uniform _ _ _ (translated_length C N z) ?_)
  ipra_enter [hi] with [hLen, hC, hz] using [Syn.shift]
  let r := monus (Syn.shift N) (var 0)
  have hr : (lt (var 0) (succ (Syn.shift N)) :: Γ.map Fm.shift) ⊢[PRAAx] le r (Syn.shift N) :=
    Common.monus_le_self _ _
  have len := stage_length (Syn.shift C) (Syn.shift N) (Syn.shift z) r hLen hr
  exact rationalLE_congr
    (qL1_congr (translated_lookup (Syn.shift C) (Syn.shift N) (Syn.shift z) (var 0)
      ((succ_monus_succ _ _).eqSymm.eqTrans hi))).eqSymm (.eqRefl _)
    (transitive (prefix_bound _ (Syn.shift z) (stageCap (Syn.shift A) (Syn.shift N) (Syn.shift Z) r) (Syn.shift Z)
        _ (le_refl _) (stage_mass_bound (Syn.shift C) (Syn.shift N) (Syn.shift z) (Syn.shift A) (Syn.shift Z) r hr hLen hC hz) hz)
      (natCode_order _ _ (LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.le_mul_mono
        (mul_le_mul_left (Syn.shift A) (pw_le_pw_exp (division_growth_positive (Syn.shift N) (Syn.shift Z)) hr))
        (growth_mono (Syn.shift Z) _ _ (le_congr len.eqSymm (.eqRefl _) (Common.succ_le_succ (Common.monus_le_self _ _)))))))

#print axioms quotient_mass_bound
#print axioms translated_mass_bound

end LeanProofs.IPRA.Analysis.GaussianRationalTranslationMassBound
