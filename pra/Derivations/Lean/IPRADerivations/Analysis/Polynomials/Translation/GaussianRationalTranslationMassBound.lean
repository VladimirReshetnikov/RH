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
  unfold divisionGrowth
  ipra_pos with [growth_positive Z (succ N)]

/-- One actual quotient costs at most a fixed factor depending on the original degree. -/
theorem quotient_mass_bound (C z m N A Z : PTm n) (hLen : Γ ⊢[PRAAx] length C ≐ succ m)
    (hm : Γ ⊢[PRAAx] le m N) (hC : Γ ⊢[PRAAx] rationalLE (coefficientNorm C) (natCode A))
    (hz : Γ ⊢[PRAAx] rationalLE (qL1 z) (natCode Z)) :
    Γ ⊢[PRAAx] rationalLE (coefficientNorm (quotient C z m)) (natCode (A*divisionGrowth N Z)) := by
  have rows : Γ ⊢[PRAAx] entryBounds (quotient C z m) m (natCode (A*growth Z (succ N))) := by
    ipra_enter [hi] with [hLen, hm, hC, hz] using [Syn.shift]
    let s (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    have observed := quotient_lookup (s C) (s z) (s m) i hi
    have kRange := le_congr (.eqRefl _) hLen.eqSymm (le_trans hi (le_succ_self _))
    have value := prefix_bound _ _ _ _ _ kRange hC hz
    have power := growth_mono (s Z) _ _ (le_trans hi (le_trans hm (le_succ_self _)))
    exact rationalLE_congr (qL1_congr observed).eqSymm (.eqRefl _)
      (transitive value (natCode_order _ _ (mul_le_mul_left _ power)))
  have h := coefficient_uniform _ _ _ (quotient_length C z m) rows
  have paid : Γ ⊢[PRAAx] le (m*(A*growth Z (succ N))) (A*divisionGrowth N Z) := by
    unfold divisionGrowth
    ipra_le! with [hm]
  exact transitive (rationalLE_congr (.eqRefl _) (natCode_multiply _ _) h) (natCode_order _ _ paid)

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
    let r : PTm (n+1) := var 0
    let P := stage (sh C) (sh N) (sh z) r
    let m := remaining (sh N) r
    have exactLen := stage_length (sh C) (sh N) (sh z) r lengthShift.wk.wk (le_of_lt hi)
    have pay := quotient_mass_bound P (sh z) m (sh N) (stageCap (sh A) (sh N) (sh Z) r) (sh Z)
      exactLen (Common.monus_le_self _ _) .hyp1 queryShift.wk.wk
    have right : (lt r (sh N) :: I :: Γ.map Fm.shift) ⊢[PRAAx]
        stageCap (sh A) (sh N) (sh Z) r*divisionGrowth (sh N) (sh Z) ≐ stageCap (sh A) (sh N) (sh Z) (succ r) := by
      unfold stageCap
      exact (mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) (pw_succ _ _).eqSymm)
    exact rationalLE_congr (coefficientNorm_congr (stage_succ _ _ _ _)).eqSymm (natCode_congr right) pay

/-- The original translated list receives a single coefficient-mass upper bound. -/
theorem translated_mass_bound (C N z A Z : PTm n) (hLen : Γ ⊢[PRAAx] length C ≐ succ N)
    (hC : Γ ⊢[PRAAx] rationalLE (coefficientNorm C) (natCode A))
    (hz : Γ ⊢[PRAAx] rationalLE (qL1 z) (natCode Z)) :
    Γ ⊢[PRAAx] rationalLE (coefficientNorm (translated C N z)) (natCode (translatedCap A N Z)) := by
  have rows : Γ ⊢[PRAAx] entryBounds (translated C N z) (succ N) (natCode (stageCap A N Z N*growth Z (succ N))) := by
    ipra_enter [hi] with [hLen, hC, hz] using [Syn.shift]
    let s (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let r := monus (s N) i
    let Q := stage (s C) (s N) (s z) r
    let Δ := lt i (succ (s N)) :: Γ.map Fm.shift
    have hr : Δ ⊢[PRAAx] le r (s N) := Common.monus_le_self _ _
    have len := stage_length (s C) (s N) (s z) r hLen hr
    have mass := stage_mass_bound (s C) (s N) (s z) (s A) (s Z) r hr hLen hC hz
    have atLength := prefix_bound Q (s z) (stageCap (s A) (s N) (s Z) r) (s Z) (length Q) (le_refl _) mass hz
    have stagePower : Δ ⊢[PRAAx] le (pw (divisionGrowth (s N) (s Z)) r)
        (pw (divisionGrowth (s N) (s Z)) (s N)) := by
      ipra_pow_le with [hr, division_growth_positive (s N) (s Z)]
    have stageOrder := mul_le_mul_left (s A) stagePower
    have lengthBound := le_congr len.eqSymm (.eqRefl _) (Common.succ_le_succ (Common.monus_le_self _ _))
    have growthOrder := growth_mono (s Z) _ _ lengthBound
    have paid := LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.le_mul_mono stageOrder growthOrder
    have coeff := translated_lookup (s C) (s N) (s z) i ((succ_monus_succ _ _).eqSymm.eqTrans hi)
    exact rationalLE_congr (qL1_congr coeff).eqSymm (.eqRefl _) (transitive atLength (natCode_order _ _ paid))
  exact rationalLE_congr (.eqRefl _) (natCode_multiply _ _)
    (coefficient_uniform _ _ _ (translated_length C N z) rows)

#print axioms quotient_mass_bound
#print axioms translated_mass_bound

end LeanProofs.IPRA.Analysis.GaussianRationalTranslationMassBound
