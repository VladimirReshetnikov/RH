import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticGaussBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaClassReflection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryGaussFourier
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! Conjugation of the original quadratic Gauss sample is controlled
by the Fourier coefficient at minus one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticGaussReflection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open LeanProofs.IPRA.Probability.MedianWeighted (ad_le_of)
open CharacterRootConjugateComplement (conjugateBudget complementary_root_residue)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor productBudget)
open CharacterRootComplement (complementProductBudget)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalConjugation (point point_congr point_embed point_mul)
open GaussianRationalConjugationFiniteOperations (pointBody point_body_at point_sum)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GaussianRationalSyntheticDivision (qmul_congr)
open TwistThetaCandidateReadback (primeCharacter)
open TwistThetaClassReflection (reflect_multiply)
open TwistThetaOrdinaryAmplitudes (signed_point_bounded)
open TwistThetaOrdinaryGaussFourier (frequency frequencyBody frequency_at ordinary_fourier_identity)
open TwistThetaOrdinaryGaussRows (gaussSum gaussBody gaussEntry gauss_entry_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem character_bound (d i : PTm n) :
    Γ ⊢[PRAAx] bounded (primeCharacter d i) one one := by
  have h := JacobiCharacter.parts_bounded (Γ := Γ) d i
  exact signed_point_bounded _ _ one
    (ad_le_of (le_trans h.andE₁ (le_add_left _ _)) (le_trans h.andE₂ (le_add_left _ _)))

private theorem subst_budget {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (conjugateBudget : PTm n) = (conjugateBudget : PTm m) := by
  simp only [conjugateBudget,complementProductBudget,productBudget,PTm.subst_add,PTm.subst_mul,
    pw,subst_ap2,PTm.subst_num,two,one,PTm.subst_succ,PTm.subst_zero]

private theorem reflected_entry (d p i t : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i d) (late : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (primeCharacter d i) (rootSample p d (rem (monus d one*i) d)))
      (point (gaussEntry d p i)) conjugateBudget (unit t) := by
  have pos := Common.pos_of_one_le hd
  have e := reflect_multiply d i pos (le_of_lt hi)
  have phase : Γ ⊢[PRAAx] rootSample p d (rem (monus d one*i) d) ≐
      rootSample p d (rem (monus d i) d) := by
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p,.eqRefl d,e] using [subst_rootSample]
  have reduce : Γ ⊢[PRAAx] rootSample p d (rem i d) ≐ rootSample p d i := by
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p,.eqRefl d,rem_small pos hi] using [subst_rootSample]
  have conjugate := (point_mul (Γ := Γ) (primeCharacter d i) (rootSample p d (rem i d))).eqTrans
    (qmul_congr (point_embed _) (point_congr reduce))
  exact distance_congr (qmul_congr (.eqRefl _) phase).eqSymm conjugate.eqSymm (.eqRefl _) (.eqRefl _)
    (multiply_distance_bound (primeCharacter d i) _ _ _ _ (unit_positive t) (character_bound d i)
      (complementary_root_residue p d i t hd (le_of_lt hi) late))

/-- The conjugate of the literal Gaussian sample is within the
finite phase error of the sample multiplied by the sign at minus one. -/
theorem reflected (d p t : PTm n) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (late : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (qmul (gaussSum d p) (primeCharacter d (monus d one)))
      (point (gaussSum d p)) (d*conjugateBudget) (unit t) := by
  let x := TwistThetaOrdinaryGaussFourier.data d p (monus d one)
  let y := pairT d p
  have positive := le_trans Common.one_le_two hd.andE₁
  have rows : Γ ⊢[PRAAx] distanceBounded (sum frequencyBody d x) (sum (pointBody gaussBody) d y)
      (d*conjugateBudget) (unit t) := by
    ipra_qsum_dist conjugateBudget (unit t) [hi] with [positive,late]
      using [x,y,subst_budget,subst_unit,subst_phasePrecisionFloor,TwistThetaOrdinaryGaussFourier.subst_data]
    ipra_scope i sh Δ
    let d' := sh d
    let p' := sh p
    let t' := sh t
    rw [point_body_at]
    have read := point_congr (gauss_entry_at (Γ := Δ) d' p' i)
    simpa only [subst_budget,d',p',t',i,sh,Syn.shift] using
      (distance_congr (frequency_at d' p' (monus d' one) i).eqSymm read.eqSymm (.eqRefl _) (.eqRefl _)
        (reflected_entry d' p' i t' positive hi late))
  exact distance_congr (ordinary_fourier_identity d p (monus d one) hd odd) (point_sum gaussBody d y).eqSymm
    (.eqRefl _) (.eqRefl _) rows

#print axioms reflected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticGaussReflection
