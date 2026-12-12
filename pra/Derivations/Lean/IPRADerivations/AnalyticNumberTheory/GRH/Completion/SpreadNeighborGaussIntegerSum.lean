import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussIntegerRows

/-! Summing the three cleared integer channels reproduces exactly
the rounded Gaussian sum at denominator W². -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTable

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (represents represents_congr qadd qadd_represents qzero
  zero_represents subst_represents)
open GaussianRootAlgebra (equal_of_values re_add im_add)
open SpreadNeighborSeries (cycleBody orbitData subst_orbitData)
variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem start (D : PTm n) :
    Γ ⊢[PRAAx] represents qzero (signed zero zero zero) D := by
  refine represents_congr (.eqRefl _) ?_ (.eqRefl _) (zero_represents D)
  apply equal_of_values <;>
    simp only [ComplexLogarithmRemainder.zeroCode,ComplexLogarithmRemainder.eval_re_code,
      ComplexLogarithmRemainder.eval_im_code,ZT.toZ_ofNat,signed_real,signed_imag] <;>
    ipra_simps <;> ring

private theorem step {D z z' p p' r r' m m' : PTm n} (hd : Γ ⊢[PRAAx] le one D)
    (a : Γ ⊢[PRAAx] represents z (signed p r m) D)
    (b : Γ ⊢[PRAAx] represents z' (signed p' r' m') D) :
    Γ ⊢[PRAAx] represents (qadd z z') (signed (p+p') (r+r') (m+m')) D := by
  refine represents_congr (.eqRefl _) ?_ (.eqRefl _) (qadd_represents _ _ _ _ _ hd a b)
  apply equal_of_values <;>
    simp only [re_add,im_add,signed_real,signed_imag,Q.mk_add,map_add] <;> ring

theorem collect (Q W : PTm 1) (q α a x N : PTm n)
    (hw : Γ ⊢[PRAAx] le one (inst1 W x)) :
    let y := orbitData q α a x
    Γ ⊢[PRAAx] represents (sum (cycleBody (entry Q W)) N y)
      (signed (ap2 (sumF (cycleBody (positive Q W))) N y)
        (ap2 (sumF (cycleBody (imaginary Q W))) N y) (ap2 (sumF (cycleBody (negative W))) N y))
      (inst1 W x*inst1 W x) := by
  dsimp only
  ipra_induct N (⟨trivial,trivial⟩) using [subst_signed,subst_represents,subst_sum,
    subst_orbitData,subst_inst1]
  · ipra_rw [GaussianRationalFiniteSum.sum_zero,sum_zero,sum_zero,sum_zero]
      using [subst_signed,subst_represents]
    exact start _
  · ipra_step [ih] with [hw] using [subst_signed,subst_represents,subst_sum,
      subst_orbitData,subst_inst1]
    ipra_rw [GaussianRationalFiniteSum.sum_succ,sum_succ',sum_succ',sum_succ']
      using [subst_signed,subst_represents]
    exact step (Common.one_le_mul _ _ hw hw) ih (orbit_represents _ _ _ _ _ _ _ hw)

#print axioms collect

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTable
