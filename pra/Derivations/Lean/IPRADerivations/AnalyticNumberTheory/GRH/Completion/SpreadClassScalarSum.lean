import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassTorus
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalUnitPermutation

/-! Reduce all complete scalar sums of a residue table to its
value at zero and one unweighted sum. The zero phase gives a
constant row. Each unit phase permutes the entire row. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qzero)
open GaussianRationalNaturalScale (naturalPoint natScale_as_product)
open GaussianRationalMonicReconstruction (spike spike_hit spike_miss)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalPermutationSum (mappedBody)
open GaussianRationalRiemannRefinement (constantBody constant_sum)
open UnitResiduePermutation (mulBody mul_body_at sum_permutation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem complete_scalar (Z : PTm 2) (d q : PTm 1) (x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 q x))
    (hd : Γ ⊢[PRAAx] inst1 d x ≐ zero ⋎ gcd (inst1 d x) (inst1 q x) ≐ one)
    (h0 : Γ ⊢[PRAAx] inst2 Z zero x ≐ naturalPoint one)
    (hz : Γ ⊢[PRAAx] sum Z (inst1 q x) x ≐ qzero) :
    Γ ⊢[PRAAx] sum (mappedBody Z (mulBody d q)) (inst1 q x) x ≐
      spike zero (naturalPoint (inst1 q x)) (inst1 d x) := by
  ipra_cases (eq_or_ne (inst1 d x) zero) as [hit,miss] with [hd,hq,h0,hz]
  · refine Prf.eqTrans ?_ (spike_hit _ _ _ hit).eqSymm
    refine Prf.eqTrans ?_ ((constant_sum (naturalPoint one) (inst1 q x)).eqTrans
      ((natScale_as_product _ _).eqTrans ?_))
    · ipra_qsum_congr [hj] with [hit,h0] using [subst_inst1]
      exact (congrInst2 Z ((congrAp2 remF ((congrMul hit (.eqRefl _)).eqTrans
        (zero_mul _)) (.eqRefl _)).eqTrans (rem_zero _)) (.eqRefl _)).eqTrans h0
    · unfold naturalPoint
      ipra_gauss_eq
  · have unit : neg (inst1 d x ≐ zero) :: Γ ⊢[PRAAx] gcd (inst1 d x) (inst1 q x) ≐ one := by
      ipra_cases hd as [hit,unit] with [miss]
      · exact .botE _ (miss.impE hit)
      · exact unit
    exact (sum_permutation Z d q x hq unit).eqTrans (hz.eqTrans (spike_miss _ _ _ miss).eqSymm)

theorem scalar_tail (Z : PTm 2) (d q : PTm 1) (x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 q x))
    (hd : Γ ⊢[PRAAx] inst1 d x ≐ zero ⋎ gcd (inst1 d x) (inst1 q x) ≐ one)
    (h0 : Γ ⊢[PRAAx] inst2 Z zero x ≐ naturalPoint one)
    (hz : Γ ⊢[PRAAx] sum Z (inst1 q x) x ≐ qzero) :
    Γ ⊢[PRAAx] qadd (naturalPoint one)
        (sum (shiftBody (mappedBody Z (mulBody d q))) (pred (inst1 q x)) x) ≐
      spike zero (naturalPoint (inst1 q x)) (inst1 d x) := by
  have h := complete_scalar Z d q x hq hd h0 hz
  have pos := Common.pos_of_two_le hq
  ipra_qsum_shift with [pos] at h
  refine (qadd_congr (Prf.eqSymm ?_) (.eqRefl _)).eqTrans h
  simp only [mul_body_at]
  exact (congrInst2 Z ((congrAp2 remF (mul_zero _) (.eqRefl _)).eqTrans
    (rem_zero _)) (.eqRefl _)).eqTrans h0

#print axioms scalar_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
