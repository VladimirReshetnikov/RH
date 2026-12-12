import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDiagonalSample

/-! Obtain all the scalar sample tests from the one trace
rule. The substitution of the actual lookup and residue is
independent of the scalar and takes place once per row. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension upper support subst_dimension subst_upper subst_support)
open SpreadKrylov (args subst_args word read_word subst_word)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.EigenvalueBound (mB_at sum_scale)
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero subst_qzero)
open SpreadClassMass (sampleAt subst_sampleAt)
open SpreadKrylov (cut cut_before cut_after subst_cut)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Dilation

private theorem check_congr (Y Z : PTm 2) (G p x y i B : PTm n) {u v a b : PTm n}
    (e : Γ ⊢[PRAAx] a ≐ b) (h : Γ ⊢[PRAAx] u ≐ v)
    (c : Γ ⊢[PRAAx] Phase.check Y selector Z G p x y i v b B) :
    Γ ⊢[PRAAx] Phase.check Y selector Z G p x y i u a B := by
  ipra_rw [e,h] using [Phase.subst_check]
  exact c

theorem row (Y Z : PTm 2) (p r k s d i : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] raw Y Z p r k s (key p r k s d))
    (hi : Γ ⊢[PRAAx] lt i (survivors p (dimension r k) s)) :
    Γ ⊢[PRAAx] Phase.row Y selector Z p r k s d i := by
  have e := lookup (Γ := Γ) p r k s i
  let N := dimension r k
  refine check_congr Y Z (survivors p N s) p (parameters p N s) (key p r k s d) i
    (pw p (upper r k*s)) e.andE₁ e.andE₂ ?_
  dsimp only [N,Phase.check]
  ipra_enter [hj] with [pr,h,hi] using [Fermat.subst_prime,subst_key,subst_raw,subst_survivors,
    subst_parameters,subst_dimension,subst_upper,subst_slot,subst_phase,subst_groupWord]
  exact sample Y Z _ _ _ _ _ _ _ pr hi hj h

theorem tests (Y Z : PTm 2) (p r k s d : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p)
    (law : Γ ⊢[PRAAx] Phase.tableLaw Z p (key p r k s d))
    (h : Γ ⊢[PRAAx] raw Y Z p r k s (key p r k s d)) :
    Γ ⊢[PRAAx] Phase.tests Y selector Z p r k s d := by
  refine .andI (selected _ _ _ _ _ _ pr) (.andI law ?_)
  ipra_enter [hi] with [pr,h] using [Fermat.subst_prime,subst_key,subst_raw,subst_survivors,
    subst_dimension,Phase.subst_row]
  exact row Y Z _ _ _ _ _ _ pr h hi

#print axioms row
#print axioms tests

end Dilation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
