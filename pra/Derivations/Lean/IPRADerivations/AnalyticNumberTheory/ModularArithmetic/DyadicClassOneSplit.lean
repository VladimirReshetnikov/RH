import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ClassOneBitSplit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DyadicMarkedPowers
import IPRADerivations.Algebra.FiniteSeries.GapProgression

/-! # Counting the dyadic marks on class one

Any odd power congruent to minus one modulo q gives a permutation
of unit labels that preserves the class of one and exchanges the
dyadic bits. The size of that power is irrelevant to this count. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ClassOneMarks

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.PermutationTables (siteMap subst_siteMap)
open LeanProofs.IPRA.Algebra.FiniteSeries (positiveGaps positive_gap_at subst_positiveGaps)
open ModularArithmetic (negative_product)
open ReducedResidues (dyadicMarks subst_dyadicMarks forwardTable inverseTable
  forward_at inverse_at subst_forwardTable forward_congruence dyadic_pair unit_action_map)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem same_residue_of_hit {q D τ υ y : PTm n}
    (div : Γ ⊢[PRAAx] dvd q D) (hit : Γ ⊢[PRAAx] dvd q (y+one))
    (pair : Γ ⊢[PRAAx] dvd D (υ+τ*y)) :
    Γ ⊢[PRAAx] rem τ q ≐ rem υ q := by
  refine Division.rem_eq_of_add_mul_eq (i := quo (υ+τ*y) q) (j := quo ((y+one)*τ) q) ?_
  ipra_lc natEq (factor_of_dvd (dvd_mul_all τ hit)) - natEq (factor_of_dvd (dvd_trans_all div pair))

private theorem exchange_at (p q D k E r i s : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one) (hd : Γ ⊢[PRAAx] dvd q D)
    (small : Γ ⊢[PRAAx] neg (dvd (pw two k) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two k) D)
    (hit : Γ ⊢[PRAAx] dvd q (pw p (succ (two*i))+one))
    (hi : Γ ⊢[PRAAx] lt i r) (hs : Γ ⊢[PRAAx] lt s (phi D))
    (odd : Γ ⊢[PRAAx] entry E i ≐ succ (two*i)) :
    Γ ⊢[PRAAx] exchanges q D (dyadicMarks p D) (entry (forwardTable p D E r) i) s := by
  have route := forward_congruence p D E r i s hD cop hi hs
  have guard := dvd_congr (congrAdd (congrAp2 powF odd.eqSymm (.eqRefl p)) (.eqRefl one)) hit
  have same := same_residue_of_hit hd guard route.andE₂
  have flip := dyadic_pair p D E r i s k hD cop small large hi hs odd
  exact .andI (Common.congrEqb same (.eqRefl _)) (.impI flip.wk)

theorem dyadic_halves (p q D k i : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one) (hd : Γ ⊢[PRAAx] dvd q D)
    (small : Γ ⊢[PRAAx] neg (dvd (pw two k) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two k) D)
    (hit : Γ ⊢[PRAAx] dvd q (pw p (succ (two*i))+one)) :
    Γ ⊢[PRAAx] markedCount q D (dyadicMarks p D) ≐ liveCount q D (dyadicMarks p D) ⋏
      two*markedCount q D (dyadicMarks p D) ≐ ap2 (sumF ClassOneCount.body) D (pairT q D) := by
  let E := positiveGaps two (succ i)
  have hi : Γ ⊢[PRAAx] lt i (succ i) := le_refl _
  have perm : Γ ⊢[PRAAx] siteMap (entry (forwardTable p D E (succ i)) i)
      (entry (inverseTable p D E (succ i)) i) (phi D) := by
    ipra_rw [forward_at _ _ _ _ _ hi,inverse_at _ _ _ _ _ hi] using [subst_siteMap]
    exact unit_action_map _ _ _ hD (negative_product p D (entry E i) hD cop)
  refine count_halves q D _ _ _ perm ?_
  ipra_enter [hs] with [hD,cop,hd,small,large,hit,hi] using [E,subst_exchanges,subst_entry,
    subst_forwardTable,subst_positiveGaps,subst_dyadicMarks,phi,↓Gcd.subst_gcd,dvd,neg,rem,pw,two,one,subst_ap2]
  exact exchange_at _ _ _ _ _ _ _ _ hD cop hd small large hit hi hs (positive_gap_at _ _ _ hi)

/-- A larger set of marks can only improve the lower bound on the
number marked. Only coverage on class one is needed. -/
theorem dyadic_half_le (p q D k i M : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one) (hd : Γ ⊢[PRAAx] dvd q D)
    (small : Γ ⊢[PRAAx] neg (dvd (pw two k) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two k) D)
    (hit : Γ ⊢[PRAAx] dvd q (pw p (succ (two*i))+one))
    (cover : Γ ⊢[PRAAx] coversMarks q D M (dyadicMarks p D)) :
    Γ ⊢[PRAAx] le (ap2 (sumF ClassOneCount.body) D (pairT q D)) (two*markedCount q D M) :=
  le_congr (dyadic_halves p q D k i hD cop hd small large hit).andE₂
    (.eqRefl _) (mul_le_mul_left two (marked_mono cover))

#print axioms same_residue_of_hit
#print axioms dyadic_halves
#print axioms dyadic_half_le

end LeanProofs.IPRA.AnalyticNumberTheory.ClassOneMarks
