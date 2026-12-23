import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.EvenPowerSupportTable
import IPRADerivations.Foundations.ShortExponent

/-! # The weighted count for a short power

The search length is i+1 and the short-power hypothesis is p^i < L.
If L ≤ p then the search tests only the original label. In this
case the full weighted count equals the class-one credit exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.EvenPowerSupport

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.LeastExponent
  (leastExponent short_large weighted_exponent weighted_exponent_add)
open ClassOneMarks (markedCount markedBody marked_at)
open ReducedResidues (label)
open ResidueMasks (classOneMask)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p i L N w a : PTm n}

theorem large_table (q D A s : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (short : Γ ⊢[PRAAx] lt (pw p i) L) (large : Γ ⊢[PRAAx] le L p)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] entry (supportTable p q (succ i) D A) s ≐
      classOneMask q (label D s)*entry A s := by
  refine (table_at p q (succ i) D A s hs).eqTrans (congrMul ?_ (.eqRefl _))
  ipra_rw [(short_large hp short large).andE₁] using [subst_support]
  exact support_at_one _ _ _

theorem large_marked_class (q D A s : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (short : Γ ⊢[PRAAx] lt (pw p i) L) (large : Γ ⊢[PRAAx] le L p)
    (hs : Γ ⊢[PRAAx] lt s (phi D))
    (live : Γ ⊢[PRAAx] neg (entry (supportTable p q (succ i) D A) s ≐ zero)) :
    Γ ⊢[PRAAx] rem (label D s) q ≐ rem one q := by
  have eq := large_table q D A s hp short large hs
  exact Common.eq_of_eqb_ne (.impI (live.wk.impE (eq.wk.eqTrans (mul_eq_zero_of_left .hyp0))))

theorem large_count (q D A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (short : Γ ⊢[PRAAx] lt (pw p i) L) (large : Γ ⊢[PRAAx] le L p) :
    Γ ⊢[PRAAx] supportCount p q (succ i) D A ≐ markedCount q D A := by
  unfold supportCount NonzeroEntries.count markedCount
  refine sum_congr_bounded NonzeroEntries.body markedBody _ _ (phi D) ?_
  ipra_enter [hs] with [hp,short,large] using [subst_supportTable,phi,pw,two,subst_ap2]
  ipra_scope s sh Δ shifting [q,D,A]
  ipra_rw [NonzeroEntries.body_at,marked_at]
  exact NonzeroEntries.masked (entry A' s) (Common.eqb_zero_or_one _ _)
    (large_table q' D' A' s hp short large hs)

theorem large_count_le (q D A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (short : Γ ⊢[PRAAx] lt (pw p i) L) :
    Γ ⊢[PRAAx] le L p ⟶ le (supportCount p q (succ i) D A) (markedCount q D A) :=
  .impI (le_congr (.eqRefl _) (large_count q D A hp.wk short.wk .hyp0) (le_refl _))

theorem weighted_count_exact (q D A w : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (short : Γ ⊢[PRAAx] lt (pw p i) L) (large : Γ ⊢[PRAAx] le L p) :
    Γ ⊢[PRAAx] p*L*leastExponent p L*w*supportCount p q (succ i) D A ≐
      p*L*w*markedCount q D A := by
  ipra_rw [(short_large hp short large).andE₂,large_count q D A hp short large]
  ipra_ring

theorem weighted_count (q D A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (short : Γ ⊢[PRAAx] lt (pw p i) L)
    (size : Γ ⊢[PRAAx] le (L*L*L) N) (weight : Γ ⊢[PRAAx] le (N*w) a) :
    Γ ⊢[PRAAx] le (p*L*leastExponent p L*w*supportCount p q (succ i) D A)
      (a*supportCount p q (succ i) D A+p*L*w*markedCount q D A) :=
  weighted_exponent hp size weight (large_count_le q D A hp short)

theorem weighted_count_add (q D A B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (short : Γ ⊢[PRAAx] lt (pw p i) L) (base : Γ ⊢[PRAAx] le p N)
    (size : Γ ⊢[PRAAx] le (L*L*L) N) (weight : Γ ⊢[PRAAx] le (N*w) a) :
    Γ ⊢[PRAAx] le (p*L*leastExponent p L*(w+B)*supportCount p q (succ i) D A)
      (phi D*(a+N*L*L*B)+p*L*w*markedCount q D A) :=
  weighted_exponent_add hp base size weight (count_le p q (succ i) D A)
    (large_count_le q D A hp short)

#print axioms large_table
#print axioms large_marked_class
#print axioms large_count
#print axioms large_count_le
#print axioms weighted_count_exact
#print axioms weighted_count
#print axioms weighted_count_add

end LeanProofs.IPRA.AnalyticNumberTheory.EvenPowerSupport
