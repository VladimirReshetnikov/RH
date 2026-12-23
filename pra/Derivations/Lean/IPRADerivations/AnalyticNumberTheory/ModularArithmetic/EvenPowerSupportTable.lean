import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ClassOneMarks
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.EvenPowerSupport
import IPRADerivations.Foundations.NonzeroEntries

/-! # Restricting row codes to an even-power orbit

Retain the full row code at every supported label. The nonzero
indicator then has the desired product form. For a positive
search length, restriction preserves each code on class one. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.EvenPowerSupport

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations
open ClassOneMarks (coversMarks liveSite liveMask markedCount markedBody marked_at markedMask)
open ReducedResidues (label subst_label)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def row : PTm 2 :=
  let y := fstT (var 1)
  let z := sndT (var 1)
  support (fstT y) (sndT y) (fstT z) (label (fstT (sndT z)) (var 0)) *
    entry (sndT (sndT z)) (var 0)

def supportTable (p q e D A : PTm n) :=
  sequence row (phi D) (pairT (pairT p q) (pairT e (pairT D A)))
ipra_subst supportTable [subst_sequence,phi]

theorem table_at (p q e D A s : PTm n) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] entry (supportTable p q e D A) s ≐
      support p q e (label D s)*entry A s := by
  unfold supportTable
  refine (sequence_decode _ hs).eqTrans ?_
  ipra_eval [row,subst_support,subst_label,subst_entry]

def markedSupport (p q e x a : PTm n) := support p q e x*monus one (eqb a zero)
ipra_subst markedSupport [subst_support]

theorem marked_support_at (p q e D A s : PTm n) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] monus one (eqb (entry (supportTable p q e D A) s) zero) ≐
      markedSupport p q e (label D s) (entry A s) :=
  NonzeroEntries.masked (entry A s) (support_bit _ _ _ _) (table_at p q e D A s hs)

def supportCount (p q e D A : PTm n) := NonzeroEntries.count (supportTable p q e D A) (phi D)
ipra_subst supportCount [NonzeroEntries.subst_count,subst_supportTable,phi]

theorem count_le (p q e D A : PTm n) :
    Γ ⊢[PRAAx] le (supportCount p q e D A) (phi D) :=
  NonzeroEntries.count_le _ _

theorem table_on_class (p q e D A s : PTm n) (hs : Γ ⊢[PRAAx] lt s (phi D))
    (he : Γ ⊢[PRAAx] le one e) (hit : Γ ⊢[PRAAx] rem (label D s) q ≐ rem one q) :
    Γ ⊢[PRAAx] entry (supportTable p q e D A) s ≐ entry A s :=
  (table_at p q e D A s hs).eqTrans
    ((congrMul (support_one _ _ _ _ he hit) (.eqRefl _)).eqTrans (one_mul _))

theorem support_covers (p q e D A M : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (cover : Γ ⊢[PRAAx] coversMarks q D A M) :
    Γ ⊢[PRAAx] coversMarks q D (supportTable p q e D A) M := by
  unfold coversMarks at cover ⊢
  ipra_enter [hs] with [he] using [subst_supportTable,phi]
  ipra_scope s sh Δ shifting [p,q,e,D,A]
  have orig := cover.allOpen.wk.impE hs
  unfold liveSite liveMask
  ipra_rcases eq_or_ne (rem (label D' s) q') (rem one q') as hit | miss with [hs,he,orig]
  · ipra_rw [table_on_class p' q' e' D' A' s hs he hit] using [subst_eqb]
    exact orig
  · exact mul_eq_zero_of_left (mul_eq_zero_of_left (eqb_of_ne miss))

theorem marked_preserved (p q e D A : PTm n) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] markedCount q D (supportTable p q e D A) ≐ markedCount q D A := by
  unfold markedCount
  refine sum_congr_bounded markedBody markedBody _ _ (phi D) ?_
  ipra_enter [hs] with [he] using [subst_supportTable,phi]
  ipra_scope s sh Δ shifting [p,q,e,D,A]
  ipra_rw* [marked_at]
  unfold markedMask
  ipra_rcases eq_or_ne (rem (label D' s) q') (rem one q') as hit | miss with [hs,he]
  · ipra_rw [table_on_class p' q' e' D' A' s hs he hit] using [subst_eqb]
  · exact (mul_eq_zero_of_left (eqb_of_ne miss)).eqTrans (mul_eq_zero_of_left (eqb_of_ne miss)).eqSymm

#print axioms subst_supportTable
#print axioms table_at
#print axioms subst_markedSupport
#print axioms marked_support_at
#print axioms subst_supportCount
#print axioms count_le
#print axioms table_on_class
#print axioms support_covers
#print axioms marked_preserved

end LeanProofs.IPRA.AnalyticNumberTheory.EvenPowerSupport
