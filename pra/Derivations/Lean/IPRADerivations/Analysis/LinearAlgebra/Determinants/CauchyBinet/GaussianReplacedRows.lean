import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianInitialSelectors
import IPRADerivations.Foundations.SequenceLookupTactic

/-! # Changing one row of a prefix selector

The new row can also occur elsewhere in the selector. Only its
ambient bound is needed, even if the change reverses the order. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianInitialSelectors

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingMinorAction (selectionIn)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalArithmetic (select subst_select select_one select_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def replacedBody : PTm 2 :=
  select (eqb (var 0) (fstT (var 1))) (var 0) (sndT (var 1))

def replacedRows (h s r : PTm n) := sequence replacedBody h (pairT s r)

ipra_subst replacedRows [subst_sequence]

private theorem replaced_lookup (h s r i : PTm n) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] entry (replacedRows h s r) i ≐ select (eqb i s) i r := by
  ipra_seq hi [replacedBody,subst_select,subst_eqb]

theorem replaced_at (h s r : PTm n) (hs : Γ ⊢[PRAAx] lt s h) :
    Γ ⊢[PRAAx] entry (replacedRows h s r) s ≐ r :=
  (replaced_lookup h s r s hs).eqTrans (select_one _ _ _ (eqb_of_eq (.eqRefl s)))

theorem replaced_other (h s r i : PTm n) (hi : Γ ⊢[PRAAx] lt i h)
    (ne : Γ ⊢[PRAAx] neg (i ≐ s)) :
    Γ ⊢[PRAAx] entry (replacedRows h s r) i ≐ i :=
  (replaced_lookup h s r i hi).eqTrans (select_zero _ _ _ (eqb_of_ne ne))

theorem replaced_in (h s r m : PTm n) (hm : Γ ⊢[PRAAx] le h m)
    (hs : Γ ⊢[PRAAx] lt s h) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] selectionIn (replacedRows h s r) h m := by
  unfold selectionIn
  ipra_enter [hi] with [hm,hs,hr] using [subst_replacedRows]
  ipra_scope i _ _ shifting [h,s,r]
  ipra_cases eq_or_ne i s' as [hit,miss] with [hi,hm,hs,hr]
  · have e := (entry_congr (.eqRefl (replacedRows h' s' r')) hit).eqTrans (replaced_at h' s' r' hs)
    exact lt_congr e.eqSymm (.eqRefl _) hr
  · exact lt_congr (replaced_other h' s' r' i hi miss).eqSymm (.eqRefl _) (lt_of_lt_of_le hi hm)

#print axioms subst_replacedRows
#print axioms replaced_at
#print axioms replaced_other
#print axioms replaced_in

end LeanProofs.IPRA.Analysis.GaussianInitialSelectors
