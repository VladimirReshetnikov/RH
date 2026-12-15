import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianRationalFiberVandermonde
import IPRADerivations.Foundations.SequenceEntries

/-! # Equality of constructed table rows from their cells -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem table_rows_equal (f g : PTm 3) (a b N x y r s : PTm n)
    (hr : Γ ⊢[PRAAx] lt r a) (hs : Γ ⊢[PRAAx] lt s b)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      entry (Syn.shift (entry (table f a N x) r)) (var 0) ≐
      entry (Syn.shift (entry (table g b N y) s)) (var 0))) :
    Γ ⊢[PRAAx] entry (table f a N x) r ≐ entry (table g b N y) s := by
  have left := table_row f a N x r hr
  have right := table_row g b N y s hs
  refine left.eqTrans ((sequence_eq_of_entries _ _ _ _ _ ?_).eqTrans right.eqSymm)
  ipra_enter [hi]
  simpa only [Syn.shift,subst_row,row,Foundations.MasterCertificate.subst_sequence,subst_pairT] using
    (entry_congr left.shift.wk.eqSymm (.eqRefl _)).eqTrans
      ((h.allOpen.wk.impE hi).eqTrans (entry_congr right.shift.wk (.eqRefl _)))

#print axioms table_rows_equal

end LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde
