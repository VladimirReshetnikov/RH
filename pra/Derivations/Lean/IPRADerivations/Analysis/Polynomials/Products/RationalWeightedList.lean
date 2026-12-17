import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedLocal
import IPRADerivations.Foundations.SequenceEntries

/-! # A common local weight on a list of rational polynomials

For a nonempty list the final stored polynomial also covers all
indices at or beyond the decoded length. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalWeightedLocal

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_at_end)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a L m i : PTm n}

def listBounds (p a L m : PTm n) :=
  Fm.all (lt (var 0) (length (Syn.shift L)) ⟶
    coefficients (Syn.shift p) (Syn.shift a) (entry (Syn.shift L) (var 0)) (Syn.shift m))

ipra_subst listBounds [Syn.shift_subst,Syn.subst_shift,subst_length,subst_coefficients,subst_entry]

theorem listBounds_at (src : Γ ⊢[PRAAx] listBounds p a L m) (hi : Γ ⊢[PRAAx] lt i (length L)) :
    Γ ⊢[PRAAx] coefficients p a (entry L i) m := by
  ipra_elim src at i with [hi] using [listBounds,subst_length,subst_coefficients,subst_entry]

theorem list_entry (i : PTm n) (hL : Γ ⊢[PRAAx] le one (length L))
    (src : Γ ⊢[PRAAx] listBounds p a L m) :
    Γ ⊢[PRAAx] coefficients p a (entry L i) m := by
  ipra_cases (lt_or_le i (length L)) as [inside,beyond] with [hL,src]
  · exact listBounds_at src inside
  have last := Common.pos_of_one_le hL
  have same := entry_at_end (le_trans beyond (le_succ_self i))
    (le_congr (.eqRefl _) last (le_refl _))
  ipra_rw [same] using [subst_coefficients]
  exact listBounds_at src (Common.pred_lt last)

#print axioms list_entry

end LeanProofs.IPRA.Analysis.RationalWeightedLocal
