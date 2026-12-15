import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeWord

/-! Check the bounded coefficient support of a Kronecker polynomial.
Outside the stored horizon the reader already returns zero. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_outside)
open GaussianRationalHorner (qzero subst_qzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def degreeSupport (P J T U k : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift J)) ⟶
    neg (exponentCoefficient (Syn.shift P) (Syn.shift J) (var 0) ≐ qzero) ⟶
    degreeWord (Syn.shift T) (Syn.shift U) (var 0) (Syn.shift k))
ipra_subst degreeSupport [Syn.shift_subst,Syn.subst_shift,subst_degreeWord,
  subst_exponentCoefficient,subst_qzero]

theorem degree_support_at (P J T U k e : PTm n)
    (support : Γ ⊢[PRAAx] degreeSupport P J T U k)
    (live : Γ ⊢[PRAAx] neg (exponentCoefficient P J e ≐ qzero)) :
    Γ ⊢[PRAAx] degreeWord T U e k := by
  ipra_cases (lt_or_le J e) as [out,inside] with [support,live]
  · exact .botE _ (live.impE (exponent_outside _ _ _ out))
  · have he := Order.lt_succ_of_le inside
    ipra_elim support at e with [he,live] using [degreeSupport,subst_degreeWord,
      subst_exponentCoefficient,subst_qzero]

theorem degree_support_tail (P J T U k e : PTm n)
    (support : Γ ⊢[PRAAx] degreeSupport P J T U k)
    (room : Γ ⊢[PRAAx] le k T) (large : Γ ⊢[PRAAx] le (pw (succ T) U) e) :
    Γ ⊢[PRAAx] exponentCoefficient P J e ≐ qzero := by
  ipra_cases (eq_or_ne (exponentCoefficient P J e) qzero) as [z,live] with [support,room,large]
  · exact z
  · have bound := degree_word_bound _ _ _ _ (degree_support_at _ _ _ _ _ _ support live) room
    exact .botE _ (lt_irrefl e _ (le_trans bound large))

#print axioms degree_support_at
#print axioms degree_support_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
