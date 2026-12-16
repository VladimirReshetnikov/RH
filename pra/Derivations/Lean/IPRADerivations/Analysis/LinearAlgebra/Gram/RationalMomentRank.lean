import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCutInputs

/-! # Mixed entries with a bound on both terms at rank zero

It suffices to put the two terms in the minor case. Their actual
vanishing, when available for trace forms, implies this condition. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rankedEntry (r : PairRow n) :=
  r.mixedEntry ⋏ (r.rank ≐ zero ⟶
    le r.x.cut.term (pw r.N r.f*r.x.cut.minor) ⋏ le r.y.cut.term (pw r.N r.f*r.y.cut.minor))

theorem ranked_of_vanishing {r : PairRow n}
    (entry : Γ ⊢[PRAAx] r.mixedEntry)
    (off : Γ ⊢[PRAAx] r.rank ≐ zero ⟶ (r.x.cut.term ≐ zero ⋏ r.y.cut.term ≐ zero)) :
    Γ ⊢[PRAAx] r.rankedEntry := by
  refine .andI entry (.impI ?_)
  have z := off.wk.impE Prf.hyp0
  exact .andI (le_congr z.andE₁.eqSymm (.eqRefl _) (zero_le _))
    (le_congr z.andE₂.eqSymm (.eqRefl _) (zero_le _))

def rankedTable (p : PairRow 2) (J u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶ (p.read (var 0) (Syn.shift u)).rankedEntry)

theorem mixed_of_ranked {p : PairRow 2} {J u : PTm n}
    (ok : Γ ⊢[PRAAx] p.rankedTable J u) :
    Γ ⊢[PRAAx] p.mixedTable J u :=
  .allI (.impI (ok.allOpen.wk.impE Prf.hyp0).andE₁)

#print axioms ranked_of_vanishing
#print axioms mixed_of_ranked

end LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow
