import IPRADerivations.Combinatorics.WeightedTests.SpreadWeightedFibers

/-! # A uniform bound on the mass of each fiber

Assign one label to each input. If every label lies below `J` and
each fiber has weight at most `a`, the total weight is at most `J*a`.
The label and the weight may use different parameters. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)

variable {n : ℕ} {Γ : List (Fm PTm n)} {tag W : PTm 2} {N J z x a j : PTm n}

def massBound (tag W : PTm 2) (N J z x a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    le (mass tag W (Syn.shift N) (var 0) (Syn.shift z) (Syn.shift x)) (Syn.shift a))

ipra_subst massBound [Syn.shift_subst,Syn.subst_shift,subst_mass]

theorem massBound_at (bound : Γ ⊢[PRAAx] massBound tag W N J z x a)
    (hj : Γ ⊢[PRAAx] lt j J) :
    Γ ⊢[PRAAx] le (mass tag W N j z x) a := by
  ipra_elim bound at j with [hj] using [massBound,subst_mass]

theorem sum_le_of_mass_bound (range : Γ ⊢[PRAAx] covers tag N J z)
    (bound : Γ ⊢[PRAAx] massBound tag W N J z x a) :
    Γ ⊢[PRAAx] le (ap2 (sumF W) N x) (J*a) := by
  refine le_congr (partition tag W N J z x range) (.eqRefl _) ?_
  ipra_sum_lin on J [hj] with [bound] using [subst_massBound]
  ipra_rw [body_at]
  exact massBound_at bound hj

#print axioms sum_le_of_mass_bound

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
