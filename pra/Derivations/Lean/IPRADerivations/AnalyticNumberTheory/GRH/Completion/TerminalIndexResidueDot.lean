import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexResidueRational

/-! Replace both rectangular stacks by congruent entries. Apply the
same reduction to the running dot product after each additional row. -/

set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open TerminalCrossGram (gram)

export RationalMonicResidues (line entries subst_line subst_entries read dots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem gram_entry (F m P Q A B d h k i j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (x : Γ ⊢[PRAAx] entries F m P A d h k) (y : Γ ⊢[PRAAx] entries F m Q B d h k)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] image F m (cell (gram P Q d h k) i j) (d+d) ≐
      image F m (cell (gram A B d h k) i j) (d+d) :=
  RationalMonicResidues.cross_entry _ _ _ _ _ _ _ _ _ _ _ _ hm x y hi hj

#print axioms gram_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues
