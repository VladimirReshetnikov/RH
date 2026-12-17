import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedList
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaWeights

/-! # Local bounds for every sampled polynomial address

The address reduction uses the list length plus one. The extra
address reads the final stored entry of a nonempty list, so one
coefficient bound covers every table and the two scalar factors. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialDeterminantTerms (subst_cell)
open TerminalLatticeCyclic (normalized)

export LeanProofs.IPRA.Analysis.RationalWeightedLocal (listBounds subst_listBounds listBounds_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a L m : PTm n}

theorem polynomial_bound (i : PTm n) (hL : Γ ⊢[PRAAx] le one (length L))
    (src : Γ ⊢[PRAAx] listBounds p a L m) :
    Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p a (polynomial L i) m :=
  RationalWeightedLocal.list_entry _ hL src

theorem normalized_bound (i : PTm n) (hL : Γ ⊢[PRAAx] le one (length L))
    (src : Γ ⊢[PRAAx] listBounds p a L m) :
    Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p a (normalized (polynomial L i) m) m :=
  RationalWeightedLocal.normalized_coefficients (polynomial_bound i hL src)

theorem table_bounds (U h k : PTm n) (hL : Γ ⊢[PRAAx] le one (length L))
    (src : Γ ⊢[PRAAx] listBounds p a L m) :
    Γ ⊢[PRAAx] tableBounds p a L m U h k := by
  unfold tableBounds tableRowBounds
  ipra_enter [_hi,_hj] with [hL,src] using [subst_length,subst_listBounds,subst_polynomial,
    subst_cell,RationalWeightedLocal.subst_coefficients]
  exact polynomial_bound _ hL src

#print axioms normalized_bound
#print axioms table_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
