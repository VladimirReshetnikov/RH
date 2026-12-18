import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicLine.Levels
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicLine.Relation

/-!
# The initial point furnished by a line norm relation

A factorization on torsion points alone gives the original
evaluation estimate for a multivariate group-ring element.
Select a single lower-level root for all factors and use that
same root in the norm relation, so the comparison is exact.
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicLine

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open CyclotomicAverage (node subst_node)
open CyclotomicMultivariate (initial sourceCost)
open PrimePowerGauss (denom)
open RationalCyclotomicLattice (action)
open RationalMatrixHorner.Multivariate (integralPolynomial)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H A N F β P s d e G s₀ C B : PTm n}

def point (p U m H A N F β s s₀ C B : PTm n) :=
  let h := height p U m H A N F β s₀ C B
  let i := column p U m H A N F β s₀ C h
  axis m (node p U m H h i) s
ipra_subst point [subst_axis,subst_node,subst_height,subst_column]

theorem source_bound (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (hN : Γ ⊢[PRAAx] le two N)
    (hs : Γ ⊢[PRAAx] le one s₀) (hC : Γ ⊢[PRAAx] le one C)
    (hf : Γ ⊢[PRAAx] le F s₀) (hb : Γ ⊢[PRAAx] valLE β (valFin B one))
    (large : Γ ⊢[PRAAx] le (auxiliary p s₀ C B) H) (order : Γ ⊢[PRAAx] le (auxiliary p s₀ C B) G)
    (v : Γ ⊢[PRAAx] family p U m H A N F β)
    (x : Γ ⊢[PRAAx] integralPolynomial p m P d)
    (a : Γ ⊢[PRAAx] normRelation p U m P s d A N F e G) :
    let X := point p U m H A N F β s s₀ C B
    Γ ⊢[PRAAx] initial p U m H X s one (slopeDen p s₀ C B) ⋏
      valLE (sourceCost p U m H P X s d) (valAdd β (CyclotomicTwists.half C)) := by
  have q := specialize hp u dim hN hs hC hf hb large v
  let h := height p U m H A N F β s₀ C B
  let i := column p U m H A N F β s₀ C h
  have t := node_initial s i hp u dim (le_of_lt (lt_of_lt_of_le q.andE₁ large))
    q.andE₁ (slope_bound p B hs hC)
  exact .andI t (valLE_trans (source_le_product hp u q.andE₁ large order a x t q.andE₂.andE₁)
    q.andE₂.andE₂)

#print axioms source_bound

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicLine
