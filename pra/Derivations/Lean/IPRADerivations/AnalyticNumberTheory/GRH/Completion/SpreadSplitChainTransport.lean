import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitChainBasis

/-! Use a common original orbit for the reference chosen by the
first vector, the reference chosen by the pair of endpoints, and
the current basis. Both reference indices can vary. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension subst_dimension)
open SpreadKrylov (starts intertwines basisData columns fitted relative fixedLast composes
  orbit_coordinates orbit_leading relative_coordinates new_columns)
open SpreadKrylov (atVector reverseRows lastDual)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem chain_at_vector (F : PTm 2) (U X : PTm 3) (v A : PTm 2) (p r k s d g h l q a i : PTm n)
    (pr : Γ ⊢[PRAAx] Primes.prime p) (hl : Γ ⊢[PRAAx] lt l s)
    (cols : Γ ⊢[PRAAx] columns X v p (dimension r k) (r+r) (SpreadKrylov.args p (dimension r k) (r+r) q))
    (rows : Γ ⊢[PRAAx] reverseRows X A p (dimension r k) (r+r) (SpreadKrylov.args p (dimension r k) (r+r) q))
    (ref : let z := SpreadKrylov.args p (dimension r k) (r+r) q
      Γ ⊢[PRAAx] change F U X v p r k s d g l z (pairT a z))
    (dual : let z := SpreadKrylov.args p (dimension r k) (r+r) q
      Γ ⊢[PRAAx] lastDual A U (dimension r k) (r+r) (pairT (r+r) z) (pairT a z))
    (cur : let z := SpreadKrylov.args p (dimension r k) (r+r) q
      Γ ⊢[PRAAx] change F U X v p r k s d h l z (pairT i z)) :
    let z := SpreadKrylov.args p (dimension r k) (r+r) q
    Γ ⊢[PRAAx] atVector U X (chainTable F) v (SpreadKrylov.orbit U v) (levelTable F)
      (scalarTable F) A p (dimension r k) (r+r) z (pairT a z) i := by
  have base := chain_basis F U X v p r k s d g l q a pr.andE₁ hl ref
  have here := chain_basis F U X v p r k s d h l q i pr.andE₁ hl cur
  have unit := scalar_units _ _ _ _ _ _ _ _ _ ref.andE₁ pr
  have same := shared_product _ _ _ _ _ _ _ _ _ _ _ pr.andE₁ cur.andE₁ ref.andE₁
  exact .andI cols (.andI rows (.andI base (.andI dual (.andI unit (.andI here same)))))

theorem chain_relative (F : PTm 2) (U X R : PTm 3) (v : PTm 2) (p r k s d g h l q a i : PTm n)
    (pr : Γ ⊢[PRAAx] Primes.prime p) (hl : Γ ⊢[PRAAx] lt l s)
    (ref : let z := SpreadKrylov.args p (dimension r k) (r+r) q
      Γ ⊢[PRAAx] inst2 F zero (pairT a z) ≐ chainData p r k s d g l)
    (cur : let z := SpreadKrylov.args p (dimension r k) (r+r) q
      Γ ⊢[PRAAx] change F U X v p r k s d h l z (pairT i z))
    (eq : let z := SpreadKrylov.args p (dimension r k) (r+r) q
      Γ ⊢[PRAAx] intertwines R (chainTable F) (chainTable F) p (dimension r k) (pairT a z) (pairT i z))
    (mat : let z := SpreadKrylov.args p (dimension r k) (r+r) q
      Γ ⊢[PRAAx] composes R U p (dimension r k) (pairT a z) (pairT i z))
    (last : let z := SpreadKrylov.args p (dimension r k) (r+r) q
      Γ ⊢[PRAAx] fixedLast R p (dimension r k) (r+r) (pairT i z)) :
    let z := SpreadKrylov.args p (dimension r k) (r+r) q
    let b := SpreadKrylov.orbit U v
    Γ ⊢[PRAAx] relative R (chainTable F) (chainTable F) b b (levelTable F) (scalarTable F)
      p (dimension r k) (r+r) r (pairT a z) (pairT i z) := by
  have basis := chain_basis F U X v p r k s d h l q i pr.andE₁ hl cur
  have coord := relative_coordinates R U v _ _ _ _ _ _ pr.andE₁ mat
  have extra := (chain_levels _ _ _ _ _ _ _ _ _ cur.andE₁).andE₂
  have unit := scalar_units _ _ _ _ _ _ _ _ _ cur.andE₁ pr
  have same := shared_scalars _ _ _ _ _ _ _ _ _ _ _ cur.andE₁ ref
  exact .andI (.andI eq (.andI coord basis.andE₂.andE₂))
    (.andI extra (.andI last (.andI unit same)))

#print axioms chain_at_vector
#print axioms chain_relative

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
