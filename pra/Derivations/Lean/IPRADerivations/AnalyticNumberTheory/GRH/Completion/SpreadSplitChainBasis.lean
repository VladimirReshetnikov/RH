import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovOrbitChange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitChainUnits

/-! For an accepted basis, test only the change of matrix and the
initial vector. The full coordinate table is computed, and the
level and leading conditions follow for the normalized chain. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def change (F : PTm 2) (U X : PTm 3) (v : PTm 2) (p r k s d g l z x : PTm n) :=
  inst2 F zero x ≐ chainData p r k s d g l ⋏ chainBit p r k s d g ≐ one ⋏
  intertwines U X (chainTable F) p (dimension r k) z x ⋏ starts U v p (dimension r k) z x

ipra_subst change [SpreadKrylov.subst_intertwines,SpreadKrylov.subst_starts]

theorem chain_basis (F : PTm 2) (U X : PTm 3) (v : PTm 2) (p r k s d g l q a : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hl : Γ ⊢[PRAAx] lt l s)
    (input : let z := SpreadKrylov.args p (dimension r k) (r+r) q
      Γ ⊢[PRAAx] change F U X v p r k s d g l z (pairT a z)) :
    let z := SpreadKrylov.args p (dimension r k) (r+r) q
    Γ ⊢[PRAAx] basisData U X (chainTable F) v (SpreadKrylov.orbit U v) (levelTable F) (scalarTable F)
      p (dimension r k) (r+r) z (pairT a z) := by
  dsimp only [change] at input
  ipra_rcases input as ⟨src,pass,eq,init⟩
  have flag := chain_flag _ _ _ _ _ _ _ _ _ src hp hl pass
  have last := (chain_levels _ _ _ _ _ _ _ _ _ src).andE₁
  exact .andI eq (.andI (orbit_coordinates _ _ _ _ _ _ _) (.andI flag
    (.andI last (orbit_leading _ _ _ _ _ _ _ _ _ init))))

theorem chain_fitted (F : PTm 2) (U X : PTm 3) (v : PTm 2) (p r k s d g l q a : PTm n)
    (pr : Γ ⊢[PRAAx] Primes.prime p) (hl : Γ ⊢[PRAAx] lt l s)
    (cols : Γ ⊢[PRAAx] columns X v p (dimension r k) (r+r) (SpreadKrylov.args p (dimension r k) (r+r) q))
    (input : let z := SpreadKrylov.args p (dimension r k) (r+r) q
      Γ ⊢[PRAAx] change F U X v p r k s d g l z (pairT a z)) :
    let z := SpreadKrylov.args p (dimension r k) (r+r) q
    Γ ⊢[PRAAx] fitted (chainTable F) (SpreadKrylov.orbit U v) (levelTable F) (scalarTable F)
      p (dimension r k) (r+r) r (pairT a z) := by
  have basis := chain_basis F U X v p r k s d g l q a pr.andE₁ hl input
  dsimp only [basisData] at basis
  ipra_rcases basis as ⟨eq,coords,flag,last,init⟩
  have steps := new_columns _ _ _ _ _ _ _ _ _ _ pr.andE₁ cols eq coords
  have units := scalar_units _ _ _ _ _ _ _ _ _ input.andE₁ pr
  have extra := (chain_levels _ _ _ _ _ _ _ _ _ input.andE₁).andE₂
  exact .andI (.andI flag (.andI last (.andI init (.andI steps units)))) extra

#print axioms chain_basis
#print axioms chain_fitted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
