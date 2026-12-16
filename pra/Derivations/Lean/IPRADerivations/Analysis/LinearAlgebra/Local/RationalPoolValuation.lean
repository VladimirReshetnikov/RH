import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedClearing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoordinateGain
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIndependentColumns

/-! # Pricing independent columns before selection

The pool may have more columns than rows and arbitrary relations.
At shift b the first u accepted columns contribute at least u·b
minus the clearing cost of the entire scaled pool. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalLocalLattice (rowLatticeVal)
open RationalLocalOptimalCarry (optCarryCost)
open RationalLocalDefect (optCarryGain optCarryGain_le_rowLatticeVal)
open RationalOrthogonalBasis (completeBasis_rank_eq_m completeBasisGain)
open RationalGramDefect (coordinate_gain)
open RationalSelectedColumns (selected_carry_cost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def poolGain (p W m k u : PTm n) (b : ZT n) :=
  ZT.ofNat u*b - ZT.ofNat (optCarryCost p W m k b)

theorem pool_gain_le_value (p H W m k u : PTm n) (b : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (sym : Γ ⊢[PRAAx] symmetric H m)
    (piv : Γ ⊢[PRAAx] positivePivots H m)
    (enough : Γ ⊢[PRAAx] le u (selectedRank H W m k)) :
    Γ ⊢[PRAAx] zle (poolGain p W m k u b)
      (rowLatticeVal p (selectedBlock H W m k u) m u) := by
  let V := selectedBlock H W m k u
  have data := select_prefix H W m k u sym piv enough
  have cost : Γ ⊢[PRAAx] le (optCarryCost p V m u b) (optCarryCost p W m k b) :=
    selected_carry_cost p _ W m zero _ u k b hp data.andE₂
  have rank := (coordinate_gain p H V m u hp sym piv data.andE₁).andE₁
  have dim := (completeBasis_rank_eq_m H V m u sym piv data.andE₁).andE₂.andE₁
  have size := le_congr (.eqRefl _) dim.eqSymm (le_add_right u (completeBasisGain H V m u))
  have gain := optCarryGain_le_rowLatticeVal p V m u b hp size rank
  unfold optCarryGain at gain
  unfold poolGain
  change Γ ⊢[PRAAx] zle _ (rowLatticeVal p V m u)
  ipra_zle zsl gain + sl cost

#print axioms pool_gain_le_value

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
