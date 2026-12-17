import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMixedChange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexComputed

/-! # Determinant identity for a mixed change

The scalar attached to each auxiliary block contributes one factor
per auxiliary column. The volume and gamma identities absorb these
factors, leaving only the two selected determinants. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRowIndependence (transpose)
open TerminalCorrectedGram (Data)
open TerminalIndexSplit (paired identity identity_of_stacks leftChange rightChange
  subst_leftChange subst_rightChange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem mixed_identity (a : Data n) (k d P Q B X Y : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hk : Γ ⊢[PRAAx] le k a.columnCount)
    (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d)
    (v : Γ ⊢[PRAAx] paired a.F (twisted a P Q d).D a.D a.Z a.degree)
    (g : Γ ⊢[PRAAx] paired a.F a.G (residue a.modulus a.degree X d)
      (residue a.modulus a.degree Y d) a.degree) :
    Γ ⊢[PRAAx] identity a k (mixed P B X a.rowCount k a.columnCount d)
      (mixed Q B Y a.rowCount k a.columnCount d)
      (RationalConstantMatrix.padded (transpose B k k) k d) d (RationalConstantMatrix.padded B k d) d := by
  let A := RationalConstantMatrix.padded (transpose B k k) k d
  let C := RationalConstantMatrix.padded B k d
  have l := basis_factor a.modulus a.degree A k d X a.columnCount hm hk
  have r := basis_factor a.modulus a.degree C k d Y a.columnCount hm hk
  refine identity_of_stacks a k (pad P d a.rowCount a.columnCount)
    (pad Q d a.rowCount a.columnCount) _ _ A d C d (basis A k d X a.columnCount) d
    (basis C k d Y a.columnCount) d _ _ hm v g l r ?_ ?_
  · ipra_rw [hw] using [subst_leftChange]
    exact mixed_left P B X a.rowCount k a.columnCount d hk
  · ipra_rw [hw] using [subst_rightChange]
    exact mixed_right Q B Y a.rowCount k a.columnCount d hk

#print axioms mixed_identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
