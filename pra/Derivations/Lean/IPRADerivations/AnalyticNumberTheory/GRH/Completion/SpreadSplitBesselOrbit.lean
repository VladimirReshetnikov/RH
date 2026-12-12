import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselUnscale

/-! Recover the uncorrected comparison for the split level from
a moment bound on the original table of errors. The selected rows
only need to be translates of the ordered residual at the original
normalization, before symmetrization or correction of the trace. -/

set_option autoImplicit false
set_option maxHeartbeats 255000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap)
open GaussianPositiveRealArithmetic (positive_congr)
open SpreadClassPairing (combination coeff)
open SpreadGramError (centered sub_congr)
open SpreadMatrixCompression renaming energy → massSq
open SpreadOrthogonalProjector (gram)
open SpreadClassMass (price)
open SpreadProjectionPairing (orthogonal)
open SpreadInducedAction (coisometry)
open SpreadRepeatedEnergy (translated)
open SpreadLevelScale (coefficient)
open SpreadRamifiedBudget (accuracy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ordered (U : PTm 2) (G b P z d M X : PTm n) :=
  let B := combination coeff U G d (pairT (coefficient b) P) z
  let c := num 16*d
  centered (gram X M d) (dilate B d (c+c)) d (accuracy b*accuracy b)

theorem before_of_orbit (U V : PTm 2) (G b P z d M X Q R F N J y : PTm n)
    (hb : Γ ⊢[PRAAx] le two b) (hd : Γ ⊢[PRAAx] le one d) (hj : Γ ⊢[PRAAx] le one J)
    (hp : Γ ⊢[PRAAx] orthogonal Q N) (hr : Γ ⊢[PRAAx] coisometry R J N)
    (budget : Γ ⊢[PRAAx] price (J*d) (pw b (num 12)) (massSq F N (d*d))) :
    let Z := rightMap R (rightMap Q F N N (d*d)) J N (d*d)
    (Γ ⊢[PRAAx] translated V Z (ordered U G b P z d M X) J d y) →
    (Γ ⊢[PRAAx] before U G (coefficient b) P z d M X) := by
  intro Z rows
  let B := combination coeff U G d (pairT (coefficient b) P) z
  let c := num 16*d
  have h := projected V b d Q R F N J y _ hb hd hj hp hr budget rows
  have eq := SpreadMatrixCompression.energy_eq (unscale (gram X M d) (dilate B d (c+c)) b d
    (le_trans (Common.one_le_succ one) hb))
  exact hermitian_budget _ _ _ hd (balance X B M d (num 32) c hd (by ipra_le!))
    (positive_congr (sub_congr (.eqRefl _) eq) h)

#print axioms before_of_orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
