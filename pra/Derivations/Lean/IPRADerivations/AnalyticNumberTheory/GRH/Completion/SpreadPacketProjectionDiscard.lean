import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionApproximation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitIdentity

/-! When the Gram matrix of a coisometry commutes with the packet action, the entire discarded-energy budget can be tested at the identity. An arbitrary reconstruction from the retained rows gives an upper bound on that loss. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalMetric (qsub)
open GaussianRationalHorner (qadd)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianPositiveRealArithmetic (positive positive_add positive_congr)
open SpreadPairingPositive (energy_positive)
open SpreadGramError (residual removed removed_energy sub_congr)
open SpreadMatrixCompression (energy energy_eq)
open SpreadInducedAction (coisometry subst_coisometry projection fixed_adjoint stable subst_stable
  commutes subst_commutes)
open SpreadOrthogonalProjector (gram subst_gram adjoint)
open SpreadSplit.RegularFrame (combinations)
open SpreadTranslatedUnitary (action step subst_action subst_step)
open SpreadTranslatedTable (translate subst_translate)
open SpreadProjectedOrbit (missing subst_missing discarded)
open SpreadPacketAction (removed_equal)
open HeckeColengthFiniteInvolution (boundedLeftInverse subst_boundedLeftInverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def errorBound (Q Y W v M d w : PTm n) :=
  positive (qsub (naturalPoint (d*w))
    (energy (residual Y (rightMap (adjoint Q v M) W M v d) M d) M d))

private theorem restore (x y z : PTm n) :
    Γ ⊢[PRAAx] qadd (qsub x y) z ≐ qsub x (qsub y z) := by ipra_gauss_eq

theorem missing_of_error (Q Y W v M d w : PTm n)
    (c : Γ ⊢[PRAAx] coisometry Q v M) (e : Γ ⊢[PRAAx] errorBound Q Y W v M d w) :
    Γ ⊢[PRAAx] missing Q Y v M d w := by
  let A := rightMap (adjoint Q v M) W M v d
  let Z := residual Y A M d
  let P := gram Q v M
  have t := combinations P (adjoint Q v M) W M v d (fixed_adjoint Q v M c)
  have a := (removed_energy P Z M d (projection _ _ _ c)).eqSymm.eqTrans
    (energy_eq (remove_approximation P Y A M d t))
  exact positive_congr ((restore _ _ _).eqTrans (sub_congr (.eqRefl _) a))
    (positive_add _ _ e (energy_positive (rightMap P Z M M d) M d))

theorem missing_at (S : PTm 3) (p q U : PTm 2) (Q G v M d y w g : PTm n)
    (c : Γ ⊢[PRAAx] coisometry Q v M)
    (a : Γ ⊢[PRAAx] action S p q U G M d y)
    (k : Γ ⊢[PRAAx] stable U (gram Q v M) G M y)
    (e : Γ ⊢[PRAAx] missing Q (translate S M d zero y) v M d w)
    (hg : Γ ⊢[PRAAx] lt g G) :
    Γ ⊢[PRAAx] missing Q (translate S M d g y) v M d w := by
  have u : Γ ⊢[PRAAx] boundedLeftInverse p q G (pairT g y) ⋏ step S p U G M d g y := by
    ipra_elim a at g with [hg] using [action,subst_step,subst_boundedLeftInverse]
  have t : Γ ⊢[PRAAx] commutes (inst2 U g y) (gram Q v M) M := by
    ipra_elim k at g with [hg] using [stable,subst_commutes,subst_gram]
  have b := removed_equal _ _ _ _ _ _ (projection _ _ _ c) u.andE₂.andE₁ t u.andE₂.andE₂.andE₁
  exact positive_congr (sub_congr (.eqRefl _) b.eqSymm) e

theorem discarded_of_error (S : PTm 3) (p q U : PTm 2) (Q G v M d y W w : PTm n)
    (c : Γ ⊢[PRAAx] coisometry Q v M)
    (a : Γ ⊢[PRAAx] action S p q U G M d y)
    (k : Γ ⊢[PRAAx] stable U (gram Q v M) G M y)
    (e : Γ ⊢[PRAAx] errorBound Q (translate S M d zero y) W v M d w) :
    Γ ⊢[PRAAx] discarded S Q G v M d y w := by
  have b := missing_of_error _ _ _ _ _ _ _ c e
  unfold discarded
  ipra_enter [hg] with [a,c,k,b] using [subst_action,subst_coisometry,subst_stable,subst_gram,
    subst_translate,subst_missing]
  exact missing_at _ _ _ _ _ _ _ _ _ _ _ _ c a k b hg

#print axioms missing_of_error
#print axioms missing_at
#print axioms discarded_of_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
