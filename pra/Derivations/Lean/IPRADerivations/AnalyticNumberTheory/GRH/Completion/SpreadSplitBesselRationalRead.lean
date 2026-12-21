import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPrimeRational

/-! Evaluate the rational reference directly on the group word.
Its value is zero off the support. On the support only the zero
test for the chain phase enters. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension subst_dimension)
open LeanProofs.IPRA.Analysis
open SpreadGramError (subst_inner)
open SpreadMatrixTrace (subst_tr)
open GaussianRationalNaturalScale (subst_naturalPoint)
open GaussianRationalHorner (subst_qadd subst_qmul)
open GaussianRationalConjugation (subst_point)
open GaussianRationalMetric (subst_qsub)
open GaussianPositiveRealArithmetic (subst_positive)
open SpreadClassMass (unitPhase subst_unitPhase)
open SpreadSingular (groupWord subst_groupWord)
open SpreadDualVolume (upper subst_upper)
open SpreadKrylov (cut subst_cut)
open GaussianRationalHorner (qzero subst_qzero)
open SpreadSplit.Dilation (key slot phase subst_slot subst_phase subst_key)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rationalAt (p r k s i : PTm n) :=
  let w := groupWord p (dimension r k) s i
  cut (slot p r k s w) (pw p (upper r k*s)) (unitPhase p zero (phase p r k s w)) qzero

ipra_subst rationalAt [pw,subst_ap2]

theorem rational_at (p r k s y i : PTm n) :
    Γ ⊢[PRAAx] inst2 normalizedPhase i (key p r k s y) ≐ rationalAt p r k s i := by
  let N := dimension r k
  have e := Dilation.lookup (Γ := Γ) p r k s i
  refine (extension_at blockDigits blockReader p N s (upper r k*s)
    (chainForm p r k s) (blockParams r k s) y i).eqTrans ?_
  ipra_rw [e.andE₂,e.andE₁] using [subst_cut,subst_unitPhase]

theorem rational_value_at (p r k s K P y : PTm n) :
    Γ ⊢[PRAAx] rationalValue p r k s K P ≐
      pairing normalizedPhase (survivors p (dimension r k) s) K P (key p r k s y) := by
  unfold rationalValue pairing
  refine SpreadClassMass.inner_eq _ _ _ _ _ _ _ _ _ (.allI (.impI (.eqRefl _))) ?_
  unfold SpreadClassMass.matchesAt
  ipra_enter [_hi] using [subst_key]
  exact (rational_at _ _ _ _ _ _).eqTrans (rational_at _ _ _ _ _ _).eqSymm

#print axioms rational_at
#print axioms rational_value_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
