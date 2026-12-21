import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselScalarOrbit

/-! The projection pairing only sees the mean over the
p−1 scalar conjugations. This works for any character table,
including a character read from the uncorrected model. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors field)
open SpreadDualVolume (dimension subst_dimension)
open LeanProofs.IPRA.Analysis
open SpreadClassPairing (character coeff)
open SpreadGramError (subst_inner)
open SpreadMatrixTrace (subst_tr)
open GaussianRationalNaturalScale (subst_naturalPoint)
open GaussianRationalHorner (subst_qadd subst_qmul)
open GaussianRationalConjugation (subst_point)
open GaussianRationalMetric (subst_qsub)
open GaussianPositiveRealArithmetic (subst_positive)
open SpreadClassPairing (average)
open SpreadClassMass (matchesAt inner_eq pick selected_pair pred_pos)
open SpreadSplit.Dilation (selector key subst_key)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem front_pair (Y : PTm 2) (G K P y u : PTm n) :
    Γ ⊢[PRAAx] pairing Y G K P y ≐ pairing (front Y) G K P (pairT y u) := by
  refine inner_eq _ _ _ _ _ _ _ _ _ (.allI (.impI (.eqRefl _))) ?_
  unfold matchesAt
  ipra_enter [_hi]
  exact (front_at _ _ _ _).eqSymm

theorem mean_pair (Y : PTm 2) (p N s G x d u : PTm n) :
    let z := pairT d (input p N s u)
    Γ ⊢[PRAAx] SpreadGramError.inner coeff (average Y (pick (forLevel conjugate) selector))
      G x (SpreadClassMass.args (pred p) x z) ≐
      SpreadGramError.inner coeff (scalarMean Y) G x (scalarArgs G p N s z) := by
  intro z
  refine inner_eq _ _ _ _ _ _ _ _ _ (.allI (.impI (.eqRefl _))) ?_
  unfold matchesAt z
  ipra_enter [_hi] using [SpreadClassMass.subst_args,subst_scalarArgs,subst_input]
  exact selected_mean _ _ _ _ _ _ _ _ _

theorem scalar_pair (Y : PTm 2) (p r k s A m K y : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p) :
    let N := dimension r k
    let G := survivors p N s
    let P := RegularFrame.ideal p N s A m
    let z := key p r k s y
    Γ ⊢[PRAAx] pairing Y G K P y ≐
      pairing (scalarMean (front Y)) G K P (scalarArgs G p N s z) := by
  intro N G P z
  let x := pairT K P
  let u := normalizedInput p r k s
  have f : Γ ⊢[PRAAx] field p N := .andI hp.andE₁ (.andI (by ipra_le! using [N,dimension]) hp)
  have c := level_central coeff p N s x y u f (RegularFrame.central _ _ _ _ _ _ _ _ f)
  have a := selected_pair coeff (front Y) _ _ selector G (pred p) G x z
    (pred_pos hp.andE₁) (Dilation.selected p r k s y x hp) c
  exact (front_pair Y G K P y (input p N s u)).eqTrans
    (a.eqSymm.eqTrans (mean_pair (front Y) p N s G x y u))

#print axioms scalar_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
