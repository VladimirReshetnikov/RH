import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselScalarOrbit

/-! The projection pairing only sees the mean over the
p−1 scalar conjugations. This works for any character table,
including a character read from the uncorrected model. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors field nonempty)
open SpreadDualVolume (dimension subst_dimension)
open LeanProofs.IPRA.Analysis
open SpreadLevelScale (coefficient)
open SpreadClassPairing (character character_at coeff hermitian_star model_trace symmetrize)
open SpreadGramError (inner subst_inner sub_congr subst_centered)
open SpreadMatrixTrace (tr subst_tr)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalHorner (qadd qmul subst_qadd subst_qmul)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianPositiveRealArithmetic (positive positive_add positive_multiply positive_natural
  positive_congr subst_positive)
open SpreadMatrixCompression (subst_energy)
open SpreadClassPairing (average average_at orbit_at)
open SpreadClassMass (matchesAt inner_eq pick pick_at repack repack_at
  selected_pair pred_pos)
open Dilation (selector key select_at subst_key)
open GaussianRationalSyntheticDivision (qmul_congr)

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
