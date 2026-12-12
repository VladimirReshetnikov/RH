import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselScalarCost

/-! Pair the projection coefficients directly with the rational
chain phase. Only the two size bounds and the dimension identity
are needed for the price of this scalar. No source matrix enters. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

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
open Labels.PrimeFactors (block bits)
open Dilation (key subst_key)
open GaussianRationalSyntheticDivision (qsub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rationalValue (p r k s K P : PTm n) :=
  pairing normalizedPhase (survivors p (dimension r k) s) K P (key p r k s zero)

ipra_subst rationalValue

theorem rational_price (p r k s A m b H d : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hh : Γ ⊢[PRAAx] le one H) (hn : Γ ⊢[PRAAx] le two (dimension r k))
    (e : Γ ⊢[PRAAx] complement p r k s A m H) :
    let N := dimension r k
    let K := coefficient b
    let P := RegularFrame.ideal p N s A m
    (Γ ⊢[PRAAx] le (K*K*s*(one+H+two*N)) p) →
    (Γ ⊢[PRAAx] le (block p N*bits (K*K)) s) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint (d*num 64))
      (symmetrize (num 16*d) (rationalValue p r k s K P)))) := by
  intro N K P size places
  let u := normalizedInput p r k s
  let G := survivors p N s
  let x := pairT K P
  have f : Γ ⊢[PRAAx] field p N := .andI hp.andE₁ (.andI (le_trans Common.one_le_two hn) hp)
  have hg := nonempty p N s f
  have bound := rank p r k s A m b H hp hb hh hn e size places
  have central := level_central coeff p N s x zero u f (RegularFrame.central _ _ _ _ _ _ _ _ f)
  have mass := normalized_mass p r k s zero hp bound.andE₁
  have energy := energy_level normalizedPhase p N s G x zero u (Γ := Γ)
  exact SpreadClassPairing.principal normalizedPhase (forLevel conjugate) (forLevel reverseConjugate)
    G G K P (key p r k s zero) two two (num 16*d) d (num 64) hg hg
    (RegularFrame.ideal_projection _ _ _ _ _) central (RegularFrame.price _ _ _ _ _ _ f bound.andE₂)
    (positive_congr (qsub_congr (.eqRefl _) energy.eqSymm) mass) (SpreadLevelScale.dimension_price _)

#print axioms rational_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
