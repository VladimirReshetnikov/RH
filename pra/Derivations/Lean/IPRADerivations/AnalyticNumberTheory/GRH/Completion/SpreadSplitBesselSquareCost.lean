import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselUniformSquare

/-! The squared discrepancy and the coefficient energy have
the same bound. Pay the trace comparison by pairing them once. -/

set_option autoImplicit false
set_option maxHeartbeats 325000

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
open SpreadGramError (mixed_at principal_of_lists)
open SpreadClassMass (pay price subst_price add_prices)
open GaussianRationalConjugation (point_congr)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalHorner (qadd_canonical)
open Labels.PrimeFactors (bits block)
open SpreadClassPairing (coeff_energy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def energyTwo (Y : PTm 2) (G y : PTm n) :=
  positive (qsub (naturalPoint two) (SpreadGramError.inner Y Y G y y))

ipra_subst energyTwo

theorem coeff_energy_bound (p r k s A m b H : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hh : Γ ⊢[PRAAx] le one H) (hn : Γ ⊢[PRAAx] le two (dimension r k))
    (e : Γ ⊢[PRAAx] complement p r k s A m H) :
    let N := dimension r k
    let G := survivors p N s
    let K := coefficient b
    let P := RegularFrame.ideal p N s A m
    (Γ ⊢[PRAAx] le (K*K*s*(one+H+two*N)) p) →
    (Γ ⊢[PRAAx] le (block p N*bits (K*K)) s) →
    (Γ ⊢[PRAAx] energyTwo coeff G (pairT K P)) := by
  intro N G K P size places
  have f : Γ ⊢[PRAAx] field p N := .andI hp.andE₁ (.andI (le_trans Common.one_le_two hn) hp)
  have a := rank p r k s A m b H hp hb hh hn e size places
  have v := coeff_energy K P G (nonempty p N s f) (RegularFrame.ideal_projection _ _ _ _ _)
  exact positive_congr (sub_congr (.eqRefl _) v.eqSymm) (RegularFrame.price _ _ _ _ _ _ f a.andE₂)

def meanSquare (X : PTm 2) (p r k s x : PTm n) :=
  let N := dimension r k
  let G := survivors p N s
  let z := scalarArgs G p N s (Dilation.key p r k s x)
  energyTwo (doubleError (scalarMean (front X)) normalizedPhase) G (pairT z (Dilation.key p r k s zero))

ipra_subst meanSquare [Dilation.subst_key]

theorem mean_excess (X : PTm 2) (p r k s A m K x : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) :
    let N := dimension r k
    let G := survivors p N s
    let P := RegularFrame.ideal p N s A m
    (Γ ⊢[PRAAx] energyTwo coeff G (pairT K P)) →
    (Γ ⊢[PRAAx] meanSquare X p r k s x) →
    (Γ ⊢[PRAAx] excess (pairing X G K P x) (rationalValue p r k s K P)) := by
  intro N G P cap cost
  have h := scalar_pair (Γ := Γ) X p r k s A m K x hp
  ipra_rw [h] using [subst_excess]
  exact excess_of_square coeff (scalarMean (front X)) normalizedPhase G (pairT K P)
    (scalarArgs G p N s (Dilation.key p r k s x)) (Dilation.key p r k s zero) cap cost

#print axioms coeff_energy_bound
#print axioms mean_excess

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
