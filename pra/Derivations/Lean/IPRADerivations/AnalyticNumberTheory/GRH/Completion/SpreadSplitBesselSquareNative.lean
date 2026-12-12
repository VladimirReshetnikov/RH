import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselSquareCost

/-! If the native and corrected character samples differ by
at most 1/W, the original trace may use another 1/W. At W² ≥ 8G
their combined error meets the squared discrepancy bound. -/

set_option autoImplicit false
set_option maxHeartbeats 435000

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem native_square (X : PTm 2) (p r k s A m K x W : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hw : Γ ⊢[PRAAx] le one W) :
    let N := dimension r k
    let G := survivors p N s
    let P := RegularFrame.ideal p N s A m
    let y := sampleData p r k s (precision p W)
    (Γ ⊢[PRAAx] le (num 8*G) (W*W)) →
    (Γ ⊢[PRAAx] energyTwo coeff G (pairT K P)) →
    (Γ ⊢[PRAAx] closeMeans X supportedSample G one W x y) →
    (Γ ⊢[PRAAx] excess (pairing X G K P x) (rationalValue p r k s K P)) := by
  intro N G P y fit cap e
  let q := precision p W
  let u := packet r k one q zero
  let z := pairT one (datum p r k s one q zero)
  let T := character (action X)
  have a := sample_close X p r k s W hp.andE₁ hw
  have near := close_trans X supportedSample T G one one W x y z hw e a
  have cost := uniform_square X T G (one+one) W x z hw (by ipra_le sl fit) near
  have h := cycle_pair T (table clockProgram) p r k s A m K z hp
    (law _ p N s u one hp.andE₁) (original X p r k s one q zero (le_refl _))
  ipra_rw [h.eqSymm] using [subst_excess]
  exact excess_of_square coeff X T G (pairT K P) x z cap cost

theorem mean_square (X : PTm 2) (p r k s x B W : PTm n)
    (hw : Γ ⊢[PRAAx] le one W)
    (fit : Γ ⊢[PRAAx] le (two*survivors p (dimension r k) s*B*B) (W*W))
    (e : Γ ⊢[PRAAx] orbitError X p r k s x B W) :
    Γ ⊢[PRAAx] meanSquare X p r k s x := by
  let N := dimension r k
  let G := survivors p N s
  exact uniform_square (scalarMean (front X)) normalizedPhase G B W
    (scalarArgs G p N s (Dilation.key p r k s x)) (Dilation.key p r k s zero) hw fit e

#print axioms native_square
#print axioms mean_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
