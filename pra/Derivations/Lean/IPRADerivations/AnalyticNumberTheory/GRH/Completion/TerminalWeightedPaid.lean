import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCoordinateMinor

/-! A single local scalar can carry a signed gain or a loss.
A valuation lower bound for the powered coordinates follows
from the denominators of the unpowered coordinates alone. -/

set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedPaid

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (denominator_valuation_zero)
open RationalMatrixProductDeterminant (product subst_product)
open RationalPrimeValuation (value nonzero value_power value_multiply subst_value subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power subst_power)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCoordinateMinor (test_of_bound)
open TerminalEffectiveColumns (columns costs)
open TerminalEffectivePrice (due subst_due)
open TerminalLocalConjugation (subst_operator)
open TerminalLocalProfile (operator)
open TerminalNewtonPrefix (subst_zle)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalWeightedLocal (weighted)
open TerminalWeightedOrbit (maps powers read subst_maps)
open TerminalWeightedScalar (matrix get subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem price (p c x P : PTm n) (d : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] nonzero c)
    (h : Γ ⊢[PRAAx] weighted p (power c P) x)
    (a : Γ ⊢[PRAAx] zle (d + ZT.ofNat P*value p c) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] nonzero x ⟶ zle d (value p x) := by
  have pow := value_power p c P hp hc
  have den := denominator_valuation_zero _ _ hp h
  have z : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (multiply (power c P) x)) :=
    le_congr ((zero_add _).eqTrans den).eqSymm (.eqRefl _) (zero_le _)
  ipra_enter [nz] with [hp,pow,z,a]
  have t := value_multiply p _ x hp pow.andE₁ nz
  ipra_zle zsl z + zsl a with -ZT.toZ_eq t.andE₂ - ZT.toZ_eq pow.andE₂

variable (s : SourceData) (P τ h r u : PTm 1) (G V : ZB)

def margin (p x c m : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  zle (due s P τ h r u G V (var 0) (Syn.shift p) (Syn.shift x) +
    ZT.ofNat (scalarAt P (Syn.shift x))*value (Syn.shift p) (Syn.shift c)) (ZT.ofNat zero))

theorem paid (p x c A B Y m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) (hc : Γ ⊢[PRAAx] nonzero c)
    (act : Γ ⊢[PRAAx] maps A B Y m)
    (int : Γ ⊢[PRAAx] matrix p c Y m)
    (fees : Γ ⊢[PRAAx] margin s P τ h r u G V p x c m) :
    Γ ⊢[PRAAx] columns s P τ h r u G V p x B (product (operator A m (scalarAt P x)) B m) m := by
  have a := powers p A B Y m (scalarAt P x) hp act
  have b := TerminalWeightedPower.powered p c Y m (scalarAt P x) hp int
  refine .andI hn ?_
  ipra_enter [hi] with [hp,hc,a,b] using [Fermat.subst_prime,subst_nonzero,subst_maps,
    subst_matrix,subst_power,subst_product,subst_operator,subst_scalarAt]
  have d := fees.allOpen.wk.impE hi
  unfold costs
  ipra_enter [hj] with [hp,hc,a,b,d,hi] using [Fermat.subst_prime,subst_nonzero,subst_maps,
    subst_matrix,subst_power,subst_product,subst_operator,subst_scalarAt,subst_zle,
    subst_due,subst_value,ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat]
  have w := get _ _ _ _ _ _ b hi hj
  exact test_of_bound _ _ _ _ _ _ _ _ hp hi hj (read a) (price _ _ _ _ _ hp hc w d)

#print axioms price
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedPaid
