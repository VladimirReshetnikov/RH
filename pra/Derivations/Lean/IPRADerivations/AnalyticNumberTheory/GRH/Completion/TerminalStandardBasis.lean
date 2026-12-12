import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalEffectiveColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStandardPower

/-! Use the standard basis at every prime where the unpowered
action is integral and every required row valuation is nonpositive.
This includes zero charges and can use a negative signed gain. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStandardBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax
  (BFm formula bit bounded_reflection bit_zero_iff bit_cases)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integralMatrix subst_integralMatrix)
open RationalMatrixProductDeterminant (product subst_product)
open RationalMonicPlaceIntegralCertificate (denominatorSyntax)
open RationalPrimeValuation (subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (subst_determinant)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalEffectiveColumns (columns costs subst_costs)
open TerminalEffectivePrice (due subst_due)
open TerminalIndexedCompanion (unit)
open TerminalLocalConjugation (subst_operator)
open TerminalLocalProfile (operator)
open TerminalNewtonPrefix (subst_zle)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardPower (basis minor)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  (s : SourceData) (P τ h r u : PTm 1) (G V : ZB)

def simple (p x A m : PTm n) :=
  integralMatrix p A m ⋏ Fm.all (lt (var 0) (Syn.shift m) ⟶
    zle (due s P τ h r u G V (var 0) (Syn.shift p) (Syn.shift x)) (ZT.ofNat zero))

ipra_subst simple [Syn.subst_shift,Syn.shift_subst,subst_integralMatrix,subst_zle,subst_due,ZT.subst_ofNat]
ipra_subst columns [Syn.subst_shift,Syn.shift_subst,subst_costs,subst_nonzero,subst_determinant]

theorem standard (p x A m F : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ok : Γ ⊢[PRAAx] simple s P τ h r u G V p x A m) :
    Γ ⊢[PRAAx] columns s P τ h r u G V p x (unit m) (product (operator A m F) (unit m) m) m := by
  have a := ok.andE₁
  refine .andI (basis p m hp).andE₁ ?_
  ipra_enter [hi] with [hp,a] using [Fermat.subst_prime,subst_integralMatrix,subst_product,subst_operator]
  have hd := ok.andE₂.allOpen.wk.impE hi
  unfold costs
  ipra_enter [hj] with [hp,a,hd] using
    [Fermat.subst_prime,subst_integralMatrix,subst_product,subst_operator,subst_due,subst_zle,ZT.subst_ofNat]
  exact minor _ _ _ _ _ _ _ hp a hj hd

def condition (A m : PTm 1) : BFm 2 :=
  let d := due s P τ h r u G V (var 0) (var 1) (var 2)
  .and (denominatorSyntax (var 0) (scalarAt A (var 1)) (scalarAt m (var 1)))
    (.all (scalarAt m (var 1)) (.le (d.pos+zero) (zero+d.neg)))

theorem test (A m : PTm 1) (p x : PTm n) :
    (formula (condition s P τ h r u G V A m)).subst ![p,x] =
      simple s P τ h r u G V p x (scalarAt A x) (scalarAt m x) := by
  change (simple s P τ h r u G V (var 0) (var 1) (scalarAt A (var 1))
    (scalarAt m (var 1))).subst ![p,x] = _
  simp only [subst_simple,subst_scalarAt,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

#print axioms standard

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStandardBasis
