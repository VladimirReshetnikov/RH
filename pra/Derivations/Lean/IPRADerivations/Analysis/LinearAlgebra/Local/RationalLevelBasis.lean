import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLevelReduction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelBasis

/-! # The basis of a congruence lattice and its index -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLevelBasis

open_ipra
open PairedDiscriminants (magnitude)
open RationalCongruenceStack (state change quotients retraction solve subst_state
  subst_change subst_quotients subst_retraction)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect)
open RationalKernelProduct (levelRestriction regular restriction_bound)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {M p W q r : PTm n}

def basis (W p q M : PTm n) := change (state W p M q)
def quotient (W p q M : PTm n) := quotients (state W p M q)
def left (W p q M : PTm n) := retraction (state W p M q)

ipra_subst basis [subst_change,subst_state]
ipra_subst quotient [subst_quotients,subst_state]
ipra_subst left [subst_retraction,subst_state]

theorem spec (iw : Γ ⊢[PRAAx] integerRect W q p) (hm : Γ ⊢[PRAAx] le one M)
    (hq : Γ ⊢[PRAAx] le q r) :
    Γ ⊢[PRAAx] levelRestriction M (basis W p q M) p r W (quotient W p q M) (left W p q M) q ⋏
      integerRect (quotient W p q M) q p := by
  have h := solve iw hm
  exact .andI (.andI hq h.andE₁.andE₂) h.andE₂

theorem index (iw : Γ ⊢[PRAAx] integerRect W q p) (hm : Γ ⊢[PRAAx] le one M)
    (hq : Γ ⊢[PRAAx] le q r) :
    Γ ⊢[PRAAx] integerMatrix (basis W p q M) p ⋏
      nonzero (determinant (basis W p q M) p) ⋏
      le (magnitude (determinant (basis W p q M) p)) (pw M r) := by
  have h := (spec iw hm hq).andE₁
  have bound := restriction_bound hm h
  exact .andI bound.andE₁ (.andI (regular hm h).andE₂ bound.andE₂)

#print axioms spec
#print axioms index

end LeanProofs.IPRA.Analysis.RationalLevelBasis
