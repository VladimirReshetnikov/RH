import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetAppend


/-! # Encoding columns modulo a system of integral congruences

The number of available labels is the absolute determinant of the
computed kernel basis. Equal labels give explicit integral coordinates
for the difference in that basis. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul integer_identity integer_add integer_neg)
open RationalMatrixAlgebra
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq matAdd_assoc matAdd_comm)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matMul_sub_right)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralAdjugate (weight subst_weight adj subst_adj)
open RationalSingleRestriction (basis subst_basis)
open RationalCyclicLift (gen coeff tail subst_gen subst_coeff subst_tail)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B X Y S T W M p q k U V D r z : PTm n}
variable {a b u v : PTm n}

theorem advance (iw : Γ ⊢[PRAAx] integerRect W q p) (hm : Γ ⊢[PRAAx] le one M)
    (hk : Γ ⊢[PRAAx] lt k q) (h : Γ ⊢[PRAAx] invariant W p M X Y k) :
    Γ ⊢[PRAAx] invariant W p M X Y (succ k) := by
  have is' : Γ ⊢[PRAAx] integerRect (lattice W p M k) p p := h.andE₁
  have row := integer_mul (RationalLevelPrefix.integer_next iw hk) is'
  unfold invariant
  ipra_rw [next,at_succ W p M X,at_succ W p M Y] using [subst_valid]
  exact extend row hm h

theorem finish (iw : Γ ⊢[PRAAx] integerRect W q p) (hm : Γ ⊢[PRAAx] le one M)
    (ix : Γ ⊢[PRAAx] integerRect X p one) (iy : Γ ⊢[PRAAx] integerRect Y p one) :
    Γ ⊢[PRAAx] invariant W p M X Y q := by
  ipra_binduct_upto q using [subst_invariant]
  · exact base W M ix iy
  · ipra_step [ih,hlt] with [iw,hm] using [subst_integerRect]
    exact advance iw hm hlt ih

def label (W p q M X : PTm n) := fstT (state W p M X q)
def delta (W p q M X Y : PTm n) :=
  matSub (sndT (state W p M X q)) (sndT (state W p M Y q)) p one

ipra_subst label [subst_fstT,subst_state]
ipra_subst delta [subst_matSub,subst_sndT,subst_state]

theorem label_lt (iw : Γ ⊢[PRAAx] integerRect W q p) (hm : Γ ⊢[PRAAx] le one M)
    (ix : Γ ⊢[PRAAx] integerRect X p one) :
    Γ ⊢[PRAAx] lt (label W p q M X) (weight (RationalLevelBasis.basis W p q M) p) :=
  (finish iw hm ix ix).andE₂.andE₁.andE₁

theorem difference (iw : Γ ⊢[PRAAx] integerRect W q p) (hm : Γ ⊢[PRAAx] le one M)
    (ix : Γ ⊢[PRAAx] integerRect X p one) (iy : Γ ⊢[PRAAx] integerRect Y p one)
    (eq : Γ ⊢[PRAAx] label W p q M X ≐ label W p q M Y) :
    Γ ⊢[PRAAx] integerRect (delta W p q M X Y) p one ⋏
      matEq (matSub X Y p one)
        (matMul (RationalLevelBasis.basis W p q M) (delta W p q M X Y) p p one) p one := by
  have h := (finish iw hm ix iy).andE₂
  exact .andI (integer_add h.andE₁.andE₂ (integer_neg h.andE₂.andE₁.andE₂))
    (h.andE₂.andE₂.impE eq)

#print axioms finish
#print axioms label_lt
#print axioms difference

end LeanProofs.IPRA.Analysis.RationalCosetCode
