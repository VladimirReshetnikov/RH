import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetIteration


/-! # Two columns with the same packed key

Keep both integral tails and an equality in the current basis.
Only equality of the keys requires comparing the original columns. -/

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

def reduced (S p a : PTm n) :=
  lt (fstT a) (weight S p) ⋏ integerRect (sndT a) p one

def valid (X Y S p a b : PTm n) :=
  integerRect S p p ⋏ reduced S p a ⋏ reduced S p b ⋏
    (fstT a ≐ fstT b ⟶ matEq (matSub X Y p one)
      (matMul S (matSub (sndT a) (sndT b) p one) p p one) p one)

def invariant (W p M X Y k : PTm n) :=
  valid X Y (lattice W p M k) p (state W p M X k) (state W p M Y k)

ipra_subst reduced [subst_weight,subst_integerRect]
ipra_subst valid [subst_reduced,subst_integerRect,subst_matEq,subst_matMul,subst_matSub]
ipra_subst invariant [subst_valid,subst_lattice,subst_state]

theorem pack (is' : Γ ⊢[PRAAx] integerRect S p p)
    (ha : Γ ⊢[PRAAx] lt a (weight S p)) (iu : Γ ⊢[PRAAx] integerRect u p one)
    (hb : Γ ⊢[PRAAx] lt b (weight S p)) (iv : Γ ⊢[PRAAx] integerRect v p one)
    (h : Γ ⊢[PRAAx] a ≐ b ⟶ matEq (matSub X Y p one)
      (matMul S (matSub u v p one) p p one) p one) :
    Γ ⊢[PRAAx] valid X Y S p (pairT a u) (pairT b v) := by
  unfold valid reduced
  ipra_rw [fst_pair a u,snd_pair a u,fst_pair b v,snd_pair b v] using
    [subst_integerRect,subst_matEq,subst_matSub,subst_matMul]
  exact .andI is' (.andI (.andI ha iu) (.andI (.andI hb iv) h))

theorem base (W M : PTm n) (ix : Γ ⊢[PRAAx] integerRect X p one)
    (iy : Γ ⊢[PRAAx] integerRect Y p one) :
    Γ ⊢[PRAAx] invariant W p M X Y zero := by
  have h : Γ ⊢[PRAAx] lt zero (weight (identityMat p) p) :=
    le_congr (.eqRefl _) (weight_id p).eqSymm (le_refl one)
  unfold invariant
  ipra_rw [initial,at_zero W p M X,at_zero W p M Y] using [subst_valid]
  exact pack (integer_identity p) h ix h iy (.impI (matEq_symm (matMul_id_left _ p one)))

#print axioms base

end LeanProofs.IPRA.Analysis.RationalCosetCode
