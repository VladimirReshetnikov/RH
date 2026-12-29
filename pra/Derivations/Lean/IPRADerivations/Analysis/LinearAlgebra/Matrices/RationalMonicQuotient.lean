import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNilpotentSeed
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalQuotientCount
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMonicDependence

/-! # Monic relations on an invariant quotient

Write T = QK where Q is idempotent and TQ = T. Every monic operator
in K descends to the corresponding operator in T. If the former is
nilpotent and Q is nonzero, a nonzero seed on the quotient satisfies
a relation of at most the given degree. Any such quotient kernel
certifies singularity on the original space. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 25400

namespace LeanProofs.IPRA.Analysis.RationalQuotientRemoval

open_ipra


open RationalBlockAlgebraDeterminant
open RationalBlockKrylov (monic subst_monic monic_block monic_intertwine monic_cap size)
open RationalBlockRank (count)
open RationalBlockTriangular (zeroMat)
open RationalCyclicAction (power)
open RationalIndependentColumns (idempotent subst_idempotent)
open RationalMatrixAlgebra
open RationalNilpotentSeed (seed seed_spec)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a K Q X V C m h d b : PTm n}

def descends (K Q b : PTm n) :=
  matEq (matMul (matMul Q K b b b) Q b b b) (matMul Q K b b b) b b

def quotient (E a K Q m h : PTm n) :=
  isBlockAlgMat E a m m h Q ⋏ idempotent Q (m*h) ⋏ descends K Q (m*h)

def singularMonic (E a K C m h d : PTm n) :=
  isBlockAlgMat E a d one h C ⋏ neg (nonzero (determinant (monic K C m h d) (m*h)))

ipra_subst descends [subst_matEq,subst_matMul]
ipra_subst quotient [subst_isBlockAlgMat,subst_idempotent,subst_descends]
ipra_subst singularMonic [subst_isBlockAlgMat,subst_nonzero,subst_determinant,subst_monic]

theorem monic_map (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (q : Γ ⊢[PRAAx] quotient E a K Q m h)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a d one h C) :
    let b := m*h
    let T := matMul Q K b b b
    Γ ⊢[PRAAx] matEq (matMul Q (monic K C m h d) b b b)
      (matMul (monic T C m h d) Q b b b) b b :=
  monic_intertwine alg hc q.andE₁ (matEq_symm q.andE₂.andE₂)

theorem monic_descends (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (q : Γ ⊢[PRAAx] quotient E a K Q m h)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a d one h C) :
    Γ ⊢[PRAAx] descends (monic K C m h d) Q (m*h) := by
  have e := monic_map alg q hc
  exact ipra_chain matEq_trans [matMul_congr_left Q _ _ _ e,matMul_replace_right _ _ q.andE₂.andE₁,
    matEq_symm e]

theorem monic_seed (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (q : Γ ⊢[PRAAx] quotient E a K Q m h)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a d one h C)
    (fix : Γ ⊢[PRAAx] matEq (matMul Q V (m*h) (m*h) h) V (m*h) h) :
    let b := m*h
    let T := matMul Q K b b b
    Γ ⊢[PRAAx] matEq (matMul (matMul Q (monic K C m h d) b b b) V b b h)
      (matMul (monic T C m h d) V b b h) b h :=
  matEq_trans (matMul_congr_left V _ _ _ (monic_map alg q hc)) (matMul_replace_right _ _ fix)

theorem monic_singular (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (q : Γ ⊢[PRAAx] quotient E a K Q m h)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a d one h C)
    (fix : Γ ⊢[PRAAx] matEq (matMul Q V (m*h) (m*h) h) V (m*h) h)
    (nz : Γ ⊢[PRAAx] neg (matEq V (zeroMat (m*h) h) (m*h) h))
    (kill : let b := m*h
      Γ ⊢[PRAAx] matEq (matMul (monic (matMul Q K b b b) C m h d) V b b h)
        (zeroMat b h) b h) :
    Γ ⊢[PRAAx] singularMonic E a K C m h d :=
  .andI hc (singular q.andE₂.andE₁ (monic_descends alg q hc) fix nz
    (matEq_trans (monic_seed alg q hc fix) kill))

theorem nilpotent_cap (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K)
    (q : Γ ⊢[PRAAx] quotient E a K Q m h)
    (pos : Γ ⊢[PRAAx] le one (count Q m m h))
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a d one h C)
    (nil : let b := m*h
      Γ ⊢[PRAAx] matEq (power (monic K C m h d) b b) (zeroMat b b) b b) :
    let b := m*h
    let T := matMul Q K b b b
    let U := seed Q (monic K C m h d) m h
    Γ ⊢[PRAAx] isBlockAlgMat E a m one h U ⋏ neg (matEq U (zeroMat b h) b h) ⋏
      matEq (matMul Q U b b h) U b h ⋏ le (size T U m h (succ d)) d := by
  have alg := isRatField_comm field
  have live := (count_pos hh field q.andE₁).iffMp pos
  have ht := isBlockAlgMat_matMul alg.andE₁ q.andE₁ hk
  ipra_obtain ⟨hu,nz,fix,killed⟩ := seed_spec alg.andE₁ q.andE₁ (monic_block alg hc hk)
    q.andE₂.andE₁ live (monic_descends alg q hc) nil
  have kill := matEq_trans (matEq_symm (monic_seed alg q hc fix)) killed
  exact .andI hu (.andI nz (.andI fix (monic_cap hh field ht hu hc kill)))

#print axioms monic_map
#print axioms monic_descends
#print axioms monic_seed
#print axioms monic_singular
#print axioms nilpotent_cap

end LeanProofs.IPRA.Analysis.RationalQuotientRemoval
