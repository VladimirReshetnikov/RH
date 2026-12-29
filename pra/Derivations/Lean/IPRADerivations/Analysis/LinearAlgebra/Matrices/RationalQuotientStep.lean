import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMonicQuotient
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKrylovProjection

/-! # One reduction step for a singular monic operator

On a nonempty quotient, a nilpotent monic operator of degree d yields
a singular monic operator of degree s with 1 ≤ s ≤ d on the full space.
Removing its cyclic subspace diminishes the quotient dimension by s. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.RationalQuotientRemoval

open_ipra


open RationalBlockAlgebraDeterminant
open RationalBlockKrylov (monic subst_monic size degree subst_degree coeff subst_coeff
  projection subst_projection projection_data projection_inclusion projection_count
  projection_stable degree_spec annihilator)
open RationalBlockRank (count)
open RationalBlockTriangular (zeroMat)
open RationalCyclicAction (power)
open RationalMatrixAlgebra
open RationalNilpotentSeed (seed subst_seed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a K Q V C m h d : PTm n}

def cut (K Q V m h s : PTm n) :=
  let b := m*h
  remove Q (projection (matMul Q K b b b) V m h s) b

ipra_subst cut [subst_remove,subst_projection,subst_matMul]

theorem cut_quotient (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K)
    (q : Γ ⊢[PRAAx] quotient E a K Q m h)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a m one h V)
    (fix : Γ ⊢[PRAAx] matEq (matMul Q V (m*h) (m*h) h) V (m*h) h)
    (cap : Γ ⊢[PRAAx] le (size (matMul Q K (m*h) (m*h) (m*h)) V m h (succ d)) d) :
    let b := m*h
    let s := degree (matMul Q K b b b) V m h d
    let U := cut K Q V m h s
    Γ ⊢[PRAAx] quotient E a K U m h ⋏ (count U m m h + s ≐ count Q m m h) := by
  intro b s U
  let T := matMul Q K b b b
  have alg := (isRatField_comm field).andE₁
  have ht := isBlockAlgMat_matMul alg q.andE₁ hk
  have r := projection_data s field ht hv
  have qr := projection_inclusion s (matMul_replace_left K b q.andE₂.andE₁) fix
  have stable := projection_stable hh field ht hv cap
  have drop := remove_count hh field q.andE₁ r.andE₁ q.andE₂.andE₁ r.andE₂.andE₁ qr
  have rank := (projection_count s hh field ht hv).eqTrans (degree_spec hh field ht hv cap).andE₂.andE₁
  exact .andI (.andI (remove_block alg q.andE₁ r.andE₁)
    (.andI (remove_idempotent q.andE₂.andE₁ r.andE₂.andE₁ qr) (remove_stable q.andE₂.andE₂ stable)))
    ((congrAdd (.eqRefl (count U m m h)) rank.eqSymm).eqTrans drop)

def nextDegree (K Q C m h d : PTm n) :=
  let b := m*h
  degree (matMul Q K b b b) (seed Q (monic K C m h d) m h) m h d

def nextCoeff (K Q C m h d : PTm n) :=
  let b := m*h
  coeff (matMul Q K b b b) (seed Q (monic K C m h d) m h) m h (nextDegree K Q C m h d)

def nextQuotient (K Q C m h d : PTm n) :=
  cut K Q (seed Q (monic K C m h d) m h) m h (nextDegree K Q C m h d)

ipra_subst nextDegree [subst_degree,subst_matMul,subst_seed,subst_monic]
ipra_subst nextCoeff [subst_coeff,subst_matMul,subst_seed,subst_monic,subst_nextDegree]
ipra_subst nextQuotient [subst_cut,subst_seed,subst_monic,subst_nextDegree]

theorem reduction (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K)
    (q : Γ ⊢[PRAAx] quotient E a K Q m h)
    (pos : Γ ⊢[PRAAx] le one (count Q m m h))
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a d one h C)
    (nil : let b := m*h
      Γ ⊢[PRAAx] matEq (power (monic K C m h d) b b) (zeroMat b b) b b) :
    let s := nextDegree K Q C m h d
    let D := nextCoeff K Q C m h d
    let U := nextQuotient K Q C m h d
    Γ ⊢[PRAAx] le one s ⋏ le s d ⋏ singularMonic E a K D m h s ⋏
      quotient E a K U m h ⋏ (count U m m h + s ≐ count Q m m h) := by
  have alg := isRatField_comm field
  have ht := isBlockAlgMat_matMul alg.andE₁ q.andE₁ hk
  ipra_obtain ⟨hv,nz,fix,cap⟩ := nilpotent_cap hh field hk q pos hc nil
  ipra_obtain ⟨lo,hi,mem,kill⟩ := annihilator hh field ht hv nz cap
  exact .andI lo (.andI hi (.andI (monic_singular alg q mem fix nz kill)
    (cut_quotient hh field hk q hv fix cap)))

#print axioms cut_quotient
#print axioms reduction

end LeanProofs.IPRA.Analysis.RationalQuotientRemoval
