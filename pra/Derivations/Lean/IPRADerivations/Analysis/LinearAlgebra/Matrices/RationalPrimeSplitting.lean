import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrimeTermination
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMonicConjugacy
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFittingSplit

/-! # The splitting alternative in prime dimension

A nonzero proper invariant subspace yields a single scalar to test.
Either translation by this scalar is nilpotent, or a monic polynomial
gives a nonzero proper projector commuting with the operator. Keep
the polynomial coefficients fixed when applying the result to a
conjugate or to a radical translate. -/

set_option autoImplicit false
set_option maxHeartbeats 1820000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.RationalPrimeSplitting

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockAlgebraDeterminant
open RationalBlockKrylov (monic monic_one_power split subst_split split_block split_commutes
  split_idempotent radical_translate)
open RationalBlockSchur (blk subst_blk)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalCharacteristicVariation (blockTranslate)
open RationalCyclicAction (power commutes subst_commutes)
open RationalIndependentColumns (idempotent subst_idempotent complement)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalQuotientRemoval
open RationalRadicalConjugacy (inRadical shear)
open RationalStableProjector (fitting_split_of_singular)
open RationalStarAlgebraTraceForm (inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a K P Y m h t : PTm n}

def resolve (K P m h : PTm n) :=
  result K (invariantCoeff K P m h) m h (invariantDegree K P m h)

def shift (h t : PTm n) := blk (coef t) zero zero h
def summand (K m h t : PTm n) := split K (coef t) m h (deg t)

def resolved (E a K m h t : PTm n) :=
  let b := m*h
  let R := summand K m h t
  isBlockAlgMat E a (deg t) one h (coef t) ⋏ isBlockAlgMat E a m m h R ⋏
    idempotent R b ⋏ commutes K R b ⋏ neg (matEq R (zeroMat b b) b b) ⋏
    neg (matEq R (identityMat b) b b)

ipra_subst resolve [subst_result,subst_invariantCoeff,subst_invariantDegree]
ipra_subst shift [subst_blk,subst_coef]
ipra_subst summand [subst_split,subst_coef,subst_deg]
ipra_subst resolved [subst_isBlockAlgMat,subst_deg,subst_coef,subst_summand,subst_idempotent,
  subst_commutes,subst_matEq,subst_zeroMat,subst_identityMat]

theorem resolved_of_live (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K)
    (ok : Γ ⊢[PRAAx] valid E a K m h t)
    (live : Γ ⊢[PRAAx] neg (vanishes K m h t)) :
    Γ ⊢[PRAAx] resolved E a K m h t := by
  have alg := isRatField_comm field
  have hm := le_trans ok.andE₁ (le_of_lt ok.andE₂.andE₁)
  have hc := ok.andE₂.andE₂.andE₁
  have proper := fitting_split_of_singular (Common.one_le_mul m h hm hh) hc.andE₂ live
  exact .andI hc.andE₁ (.andI (split_block alg hc.andE₁ hk)
    (.andI (split_idempotent _ _ _ _ _) (.andI (split_commutes alg hc.andE₁ hk) proper)))

theorem terminal_dichotomy (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K)
    (ok : Γ ⊢[PRAAx] valid E a K m h t)
    (done : Γ ⊢[PRAAx] finished K m h t) :
    let b := m*h
    let Z := shift h t
    Γ ⊢[PRAAx] inRegAlg E a h Z ⋏
      (matEq (power (blockTranslate K Z m h) b b) (zeroMat b b) b b ⋎ resolved E a K m h t) := by
  intro b Z
  have hc := ok.andE₂.andE₂.andE₁.andE₁
  refine .andI (isBlockAlgMat_at hc ok.andE₁ (le_refl one)) ?_
  ipra_rcases matEq_decidable (power (monic K (coef t) m h (deg t)) b b)
    (zeroMat b b) b b as nil | live with [hh,field,hk,ok,done]
  · have e := Prf.orE done Prf.hyp0 (.botE (deg t ≐ one) (Prf.hyp0.impE nil.wk))
    ipra_rw [e] at nil using [subst_matEq,RationalCyclicAction.subst_power,RationalBlockKrylov.subst_monic]
    exact .orI₁ (matEq_trans (matEq_symm (monic_one_power K (coef t) m h b)) nil)
  exact .orI₂ (resolved_of_live hh field hk ok live)

theorem invariant_dichotomy (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (hp : Γ ⊢[PRAAx] prime m) (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K)
    (hP : Γ ⊢[PRAAx] isBlockAlgMat E a m m h P)
    (p : Γ ⊢[PRAAx] idempotent P (m*h))
    (stable : let b := m*h
      Γ ⊢[PRAAx] matEq (matMul P (matMul K P b b b) b b b) (matMul K P b b b) b b)
    (live : Γ ⊢[PRAAx] neg (matEq P (zeroMat (m*h) (m*h)) (m*h) (m*h)))
    (proper : Γ ⊢[PRAAx] neg (matEq P (identityMat (m*h)) (m*h) (m*h))) :
    let b := m*h
    let t := resolve K P m h
    let Z := shift h t
    Γ ⊢[PRAAx] inRegAlg E a h Z ⋏
      (matEq (power (blockTranslate K Z m h) b b) (zeroMat b b) b b ⋎ resolved E a K m h t) := by
  ipra_obtain ⟨pos,small,hc⟩ := invariant_monic hh field hk hP p stable live proper
  have out := result_spec hh field hp hk pos small hc
  exact terminal_dichotomy hh field hk out.andE₁ out.andE₂

theorem resolved_radical (field : Γ ⊢[PRAAx] isRatField E a h)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K)
    (out : Γ ⊢[PRAAx] resolved E a K m h t)
    (hy : Γ ⊢[PRAAx] isBlockAlgMat E a m m h Y)
    (rad : Γ ⊢[PRAAx] inRadical (summand K m h t) Y (m*h)) :
    let b := m*h
    let R := summand K m h t
    let L := matMul K (shear Y b) b b b
    let Z := matSub (summand L m h t) R b b
    Γ ⊢[PRAAx] isBlockAlgMat E a m m h Z ⋏ inRadical R Z b ⋏
      matEq (matMul (matMul (complement Z b) K b b b) (shear Z b) b b b) L b b :=
  radical_translate (isRatField_comm field) out.andE₁ hk hy rad

#print axioms resolved_of_live
#print axioms terminal_dichotomy
#print axioms invariant_dichotomy
#print axioms resolved_radical

end LeanProofs.IPRA.Analysis.RationalPrimeSplitting
