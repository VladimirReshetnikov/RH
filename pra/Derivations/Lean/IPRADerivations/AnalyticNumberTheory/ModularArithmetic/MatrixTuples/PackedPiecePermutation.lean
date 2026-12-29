import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceBit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedConjugationPermutation

/-! # Invariance of the finite membership test

Any one member certifies that conjugation permutes the full space
of codes. On this space membership is invariant even if the piece
is empty, since a member on either side supplies the inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 22600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (clash)
open RationalMatrixHorner (coefficientsIntegral)
open RationalPermutationSum (permutes)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p a m d y z W T i j R : PTm n}

def piecePermutation (p a m z W T R : PTm n) :=
  conjugateData (pieceModulus p a) m (pieceUnit p a m z W T R) (pieceInverse p a m z W T R)

ipra_subst piecePermutation [subst_conjugateData,subst_pieceModulus,subst_pieceUnit,subst_pieceInverse]

theorem pieceClass.permutation (R : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] pieceClass F p a m d y z W T i) :
    Γ ⊢[PRAAx] permutes (conjugateBody false) (conjugateBody true)
      (size (pieceModulus p a) m m) (piecePermutation p a m z W T R) :=
  conjugate_permutation (pieceModulus_ge_two a hp) (pieceClass.basis R hp h)

theorem pieceClass.conjugate_iff (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (hr : let b := shearCandidateWidth p a (a+one) m z
      Γ ⊢[PRAAx] lt R (size p b (monus m b)))
    (hj : Γ ⊢[PRAAx] lt j (size (pieceModulus p a) m m)) :
    let l := conjugate (pieceModulus p a) m (pieceUnit p a m z W T R) (pieceInverse p a m z W T R) j
    Γ ⊢[PRAAx] Fm.iff (pieceClass F p a m d y z W T j) (pieceClass F p a m d y z W T l) := by
  refine .andI (.impI (pieceClass.forward hp.wk hf.wk Prf.hyp0 hr.wk).andE₁) (.impI ?_)
  let l := conjugate (pieceModulus p a) m (pieceUnit p a m z W T R) (pieceInverse p a m z W T R) j
  have h : pieceClass F p a m d y z W T l :: Γ ⊢[PRAAx] pieceClass F p a m d y z W T l := Prf.hyp0
  have u := (pieceClass.backward hp.wk hf.wk h hr.wk).andE₁
  have e := conjugate_inverse (pieceModulus_ge_two a hp.wk)
    (pieceClass.basis R hp.wk h).andE₂.andE₂ hj.wk
  ipra_rw [e] at u using [subst_pieceClass]
  exact u

theorem pieceBit_conjugate (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (hr : let b := shearCandidateWidth p a (a+one) m z
      Γ ⊢[PRAAx] lt R (size p b (monus m b)))
    (hj : Γ ⊢[PRAAx] lt j (size (pieceModulus p a) m m)) :
    let l := conjugate (pieceModulus p a) m (pieceUnit p a m z W T R) (pieceInverse p a m z W T R) j
    Γ ⊢[PRAAx] pieceBit F p a m d y z W T l ≐ pieceBit F p a m d y z W T j := by
  let l := conjugate (pieceModulus p a) m (pieceUnit p a m z W T R) (pieceInverse p a m z W T R) j
  have h := pieceClass.conjugate_iff (W := W) (T := T) hp hf hr hj
  have s := pieceBit_iff (Γ := Γ) F p a m d y z W T j
  have t := pieceBit_iff (Γ := Γ) F p a m d y z W T l
  refine .orE (pieceBit_cases F p a m d y z W T j) ?_ ?_
  · refine .orE (pieceBit_cases F p a m d y z W T l) (Prf.hyp0.eqTrans Prf.hyp1.eqSymm) ?_
    exact clash _ Prf.hyp1 (s.wk.wk.iffMpr (h.wk.wk.iffMpr (t.wk.wk.iffMp Prf.hyp0)))
  · exact (t.wk.iffMpr (h.wk.iffMp (s.wk.iffMp Prf.hyp0))).eqTrans Prf.hyp0.eqSymm

#print axioms pieceClass.permutation
#print axioms pieceClass.conjugate_iff
#print axioms pieceBit_conjugate

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
