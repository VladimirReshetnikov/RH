import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisSection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedConjugationPermutation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedStandardMass
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedDeepLifts
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceAction
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOppositeSignProduct

/-! # Central weights descend to coarser matrix codes

A lifted basis change permutes all high codes. In a fibre over
an invertible matrix every summand has invertible input, so centrality
on units suffices. Outside the fibre both summands vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (isEq subst_isEq isEq_of_eq isEq_of_ne)
open RationalDivision (multiply_rationalEq_congr rationalEq_refl)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (multiply subst_multiply)
open RationalPermutationSum (reindexes)
open RationalOppositeSignProduct (multiply_natCode_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D : PTm 2} {p a d s m K L U V i j v : PTm n}

theorem deepLifts_at_base (q m i : PTm n) :
    Γ ⊢[PRAAx] inst2 deepLifts i (pairT q m) ≐ rationalLift q m m i := by
  ipra_eval! [deepLifts,subst_rationalLift]

theorem standardTerms_at_lift (D : PTm 2) (q a m N v j i : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] inst2 (standardTerms deepLifts D) i (pairT (standardArgs p a m N (pairT q m) v) j) ≐
      multiply (natCode (isEq (changeBase q (pieceModulus p a) m m i) j)) (inst2 D i v) := by
  refine (standardTerms_at deepLifts D p a m N (pairT q m) v j i).eqTrans ?_
  ipra_rw [deepLifts_at_base,localPack_rationalLift q (a+pieceDepth a) m m i hp] using
    [subst_localPack,subst_multiply,subst_natCode,subst_isEq]

private theorem conjugate_term (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (higher : Γ ⊢[PRAAx] le d s)
    (central : Γ ⊢[PRAAx] centralUnits D (pw p s) m v)
    (b : Γ ⊢[PRAAx] basisChange (pw p d) m K L)
    (lifted : Γ ⊢[PRAAx] basisChange (pw p s) m U V)
    (uk : Γ ⊢[PRAAx] changeBase (pw p s) (pw p d) m m U ≐ K)
    (vl : Γ ⊢[PRAAx] changeBase (pw p s) (pw p d) m m V ≐ L)
    (hj : Γ ⊢[PRAAx] lt j (size (pw p d) m m)) (tj : Γ ⊢[PRAAx] frameTest (pw p d) m m j ≐ one)
    (hi : Γ ⊢[PRAAx] lt i (size (pw p s) m m)) :
    let q := pw p d
    let Q := pw p s
    let X := conjugate Q m U V i
    Γ ⊢[PRAAx] multiply (natCode (isEq (changeBase Q q m m X) (conjugate q m K L j))) (inst2 D X v) ≐
      multiply (natCode (isEq (changeBase Q q m m i) j)) (inst2 D i v) := by
  dsimp only
  have hs := le_trans hd higher
  have hq := le_trans hp (le_base_pw hd)
  have hQ := le_trans hp (le_base_pw hs)
  have h := le_trans Common.one_le_two hq
  have e := changeBase_conjugate i h (le_trans Common.one_le_two hQ) (Common.pw_dvd_of_le p higher) uk vl
  ipra_rw [e] using [subst_multiply,subst_natCode,subst_isEq]
  have small := changeBase_lt (pw p s) m m i h
  ipra_cases (eq_or_ne (changeBase (pw p s) (pw p d) m m i) j) as [hit,miss]
    with [hp,hd,hs,hq,hQ,central,b,lifted,hj,tj,hi,small]
  · have t := basisChange.of_reduction hp hd hs hi hit
      (L := frameInverse (pw p d) m m j) (.andI hj (frameInverse_spec tj))
    have c := centralUnits_conjugate hQ central lifted hi (frameTest_of t.andE₂.andE₁ t.andE₂.andE₂)
    ipra_rw [hit] using [subst_multiply,subst_natCode,subst_isEq,subst_conjugate]
    ipra_rw [isEq_of_eq (.eqRefl (conjugate (pw p d) m K L j)),isEq_of_eq (.eqRefl j)] using
      [subst_multiply,subst_natCode]
    exact multiply_rationalEq_congr (rationalEq_refl _) c
  have bad : _ ⊢[PRAAx] neg (conjugate (pw p d) m K L (changeBase (pw p s) (pw p d) m m i) ≐
      conjugate (pw p d) m K L j) :=
    .impI (miss.wk.impE (conjugate_injective hq.wk b.wk small.wk hj.wk .hyp0))
  ipra_rw [isEq_of_ne miss,isEq_of_ne bad] using [subst_multiply,subst_natCode]
  exact (multiply_natCode_zero _).eqTrans (multiply_natCode_zero _).eqSymm

theorem standardMass.conjugate (hp : Γ ⊢[PRAAx] prime p)
    (higher : Γ ⊢[PRAAx] le (a+pieceDepth a) s)
    (central : Γ ⊢[PRAAx] centralUnits D (pw p s) m v)
    (b : Γ ⊢[PRAAx] basisChange (pieceModulus p a) m K L)
    (hj : Γ ⊢[PRAAx] lt j (size (pieceModulus p a) m m))
    (tj : Γ ⊢[PRAAx] frameTest (pieceModulus p a) m m j ≐ one) :
    let N := size (pw p s) m m
    let y := pairT (pw p s) m
    Γ ⊢[PRAAx] standardMass deepLifts D p a m N y v (conjugate (pieceModulus p a) m K L j) ≐
      standardMass deepLifts D p a m N y v j := by
  dsimp only [standardMass]
  have hd := le_trans (pieceDepth_pos (Γ := Γ) a) (le_add_left _ a)
  ipra_obtain ⟨lifted,uk,vl⟩ := basisChange.higher hp.andE₁ hd higher b
  have hQ := le_trans hp.andE₁ (le_base_pw (le_trans hd higher))
  refine RationalPermutationSum.sum_eq (conjugate_permutation hQ lifted) ?_
  unfold reindexes
  ipra_enter [hi] with [hp,hd,higher,central,b,lifted,uk,vl,hj,tj] using
    [Fermat.subst_prime,subst_size,subst_pieceDepth,subst_pieceModulus,subst_centralUnits,
     subst_basisChange,subst_changeBase,subst_frameTest,subst_frameInverse,subst_conjugateData,
     subst_inst2,subst_pairT,subst_standardArgs,subst_conjugate,subst_ap2]
  ipra_rw [conjugateBody_at] using [subst_inst2]
  refine (standardTerms_at_lift D _ _ _ _ _ _ _ hp).eqTrans
    (Prf.eqTrans ?_ (standardTerms_at_lift D _ _ _ _ _ _ _ hp).eqSymm)
  exact conjugate_term hp.andE₁ hd higher central b lifted uk vl hj tj hi

theorem standardMass.orbitMinimum (hp : Γ ⊢[PRAAx] prime p)
    (higher : Γ ⊢[PRAAx] le (a+pieceDepth a) s)
    (central : Γ ⊢[PRAAx] centralUnits D (pw p s) m v)
    (hj : Γ ⊢[PRAAx] lt j (size (pieceModulus p a) m m))
    (tj : Γ ⊢[PRAAx] frameTest (pieceModulus p a) m m j ≐ one) :
    let N := size (pw p s) m m
    let y := pairT (pw p s) m
    Γ ⊢[PRAAx] standardMass deepLifts D p a m N y v (orbitMinimum (pieceModulus p a) m j) ≐
      standardMass deepLifts D p a m N y v j :=
  standardMass.conjugate hp higher central (orbitMinimum.basis m j (pieceModulus_ge_two a hp)) hj tj

#print axioms deepLifts_at_base
#print axioms standardTerms_at_lift
#print axioms standardMass.conjugate
#print axioms standardMass.orbitMinimum

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
