import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedListedWeights
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTraceInvertible
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedUnitClass

/-! # Centrality after restricting to listed signatures

On units at signature precision the unit test always passes.
The remaining lookup depends only on the cyclic power traces,
so the restricted table is a class function. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 25400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.FiniteKeyLookup (contains subst_contains contains_cases)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_refl rationalEq_of_eq rationalEq_trans)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra (condVal condVal_one condVal_zero subst_condVal)
open RationalMatrixValuation (eqAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W : PTm 2} {p a m h w X Y : PTm n}

theorem signatureDepth_pos (a m h : PTm n) :
    Γ ⊢[PRAAx] le one (signatureDepth a m h) :=
  le_trans (pieceDepth_pos a) (le_trans (le_add_right _ _) (signatureDepth_ge a m h))

theorem listedWeights.unit (G W : PTm 2) (L u R x w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] lt X (size (pw p (signatureDepth a m h)) m m))
    (tx : Γ ⊢[PRAAx] frameTest (pw p (signatureDepth a m h)) m m X ≐ one) :
    let z := readingContext p a m h u R x
    let s := signatureDepth a m h
    Γ ⊢[PRAAx] inst2 (listedWeights G W) X (listedArgs L z w) ≐
      condVal (contains (highKey G) L z (liftedSignature p s s m (m+a) X)) (inst2 W X w) scalarZero := by
  let s := signatureDepth a m h
  have ia := integral_rationalLift (pw p s) m m X hp
  have inv : Γ ⊢[PRAAx] frameTest (pw p s) m m
      (localPack p s m m (rationalLift (pw p s) m m X)) ≐ one := by
    ipra_rw [localPack_rationalLift_self hp hx] using [subst_frameTest]
    exact tx
  have t := unimodular_of_frameTest hp (signatureDepth_pos a m h) ia inv
  have ok := frameTest_of_section hp ia t.andE₂.andE₁ (eqAt hp t.andE₂.andE₂.andE₁)
  have val := listedWeights_at (Γ := Γ) G W p a m h u R x L w X
  dsimp only at val
  ipra_rw [deepLifts_at_signature] at val using [subst_listedValue]
  exact val.eqTrans (condVal_one (eqb_of_eq ok))

private theorem gate {i j v t b c : PTm n} {K : PTm 2} {L z : PTm n}
    (l : Γ ⊢[PRAAx] i ≐ condVal (contains K L z b) v scalarZero)
    (r : Γ ⊢[PRAAx] j ≐ condVal (contains K L z c) t scalarZero)
    (e : Γ ⊢[PRAAx] b ≐ c) (eq : Γ ⊢[PRAAx] rationalEq v t) :
    Γ ⊢[PRAAx] rationalEq i j := by
  ipra_rw [e] at l using [subst_condVal,subst_contains]
  ipra_cases (contains_cases K L z c) as [off,on] with [l,r,eq]
  · exact rationalEq_of_eq ((l.eqTrans (condVal_zero off)).eqTrans (r.eqTrans (condVal_zero off)).eqSymm)
  exact rationalEq_trans (rationalEq_of_eq (l.eqTrans (condVal_one on)))
    (rationalEq_trans eq (rationalEq_of_eq (r.eqTrans (condVal_one on)).eqSymm))

theorem listedWeights.swap (G : PTm 2) (L u R x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] centralUnits W (pw p (signatureDepth a m h)) m w)
    (hx : Γ ⊢[PRAAx] lt X (size (pw p (signatureDepth a m h)) m m))
    (tx : Γ ⊢[PRAAx] frameTest (pw p (signatureDepth a m h)) m m X ≐ one)
    (hy : Γ ⊢[PRAAx] lt Y (size (pw p (signatureDepth a m h)) m m))
    (ty : Γ ⊢[PRAAx] frameTest (pw p (signatureDepth a m h)) m m Y ≐ one) :
    let q := pw p (signatureDepth a m h)
    let f := fun Z => inst2 (listedWeights G W) Z (listedArgs L (readingContext p a m h u R x) w)
    Γ ⊢[PRAAx] rationalEq (f (mul q m m m X Y)) (f (mul q m m m Y X)) := by
  let s := signatureDepth a m h
  have hq := le_trans hp.andE₁ (le_base_pw (signatureDepth_pos a m h))
  have oneq := le_trans Common.one_le_two hq
  have l := listedWeights.unit G W L u R x w hp (mul_lt m m m X Y oneq) (frameTest_mul hq hy tx ty)
  have r := listedWeights.unit G W L u R x w hp (mul_lt m m m Y X oneq) (frameTest_mul hq hx ty tx)
  have e := liftedSignature_cyclic (m+a) hp (le_refl s) hx hy
  have eq := centralUnits_at c hx tx hy ty
  exact gate l r e eq

theorem listedWeights.central (G : PTm 2) (L u R x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] centralUnits W (pw p (signatureDepth a m h)) m w) :
    Γ ⊢[PRAAx] centralUnits (listedWeights G W) (pw p (signatureDepth a m h)) m
      (listedArgs L (readingContext p a m h u R x) w) := by
  unfold centralUnits centralUnitRow
  ipra_enter [hx,tx,hy,ty] with [hp,c] using [Fermat.subst_prime,subst_centralUnits,subst_size,
    subst_frameTest,subst_rationalEq,subst_mul,subst_inst2,subst_listedArgs,subst_readingContext,
    subst_signatureDepth,subst_ap2]
  ipra_scope [i,j] _ _ shifting [L,u,R,x]
  exact listedWeights.swap G L' u' R' x' hp c hx tx hy ty

#print axioms signatureDepth_pos
#print axioms listedWeights.unit
#print axioms listedWeights.swap
#print axioms listedWeights.central

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
