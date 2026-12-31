import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnModularInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCayleyLift
import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeEnumeration
import IPRADerivations.Combinatorics.WeightedTests.MatrixTuplePlace

/-! # Cayley factors for the matrices in a simultaneous tuple

A tuple stores the entries row by row. Repack the matrix in column
order before lifting it. The two primes have separate matrix codes
but use the same place index. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (cayleyLift cayley_lift frameTest subst_frameTest subst_cayleyLift)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p m f i j A : PTm n}

theorem unit_frame_test (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] isUnit p m A) :
    Γ ⊢[PRAAx] frameTest p m m (code p m A) ≐ one := by
  have valid := Tuple.single_valid ha
  have test := tupleWord_frame_modular hp hm (Tuple.index_lt hp valid)
  unfold tupleWord at test
  ipra_rw [Tuple.code_index hp valid] at test using [subst_frameTest,subst_code]
  exact test

theorem unit_cayley (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (room : Γ ⊢[PRAAx] lt (two*m+one) p) (ha : Γ ⊢[PRAAx] isUnit p m A) :
    Γ ⊢[PRAAx] cayleyLift p m (code p m A) := by
  have odd : Γ ⊢[PRAAx] lt two p := by ipra_le! with [hm,room]
  exact cayley_lift hp odd room (code_lt A hp.andE₁ hm) (unit_frame_test hp.andE₁ hm ha)

def slotFactors (q p m f i j : PTm n) :=
  let a := Simultaneous.code q p m f i
  let u := Tuple.get q m (Simultaneous.left p m f a) j
  let v := Tuple.get p m (Simultaneous.right p m f a) j
  cayleyLift q m (code q m u) ⋏ cayleyLift p m (code p m v)

ipra_subst slotFactors [Simultaneous.subst_code,Simultaneous.subst_left,Simultaneous.subst_right,
  Tuple.subst_get,subst_code,subst_cayleyLift]

def factorBounds (q p m : PTm n) :=
  prime q ⋏ prime p ⋏ le one m ⋏ lt (two*m+one) q ⋏ lt (two*m+one) p

ipra_subst factorBounds [subst_prime]

theorem slot_factors (b : Γ ⊢[PRAAx] factorBounds q p m)
    (hi : Γ ⊢[PRAAx] lt i (Simultaneous.total q p m f)) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] slotFactors q p m f i j := by
  unfold factorBounds at b
  ipra_rcases b as ⟨hq,hp,hm,l,r⟩
  have a := Simultaneous.code_valid hi
  exact .andI (unit_cayley hq hm l (Tuple.get_unit a.andE₁ hj))
    (unit_cayley hp hm r (Tuple.get_unit a.andE₂ hj))

#print axioms unit_frame_test
#print axioms unit_cayley
#print axioms subst_slotFactors
#print axioms subst_factorBounds
#print axioms slot_factors

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
