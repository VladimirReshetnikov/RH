import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisShortSource
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPivots
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower

/-! # A common basis for the ramified source

The basis consists of pivot columns of the explicit short source.
Its indices are chosen before the prime. The cyclic trace bound
controls the number of columns retained. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalSyntheticBounds (natCode)
open Primes (prime)
open RationalCyclicAction (joint bound pivotBasis pivotCount pivotCoordinates pivot_properties
  pivot_integral pivot_span pivot_rank retained_rank)
open RationalFullRankSolver (fullColumns)
open RationalIndependentColumns (columnCap)
open RationalMatrixAlgebra (matEq matMul integralRect)
open TerminalSourceFamilyTable (familyAt tableSize subst_tableSize)
open TerminalSourceFamilyRowBounds (subst_familyAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S q c k f h a z B s p : PTm n}

def sourceConditions (S q c k f h a z B s : PTm n) :=
  lt c (tableSize S) ⋏ le one (length (familyAt S q c)) ⋏ le one k ⋏ le one f ⋏ le one h ⋏
    le q (f*k) ⋏ boxesByColour S c f a ⋏ (s ≐ sumWidth S q c (pw (succ z) f * B))

ipra_subst sourceConditions [subst_tableSize,subst_length,subst_familyAt,subst_boxesByColour,subst_sumWidth]

def shortRank (S q c k f z B s : PTm n) :=
  pivotCount (sumMetric S q c (pw (succ z) f * B)) (scalarMoves S q c z f B)
    (unitBasis S q c k f z B) s f

def shortBasis (S q c k f z B s : PTm n) :=
  pivotBasis (sumMetric S q c (pw (succ z) f * B)) (scalarMoves S q c z f B)
    (unitBasis S q c k f z B) s f

theorem short_basis_test (hp : Γ ⊢[PRAAx] prime p)
    (data : Γ ⊢[PRAAx] sourceConditions S q c k f h a z B s) :
    let r := shortRank S q c k f z B s
    let V := shortBasis S q c k f z B s
    Γ ⊢[PRAAx] integralRect p (matMul (unitTest p S q c k f z B) V s s r) s r := by
  intro r V
  unfold sourceConditions at data
  ipra_rcases data as ⟨hc,ht,hk,hf,hh,rows,boxes,dim⟩
  have g := positive_sum_metric hc ht dim
  have test := short_source_at hp hc ht hk hf hh rows boxes dim
  exact pivot_integral hp g.andE₁ g.andE₂ test.andE₂.andE₂.andE₂

theorem short_basis (data : Γ ⊢[PRAAx] sourceConditions S q c k f h a z B s) :
    let G := sumMetric S q c (pw (succ z) f * B)
    let r := shortRank S q c k f z B s
    let V := shortBasis S q c k f z B s
    Γ ⊢[PRAAx] fullColumns V s r ⋏ joint (scalarMoves S q c z f B) s (succ z) f V r ⋏
      columnCap G V s r (bound (natCode (sourceBound k f h a)) f) ⋏
      le (succ z * s) (succ z * r + f*s) := by
  intro G r V
  unfold sourceConditions at data
  ipra_rcases data as ⟨hc,ht,hk,hf,hh,rows,boxes,dim⟩
  have g := positive_sum_metric hc ht dim
  have test := short_source_at PhiLower.prime_two hc ht hk hf hh rows boxes dim
  have laws := RationalBlockProjection.rotation_laws z f B _ dim
  have hd := Common.one_le_succ (Γ := Γ) z
  have comm := laws.andE₁
  have per := laws.andE₂.andE₁
  have pv := pivot_properties g.andE₁ g.andE₂ comm per test.andE₂.andE₂.andE₁
  have cnt := pivot_rank g.andE₁ g.andE₂ hd comm per test.andE₁
  have loss := retained_rank G _ _ _ _ _ g.andE₁ g.andE₂ hd comm per laws.andE₂.andE₂
  exact .andI pv.andE₁ (.andI pv.andE₂.andE₁ (.andI pv.andE₂.andE₂
    (le_congr (.eqRefl _) (congrAdd (congrMul (.eqRefl _) cnt.eqSymm) (.eqRefl _)) loss)))

theorem short_basis_span {X l : PTm n} (data : Γ ⊢[PRAAx] sourceConditions S q c k f h a z B s)
    (hx : Γ ⊢[PRAAx] joint (scalarMoves S q c z f B) s (succ z) f X l) :
    let G := sumMetric S q c (pw (succ z) f * B)
    let r := shortRank S q c k f z B s
    let V := shortBasis S q c k f z B s
    let T := scalarMoves S q c z f B
    let W := unitBasis S q c k f z B
    Γ ⊢[PRAAx] matEq (matMul V (pivotCoordinates G T W s (succ z) f X l) s r l) X s l := by
  unfold sourceConditions at data
  ipra_rcases data as ⟨hc,ht,hk,hf,hh,rows,boxes,dim⟩
  have g := positive_sum_metric hc ht dim
  have test := short_source_at PhiLower.prime_two hc ht hk hf hh rows boxes dim
  have laws := RationalBlockProjection.rotation_laws z f B _ dim
  exact pivot_span g.andE₁ g.andE₂ (Common.one_le_succ z) laws.andE₁ test.andE₁ hx

#print axioms short_basis_test
#print axioms short_basis
#print axioms short_basis_span

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
