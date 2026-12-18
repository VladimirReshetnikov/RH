import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexGeneratedLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSourceColumns

/-! # Test the unnormalized source against the local columns

The columns depend on the place, the scalar action, the local frame
and the common denominator. Once these are fixed the source matrix Z
appears only as the left factor of an integral product. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.LocalLift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open Primes (prime)
open RationalBlockProjection (rotation_laws)
open RationalDivision (reciprocal)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (integralRect matMul integral_scaled_input integral_scaled_columns)
open SpreadColumnBasis (listInputs scalarMoves scalarTest scalar_gauges sumWidth subst_sumWidth)
open TerminalSourceFamilyTable (familyAt tableSize subst_tableSize)
open TerminalSourceFamilyRowBounds (subst_familyAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def constraints (a : LocalLift n) (I : Index n) (p S q c k f z B b s : PTm n) :=
  let T := scalarMoves S q c z f B
  let F := scalarTest p S q c a.C a.Q k f z B
  let D := localColumns I a.level a.aug p F T s (succ z) f
  scaleMat (reciprocal b) D s (columnCount I a.aug p s)

def columnConditions (a : LocalLift n) (I : Index n) (p S q c Y X k f J z B b Z m s : PTm n) :=
  let r := columnCount I a.aug p s
  listInputs p S q c Y X a.C a.Q k f J B ⋏
    localCosts I a.level a.aug p f s ⋏
    integralRect p (matMul Z (a.constraints I p S q c k f z B b s) m s r) m r

variable (a : LocalLift (n+1)) {I : Index n} {S q c Y X k f J z B b Z m s : PTm n}

def columns (I : Index n) (S q c Y X k f J z B b Z m s : PTm n) :=
  Fm.all (prime (var 0) ⟶ a.columnConditions I.shift (var 0) (Syn.shift S) (Syn.shift q)
    (Syn.shift c) (Syn.shift Y) (Syn.shift X) (Syn.shift k) (Syn.shift f) (Syn.shift J)
    (Syn.shift z) (Syn.shift B) (Syn.shift b) (Syn.shift Z) (Syn.shift m) (Syn.shift s))

theorem raw_of_columns (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth S q c (pw (succ z) f * B))
    (h : Γ ⊢[PRAAx] a.columns I S q c Y X k f J z B b Z m s) :
    Γ ⊢[PRAAx] a.rawTests I S q c Y X k f J z B b Z m s := by
  dsimp only [rawTests]
  ipra_enter [hp] with [hc,ht,dim] using [subst_length,subst_tableSize,subst_familyAt,subst_sumWidth]
  ipra_scope p sh Δ shifting [z,f,B]
  have test := h.allOpen.wk.impE hp
  dsimp only [columnConditions,constraints] at test
  ipra_rcases test as ⟨inputs,cost,integral⟩
  have rank := (scalar_gauges hp hc ht dim (.eqRefl _) inputs).andE₁
  have laws := rotation_laws z' f' B' _ dim
  exact .andI inputs (checks_of_columns _ _ _ hp (Common.one_le_succ _) laws.andE₁ rank
    (.andI cost (integral_scaled_input hp integral)))

theorem columns_of_raw (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth S q c (pw (succ z) f * B))
    (h : Γ ⊢[PRAAx] a.rawTests I S q c Y X k f J z B b Z m s) :
    Γ ⊢[PRAAx] a.columns I S q c Y X k f J z B b Z m s := by
  unfold columns
  ipra_enter [hp] with [hc,ht,dim] using [subst_length,subst_tableSize,subst_familyAt,subst_sumWidth]
  ipra_scope p sh Δ shifting [z,f,B]
  have test := h.allOpen.wk.impE hp
  have rank := (scalar_gauges hp hc ht dim (.eqRefl _) test.andE₁).andE₁
  have laws := rotation_laws z' f' B' _ dim
  have cols := columns_of_checks _ _ _ hp laws.andE₁ laws.andE₂.andE₁ rank test.andE₂
  exact .andI test.andE₁ (.andI cols.andE₁ (integral_scaled_columns hp cols.andE₂))

#print axioms raw_of_columns
#print axioms columns_of_raw

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.LocalLift
