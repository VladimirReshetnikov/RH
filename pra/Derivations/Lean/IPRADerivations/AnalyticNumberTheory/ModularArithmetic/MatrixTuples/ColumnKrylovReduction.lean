import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnKrylovProper
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnDisjointInduction

/-! # Reduction of radical cancellation to full block Krylov bases

The first dependence is found by bounded search. Only a square
prefix of independent blocks can evade the proper-space argument.
At rank one, cancellation already holds for the canonical packet. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size subst_args subst_mul
open LeanProofs.IPRA.Analysis
open RationalGaussianEmbedding (scalarZero)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open PackedRectangle (frameTest subst_frameTest width_le_height frameInverse_spec blockCount_spec)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b g i : PTm n}

def fullKrylovAt (p N b g : PTm n) :=
  let q := Syn.shift p
  let m := Syn.shift N
  let a := Syn.shift b
  let j := Syn.shift g
  Fm.all (a * var 0 ≐ m ⟶ frameTest q m (a * var 0) (orbitBlocks q m a j (var 0)) ≐ one ⟶
    cosetSum degreeCode lowerCode q m a (canonicalData q m) j ≐ scalarZero)

ipra_subst fullKrylovAt [Syn.shift_subst,Syn.subst_shift,subst_frameTest,subst_orbitBlocks,
  subst_cosetSum,subst_canonicalData]

theorem fullKrylovAt_apply (d : Γ ⊢[PRAAx] fullKrylovAt p N b g)
    (e : Γ ⊢[PRAAx] b*i ≐ N)
    (f : Γ ⊢[PRAAx] frameTest p N (b*i) (orbitBlocks p N b g i) ≐ one) :
    Γ ⊢[PRAAx] cosetSum degreeCode lowerCode p N b (canonicalData p N) g ≐ scalarZero := by
  ipra_elim d at i with [e,f] using [fullKrylovAt,subst_frameTest,subst_orbitBlocks,subst_cosetSum,
    subst_canonicalData]

theorem krylov_reduce (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] le one b) (hl : Γ ⊢[PRAAx] le b (monus N b))
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one))
    (ih : Γ ⊢[PRAAx] smallerCosets degreeCode lowerCode p N b (canonicalData p N))
    (d : Γ ⊢[PRAAx] le two b ⟶ fullKrylovAt p N b g) :
    Γ ⊢[PRAAx] cosetSum degreeCode lowerCode p N b (canonicalData p N) g ≐ scalarZero := by
  have h := half_proper hb hl
  ipra_cases (lt_or_eq_of_le hb) as [big,line] with [hf,hb,hl,hg,ih,d,h]
  · have a := blockCount_spec (tupleWord p N g) hf.andE₁ hb (le_of_lt h)
    have width := width_le_height hf.andE₁ (frameInverse_spec a.andE₂.andE₁).andE₂
    ipra_cases (lt_or_eq_of_le width) as [proper,full] with [hf,hb,hl,hg,ih,d,big,a]
    · have v := (canonical_labels hf.andE₂.andE₂ hf.andE₂.andE₁).andE₁
      exact orbit_proper_zero hf hb hl hg v ih a.andE₁ proper a.andE₂.andE₁ a.andE₂.andE₂
    exact fullKrylovAt_apply (d.impE big) full a.andE₂.andE₁
  ipra_rw [line.eqSymm] using [subst_cosetSum,subst_canonicalData]
  exact line_coset_zero hf (lt_of_le_of_lt hb h) hg

#print axioms fullKrylovAt_apply
#print axioms krylov_reduce

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
