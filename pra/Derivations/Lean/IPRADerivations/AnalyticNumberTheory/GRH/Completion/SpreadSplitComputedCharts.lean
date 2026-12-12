import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitWalkStart

/-! The chain charts are determined entirely by the query.
At every prime they satisfy the matrix tests for all dual
indices, including those whose projected list is empty. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support subst_dimension subst_support)
open SpreadKrylov (word rows subst_word placeKey firstWord subst_placeKey sameMatrix subst_sameMatrix
  equalMod subst_equalMod word_congr separatesAt subst_distinctPair)
open SpreadKrylov (dot subst_dot mixed_at row_at col_at fixedLast subst_fixedLast subst_args)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (subst_digit)
open SpreadKrylov (args read_word columns reverseRows starts lastDual subst_starts subst_lastDual
  subst_columns subst_reverseRows subst_firstWord)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

def computed : Charts :=
  ⟨coordTable,dualTable,turnTable vectors coordTable,probes vectors,vectors,orbit⟩

theorem computed_row (p r k s d l a : PTm n)
    (f : Γ ⊢[PRAAx] field p (dimension r k)) (hl : Γ ⊢[PRAAx] lt l s)
    (ha : Γ ⊢[PRAAx] lt a (lengthAt (pairT l (query p r k s d)))) :
    Γ ⊢[PRAAx] computed.row p (dimension r k) (r+r) (pairT l (query p r k s d)) a := by
  let t := pairT l (query p r k s d)
  let N := dimension r k
  let v := firstWord vectors p N t a
  have act := coord_action p r k s d l v a f hl ha
  have start := initial p r k s d l a f hl ha
  have cols := forward_columns dualTable firstSeed p N (r+r) (pairT v t) f.andE₁
  have rev := backward_rows dualTable (lastSeed vectors) p N (r+r) (pairT v t) f.andE₁
  have last := probes_last vectors p r k s d l v f.andE₁
  have change := turn_action vectors p r k s d l a f hl ha
  have fixed := fixes vectors p r k s d l a f hl ha
  have sep := separate vectors coordTable p r k s d l a f hl ha
  exact .andI (.andI act start) (.andI cols (.andI rev (.andI last
    (.andI change.andE₁ (.andI change.andE₂ (.andI fixed sep))))))

theorem computed_tests (p r k s D : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] computed.tests p r k s D := by
  have hn : Γ ⊢[PRAAx] le one (dimension r k) := by ipra_le! using [dimension]
  have f : Γ ⊢[PRAAx] field p (dimension r k) := .andI pr.andE₁ (.andI hn pr)
  unfold Charts.tests Charts.places Charts.atPlace
  ipra_enter [_hd,hl,ha] with [f] using [subst_field,subst_dimension,subst_lengthAt,subst_query,
    Charts.subst_row]
  exact computed_row _ _ _ _ _ _ _ f hl ha

#print axioms computed_row
#print axioms computed_tests

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
