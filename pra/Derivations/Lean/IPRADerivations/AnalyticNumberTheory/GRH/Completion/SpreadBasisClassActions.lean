import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisClassGenerator
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTaggedCycles
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisPermutationFamily

/-! # A finite list of computed class generators

Both the archimedean and local tests use the same list. The
prime and the local bases do not occur in its program. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 11500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (range)
open RationalBlockProjection (taggedFamily taggedAction subst_taggedAction tagged_of_sparse squares returns labels cyclic_laws)
open RationalCyclicAction (commuting periodic traceBound subst_commuting subst_periodic subst_traceBound)
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram)
open TerminalReferenceGram (count subst_count)
open TerminalSourceFamilyTable (columns subst_columns)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open private listData from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisTwistedLists

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def classBody
    (build : PTm 2 → PTm 2 → PTm 2 → PTm 2 → PTm 2 → PTm 2 → PTm 2 → PTm 2 → PTm 2) : PTm 2 :=
  let s := fstT (sndT (var 1))
  let a := fstT (sndT (sndT (var 1)))
  let b := sndT (sndT (sndT (var 1)))
  build (fstT s) (fstT (sndT s)) (sndT (sndT s))
    (fstT b) (sndT b) (fstT (var 1)) (entry (fstT a) (var 0)) (entry (sndT a) (var 0))

def classActions (S q c m N r tags K f : PTm n) :=
  sequence (classBody generator) f (pairT r (listData S q c tags K m N))

def transfers (S q c m N r tags K f : PTm n) :=
  sequence (classBody transferList) f (pairT r (listData S q c tags K m N))

ipra_subst transfers

def validActions (S q c m N r tags K f : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    validGenerator (Syn.shift S) (Syn.shift q) (Syn.shift c) (Syn.shift m) (Syn.shift N)
      (Syn.shift r) (entry (Syn.shift tags) (var 0)) (entry (Syn.shift K) (var 0)))

ipra_subst classActions
ipra_subst validActions [Syn.shift_subst,Syn.subst_shift,subst_validGenerator,subst_entry]

variable {S q c m N r tags K f i : PTm n}

theorem class_actions_at (S q c m N r tags K : PTm n) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] entry (classActions S q c m N r tags K f) i ≐
      generator S q c m N r (entry tags i) (entry K i) := by
  refine (sequence_decode (classBody generator) hi).eqTrans ?_
  ipra_eval [classBody,listData,subst_generator,subst_entry]

theorem transfers_at (S q c m N r tags K : PTm n) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] entry (transfers S q c m N r tags K f) i ≐
      transferList S q c m N r (entry tags i) (entry K i) := by
  refine (sequence_decode (classBody transferList) hi).eqTrans ?_
  ipra_eval [classBody,listData,subst_transferList,subst_entry]

theorem generator_range (h : Γ ⊢[PRAAx] validGenerator S q c m N r tags K) :
    Γ ⊢[PRAAx] range tags r := by
  unfold range
  ipra_enter [hj] using [subst_entry]
  exact (h.andE₂.allOpen.wk.impE hj).andE₁

theorem tagged_actions (h : Γ ⊢[PRAAx] validActions S q c m N r tags K f) :
    Γ ⊢[PRAAx] taggedFamily (classActions S q c m N r tags K f) tags
      (transfers S q c m N r tags K f) (count (cellDiagram S q c) (columns S)) r f := by
  unfold taggedFamily
  ipra_enter [hi] using [subst_taggedAction,subst_entry,subst_classActions,subst_transfers,
    subst_count,subst_cellDiagram,subst_columns]
  ipra_scope i sh Δ shifting [S,q,c,m,N,r,tags,K]
  ipra_rw [class_actions_at S' q' c' m' N' r' tags' K' hi,
    transfers_at S' q' c' m' N' r' tags' K' hi] using [subst_taggedAction]
  exact tagged_of_sparse _ _ (generator_range (h.allOpen.wk.impE hi))

theorem permutations_of_actions (h : Γ ⊢[PRAAx] validActions S q c m N r tags K f) :
    Γ ⊢[PRAAx] permutationFamily S q c m N r (classActions S q c m N r tags K f) tags K f := by
  unfold permutationFamily
  ipra_enter [hi] using [subst_classPermutation,subst_entry,subst_classActions]
  ipra_scope i sh Δ shifting [S,q,c,m,N,r,tags,K]
  ipra_rw [class_actions_at S' q' c' m' N' r' tags' K' hi] using [subst_classPermutation]
  exact generator_permutation (h.allOpen.wk.impE hi)

/-- Check pairs and individual cycles of the small transfers. The
label for one generator can be unrelated to all the other labels. -/
def actionCycles (S q c m N r tags K f C z : PTm n) :=
  let V := transfers S q c m N r tags K f
  let k := count (cellDiagram S q c) (columns S)
  squares tags V k r f ⋏ returns tags V k r (succ z) f ⋏ labels C tags r (succ z) f

theorem action_laws {T C z s : PTm n}
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth S q c r)
    (valid : Γ ⊢[PRAAx] validActions S q c m N r tags K f)
    (code : Γ ⊢[PRAAx] T ≐ classActions S q c m N r tags K f)
    (h : Γ ⊢[PRAAx] actionCycles S q c m N r tags K f C z) :
    Γ ⊢[PRAAx] commuting T s f ⋏ periodic T s (succ z) f ⋏ traceBound T s (succ z) f s := by
  ipra_rw [code] using [subst_commuting,subst_periodic,subst_traceBound]
  exact cyclic_laws dim (tagged_actions valid) h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂

#print axioms action_laws
#print axioms tagged_actions
#print axioms class_actions_at
#print axioms permutations_of_actions

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
