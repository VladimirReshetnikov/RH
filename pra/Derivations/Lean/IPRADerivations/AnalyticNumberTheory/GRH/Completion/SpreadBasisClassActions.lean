import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisClassGenerator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisPermutationFamily

/-! # A finite list of computed class generators

Both the archimedean and local tests use the same list. The
prime and the local bases do not occur in its program. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 11500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open private listData from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisTwistedLists

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def generatorBody : PTm 2 :=
  let s := fstT (sndT (var 1))
  let a := fstT (sndT (sndT (var 1)))
  let b := sndT (sndT (sndT (var 1)))
  generator (fstT s) (fstT (sndT s)) (sndT (sndT s))
    (fstT b) (sndT b) (fstT (var 1)) (entry (fstT a) (var 0)) (entry (sndT a) (var 0))

def classActions (S q c m N r tags K f : PTm n) :=
  sequence generatorBody f (pairT r (listData S q c tags K m N))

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
  refine (sequence_decode generatorBody hi).eqTrans ?_
  ipra_eval [generatorBody,listData,subst_generator,subst_entry]

theorem permutations_of_actions (h : Γ ⊢[PRAAx] validActions S q c m N r tags K f) :
    Γ ⊢[PRAAx] permutationFamily S q c m N r (classActions S q c m N r tags K f) tags K f := by
  unfold permutationFamily
  ipra_enter [hi] using [subst_classPermutation,subst_entry,subst_classActions]
  ipra_scope i sh Δ shifting [S,q,c,m,N,r,tags,K]
  ipra_rw [class_actions_at S' q' c' m' N' r' tags' K' hi] using [subst_classPermutation]
  exact generator_permutation (h.allOpen.wk.impE hi)

#print axioms class_actions_at
#print axioms permutations_of_actions

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
