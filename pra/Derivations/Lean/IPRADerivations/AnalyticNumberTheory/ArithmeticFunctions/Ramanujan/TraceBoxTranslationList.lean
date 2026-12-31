import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxTranslationBit
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxTranslationCodes
import IPRADerivations.Foundations.FilteredEnumerationCode
import IPRADerivations.Foundations.FilteredPairs

/-! # Enumeration of the two cleared unitary matrices modulo K

The search scans pairs of bounded residue words in lexicographic order.
The right word varies fastest. Every index below the computed count
gives a pair passing both tests. Ranking such a pair recovers its index. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Foundations
open FilteredEnumeration (rank sel)
open FiniteSetExponential (pair_fst pair_snd)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst wordLimit [pw,phi,subst_ap2]

private def wordTest : PTm 9 :=
  let d := wordLimit (var 2) (var 8) (var 4)
  translationBit (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
    (quo (var 0) d) (rem (var 0) d)

def translationKeep : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 7 (var 1))) wordTest

def translationArgs (T P U V a L H K : PTm n) :=
  pairT T (pairT P (pairT U (pairT V (pairT a (pairT L (pairT H K))))))

ipra_subst translationArgs [subst_pairT]

theorem translation_keep (T P U V a L H K b c : PTm n)
    (hc : Γ ⊢[PRAAx] lt c (wordLimit P K V)) :
    Γ ⊢[PRAAx] Fm.iff (neg (inst2 translationKeep (b*wordLimit P K V+c)
      (translationArgs T P U V a L H K) ≐ zero)) (readerTests T P U V a L H K b c K zero) := by
  let d := wordLimit P K V
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hc)
  have h : Γ ⊢[PRAAx] inst2 translationKeep (b*d+c) (translationArgs T P U V a L H K) ≐
      translationBit T P U V a L H K b c := by
    refine (subst_pairVector_eq (k := 7) wordTest (b*d+c) ![T,P,U,V,a,L,H,K]).eqTrans ?_
    simp only [wordTest,subst_translationBit,subst_wordLimit,quo,rem,subst_ap2]
    ipra_rw [pair_fst (i := b) pos hc,pair_snd (i := b) pos hc] using [subst_translationBit]
  have t := translation_bit (Γ := Γ) T P U V a L H K b c
  exact .iffI (.impI (t.wk.iffMp (Order.ne_zero_congr h.wk .hyp0)))
    (.impI (Order.ne_zero_congr h.eqSymm.wk (t.wk.iffMpr .hyp0)))

def translationCount (T P U V a L H K : PTm n) :=
  rank translationKeep (wordLimit P K U*wordLimit P K V) (translationArgs T P U V a L H K)

def wordRank (T P U V a L H K b c : PTm n) :=
  rank translationKeep (b*wordLimit P K V+c) (translationArgs T P U V a L H K)

def selectTranslation (T P U V a L H K r : PTm n) :=
  sel translationKeep r (wordLimit P K U*wordLimit P K V) (translationArgs T P U V a L H K)

ipra_subst translationCount [rank,subst_translationArgs,subst_wordLimit]
ipra_subst wordRank [rank,subst_translationArgs,subst_wordLimit]
ipra_subst selectTranslation [FilteredEnumerationCode.subst_sel,subst_translationArgs,subst_wordLimit]

theorem translation_count_le (T P U V a L H K : PTm n) :
    Γ ⊢[PRAAx] le (translationCount T P U V a L H K) (wordLimit P K U*wordLimit P K V) :=
  FilteredEnumerationCode.count_le _ _ _

theorem translation_pick (T P U V a L H K r : PTm n)
    (hr : Γ ⊢[PRAAx] lt r (translationCount T P U V a L H K)) :
    let x := selectTranslation T P U V a L H K r
    let b := quo x (wordLimit P K V)
    let c := rem x (wordLimit P K V)
    Γ ⊢[PRAAx] lt b (wordLimit P K U) ⋏ lt c (wordLimit P K V) ⋏
      readerTests T P U V a L H K b c K zero ⋏ wordRank T P U V a L H K b c ≐ r := by
  have s := FilteredPairs.pick_spec translationKeep (wordLimit P K U) (wordLimit P K V)
    (translationArgs T P U V a L H K) r hr
  ipra_rcases s as ⟨hb,hc,hk,e⟩
  exact .andI hb (.andI hc (.andI ((translation_keep T P U V a L H K _ _ hc).iffMp hk) e))

theorem word_rank (T P U V a L H K b c : PTm n)
    (hb : Γ ⊢[PRAAx] lt b (wordLimit P K U)) (hc : Γ ⊢[PRAAx] lt c (wordLimit P K V))
    (h : Γ ⊢[PRAAx] readerTests T P U V a L H K b c K zero) :
    let r := wordRank T P U V a L H K b c
    let x := selectTranslation T P U V a L H K r
    Γ ⊢[PRAAx] lt r (translationCount T P U V a L H K) ⋏
      (quo x (wordLimit P K V) ≐ b) ⋏ (rem x (wordLimit P K V) ≐ c) :=
  FilteredPairs.rank_spec translationKeep _ _ _ _ _ hb hc
    ((translation_keep T P U V a L H K b c hc).iffMpr h)

#print axioms translation_keep
#print axioms translation_count_le
#print axioms translation_pick
#print axioms word_rank

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
