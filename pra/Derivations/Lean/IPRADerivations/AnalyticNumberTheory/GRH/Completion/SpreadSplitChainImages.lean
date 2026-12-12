import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitImageProduct

/-! Install the actual projected lists at the normalized chain.
The sum of acceptance bits is paid by the product theorem.
Every local entry refers to an accepted global basis. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support subst_dimension subst_support)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

def keep := testBody (matrixCode blockDigits) (formCode blockDigits) blockDual

def query (p r k s d : PTm n) := pairT d (chainInput p r k s)

def lengthAt (t : PTm n) := inst2 (LocalImages.sizes keep) (fstT t) (sndT t)

def owner : PTm 2 :=
  let t := sndT (sndT (sndT (var 1)))
  LocalImages.representative keep (sndT t) (fstT t) (var 0)

ipra_subst query
ipra_subst lengthAt

theorem length_at (l w : PTm n) :
    Γ ⊢[PRAAx] lengthAt (pairT l w) ≐ inst2 (LocalImages.sizes keep) l w :=
  congrInst2 _ (fst_pair _ _) (snd_pair _ _)

theorem owner_at (p N L v l w j : PTm n) :
    Γ ⊢[PRAAx] inst2 owner j (SpreadKrylov.args p N L (pairT v (pairT l w))) ≐
      LocalImages.representative keep w l j := by
  unfold SpreadKrylov.args
  ipra_eval [owner,LocalImages.subst_representative]

theorem chain_count (p r k s d : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] le (inst2 (tally (matrixCode blockDigits) (formCode blockDigits) blockDual) d
      (chainInput p r k s)) (ap2 (prodF (LocalImages.sizes keep)) s (query p r k s d)) := by
  have hn : Γ ⊢[PRAAx] le one (dimension r k) := by ipra_le! using [dimension]
  have f : Γ ⊢[PRAAx] field p (dimension r k) := .andI pr.andE₁ (.andI hn pr)
  exact LocalImages.tally_product _ _ _ p _ s (support p r k s) d
    (blockPayload p r k s (chainForm p r k s)) f

theorem admitted (p r k s d g : PTm n)
    (h : Γ ⊢[PRAAx] LocalImages.live keep (query p r k s d) g) :
    Γ ⊢[PRAAx] lt g (survivors p (dimension r k) s) ⋏ chainBit p r k s d g ≐ one := by
  let V := support p r k s
  let u := blockPayload p r k s (chainForm p r k s)
  let a := matrixCode blockDigits
  let b := formCode blockDigits
  have hg := lt_congr (.eqRefl _) (LocalImages.source_size p (dimension r k) s V d u) h.andE₁
  refine .andI hg ((test_at a b blockDual V d g (data p (dimension r k) s u)).eqSymm.eqTrans ?_)
  have pass := h.andE₂
  ipra_cases (LocalImages.bit_cases (Γ := Γ) a b blockDual V d g (data p (dimension r k) s u))
    as [miss,hit] with [pass]
  · exact .botE _ (pass.impE miss)
  · exact hit

theorem owner_valid (p r k s d l v j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (lengthAt (pairT l (query p r k s d)))) :
    let z := SpreadKrylov.args p (dimension r k) (r+r) (pairT v (pairT l (query p r k s d)))
    let g := inst2 owner j z
    Γ ⊢[PRAAx] lt g (survivors p (dimension r k) s) ⋏ chainBit p r k s d g ≐ one ⋏
      LocalImages.locate keep (query p r k s d) l g ≐ j := by
  have h := LocalImages.selected_image _ _ _ _ (lt_congr (.eqRefl _) (length_at l _) hj)
  have a := admitted p r k s d _ h.andE₁
  dsimp only
  ipra_rw [owner_at] using [subst_chainBit,LocalImages.subst_locate]
  exact .andI a.andE₁ (.andI a.andE₂ h.andE₂.andE₂)

#print axioms chain_count
#print axioms owner_valid

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
