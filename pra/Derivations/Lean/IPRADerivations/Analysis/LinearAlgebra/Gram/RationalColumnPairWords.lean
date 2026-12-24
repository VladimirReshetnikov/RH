import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectRestore

/-! # A bounded word for two integral residue columns -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open RationalIntegralBlocks (integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairCount (d B : PTm n) :=
  let H := pw (pw B one) d
  succ (pairT H H)

def pairFirst (d B j : PTm n) := readRect B d one (fstT j)
def pairSecond (d B j : PTm n) := readRect B d one (sndT j)

ipra_subst pairCount [subst_pairT]
ipra_subst pairFirst [subst_readRect,subst_fstT]
ipra_subst pairSecond [subst_readRect,subst_sndT]

theorem pair_integral (d B j : PTm n) :
    Γ ⊢[PRAAx] integerRect (pairFirst d B j) d one ⋏ integerRect (pairSecond d B j) d one :=
  .andI (readRect_integer B d one (fstT j)) (readRect_integer B d one (sndT j))

theorem pair_word (d X Y : PTm n) {B : PTm n} (hB : Γ ⊢[PRAAx] le one B) :
    let j := pairT (rectKey X d one B) (rectKey Y d one B)
    Γ ⊢[PRAAx] lt j (pairCount d B) ⋏
      (rectKey (pairFirst d B j) d one B ≐ rectKey X d one B) ⋏
      (rectKey (pairSecond d B j) d one B ≐ rectKey Y d one B) := by
  intro j
  refine .andI (Common.lt_succ_of_le (pairT_mono (le_of_lt (rectKey_lt X d one hB))
    (le_of_lt (rectKey_lt Y d one hB)))) (.andI ?_ ?_)
  · unfold pairFirst j
    ipra_rw [fst_pair] using [subst_readRect,subst_rectKey]
    exact rectKey_readRect X d one hB
  · unfold pairSecond j
    ipra_rw [snd_pair] using [subst_readRect,subst_rectKey]
    exact rectKey_readRect Y d one hB

#print axioms subst_pairCount
#print axioms subst_pairFirst
#print axioms subst_pairSecond
#print axioms pair_integral
#print axioms pair_word

end LeanProofs.IPRA.Analysis.RationalLatticeBox
