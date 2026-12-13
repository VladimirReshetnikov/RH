import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftUnits
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueFoldExchange
import IPRADerivations.Foundations.RuntimePermutationSums

/-! A product of lifted residue vectors is unchanged by a permutation
word. Each descent in the numerical sorting trace swaps two adjacent
factors. This uses the monic tensor laws at full precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap
  (swapWord subst_swapWord sumSwapBody swapped_digit sum_swap_body_at tau)
open LeanProofs.IPRA.Foundations.RuntimePermutationSums (data subst_data reader reader_at)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (horizon permutationBit)
open LeanProofs.IPRA.Foundations.RuntimeWordSorting
  (sortStep active_cases inactive_of_active_zero step_inactive step_active descent_found
    state subst_state state_zero state_succ fuel permutation_final_identity identityCode
    subst_identityCode identity_code_digit)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthResidueAlgebra (product_fold_congr_bounded)
open HeckeColengthResidueFoldExchange (monic_raw_product_fold_adjacent)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lifted_product_data_congr (f : PTm 2) (p F S H m : PTm n) {x y : PTm n}
    (e : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] liftedProduct f p F S H m x ≐ liftedProduct f p F S H m y := by
  ipra_congr (liftedProduct f (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl p, .eqRefl F, .eqRefl S, .eqRefl H, .eqRefl m, e]

private theorem reader_congr (f : PTm 2) (p F S H m x : PTm n) {w w' : PTm n}
    (e : Γ ⊢[PRAAx] w ≐ w') :
    Γ ⊢[PRAAx] liftedProduct (reader f) p F S H m (data m w x) ≐
      liftedProduct (reader f) p F S H m (data m w' x) :=
  lifted_product_data_congr _ _ _ _ _ _ (congrPairT (congrPairT e (.eqRefl m)) (.eqRefl x))

private theorem adjacent_product (f : PTm 2) (p F S H m w x j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hj : Γ ⊢[PRAAx] lt (succ j) m) :
    Γ ⊢[PRAAx] liftedProduct (reader f) p F S H m (data m (swapWord m w j) x) ≐
      liftedProduct (reader f) p F S H m (data m w x) := by
  let q := pw p (succ H)
  let W := prescribedMonicWord p (succ H) F
  have hq := le_trans hp.andE₁ (le_base_pw (Common.one_le_succ H))
  have fit : Γ ⊢[PRAAx] lt W (pw q F) := lift_monic_word_lt _ _ _ _ (le_trans Common.one_le_two hq)
  have swap := monic_raw_product_fold_adjacent (reader f) q F W S (unit (liftPacket p F S H))
    m j (data m w x) hq hF fit hj
  refine .eqTrans ?_ swap.eqSymm
  apply product_fold_congr_bounded (reader f) (sumSwapBody (reader f))
  ipra_enter [hi] with [hj] using [subst_data,subst_swapWord]
  ipra_scope i sh Δ shifting [m,w,x,j]
  refine (reader_at f m' (swapWord m' w' j') x' i).eqTrans ?_
  refine .eqTrans ?_ (sum_swap_body_at (reader f) j' i (data m' w' x')).eqSymm
  exact (congrInst2 f (swapped_digit m' w' j' i hj hi) (.eqRefl x')).eqTrans
    (reader_at f m' w' x' (tau j' i)).eqSymm

private theorem step_product (f : PTm 2) (p F S H m w x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] liftedProduct (reader f) p F S H m (data m (sortStep m w) x) ≐
      liftedProduct (reader f) p F S H m (data m w x) := by
  ipra_rcases active_cases m w as done | more with [hp,hF]
  · exact reader_congr _ _ _ _ _ _ _ (step_inactive m w (inactive_of_active_zero m w done))
  · refine (reader_congr f p F S H m x (step_active m w more)).eqTrans ?_
    exact adjacent_product f p F S H m w x _ hp hF (descent_found m w more).andE₁

private theorem sorting_product (f : PTm 2) (p F S H m w x t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] liftedProduct (reader f) p F S H m (data m (state m w t) x) ≐
      liftedProduct (reader f) p F S H m (data m w x) := by
  ipra_induct t using [subst_liftedProduct,subst_data,subst_state]
  · exact reader_congr _ _ _ _ _ _ _ (state_zero _ _)
  · ipra_step [ih] with [hp,hF] using [Fermat.subst_prime,subst_liftedProduct,subst_data,subst_state]
    ipra_scope i sh Δ shifting [p,F,S,H,m,w,x]
    refine (reader_congr f p' F' S' H' m' x' (state_succ m' w' i)).eqTrans ?_
    exact (step_product f p' F' S' H' m' (state m' w' i) x' hp hF).eqTrans ih

theorem lifted_product_permutation (f : PTm 2) (p F S H m w x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hw : Γ ⊢[PRAAx] lt w (horizon m)) (ok : Γ ⊢[PRAAx] permutationBit m w ≐ one) :
    Γ ⊢[PRAAx] liftedProduct (reader f) p F S H m (data m w x) ≐
      liftedProduct f p F S H m x := by
  refine (sorting_product f p F S H m w x (fuel m) hp hF).eqSymm.eqTrans ?_
  refine (reader_congr f p F S H m x (permutation_final_identity m w hw ok)).eqTrans ?_
  apply product_fold_congr_bounded (reader f) f
  ipra_enter [hi] using [subst_data,subst_identityCode]
  ipra_scope i sh Δ shifting [m,x]
  exact (reader_at f m' (identityCode m') x' i).eqTrans
    (congrInst2 f (identity_code_digit m' i hi) (.eqRefl x'))

#print axioms lifted_product_data_congr
#print axioms lifted_product_permutation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
