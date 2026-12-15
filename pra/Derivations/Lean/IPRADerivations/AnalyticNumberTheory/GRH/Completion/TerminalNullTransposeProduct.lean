import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftUnits
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueFoldExchange
import IPRADerivations.Foundations.RuntimePermutationInvariant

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
  (identityCode subst_identityCode identity_code_digit)
open LeanProofs.IPRA.Foundations.RuntimePermutationInvariant (swapInvariant atWord invariant_permutation)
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

private def liftArgs (p F S H m x : PTm n) := pairT (pairT p F) (pairT (pairT S H) (pairT m x))
ipra_subst liftArgs

private def liftReader (f : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  liftedProduct (reader f) (fstT a) (sndT a) (fstT b) (sndT b) (fstT c)
    (data (fstT c) (var 0) (sndT c))

private theorem lift_reader_at (f : PTm 2) (p F S H m w x : PTm n) :
    Γ ⊢[PRAAx] inst2 (liftReader f) w (liftArgs p F S H m x) ≐
      liftedProduct (reader f) p F S H m (data m w x) := by
  ipra_eval [liftReader,liftArgs,subst_liftedProduct,subst_data]

private theorem lift_invariant (f : PTm 2) (p F S H m x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] swapInvariant (liftReader f) m (liftArgs p F S H m x) := by
  unfold swapInvariant atWord
  ipra_enter [hj] with [hp,hF] using [subst_liftArgs,Fermat.subst_prime]
  refine (lift_reader_at _ _ _ _ _ _ _ _).eqTrans ?_
  exact (adjacent_product _ _ _ _ _ _ _ _ _ hp hF hj).eqTrans
    (lift_reader_at _ _ _ _ _ _ _ _).eqSymm

theorem lifted_product_permutation (f : PTm 2) (p F S H m w x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hw : Γ ⊢[PRAAx] lt w (horizon m)) (ok : Γ ⊢[PRAAx] permutationBit m w ≐ one) :
    Γ ⊢[PRAAx] liftedProduct (reader f) p F S H m (data m w x) ≐
      liftedProduct f p F S H m x := by
  have eq := invariant_permutation _ _ _ _ (lift_invariant f p F S H m x hp hF) hw ok
  refine (lift_reader_at _ _ _ _ _ _ _ _).eqSymm.eqTrans (eq.eqTrans ?_)
  refine (lift_reader_at _ _ _ _ _ _ _ _).eqTrans ?_
  apply product_fold_congr_bounded (reader f) f
  ipra_enter [hi] using [subst_data,subst_identityCode]
  ipra_scope i sh Δ shifting [m,x]
  exact (reader_at f m' (identityCode m') x' i).eqTrans
    (congrInst2 f (identity_code_digit m' i hi) (.eqRefl x'))

#print axioms lifted_product_data_congr
#print axioms lifted_product_permutation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
