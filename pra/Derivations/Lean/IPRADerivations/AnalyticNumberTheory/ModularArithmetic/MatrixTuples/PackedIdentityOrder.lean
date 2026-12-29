import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceAdjoint
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationParts
import IPRADerivations.Foundations.FiniteLargestFiber

/-! # The two identity fibres have the same positive order

The unit itself lies in each fibre. Conjugating transpose in
frame coordinates gives the equality of their counts without
enumerating a complementary block. -/

set_option autoImplicit false
set_option maxHeartbeats 1690000
set_option maxRecDepth 29500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalPermutationSum (sum_natural reindexes)
open LeanProofs.IPRA.Foundations.FiniteLargestFiber
  (count subst_count count_at classBody class_body_at)
open LeanProofs.IPRA.Foundations.FiniteLargestFiber.ClassList (listed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {p a m d y z W T j : PTm n}

def identityOrder (t : PTm 2) (p a m h z w : PTm n) :=
  let x := keyArgs p a m h z zero zero zero w
  count t (keyCount p a m h) x (inst2 t (unit (pw p (signatureDepth a m h)) m) x)

ipra_subst identityOrder [subst_count,subst_keyCount,subst_inst2,subst_unit,subst_keyArgs,
  subst_signatureDepth,subst_ap2]

theorem identityOrder_pos (t : PTm 2) (a m h z w : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le one (identityOrder t p a m h z w) := by
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (signatureDepth a m h)
  let x := keyArgs p a m h z zero zero zero w
  exact le_trans (Common.one_le_succ _) (listed t _ x _ _ (unit_lt m hq) (.eqRefl _)).andE₁

theorem pieceClass.identityOrder_eq (h w v : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j) :
    Γ ⊢[PRAAx] identityOrder targetTag p a m h z v ≐ identityOrder sourceTag p a m h z w := by
  have hq := le_trans hp.andE₁ (le_base_pw (signatureDepth_pos a m h))
  have perm := adjoint_permutation hq (pieceClass.adjointBasis h hp c)
  unfold identityOrder
  refine (count_at targetTag _ _ _).eqTrans (Prf.eqTrans ?_ (count_at sourceTag _ _ _).eqSymm)
  refine sum_natural (f := classBody targetTag) (g := classBody sourceTag) perm ?_
  unfold reindexes
  ipra_enter [hi] with [hp,c] using [Fermat.subst_prime,subst_pieceClass,subst_keyCount,subst_size,
    subst_inst2,subst_pairT,subst_unit,subst_adjointData,subst_pieceGram,subst_pieceDualGram,
    subst_signatureDepth,subst_ap2,subst_keyArgs]
  ipra_scope X _ _ shifting [p,a,m,h,z,w,v]
  let q := pw p' (signatureDepth a' m' h')
  let J := pieceGram p' a' m' h' z'
  let H := pieceDualGram p' a' m' h' z'
  ipra_rw [adjointBody_at q m' J H X] using [subst_inst2]
  exact ipra_chain [class_body_at targetTag _ _ _,pieceClass.adjointTest w' v' hp c hi,
    ← class_body_at sourceTag _ _ _]

#print axioms identityOrder_pos
#print axioms pieceClass.identityOrder_eq

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
