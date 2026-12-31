import IPRADerivations.Algebra.QuadraticCongrRestriction
import IPRADerivations.Algebra.QuadraticMatrixBlocks
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticMatrixPatch

/-! # Products of patched quadratic matrices

Multiplying a patched matrix by a common right factor recovers the
local product modulo each prime power, also when a column of the
product is read in consecutive blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftQ liftZ subst_args)
open LeanProofs.IPRA.AnalyticNumberTheory
open ModularArithmetic.PrimePowerCRT (part_dvd_of_dvd primePart subst_primePart part_positive)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem patch_product (F W : QBody) (a b : ZT n) (N K z y p i j : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt p (succ K)) :
    Γ ⊢[PRAAx] congr (product (patch F) W a b N i j (pairT K z) y)
      (product F W a b N i j (pairT p z) y) (primePart p K) := by
  refine product_mod_left _ _ _ _ _ _ _ _ _ _ _ _ _ (part_positive p K hp) ?_
  ipra_enter [_ht] with [hk,hp,hl] using [subst_primePart,subst_pairT,Fermat.subst_prime]
  exact patch_cell F _ _ _ _ _ hk hp hl

theorem patch_blocks (F W : QBody) (a b : ZT n) (N R K z y p i j k : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt p (succ K)) :
    Γ ⊢[PRAAx] congr (product (patch F) W a b N (i*R+k) j (pairT K z) y)
      ((blocks F W).cell i k (pairT p (blockArgs a b R N j z y))) (primePart p K) :=
  congr_trans (patch_product F W a b N K z y p (i*R+k) j hk hp hl)
    (congr_symm (congr_of_eq (part_positive p K hp) (blocks_at F W a b R N j z y p i k)))

/-- Patching commutes with multiplication and reduction to a divisor. -/
theorem patch_blocks_restrict (F W : QBody) (a b : ZT n) (N R K d z y i j k : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hd : Γ ⊢[PRAAx] dvd d K) :
    Γ ⊢[PRAAx] congr (product (patch F) W a b N (i*R+k) j (pairT K z) y)
      ((patch (blocks F W)).cell i k (pairT d (blockArgs a b R N j z y))) d := by
  have pos := OrderTactics.one_le_of_mul_left (le_congr (.eqRefl one) (factor_of_dvd hd) hk)
  refine congr_patch _ _ _ _ _ _ pos ?_
  ipra_enter [hl,hp] with [hk] using
    [liftQ,liftZ,product,sum,termArgs,ZB.subst_sum,blockArgs,subst_args,subst_pairT]
  ipra_scope p sh Δ
  have div : Δ ⊢[PRAAx] dvd (sh d) (sh K) := (Gcd.shift_dvd hd).wk2
  have bound := lt_of_lt_of_le hl (Order.succ_le_succ (dvd_le_of_pos div (Common.pos_of_one_le hk)))
  exact congr_restrict _ _ _ _ (part_positive p (sh K) hp) (part_dvd_of_dvd p _ _ hp hk div)
    (patch_blocks F W (liftZ a) (liftZ b) (sh N) (sh R) (sh K) (sh z) (sh y) p
      (sh i) (sh j) (sh k) hk hp bound)

#print axioms patch_product
#print axioms patch_blocks
#print axioms patch_blocks_restrict

end LeanProofs.IPRA.QBody
