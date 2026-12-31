import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalReading
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalResidueColumn
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerDetection

/-! # Local criterion for equality of integral column codes

Rounding an integral column modulo k preserves its congruence at every
prime to precision vₚ(k). Conversely those local tests determine each
rounded digit by the Chinese remainder theorem. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalResidueColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT (part_dvd detect)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val subst_val)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (dg_lt rem_of_lt)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open RationalBlockTriangular (matAdd_congr_matEq matAdd_zero_right)
open RationalDigitColumns (column subst_column cell_read word_eq)
open RationalIntegralBlocks (integerRect subst_integerRect integral_of_integer)
open RationalMatrixAlgebra (matEq_refl matEq_trans)
open RationalMatrixValuation
open RationalNaturalScaling (scale_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y m k p i a b : PTm n}

def localCongr (X Y m k : PTm n) :=
  Fm.all (le (var 0) (Syn.shift k) ⟶ prime (var 0) ⟶
    modAt (var 0) (val (var 0) (Syn.shift k)) (Syn.shift X) (Syn.shift Y) (Syn.shift m) one)

ipra_subst localCongr [Syn.shift_subst,Syn.subst_shift,subst_prime,subst_modAt,subst_val]

theorem local_congr_at (h : Γ ⊢[PRAAx] localCongr X Y m k)
    (hp : Γ ⊢[PRAAx] prime p) (hle : Γ ⊢[PRAAx] le p k) :
    Γ ⊢[PRAAx] modAt p (val p k) X Y m one := by
  ipra_elim h at p with [hle,hp] using [localCongr,subst_prime,subst_modAt,subst_val]

theorem round_at (hp : Γ ⊢[PRAAx] prime p) (ix : Γ ⊢[PRAAx] integerRect X m one)
    (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] modAt p (val p k) (column m k (code X m k k)) X m one := by
  have q := (round ix hk (le_refl k)).andE₂
  have z := natAt (k := val p k) hp (integral_of_integer hp q.andE₁)
    ((part_dvd p k).eqTrans (rem_zero _).eqSymm)
  exact transAt hp (eqAt hp q.andE₂) (transAt hp (addAt hp (eqAt hp (matEq_refl X m one)) z)
    (eqAt hp (matEq_trans (matAdd_congr_matEq (matEq_refl X m one) (scale_zero _ _ _))
      (matAdd_zero_right X m one))))

private theorem digit_of_local (hk : Γ ⊢[PRAAx] le one k) (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] localCongr (column m k a) (column m k b) m k) :
    Γ ⊢[PRAAx] dg k i a ≐ dg k i b := by
  have pos := Common.pos_of_one_le hk
  refine (rem_of_lt pos (dg_lt pos i a)).eqSymm.eqTrans
    ((detect k _ _ hk ?_).eqTrans (rem_of_lt pos (dg_lt pos i b)))
  ipra_enter [hl,hp] with [hi,h] using [subst_localCongr,subst_column,dg]
  exact natural_reading hp (local_congr_at h hp (Order.le_of_lt_succ hl)) hi (le_refl one)
    (cell_read _ _ hi (le_refl one)) (cell_read _ _ hi (le_refl one))

theorem word_of_local (hk : Γ ⊢[PRAAx] le one k)
    (ha : Γ ⊢[PRAAx] lt a (pw k m)) (hb : Γ ⊢[PRAAx] lt b (pw k m))
    (h : Γ ⊢[PRAAx] localCongr (column m k a) (column m k b) m k) :
    Γ ⊢[PRAAx] a ≐ b := by
  have same : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      dg (Syn.shift k) (var 0) (Syn.shift a) ≐ dg (Syn.shift k) (var 0) (Syn.shift b)) := by
    ipra_enter [hi] with [hk,h] using [subst_localCongr,subst_column]
    exact digit_of_local hk hi h
  exact word_eq hk ha hb (same.allOpen.wk.impE .hyp0)

theorem code_iff (X Y m k : PTm n) (ix : Γ ⊢[PRAAx] integerRect X m one)
    (iy : Γ ⊢[PRAAx] integerRect Y m one) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] Fm.iff (code X m k k ≐ code Y m k k) (localCongr X Y m k) := by
  refine .iffI ?_ ?_
  · unfold localCongr
    ipra_enter [e,_hl,hp] with [ix,iy,hk] using [subst_integerRect,subst_code,subst_modAt,subst_val]
    have a := round_at hp ix hk
    ipra_rw [e] at a using [subst_modAt,subst_column]
    exact transAt hp (symmAt hp a) (round_at hp iy hk)
  ipra_enter [h] with [ix,iy,hk]
  refine word_of_local hk (code_lt X m k hk) (code_lt Y m k hk) ?_
  unfold localCongr
  ipra_enter [hl,hp] with [h,ix,iy,hk] using
    [subst_localCongr,subst_integerRect,subst_column,subst_code,subst_modAt,subst_val]
  exact transAt hp (round_at hp ix hk)
    (transAt hp (local_congr_at h hp hl) (symmAt hp (round_at hp iy hk)))

#print axioms local_congr_at
#print axioms round_at
#print axioms word_of_local
#print axioms code_iff

end LeanProofs.IPRA.Analysis.RationalResidueColumn
