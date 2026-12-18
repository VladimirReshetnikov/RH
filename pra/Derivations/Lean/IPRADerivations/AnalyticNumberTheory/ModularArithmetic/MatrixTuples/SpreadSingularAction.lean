import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularLinear

/-! Pack the row residues to get the action on vector words.
If a matrix passes the trivial-kernel test, a collision
forces the vector difference to be zero. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def outputBody : PTm 2 :=
  let a := fstT (var 1)
  rowValue (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (sndT (var 1)) (var 0)

def act (p N w l u : PTm n) := word outputBody p N (rowData p N w l u)

def diff (p N u v : PTm n) := plusWord p N u (scaleWord p N (monus p one) v)

ipra_subst act
ipra_subst diff [subst_plusWord,subst_scaleWord]

theorem output_at (p N w l u i : PTm n) :
    Γ ⊢[PRAAx] inst2 outputBody i (rowData p N w l u) ≐ rowValue p N w l u i := by
  unfold rowData args
  ipra_eval [outputBody,subst_rowValue]

theorem act_lt (p N w l u : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt (act p N w l u) (pw p N) := below _ _ _ _ hp

theorem act_digit (p N w l u i : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] digit p (act p N w l u) i ≐ rem (rowValue p N w l u i) p :=
  (read_word _ _ _ _ _ hp hi).eqTrans (congrAp2 remF (output_at _ _ _ _ _ _) (.eqRefl _))

theorem diff_kernel (p N w l u v : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (e : Γ ⊢[PRAAx] act p N w l u ≐ act p N w l v) :
    Γ ⊢[PRAAx] vanishes p N w l (diff p N u v) ≐ one := by
  refine all_rows _ _ _ _ _ ?_
  ipra_enter [hi] with [hp,e] using [subst_rowValue,subst_diff,subst_act]
  refine difference_row _ _ _ _ _ _ _ hp ?_
  ipra_rw [← act_digit _ _ _ _ _ _ hp hi,← act_digit _ _ _ _ _ _ hp hi,e]
    using [subst_rowValue,subst_digit,subst_act]

theorem diff_zero (p N u v : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hu : Γ ⊢[PRAAx] lt u (pw p N)) (hv : Γ ⊢[PRAAx] lt v (pw p N))
    (h : Γ ⊢[PRAAx] diff p N u v ≐ zero) : Γ ⊢[PRAAx] u ≐ v := by
  have pos := le_trans Common.one_le_two hp
  have left : Γ ⊢[PRAAx] plusWord p N v (diff p N u v) ≐ u := by
    refine (padd_comm p N pos v _).eqTrans ((padd_assoc p N pos u (pneg p N v) v).eqTrans ?_)
    have z := (padd_comm p N pos (pneg p N v) v).eqTrans (padd_neg p N pos v)
    change Γ ⊢[PRAAx] plusWord p N u (padd p N (pneg p N v) v) ≐ u
    ipra_rw [z] using [subst_plusWord]
    exact padd_zero_right p N pos hu
  ipra_rw [h] at left using [subst_plusWord]
  exact left.eqSymm.eqTrans (padd_zero_right p N pos hv)

theorem injective (p N w l u v : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] regularAt p N w l)
    (hu : Γ ⊢[PRAAx] lt u (pw p N)) (hv : Γ ⊢[PRAAx] lt v (pw p N))
    (e : Γ ⊢[PRAAx] act p N w l u ≐ act p N w l v) : Γ ⊢[PRAAx] u ≐ v := by
  have fit : Γ ⊢[PRAAx] lt (diff p N u v) (pw p N) :=
    padd_lt _ _ _ _ (le_trans Common.one_le_two hp)
  have k := diff_kernel _ _ _ _ _ _ hp e
  refine diff_zero _ _ _ _ hp hu hv ?_
  ipra_elim a at (diff p N u v) with [fit,k] using [regularAt,subst_vanishes]

#print axioms act_digit
#print axioms diff_kernel
#print axioms diff_zero
#print axioms injective

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
