import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovSilent
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovMeasured

/-! A common test vector for comparing bases with the same
last dual row. If it lies in the middle complement of the
reference basis, its coordinates in the second basis vanish
at every chain position from r to L, including position r. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def auxiliaryChart (U X Y : PTm 3) (v b h d W : PTm 2) (p N L z s x : PTm n) :=
  intertwines U X Y p N z s ⋏ coordinates U v b p N L z s ⋏
  flag Y h d p N L s ⋏ inst2 h L s ≐ L ⋏ lastDual W U N L x s

ipra_subst auxiliaryChart

theorem last_sample (U : PTm 3) (v b W : PTm 2) (p N L z s x j : PTm n)
    (hn : Γ ⊢[PRAAx] lt L N)
    (k : Γ ⊢[PRAAx] coordinates U v b p N L z s)
    (w : Γ ⊢[PRAAx] lastDual W U N L x s)
    (hj : Γ ⊢[PRAAx] le j L) :
    Γ ⊢[PRAAx] rem (inst2 b L (pairT j s)) p ≐ rem (dot W v N x (pairT j z)) p := by
  have a := coords_at _ _ _ _ _ _ _ _ _ k (le_trans hj (le_add_right L L))
  refine Prf.eqTrans ?_ (congrAp2 remF (read_dual _ _ _ _ _ _ _ _ w).eqSymm (.eqRefl _))
  ipra_elim a at L with [hn] using [image,subst_dot]

theorem same_last (U : PTm 3) (v b W : PTm 2) (p N L R z s a x : PTm n)
    (hn : Γ ⊢[PRAAx] lt L N) (hr : Γ ⊢[PRAAx] le R L)
    (k : Γ ⊢[PRAAx] coordinates U v b p N L z s)
    (w : Γ ⊢[PRAAx] lastDual W U N L x s)
    (k' : Γ ⊢[PRAAx] coordinates U v b p N L z a)
    (w' : Γ ⊢[PRAAx] lastDual W U N L x a)
    (obs : Γ ⊢[PRAAx] silent b p L R s) :
    Γ ⊢[PRAAx] silent b p L R a := by
  unfold silent
  ipra_enter [hj] with [hn,hr,k,w,k',w'] using [subst_coordinates,subst_lastDual]
  have hi := le_trans (Order.le_of_lt_succ hj) hr
  have e := last_sample U v b W _ _ _ _ _ _ _ hn k w hi
  have f := last_sample U v b W _ _ _ _ _ _ _ hn k' w' hi
  exact f.eqTrans (e.eqSymm.eqTrans (obs.allOpen.wk.impE hj))

theorem auxiliary (U X Y : PTm 3) (v b h d W : PTm 2) (p N r R z s a x : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt (r+R) N)
    (orbit : Γ ⊢[PRAAx] columns X v p N (r+R) z)
    (first : Γ ⊢[PRAAx] auxiliaryChart U X Y v b h d W p N (r+R) z s x)
    (second : Γ ⊢[PRAAx] auxiliaryChart U X Y v b h d W p N (r+R) z a x)
    (start : Γ ⊢[PRAAx] misses b h p N s r (pairT zero s))
    (u : Γ ⊢[PRAAx] units d p (r+R) a)
    (top : Γ ⊢[PRAAx] topLevels h N (r+R) r a) :
    Γ ⊢[PRAAx] clearFrom b p (r+R) r (pairT zero a) := by
  unfold auxiliaryChart at first second
  ipra_rcases first as ⟨i,k,f,l,w⟩
  ipra_rcases second as ⟨i',k',f',l',w'⟩
  have c := new_columns _ _ _ _ _ _ _ _ _ _ hp orbit i k
  have c' := new_columns _ _ _ _ _ _ _ _ _ _ hp orbit i' k'
  have e := delayed _ _ _ _ _ _ _ _ _ hp hn f l c start
  exact recover_zeros _ _ _ _ _ _ _ _ _ hp hn f' l' u top c'
    (same_last U v b W _ _ _ _ _ _ _ _ hn (le_add_left R r) k w k' w' e)

#print axioms auxiliary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
