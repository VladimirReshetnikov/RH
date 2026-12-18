import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovIntertwine

/-! Each admissible basis may have its own matrix Y and
coordinate reader U. The original matrix and orbit have the
same parameter z across the family. Only the product of the
chain entries matters for the last evaluation. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coordinates (U : PTm 3) (v b : PTm 2) (p N L z s : PTm n) :=
  Fm.all (le (var 0) (Syn.shift L+Syn.shift L) ⟶
    image U v b (Syn.shift p) (Syn.shift N) (Syn.shift s)
      (pairT (var 0) (Syn.shift z)) (pairT (var 0) (Syn.shift s)))

def basisData (U X Y : PTm 3) (v b h d : PTm 2) (p N L z s : PTm n) :=
  intertwines U X Y p N z s ⋏ coordinates U v b p N L z s ⋏
  flag Y h d p N L s ⋏ inst2 h L s ≐ L ⋏ leading b h d p N s zero

ipra_subst coordinates [Syn.subst_shift,Syn.shift_subst]
ipra_subst basisData

theorem coords_at (U : PTm 3) (v b : PTm 2) (p N L z s i : PTm n)
    (k : Γ ⊢[PRAAx] coordinates U v b p N L z s) (hi : Γ ⊢[PRAAx] le i (L+L)) :
    Γ ⊢[PRAAx] image U v b p N s (pairT i z) (pairT i s) := by
  ipra_elim k at i with [hi] using [coordinates,subst_image]

theorem new_columns (U X Y : PTm 3) (v b : PTm 2) (p N L z s : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (a : Γ ⊢[PRAAx] columns X v p N L z)
    (e : Γ ⊢[PRAAx] intertwines U X Y p N z s)
    (k : Γ ⊢[PRAAx] coordinates U v b p N L z s) :
    Γ ⊢[PRAAx] columns Y b p N L s := by
  unfold columns
  ipra_enter [hi] with [hp,e,k] using [subst_intertwines,subst_coordinates,subst_rightStep]
  have step := a.allOpen.wk.impE hi
  exact transfer_step U X Y v b _ _ _ _ _ _ _ _ hp e step
    (coords_at _ _ _ _ _ _ _ _ _ k (le_of_lt hi)) (coords_at _ _ _ _ _ _ _ _ _ k hi)

theorem last_row (U X Y : PTm 3) (v b h d : PTm 2) (p N L z s t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt L N)
    (a : Γ ⊢[PRAAx] columns X v p N L z)
    (k : Γ ⊢[PRAAx] basisData U X Y v b h d p N L z s)
    (ht : Γ ⊢[PRAAx] le t L) :
    Γ ⊢[PRAAx] rem (dot (rowB U) v N (pairT L s) (pairT t z)) p ≐
      rem (expected d L t s) p := by
  unfold basisData at k
  ipra_rcases k as ⟨e,u,f,l,b₀⟩
  have arrived := terminal Y _ _ _ _ _ _ _ hp hn f l b₀ (new_columns _ _ _ _ _ _ _ _ _ _ hp a e u)
  have m := coords_at _ _ _ _ _ _ _ _ _ u (le_trans ht (le_add_right L L))
  have readout : Γ ⊢[PRAAx] rem (inst2 b L (pairT t s)) p ≐
      rem (dot (rowB U) v N (pairT L s) (pairT t z)) p := by
    ipra_elim m at L with [hn] using [image,subst_dot]
  refine readout.eqSymm.eqTrans ?_
  ipra_elim arrived at t with [ht] using [arrival,subst_expected]

#print axioms last_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
